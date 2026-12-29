import Watertight.Machine
import Watertight.Reader

/-! # `u32` reads the number the specification says -/

namespace Watertight
open Wasm Wasm.SmallStep

/-! ## Bytes in words -/

set_option maxRecDepth 10000 in
theorem low_bits : ∀ n < 256, (UInt32.ofNat n &&& 127).toNat = n % 128 := by decide

set_option maxRecDepth 10000 in
theorem high_bit : ∀ n < 256, UInt32.ofNat n &&& 128 = 0 ↔ n < 128 := by decide

theorem byte_word (x : UInt8) : x.toUInt32 = UInt32.ofNat x.toNat := by
  apply UInt32.toNat.inj
  simp

/-- Adding seven more bits above `shift` neither overlaps nor overflows. -/
theorem next_value {value shift digit : UInt32} {k : Nat} (hs : shift.toNat = k) (hk : k ≤ 28)
    (hv : value.toNat < 2 ^ k) (hd : digit.toNat * 2 ^ k < 2 ^ 32) :
    (value ||| (digit <<< (shift % 32))).toNat = value.toNat + 2 ^ k * digit.toNat := by
  have h32 : (shift % 32).toNat = k := by
    rw [UInt32.toNat_mod, hs]; exact Nat.mod_eq_of_lt (by simp; omega)
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, h32, Nat.mod_eq_of_lt (show k < 32 by omega),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt hd, Nat.or_comm, Nat.mul_comm digit.toNat,
    ← Nat.two_pow_add_eq_or_of_lt hv, Nat.add_comm]

/-! ## The loop -/

def u32Frame : ControlFrame :=
  ⟨.loop, 0, 0, u32Loop, [.localGet 2, .localGet 0], []⟩

/-- The machine at the start of a turn of the loop. -/
def turn {α : Type} (store : MachineStore α) (calls : List CallFrame) (pos stop value shift byte : UInt32) :
    Config α :=
  ⟨.running ⟨⟨[.i32 pos, .i32 stop], [.i32 value, .i32 shift, .i32 byte], []⟩,
    u32Loop, 2, [], [u32Frame], calls⟩, store⟩

/-- The two results on the stack, the position on top. -/
def results : Option (Nat × Nat) → List Value
  | some (v, q) => [.i32 (UInt32.ofNat q), .i32 (UInt32.ofNat v)]
  | none => [.i32 0, .i32 0]

set_option maxHeartbeats 4000000 in
theorem loop_reads {α : Type} {store : MachineStore α} {calls : List CallFrame} (hcalls : Local store calls)
    {stop : UInt32} (hstop : stop.toNat ≤ store.wasm.mem.pages * 65536) (n : Nat) :
    ∀ (k : Nat) (pos value shift byte : UInt32), n + k = 32 → k ≤ 28 → 7 ∣ k → shift.toNat = k →
      value.toNat < 2 ^ k →
      Reaches (turn store calls pos stop value shift byte)
        (after store 2 (results ((read store.wasm.mem.bytes stop.toNat n pos.toNat).map
          fun (m, q) => (value.toNat + 2 ^ k * m, q))) calls) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k pos value shift byte hnk hk hdvd hshift hvalue
    unfold turn u32Loop
    go
    by_cases hpos : pos.toNat < stop.toNat
    case neg =>
      refine .head (iff_true (by rw [ite_eq_left (by simpa [UInt32.le_iff_toNat_le] using hpos)]; decide)) ?_
      unfold giveUp
      go
      rw [read, ite_eq_right hpos]
      exact reaches_ret hcalls
    refine .head (iff_false (by
      rw [ite_eq_right (by simpa [UInt32.le_iff_toNat_le] using hpos)])) ?_
    refine .head (.exitControl rfl) ?_
    go
    refine .head (.load8U rfl (by simp; omega)) ?_
    go
    have hbyte := (store.wasm.mem.read8 (pos + 0)).toNat_lt
    have hread : store.wasm.mem.read8 (pos + 0) = store.wasm.mem.bytes pos.toNat := by
      simp [Mem.read8]
    rw [hread] at hbyte ⊢
    obtain ⟨x, hx⟩ : ∃ x, store.wasm.mem.bytes pos.toNat = x := ⟨_, rfl⟩
    rw [hx] at hbyte ⊢
    have hword : x.toUInt32.toNat = x.toNat := by simp
    have hnext : (pos + 1).toNat = pos.toNat + 1 := by
      have := stop.toNat_lt
      rw [UInt32.toNat_add]; simp; omega
    have hlow : (x.toUInt32 &&& 127).toNat = x.toNat % 128 := by rw [byte_word]; exact low_bits _ hbyte
    have hhigh : x.toUInt32 &&& 128 = 0 ↔ x.toNat < 128 := by rw [byte_word]; exact high_bit _ hbyte
    have hlast : shift = 28 ↔ k = 28 := by rw [← UInt32.toNat_inj, hshift]; rfl
    have hbig : x.toUInt32 > 15 ↔ 15 < x.toNat := by rw [gt_iff_lt, UInt32.lt_iff_toNat_lt, hword]; rfl
    by_cases hbad : k = 28 ∧ 15 < x.toNat
    · -- The fifth byte holds more than the four bits that are left.
      refine .head (iff_true (by simp [hlast, hbig, hbad])) ?_
      unfold giveUp
      go
      have : n = 4 := by omega
      subst this
      have hnone : read store.wasm.mem.bytes stop.toNat 4 pos.toNat = none := by
        rw [read, ite_eq_left hpos, hx]
        split
        · rw [ite_eq_right (by omega)]
        · rfl
      rw [hnone]
      exact reaches_ret hcalls
    refine .head (iff_false (by
      by_cases h28 : k = 28
      · have : ¬ 15 < x.toNat := fun h => hbad ⟨h28, h⟩
        simp [hbig, this]
      · simp [hlast, h28])) ?_
    refine .head (.exitControl rfl) ?_
    go
    rw [UInt32.add_comm 1 pos, UInt32.add_comm 7 shift]
    have hroom : x.toNat % 128 * 2 ^ k < 2 ^ 32 := by
      obtain h28 | h21 : k = 28 ∨ k ≤ 21 := by omega
      · subst h28; have : ¬ 15 < x.toNat := fun h => hbad ⟨rfl, h⟩
        omega
      · calc x.toNat % 128 * 2 ^ k ≤ 128 * 2 ^ 21 :=
              Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) h21)
          _ < 2 ^ 32 := by norm_num
    have hvalue' := next_value hshift hk hvalue (hlow ▸ hroom)
    rw [hlow] at hvalue'
    generalize value ||| ((x.toUInt32 &&& 127) <<< (shift % 32)) = value' at hvalue' ⊢
    by_cases hmore : x.toNat < 128
    · -- The last byte.
      refine .head (br_if_false (hhigh.mpr hmore)) ?_
      refine .head (.exitControl rfl) ?_
      go
      have hfits : x.toNat < 2 ^ n := by
        obtain h28 | h21 : k = 28 ∨ k ≤ 21 := by omega
        · have : ¬ 15 < x.toNat := fun h => hbad ⟨h28, h⟩
          have : n = 4 := by omega
          subst this; omega
        · exact lt_of_lt_of_le hmore (Nat.pow_le_pow_right (n := 2) (by omega) (show 7 ≤ n by omega))
      have hlastread : read store.wasm.mem.bytes stop.toNat n pos.toNat = some (x.toNat, pos.toNat + 1) := by
        rw [read, ite_eq_left hpos, hx, ite_eq_left hmore, ite_eq_left hfits]
      rw [hlastread]
      have h1 : UInt32.ofNat (value.toNat + 2 ^ k * x.toNat) = value' := by
        rw [← UInt32.ofNat_toNat (x := value'), hvalue', Nat.mod_eq_of_lt hmore]
      have h2 : UInt32.ofNat (pos.toNat + 1) = pos + 1 := by
        rw [← hnext, UInt32.ofNat_toNat]
      simp only [Option.map_some, results, h1, h2]
      exact reaches_end hcalls
    · -- One more byte follows.
      have hk21 : k ≤ 21 := by
        by_contra h
        exact hbad ⟨by omega, by omega⟩
      refine .head (.brIf (fun h => hmore (hhigh.mp h)) rfl) ?_
      have hshift' : (shift + 7).toNat = k + 7 := by
        rw [UInt32.toNat_add, hshift]; simp; omega
      have hbits : x.toNat % 128 = x.toNat - 128 := by omega
      have hsmall : value'.toNat < 2 ^ (k + 7) := by
        rw [hvalue', pow_add]
        have : 2 ^ k * (x.toNat % 128 + 1) ≤ 2 ^ k * 2 ^ 7 := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add] at this
        omega
      have next := ih (n - 7) (by omega) (k + 7) (pos + 1) value' (shift + 7) x.toUInt32
        (by omega) (by omega) (by omega) hshift' hsmall
      rw [hnext, hvalue', hbits] at next
      have hsame : (read store.wasm.mem.bytes stop.toNat n pos.toNat).map
            (fun (m, q) => (value.toNat + 2 ^ k * m, q)) =
          (read store.wasm.mem.bytes stop.toNat (n - 7) (pos.toNat + 1)).map
            (fun (m, q) => (value.toNat + 2 ^ k * (x.toNat - 128) + 2 ^ (k + 7) * m, q)) := by
        rw [read, ite_eq_left hpos, hx, ite_eq_right hmore, ite_eq_left (show 7 < n by omega)]
        cases read store.wasm.mem.bytes stop.toNat (n - 7) (pos.toNat + 1) with
        | none => simp only [Option.map_none]
        | some r =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
          rw [pow_add]; ring
      rw [hsame]
      exact next

/-- What `u32` gives for a memory: value and next position, or 0 and 0. -/
theorem u32_reaches {α : Type} {store : MachineStore α} {calls : List CallFrame} (hcalls : Local store calls)
    {pos stop : UInt32} (hstop : stop.toNat ≤ store.wasm.mem.pages * 65536) :
    Reaches ⟨.running ⟨⟨[.i32 pos, .i32 stop], [.i32 0, .i32 0, .i32 0], []⟩, u32Function.body, 2, [], [], calls⟩, store⟩
      (after store 2 (results (read store.wasm.mem.bytes stop.toNat 32 pos.toNat)) calls) := by
  refine .head .loop ?_
  have h := loop_reads hcalls hstop 32 0 pos 0 0 0 rfl (by omega) (by omega) rfl (by simp)
  have hid : (read store.wasm.mem.bytes stop.toNat 32 pos.toNat).map
      (fun (m, q) => ((0 : UInt32).toNat + 2 ^ 0 * m, q)) = read store.wasm.mem.bytes stop.toNat 32 pos.toNat := by
    cases read store.wasm.mem.bytes stop.toNat 32 pos.toNat <;> simp
  rw [hid] at h
  exact h

end Watertight
