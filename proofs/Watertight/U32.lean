import Watertight.Machine
import Watertight.Reader

/-! # `u32` reads the number the specification says -/

namespace Watertight
open Wasm Wasm.SmallStep

set_option maxRecDepth 10000 in
theorem low_bits (x : UInt8) : (x.toUInt32 &&& 127).toNat = x.toNat % 128 ∧ (x.toUInt32 &&& 128 = 0 ↔ x.toNat < 128) := by
  have h : ∀ n < 256, (UInt32.ofNat n &&& 127).toNat = n % 128 ∧ (UInt32.ofNat n &&& 128 = 0 ↔ n < 128) := by decide
  simpa using h x.toNat x.toNat_lt

theorem word_of {w : UInt32} {n : Nat} (h : w.toNat = n) : UInt32.ofNat n = w := by simp [← h]

/-- More bits above `shift` neither overlap nor overflow. -/
theorem next_value {value shift digit : UInt32} (hs : shift.toNat < 32) (hv : value.toNat < 2 ^ shift.toNat)
    (hd : digit.toNat * 2 ^ shift.toNat < 2 ^ 32) :
    (value ||| (digit <<< (shift % 32))).toNat = value.toNat + 2 ^ shift.toNat * digit.toNat := by
  have h : (shift % 32).toNat = shift.toNat := by simpa using Nat.mod_eq_of_lt hs
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, h, Nat.mod_eq_of_lt hs, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hd,
    Nat.or_comm, Nat.mul_comm digit.toNat, ← Nat.two_pow_add_eq_or_of_lt hv, Nat.add_comm]

/-- The two results on the stack, the position on top, when `value` and `pos` were reached before the rest was read. -/
def results (value shift pos : Nat) : Option (Nat × Nat) → List Value
  | some (v, k) => [.i32 (UInt32.ofNat (pos + k)), .i32 (UInt32.ofNat (value + 2 ^ shift * v))]
  | none => [.i32 0, .i32 0]

theorem loop_reads {α : Type} {store : MachineStore α} {calls : List CallFrame} (hcalls : Local store calls)
    {stop : UInt32} (hstop : stop.toNat ≤ store.wasm.mem.pages * 65536) (n : Nat) (pos value shift byte : UInt32)
    (hn : n + shift.toNat = 32) (hs : 7 ∣ shift.toNat ∧ shift.toNat ≤ 28) (hv : value.toNat < 2 ^ shift.toNat) :
    Reaches ⟨.running ⟨⟨[.i32 pos, .i32 stop], [.i32 value, .i32 shift, .i32 byte], []⟩, u32Loop, 2, [],
        [⟨.loop, 0, 0, u32Loop, [.localGet 2, .localGet 0], []⟩], calls⟩, store⟩
      (after store 2 (results value.toNat shift.toNat pos.toNat (read store.wasm.mem.bytes stop.toNat n pos.toNat)) calls) := by
  have := stop.toNat_lt
  rw [read, u32Loop, giveUp]
  by_cases hpos : pos.toNat < stop.toNat
  case neg => go; simpa [hpos, results] using reaches_ret hcalls rfl
  go
  simp only [Mem.read8, UInt32.add_zero, hpos, ite_true]
  generalize store.wasm.mem.bytes pos.toNat = x
  obtain ⟨hlow, hhigh⟩ := low_bits x
  have hs : shift.toNat = 0 ∨ shift.toNat = 7 ∨ shift.toNat = 14 ∨ shift.toNat = 21 ∨ shift.toNat = 28 := by omega
  have hx := x.toNat_lt
  by_cases hbad : shift.toNat = 28 ∧ 15 < x.toNat
  · go
    obtain rfl : n = 4 := by omega
    exact reaches_ret hcalls (by simp [results, show ¬ x.toNat < 16 by omega])
  have hvalue := next_value (digit := x.toUInt32 &&& 127) (by omega) hv
    (by rw [hlow]; rcases hs with h | h | h | h | h <;> simp [h] <;> omega)
  have hpow : 2 ^ (shift.toNat + 7) = 128 * 2 ^ shift.toNat := by ring
  have hnext : (1 + pos).toNat = pos.toNat + 1 := by simp; omega
  by_cases hmore : x.toNat < 128
  · go
    have hfits : x.toNat < 2 ^ n := by
      rcases hs with h | h | h | h | h <;> obtain rfl : n = 32 - shift.toNat := by omega
      all_goals simp [h]; omega
    simp only [hmore, hfits, ite_true, results]
    rw [word_of hnext, word_of (by rw [hvalue, hlow, Nat.mod_eq_of_lt hmore])]
    exact reaches_end hcalls rfl
  · go
    refine .head (.brIf (mt hhigh.mp hmore) rfl) ?_
    have hshift : (7 + shift).toNat = shift.toNat + 7 := by simp; omega
    have next := loop_reads hcalls hstop (n - 7) (1 + pos) (value ||| ((x.toUInt32 &&& 127) <<< (shift % 32))) (7 + shift)
      x.toUInt32 (by omega) (by omega) (by
        rw [hshift, hvalue, hpow, hlow]; nlinarith [Nat.mod_lt x.toNat (show 128 > 0 by omega)])
    rw [hnext, hvalue, hshift, hlow, show x.toNat % 128 = x.toNat - 128 by omega] at next
    refine cast (congrArg (fun r => Reaches _ (after store 2 r calls)) ?_) next
    rw [ite_eq_right hmore, ite_eq_left (by omega)]
    cases read store.wasm.mem.bytes stop.toNat (n - 7) (pos.toNat + 1) <;> simp only [Option.map, results, hpow]
    ring_nf
termination_by n

/-- What `u32` gives for a memory: value and next position, or 0 and 0. -/
theorem u32_reaches {α : Type} {store : MachineStore α} {calls : List CallFrame} (hcalls : Local store calls)
    {pos stop : UInt32} (hstop : stop.toNat ≤ store.wasm.mem.pages * 65536) :
    Reaches ⟨.running ⟨⟨[.i32 pos, .i32 stop], [.i32 0, .i32 0, .i32 0], []⟩, u32Function.body, 2, [], [], calls⟩, store⟩
      (after store 2 (results 0 0 pos.toNat (read store.wasm.mem.bytes stop.toNat 32 pos.toNat)) calls) :=
  .head .loop (loop_reads hcalls hstop 32 pos 0 0 0 rfl (by simp) (by simp))

end Watertight
