import Watertight.Machine
import Watertight.Reader

/-! # `u32` reads the number the specification says -/

namespace Watertight
open Wasm Wasm.SmallStep

set_option maxRecDepth 10000 in
theorem low_bits (x : UInt8) : (x.toUInt32 &&& 127).toNat = x.toNat % 128 := by
  have h : ∀ n < 256, (UInt32.ofNat n &&& 127).toNat = n % 128 := by decide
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

/-- What a step leaves to the bytes after it: `value` holds the bits below `shift`, and `n` bits are left to read. -/
def Reads {α : Type} (store : MachineStore α) (calls : List CallFrame) (stop : UInt32) (code : Program) (n shift : Nat) : Prop :=
  ∀ pos value byte : UInt32, value.toNat < 2 ^ shift →
    Reaches ⟨.running ⟨⟨[.i32 pos, .i32 stop], [.i32 value, .i32 byte], []⟩, code, 2, [], [], calls⟩, store⟩
      (after store 2 (results value.toNat shift pos.toNat (read store.wasm.mem.bytes stop.toNat n pos.toNat)) calls)

section
variable {α : Type} {store : MachineStore α} {calls : List CallFrame} {stop : UInt32}

theorem step_reads (hcalls : Local store calls) (hstop : stop.toNat ≤ store.wasm.mem.pages * 65536) {rest : Program}
    {shift : UInt32} (hs : shift.toNat ≤ 21) (hrest : Reads store calls stop rest (25 - shift.toNat) (shift.toNat + 7)) :
    Reads store calls stop (u32Step shift rest) (32 - shift.toNat) shift.toNat := by
  intro pos value byte hv
  have := stop.toNat_lt
  rw [read, u32Step, giveUp]
  by_cases hpos : pos.toNat < stop.toNat
  case neg => go; simpa [hpos, results] using reaches_ret hcalls rfl
  go
  simp only [Mem.read8, UInt32.add_zero, hpos, ite_true]
  generalize store.wasm.mem.bytes pos.toNat = x
  have hlow := low_bits x
  have hx := x.toNat_lt
  have hpow : 2 ^ (shift.toNat + 7) = 128 * 2 ^ shift.toNat := by ring
  have hroom : 2 ^ (shift.toNat + 7) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by simp) (by omega)
  have hvalue := next_value (digit := x.toUInt32 &&& 127) (by omega) hv (by rw [hlow]; nlinarith [Nat.mod_lt x.toNat (show 128 > 0 by omega)])
  have hnext : (1 + pos).toNat = pos.toNat + 1 := by simp; omega
  by_cases hmore : x.toNat < 128
  · go
    have hfits : x.toNat < 2 ^ (32 - shift.toNat) := lt_of_lt_of_le hmore (Nat.pow_le_pow_right (n := 2) (i := 7) (by simp) (by omega))
    simp only [hmore, hfits, ite_true, results]
    rw [word_of hnext, word_of (by rw [hvalue, hlow, Nat.mod_eq_of_lt hmore])]
    exact reaches_ret hcalls rfl
  · go
    have next := hrest (1 + pos) (value ||| ((x.toUInt32 &&& 127) <<< (shift % 32))) x.toUInt32
      (by rw [hvalue, hpow, hlow]; nlinarith [Nat.mod_lt x.toNat (show 128 > 0 by omega)])
    rw [hnext, hvalue, hlow, show x.toNat % 128 = x.toNat - 128 by omega] at next
    refine cast (congrArg (fun r => Reaches _ (after store 2 r calls)) ?_) next
    rw [ite_eq_right hmore, ite_eq_left (by omega), show 32 - shift.toNat - 7 = 25 - shift.toNat by omega]
    cases read store.wasm.mem.bytes stop.toNat (25 - shift.toNat) (pos.toNat + 1) <;> simp only [Option.map, results, hpow]
    ring_nf

theorem last_reads (hcalls : Local store calls) (hstop : stop.toNat ≤ store.wasm.mem.pages * 65536) :
    Reads store calls stop u32Last 4 28 := by
  intro pos value byte hv
  have := stop.toNat_lt
  rw [read, u32Last, giveUp]
  by_cases hpos : pos.toNat < stop.toNat
  case neg => go; simpa [hpos, results] using reaches_ret hcalls rfl
  go
  simp only [Mem.read8, UInt32.add_zero, hpos, ite_true]
  generalize store.wasm.mem.bytes pos.toNat = x
  have hx := x.toNat_lt
  by_cases hbad : 15 < x.toNat
  · go
    exact reaches_ret hcalls (by simp [results, show ¬ x.toNat < 16 by omega])
  have hlow : (x.toUInt32 &&& 127).toNat = x.toNat := by rw [low_bits x]; omega
  have hvalue := next_value (shift := 28) (digit := x.toUInt32 &&& 127) (by simp) hv (by rw [hlow]; simp; omega)
  have hnext : (1 + pos).toNat = pos.toNat + 1 := by simp; omega
  go
  simp only [show x.toNat < 128 by omega, show x.toNat < 2 ^ 4 by omega, ite_true, results]
  rw [word_of hnext, word_of (by rw [hvalue, hlow]; rfl)]
  exact reaches_end hcalls rfl

/-- What `u32` gives for a memory: value and next position, or 0 and 0. -/
theorem u32_reaches (hcalls : Local store calls) {pos : UInt32} (hstop : stop.toNat ≤ store.wasm.mem.pages * 65536) :
    Reaches ⟨.running ⟨⟨[.i32 pos, .i32 stop], [.i32 0, .i32 0], []⟩, u32Function.body, 2, [], [], calls⟩, store⟩
      (after store 2 (results 0 0 pos.toNat (read store.wasm.mem.bytes stop.toNat 32 pos.toNat)) calls) :=
  step_reads (shift := 0) hcalls hstop (by simp) (step_reads (shift := 7) hcalls hstop (by simp)
    (step_reads (shift := 14) hcalls hstop (by simp) (step_reads (shift := 21) hcalls hstop (by simp)
      (last_reads hcalls hstop)))) pos 0 0 (by simp)

end

end Watertight
