import Watertight.Sealed

/-! # What is proven

These statements are the ones to read. They are about the text of `wasm/watertight.wat`, `Spec.lean` and Talos's
machine. The other files hold how they are proven. -/

namespace Watertight
open Wasm Wasm.SmallStep

/-- The module that the text of the program is, by Talos's decoder. -/
def IsProgram (m : Module) : Prop := Decoder.Wat.decode source = .ok m

/-- Works out where a call of one of the two functions begins. -/
macro "starts" h:ident : tactic => `(tactic| simp [initConfig, $h:ident, program, u32Function, sealedFunction,
  Function.toLocals, Function.numParams, ValueType.zero])

theorem program_exists : ∃ m, IsProgram m := ⟨program, program_is_source⟩

/-- `u32` gives the LEB128 number at `pos` and the position after it, or 0 and 0 when there is none before `stop`.
A real next position is never 0. This holds for every memory and every `pos`, and for every `stop` inside the memory. -/
theorem u32_correct {α : Type} {m : Module} (hm : IsProgram m) {instance_ : ModuleInstance α}
    (hinstance : instance_.module = m) (store : Store α) (pos stop : UInt32)
    (hstop : stop.toNat ≤ store.mem.pages * 65536) :
    ∃ value next : UInt32,
      Runs instance_ 0 store [.i32 stop, .i32 pos] [.i32 next, .i32 value] ∧
      (∀ length number, pos.toNat + length ≤ stop.toNat → U 32 (take store.mem.bytes pos.toNat length) number →
        value.toNat = number ∧ next.toNat = pos.toNat + length ∧ next ≠ 0) ∧
      ((¬ ∃ length number, pos.toNat + length ≤ stop.toNat ∧ U 32 (take store.mem.bytes pos.toNat length) number) →
        value = 0 ∧ next = 0) := by
  obtain rfl : m = program := Except.ok.inj (hm.symm.trans program_is_source)
  have hrun := u32_reaches (store := ⟨{ instances := #[instance_], entry := ⟨0⟩ }, store⟩) (calls := [])
    (by simp [Local]) (pos := pos) hstop
  have := stop.toNat_lt
  cases hread : read store.mem.bytes stop.toNat 32 pos.toNat with
  | none =>
    simp only [hread] at hrun
    exact ⟨0, 0, runs_of_reaches (by starts hinstance) hrun,
      fun l n hfits h => by simp [read_complete h hfits] at hread, fun _ => ⟨rfl, rfl⟩⟩
  | some r =>
    simp only [hread] at hrun
    obtain ⟨_, _, _, h⟩ := read_sound hread
    refine ⟨_, _, runs_of_reaches (by starts hinstance) hrun, fun l n hfits h => ?_, fun hnone => absurd ⟨_, _, ?_, h⟩ hnone⟩
    on_goal 1 => obtain rfl : r = (n, l) := by simpa [hread] using read_complete h hfits
    all_goals simp [← UInt32.toNat_inj] at * <;> omega

/-- `sealed` answers 2 exactly for whole sections with no import section, 1 exactly for whole sections with one, and
0 exactly for bytes that are not a header and whole sections. This holds for every memory, and for every length inside it. -/
theorem sealed_correct {α : Type} {m : Module} (hm : IsProgram m) {instance_ : ModuleInstance α}
    (hinstance : instance_.module = m) (store : Store α) (len : UInt32)
    (hlen : len.toNat ≤ store.mem.pages * 65536) :
    ∃ value : UInt32,
      Runs instance_ 1 store [.i32 len] [.i32 value] ∧
      (value = 2 ↔ Sealed (take store.mem.bytes 0 len.toNat)) ∧
      (value = 1 ↔ HasImportSection (take store.mem.bytes 0 len.toNat)) ∧
      (value = 0 ↔ ¬ ∃ ids, Framed (take store.mem.bytes 0 len.toNat) ids) := by
  obtain rfl : m = program := Except.ok.inj (hm.symm.trans program_is_source)
  have hrun := sealed_reaches (store := ⟨{ instances := #[instance_], entry := ⟨0⟩ }, store⟩)
    (by simp [hinstance]) hlen
  refine ⟨_, runs_of_reaches (by starts hinstance) hrun, ?_⟩
  simp only [Sealed, HasImportSection, ← found_iff]
  cases found store.mem len.toNat with
  | none => simp [answer]
  | some ids => by_cases h : importId ∈ ids <;> simp [answer, h]

end Watertight
