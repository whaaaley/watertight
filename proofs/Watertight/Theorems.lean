import Watertight.Sealed

/-! # What is proven

These statements are the ones to read. They are about the text of `wasm/watertight.wat`, `Spec.lean` and Talos's
machine. The other files hold how they are proven. -/

namespace Watertight
open Wasm Wasm.SmallStep

/-- A call of one function of a module, on its own, ends with these results and leaves the store as it was.
Every run that ends gives them, and no run traps. `arguments` and `values` are stacks: the last one comes first. -/
def Runs {α : Type} (instance_ : ModuleInstance α) (function : Nat) (store : Store α)
    (arguments values : List Value) : Prop :=
  ∃ start, initConfig instance_ function store arguments = .ok start ∧
    TerminatesWith start (fun out after => out = values ∧ after.wasm = store) ∧
    PartiallyMeets start (fun out after => out = values ∧ after.wasm = store) ∧
    ∀ reason, ¬ TrapsWith start reason (fun _ => True)

/-- The module that the text of the program is, by Talos's decoder. -/
def IsProgram (m : Module) : Prop := Decoder.Wat.decode source = .ok m

theorem program_exists : ∃ m, IsProgram m := ⟨program, program_is_source⟩

theorem runs_of_reaches {α : Type} {instance_ : ModuleInstance α} {function : Nat} {store : Store α}
    {arguments values : List Value} {start : Config α} {runtime : RuntimeEnv α}
    (hstart : initConfig instance_ function store arguments = .ok start)
    (h : Reaches start ⟨.done values, ⟨runtime, store⟩⟩) : Runs instance_ function store arguments values := by
  obtain ⟨trace, steps⟩ := h
  have hends : TerminatesWith start (fun out after => out = values ∧ after.wasm = store) :=
    ⟨trace, _, _, steps, rfl, rfl⟩
  exact ⟨start, hstart, hends, hends.toPartiallyMeets, fun _ trapped => hends.not_trapsWith trapped⟩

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
  have : m = program := Except.ok.inj (hm.symm.trans program_is_source)
  subst this
  have hstart : initConfig instance_ 0 store [.i32 stop, .i32 pos] = .ok
      ⟨.running ⟨⟨[.i32 pos, .i32 stop], [.i32 0, .i32 0, .i32 0], []⟩, u32Function.body, 2, [], [], []⟩,
        ⟨{ instances := #[instance_], entry := ⟨0⟩ }, store⟩⟩ := by
    simp [initConfig, hinstance, program, u32Function, Function.toLocals, Function.numParams, ValueType.zero]
  have hrun := u32_reaches (store := ⟨{ instances := #[instance_], entry := ⟨0⟩ }, store⟩) (calls := [])
    (by simp [Local]) (pos := pos) hstop
  have hword := stop.toNat_lt
  cases hread : read store.mem.bytes stop.toNat 32 pos.toNat with
  | none =>
    simp only [hread] at hrun
    refine ⟨0, 0, runs_of_reaches hstart hrun, ?_, fun _ => ⟨rfl, rfl⟩⟩
    intro length number hfits hnumber
    have := read_complete (b := store.mem.bytes) (p := pos.toNat) (stop := stop.toNat) hnumber (by simp) (by simpa using hfits)
    simp [hread] at this
  | some r =>
    obtain ⟨v, q⟩ := r
    simp only [hread] at hrun
    obtain ⟨h1, h2, h3⟩ := read_sound hread
    have hv := h3.lt
    refine ⟨UInt32.ofNat v, UInt32.ofNat q, runs_of_reaches hstart hrun, ?_, ?_⟩
    · intro length number hfits hnumber
      have := read_complete (b := store.mem.bytes) (p := pos.toNat) (stop := stop.toNat) hnumber (by simp) (by simpa using hfits)
      rw [hread] at this
      simp only [Option.some.injEq, Prod.mk.injEq, take_length] at this
      obtain ⟨rfl, rfl⟩ := this
      have hq : (UInt32.ofNat (pos.toNat + length)).toNat = pos.toNat + length := by simp; omega
      refine ⟨by simp; omega, hq, fun h => ?_⟩
      rw [h] at hq; simp at hq; omega
    · intro hnone
      exact absurd ⟨q - pos.toNat, v, by omega, h3⟩ hnone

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
  have : m = program := Except.ok.inj (hm.symm.trans program_is_source)
  subst this
  have hstart : initConfig instance_ 1 store [.i32 len] = .ok
      ⟨.running ⟨⟨[.i32 len], [.i32 0, .i32 0, .i32 0, .i32 0], []⟩, sealedFunction.body, 1, [], [], []⟩,
        ⟨{ instances := #[instance_], entry := ⟨0⟩ }, store⟩⟩ := by
    simp [initConfig, hinstance, program, sealedFunction, Function.toLocals, Function.numParams, ValueType.zero]
  have hrun := sealed_reaches (store := ⟨{ instances := #[instance_], entry := ⟨0⟩ }, store⟩)
    (by simp [hinstance]) hlen
  refine ⟨_, runs_of_reaches hstart hrun, ?_⟩
  simp only [Sealed, HasImportSection, ← found_iff]
  cases found store.mem len.toNat with
  | none => simp [answer]
  | some ids => by_cases h : importId ∈ ids <;> simp [answer, h]

end Watertight
