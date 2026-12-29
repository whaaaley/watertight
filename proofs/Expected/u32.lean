import Watertight

/-! What `u32_correct` has to say, written out again in the words of Talos and Spec.lean.
`scripts/check proofs` has Lean prove it from the theorem, so a theorem that says less is refused, whatever its name. -/

open Watertight Wasm Wasm.SmallStep

theorem program_decodes : ∃ m, Decoder.Wat.decode (include_str "../../wasm/watertight.wat") = .ok m := program_exists

theorem expected : ∀ {α : Type} (m : Module), Decoder.Wat.decode (include_str "../../wasm/watertight.wat") = .ok m →
    ∀ (instance_ : ModuleInstance α), instance_.module = m →
    ∀ (store : Store α) (pos stop : UInt32), stop.toNat ≤ store.mem.pages * 65536 →
    ∃ value next : UInt32,
      (∃ start, initConfig instance_ 0 store [.i32 stop, .i32 pos] = .ok start ∧
        TerminatesWith start (fun out after => out = [.i32 next, .i32 value] ∧ after.wasm = store) ∧
        PartiallyMeets start (fun out after => out = [.i32 next, .i32 value] ∧ after.wasm = store) ∧
        ∀ reason, ¬ TrapsWith start reason (fun _ => True)) ∧
      (∀ length number, pos.toNat + length ≤ stop.toNat → U 32 (take store.mem.bytes pos.toNat length) number →
        value.toNat = number ∧ next.toNat = pos.toNat + length ∧ next ≠ 0) ∧
      ((¬ ∃ length number, pos.toNat + length ≤ stop.toNat ∧ U 32 (take store.mem.bytes pos.toNat length) number) →
        value = 0 ∧ next = 0) :=
  fun _ hm _ hinstance store pos stop hstop => u32_correct hm hinstance store pos stop hstop

theorem both : type_of% program_decodes ∧ type_of% @expected := ⟨program_decodes, @expected⟩

#print axioms both
