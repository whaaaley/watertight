import Watertight

/-! What `sealed_correct` has to say, written out again in the words of Talos and Spec.lean.
`scripts/check proofs` has Lean prove it from the theorem, so a theorem that says less is refused, whatever its name. -/

open Watertight Wasm Wasm.SmallStep

theorem program_decodes : ∃ m, Decoder.Wat.decode (include_str "../../wasm/watertight.wat") = .ok m := program_exists

theorem expected : ∀ {α : Type} (m : Module), Decoder.Wat.decode (include_str "../../wasm/watertight.wat") = .ok m →
    ∀ (instance_ : ModuleInstance α), instance_.module = m →
    ∀ (store : Store α) (len : UInt32), len.toNat ≤ store.mem.pages * 65536 →
    ∃ value : UInt32,
      (∃ start, initConfig instance_ 1 store [.i32 len] = .ok start ∧
        TerminatesWith start (fun out after => out = [.i32 value] ∧ after.wasm = store) ∧
        PartiallyMeets start (fun out after => out = [.i32 value] ∧ after.wasm = store) ∧
        ∀ reason, ¬ TrapsWith start reason (fun _ => True)) ∧
      (value = 2 ↔ ∃ ids, Framed (take store.mem.bytes 0 len.toNat) ids ∧ (2 : UInt8) ∉ ids) ∧
      (value = 1 ↔ ∃ ids, Framed (take store.mem.bytes 0 len.toNat) ids ∧ (2 : UInt8) ∈ ids) ∧
      (value = 0 ↔ ¬ ∃ ids, Framed (take store.mem.bytes 0 len.toNat) ids) :=
  fun _ hm _ hinstance store len hlen => sealed_correct hm hinstance store len hlen

theorem both : type_of% program_decodes ∧ type_of% @expected := ⟨program_decodes, @expected⟩

#print axioms both
