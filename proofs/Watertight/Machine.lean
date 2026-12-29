import Mathlib.Tactic
import Watertight.Program

/-! # Running Talos's machine inside a proof -/

namespace Watertight
open Wasm Wasm.SmallStep

/-- The machine gets from one configuration to another in some number of steps. -/
def Reaches {α : Type} (a b : Config α) : Prop := ∃ trace, Steps a trace b

namespace Reaches

theorem refl {α : Type} (a : Config α) : Reaches a a := ⟨[], .refl a⟩

theorem head {α : Type} {a b c : Config α} {kind : StepKind} (step : Step a kind b) :
    Reaches b c → Reaches a c
  | ⟨_, rest⟩ => ⟨_, .cons step rest⟩

theorem trans {α : Type} {a b c : Config α} : Reaches a b → Reaches b c → Reaches a c
  | ⟨_, first⟩, ⟨_, rest⟩ => ⟨_, first.trans rest⟩

end Reaches

section
variable {α : Type} {params locals values : List Value} {thenBody elseBody code : Program}
  {p r arity : Nat} {remainder : List Value} {controls : List ControlFrame} {calls : List CallFrame}
  {store : MachineStore α} {c : UInt32}

theorem iff_true (h : c ≠ 0) :
    Step ⟨.running ⟨⟨params, locals, .i32 c :: values⟩, .iff p r thenBody elseBody [] [] :: code,
        arity, remainder, controls, calls⟩, store⟩ (.instruction (.iff p r thenBody elseBody [] []))
      ⟨.running ⟨⟨params, locals, values⟩, thenBody, arity, remainder,
        ⟨.block, p, r, thenBody, code, values.drop p⟩ :: controls, calls⟩, store⟩ :=
  .iff (by rw [ite_eq_left h])

theorem iff_false (h : c = 0) :
    Step ⟨.running ⟨⟨params, locals, .i32 c :: values⟩, .iff p r thenBody elseBody [] [] :: code,
        arity, remainder, controls, calls⟩, store⟩ (.instruction (.iff p r thenBody elseBody [] []))
      ⟨.running ⟨⟨params, locals, values⟩, elseBody, arity, remainder,
        ⟨.block, p, r, elseBody, code, values.drop p⟩ :: controls, calls⟩, store⟩ :=
  .iff (by rw [ite_eq_right (not_not.mpr h)])

theorem br_if_false {depth : Nat} (h : c = 0) :
    Step ⟨.running ⟨⟨params, locals, .i32 c :: values⟩, .br_if depth :: code,
        arity, remainder, controls, calls⟩, store⟩ (.instruction (.br_if depth))
      ⟨.running ⟨⟨params, locals, values⟩, code, arity, remainder, controls, calls⟩, store⟩ := by
  subst h; exact .brIfZero

end

/-- What a function that ends with `values` leaves behind: the result, or its caller with the results on the stack. -/
def after {α : Type} (store : MachineStore α) (arity : Nat) (values : List Value) :
    List CallFrame → Config α
  | [] => ⟨.done (values.take arity ++ []), store⟩
  | c :: calls =>
    ⟨.running ⟨{ c.locals with values := values.take arity ++ c.locals.values }, c.continuation,
      c.resultArity, c.callerRemainder, c.control, calls⟩, store⟩

/-- Each caller waits in the instance that runs. -/
def Local {α : Type} (store : MachineStore α) (calls : List CallFrame) : Prop :=
  ∀ c ∈ calls, c.returningInstance = store.runtime.entry

theorem reaches_ret {α : Type} {store : MachineStore α} {locals : Locals} {code : Program} {arity : Nat}
    {controls : List ControlFrame} {calls : List CallFrame} (h : Local store calls) :
    Reaches ⟨.running ⟨locals, .ret :: code, arity, [], controls, calls⟩, store⟩
      (after store arity locals.values calls) := by
  cases calls with
  | nil => exact ⟨_, .single .returnFromFunction⟩
  | cons c calls => exact ⟨_, .single (.returnFromCallExplicit (h c (by simp)))⟩

theorem reaches_end {α : Type} {store : MachineStore α} {locals : Locals} {arity : Nat}
    {calls : List CallFrame} (h : Local store calls) :
    Reaches ⟨.running ⟨locals, [], arity, [], [], calls⟩, store⟩ (after store arity locals.values calls) := by
  cases calls with
  | nil => exact ⟨_, .single .finish⟩
  | cons c calls => exact ⟨_, .single (.returnFromCallFallthrough (h c (by simp)))⟩

/-- Runs the instructions that always go on, up to one that needs an argument. -/
macro "go" : tactic => `(tactic| repeat (first
  | refine Reaches.head (Step.const) ?_
  | refine Reaches.head (Step.localGet rfl) ?_
  | refine Reaches.head (Step.localSet rfl) ?_
  | refine Reaches.head (Step.add) ?_
  | refine Reaches.head (Step.sub) ?_
  | refine Reaches.head (Step.and) ?_
  | refine Reaches.head (Step.or) ?_
  | refine Reaches.head (Step.shl) ?_
  | refine Reaches.head (Step.eq rfl) ?_
  | refine Reaches.head (Step.ne rfl) ?_
  | refine Reaches.head (Step.eqz rfl) ?_
  | refine Reaches.head (Step.geU rfl) ?_
  | refine Reaches.head (Step.gtU rfl) ?_
  | refine Reaches.head (Step.ltU rfl) ?_))

end Watertight
