import Mathlib.Tactic
import Watertight.Program

/-! # Running Talos's machine inside a proof -/

namespace Watertight
open Wasm Wasm.SmallStep

/-- The machine gets from one configuration to another in some number of steps. -/
def Reaches {α : Type} (a b : Config α) : Prop := ∃ trace, Steps a trace b

theorem Reaches.head {α : Type} {a b c : Config α} {kind : StepKind} (step : Step a kind b) :
    Reaches b c → Reaches a c
  | ⟨_, rest⟩ => ⟨_, .cons step rest⟩

theorem Reaches.trans {α : Type} {a b c : Config α} : Reaches a b → Reaches b c → Reaches a c
  | ⟨_, first⟩, ⟨_, rest⟩ => ⟨_, first.trans rest⟩

/-- What a function that ends with `values` leaves behind: the result, or its caller with the results on the stack. -/
def after {α : Type} (store : MachineStore α) (arity : Nat) (values : List Value) : List CallFrame → Config α
  | [] => ⟨.done (values.take arity ++ []), store⟩
  | c :: calls => ⟨.running ⟨{ c.locals with values := values.take arity ++ c.locals.values }, c.continuation,
      c.resultArity, c.callerRemainder, c.control, calls⟩, store⟩

/-- Each caller waits in the instance that runs. -/
def Local {α : Type} (store : MachineStore α) (calls : List CallFrame) : Prop :=
  ∀ c ∈ calls, c.returningInstance = store.runtime.entry

section
variable {α : Type} {store : MachineStore α} {locals : Locals} {code : Program} {arity : Nat}
  {controls : List ControlFrame} {calls : List CallFrame} {values : List Value}

theorem reaches_ret (h : Local store calls) (hv : locals.values.take arity = values.take arity) :
    Reaches ⟨.running ⟨locals, .ret :: code, arity, [], controls, calls⟩, store⟩ (after store arity values calls) := by
  cases calls <;> simp only [after, ← hv]
  exacts [⟨_, .single .returnFromFunction⟩, ⟨_, .single (.returnFromCallExplicit (h _ (by simp)))⟩]

theorem ret_one {params locals : List Value} {v w : UInt32} (h : v = w) :
    Reaches ⟨.running ⟨⟨params, locals, .i32 v :: values⟩, .ret :: code, 1, [], controls, []⟩, store⟩
      ⟨.done [.i32 w], store⟩ :=
  h ▸ ⟨_, .single .returnFromFunction⟩

theorem reaches_end (h : Local store calls) (hv : locals.values.take arity = values.take arity) :
    Reaches ⟨.running ⟨locals, [], arity, [], [], calls⟩, store⟩ (after store arity values calls) := by
  cases calls <;> simp only [after, ← hv]
  exacts [⟨_, .single .finish⟩, ⟨_, .single (.returnFromCallFallthrough (h _ (by simp)))⟩]

theorem br_if_zero {params locals : List Value} {c : UInt32} {r : List Value} {depth : Nat} (h : c = 0) :
    Step ⟨.running ⟨⟨params, locals, .i32 c :: values⟩, .br_if depth :: code, arity, r, controls, calls⟩, store⟩
      (.instruction (.br_if depth)) ⟨.running ⟨⟨params, locals, values⟩, code, arity, r, controls, calls⟩, store⟩ := by
  subst h; exact .brIfZero

end

/-- A call of one function of a module, on its own, ends with these results and leaves the store as it was.
Every run that ends gives them, and no run traps. `arguments` and `values` are stacks: the last one comes first. -/
def Runs {α : Type} (instance_ : ModuleInstance α) (function : Nat) (store : Store α)
    (arguments values : List Value) : Prop :=
  ∃ start, initConfig instance_ function store arguments = .ok start ∧
    TerminatesWith start (fun out after => out = values ∧ after.wasm = store) ∧
    PartiallyMeets start (fun out after => out = values ∧ after.wasm = store) ∧
    ∀ reason, ¬ TrapsWith start reason (fun _ => True)

theorem runs_of_reaches {α : Type} {instance_ : ModuleInstance α} {function : Nat} {store : Store α}
    {arguments values : List Value} {start : Config α} {runtime : RuntimeEnv α}
    (hstart : initConfig instance_ function store arguments = .ok start)
    (h : Reaches start ⟨.done values, ⟨runtime, store⟩⟩) : Runs instance_ function store arguments values := by
  obtain ⟨trace, steps⟩ := h
  have hends : TerminatesWith start (fun out after => out = values ∧ after.wasm = store) :=
    ⟨trace, _, _, steps, rfl, rfl⟩
  exact ⟨start, hstart, hends, hends.toPartiallyMeets, fun _ trapped => hends.not_trapsWith trapped⟩

/-- Settles a question about words with what is known, in plain numbers. -/
macro "settle" : tactic => `(tactic| first
  | (simp [*]; done)
  | (simp_all [UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt, ← UInt32.toNat_inj] <;> omega)
  | (split_ifs <;> simp_all [UInt32.lt_iff_toNat_lt, ← UInt32.toNat_inj] <;> omega))

/-- Runs the program as far as what is known decides where it goes, but never back into a loop. -/
macro "go" : tactic => `(tactic| repeat (first
  | refine Reaches.head Step.const ?_ | refine Reaches.head (Step.localGet rfl) ?_
  | refine Reaches.head (Step.localSet rfl) ?_ | refine Reaches.head Step.add ?_
  | refine Reaches.head Step.sub ?_ | refine Reaches.head Step.and ?_
  | refine Reaches.head Step.or ?_ | refine Reaches.head Step.shl ?_
  | refine Reaches.head (Step.eq rfl) ?_ | refine Reaches.head (Step.ne rfl) ?_
  | refine Reaches.head (Step.eqz rfl) ?_ | refine Reaches.head (Step.geU rfl) ?_
  | refine Reaches.head (Step.gtU rfl) ?_ | refine Reaches.head (Step.ltU rfl) ?_
  | refine Reaches.head (Step.exitControl rfl) ?_
  | (refine Reaches.head (Step.load8U rfl ?_) ?_; · settle) | (refine Reaches.head (Step.load32 rfl ?_) ?_; · settle)
  | (refine Reaches.head (Step.iff (ite_eq_left ?_).symm) ?_; · settle)
  | (refine Reaches.head (Step.iff (ite_eq_right ?_).symm) ?_; · settle)
  | (refine Reaches.head (br_if_zero ?_) ?_; · settle)))

end Watertight
