import Mathlib.Tactic
import Watertight.Spec

/-! # The specification as functions

`read` and `walk` do in plain numbers what the program does in words. Each is proven to agree with the grammar
in `Spec.lean`, so the proofs about the program only have to reach these. -/

namespace Watertight

/-- The `k` bytes of a memory from `p` on. -/
def take (b : Nat → UInt8) (p : Nat) : Nat → List UInt8
  | 0 => []
  | k + 1 => b p :: take b (p + 1) k

@[simp] theorem take_length (b : Nat → UInt8) (p k : Nat) : (take b p k).length = k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp [take, ih]

theorem take_add (b : Nat → UInt8) (p j k : Nat) :
    take b p (j + k) = take b p j ++ take b (p + j) k := by
  induction j generalizing p with
  | zero => simp [take]
  | succ j ih =>
    rw [show j + 1 + k = (j + k) + 1 by omega]
    simp [take, ih, show p + 1 + j = p + (j + 1) by omega]

/-- Splits bytes of memory that are known to be one list after another. -/
theorem take_split {b : Nat → UInt8} {p k : Nat} {xs ys : List UInt8} (h : xs ++ ys = take b p k) :
    xs = take b p xs.length ∧ ys = take b (p + xs.length) ys.length := by
  have hk : k = xs.length + ys.length := by
    have := congrArg List.length h
    simpa using this.symm
  rw [hk, take_add] at h
  exact List.append_inj h (by simp)

/-- The number of at most `n` bits at `p`, and the position after it. -/
def read (b : Nat → UInt8) (stop n p : Nat) : Option (Nat × Nat) :=
  if p < stop then
    if (b p).toNat < 128 then
      if (b p).toNat < 2 ^ n then some ((b p).toNat, p + 1) else none
    else if 7 < n then
      match read b stop (n - 7) (p + 1) with
      | some (m, q) => some (128 * m + ((b p).toNat - 128), q)
      | none => none
    else none
  else none
termination_by n

theorem read_sound {b : Nat → UInt8} {stop n p v q : Nat} (h : read b stop n p = some (v, q)) :
    p < q ∧ q ≤ stop ∧ U n (take b p (q - p)) v := by
  induction n using Nat.strong_induction_on generalizing p v q with
  | _ n ih =>
    rw [read] at h
    split at h
    case isFalse => simp at h
    rename_i hp
    split at h
    · rename_i hlow
      split at h
      case isFalse => simp at h
      rename_i hfits
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, by omega, ?_⟩
      rw [show p + 1 - p = 0 + 1 by omega]
      exact .last hlow hfits
    · rename_i hhigh
      split at h
      case isFalse => simp at h
      rename_i hn
      split at h
      case h_2 => simp at h
      rename_i m q' hrest
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := ih (n - 7) (by omega) hrest
      refine ⟨by omega, h2, ?_⟩
      rw [show q' - p = (q' - (p + 1)) + 1 by omega]
      exact .more (by simpa using hhigh) hn h3

theorem read_complete {b : Nat → UInt8} {stop n p v : Nat} {bytes : List UInt8} (h : U n bytes v)
    (hb : bytes = take b p bytes.length) (hs : p + bytes.length ≤ stop) :
    read b stop n p = some (v, p + bytes.length) := by
  induction h generalizing p with
  | @last n x hlow hfits =>
    simp only [List.length_singleton, take, List.cons.injEq, and_true] at hb hs ⊢
    subst hb
    rw [read, ite_eq_left (by omega), ite_eq_left (by simpa using hlow), ite_eq_left hfits]
  | @more n x xs m hhigh hn _ ih =>
    simp only [List.length_cons, take, List.cons.injEq] at hb hs ⊢
    obtain ⟨rfl, hxs⟩ := hb
    rw [read, ite_eq_left (by omega), ite_eq_right (by simpa using hhigh), ite_eq_left hn,
      ih hxs (by omega)]
    simp only [Option.some.injEq, Prod.mk.injEq]
    exact ⟨by norm_num, by omega⟩

/-- A number of at most `n` bits is below `2^n`. -/
theorem U.lt {n v : Nat} {bytes : List UInt8} (h : U n bytes v) : v < 2 ^ n := by
  induction h with
  | last _ h => exact h
  | @more n x _ m hhigh hn _ ih =>
    have hx := x.toNat_lt
    have hpow : 2 ^ n = 2 ^ 7 * 2 ^ (n - 7) := by rw [← pow_add]; congr 1; omega
    rw [hpow]
    have : 2 ^ 7 * (m + 1) ≤ 2 ^ 7 * 2 ^ (n - 7) := Nat.mul_le_mul_left _ ih
    omega

/-- The ids of the sections from `p` up to `stop`. -/
def walk (b : Nat → UInt8) (stop p : Nat) : Option (List UInt8) :=
  if p = stop then some []
  else
    match read b stop 32 (p + 1) with
    | none => none
    | some (size, q) =>
      if _h : p < q ∧ q ≤ stop ∧ size ≤ stop - q then (walk b stop (q + size)).map (b p :: ·)
      else none
termination_by stop - p
decreasing_by omega

theorem walk_sound {b : Nat → UInt8} {stop p : Nat} {ids : List UInt8} (hp : p ≤ stop)
    (h : walk b stop p = some ids) : Sections (take b p (stop - p)) ids := by
  induction hk : stop - p using Nat.strong_induction_on generalizing p ids with
  | _ k ih =>
    rw [walk] at h
    split at h
    · rename_i heq
      simp only [Option.some.injEq] at h
      subst h
      rw [show k = 0 by omega]
      exact .none
    · split at h
      case h_1 => simp at h
      rename_i size q hread
      split at h
      case isFalse => simp at h
      rename_i hfit
      obtain ⟨h1, h2, h3⟩ := read_sound hread
      rw [Option.map_eq_some_iff] at h
      obtain ⟨rest, hrest, rfl⟩ := h
      have hsections := ih (stop - (q + size)) (by omega) (by omega) hrest rfl
      rw [show k = ((q - (p + 1)) + (size + (stop - (q + size)))) + 1 by omega]
      rw [take, take_add, take_add, ← List.append_assoc,
        show p + 1 + (q - (p + 1)) = q by omega]
      exact .one (by simpa using h3) hsections

theorem walk_complete {b : Nat → UInt8} {stop p : Nat} {bytes ids : List UInt8} (h : Sections bytes ids)
    (hb : bytes = take b p bytes.length) (hs : p + bytes.length = stop) :
    walk b stop p = some ids := by
  induction h generalizing p with
  | none => rw [walk, ite_eq_left (by simpa using hs)]
  | @one id size content rest ids hsize _ ih =>
    simp only [List.length_cons, List.length_append, take, List.cons.injEq] at hb hs
    obtain ⟨rfl, htail⟩ := hb
    obtain ⟨hfront, hrest⟩ := take_split htail
    obtain ⟨hbytes, _⟩ := take_split hfront
    simp only [List.length_append] at hrest
    have hread := read_complete (stop := stop) hsize hbytes (by omega)
    rw [walk, ite_eq_right (by omega), hread]
    simp only
    rw [dite_eq_left (by omega),
      ih (by rw [show p + 1 + size.length + content.length = p + 1 + (size.length + content.length) by omega]
             exact hrest) (by omega)]
    rfl

end Watertight
