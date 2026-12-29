import Mathlib.Tactic
import Watertight.Spec

/-! # The specification as functions

`read` and `walk` do in plain numbers what the program does in words. Each is proven to agree with the grammar
in `Spec.lean`, so the proofs about the program only have to reach these. -/

namespace Watertight

@[simp, grind =] theorem take_length (b : Nat → UInt8) (p k : Nat) : (take b p k).length = k := by
  induction k generalizing p <;> simp_all [take]

theorem take_add (b : Nat → UInt8) (p j k : Nat) : take b p (j + k) = take b p j ++ take b (p + j) k := by
  induction j generalizing p with
  | zero => simp [take]
  | succ j ih => grind [take]

theorem take_split {b : Nat → UInt8} {p k : Nat} {xs ys : List UInt8} (h : xs ++ ys = take b p k) :
    xs = take b p xs.length ∧ ys = take b (p + xs.length) ys.length := by
  induction xs generalizing p k <;> cases k <;> grind [take]

/-- The number of at most `n` bits at `p`, and how many bytes it takes. -/
def read (b : Nat → UInt8) (stop n p : Nat) : Option (Nat × Nat) :=
  if p < stop then
    if (b p).toNat < 128 then if (b p).toNat < 2 ^ n then some ((b p).toNat, 1) else none
    else if 7 < n then (read b stop (n - 7) (p + 1)).map fun r => (128 * r.1 + ((b p).toNat - 128), r.2 + 1)
    else none
  else none
termination_by n

theorem pow7 {n : Nat} (h : 7 < n) : 2 ^ n = 128 * 2 ^ (n - 7) := by
  rw [show n = 7 + (n - 7) by omega, pow_add]; simp

theorem read_sound {b : Nat → UInt8} {stop n p v k : Nat} (h : read b stop n p = some (v, k)) :
    0 < k ∧ p + k ≤ stop ∧ v < 2 ^ n ∧ U n (take b p k) v := by
  fun_induction read generalizing v k with
  | case1 => simp at h; grind [U, take]
  | case3 n p _ hb hn ih => simp at h; have := pow7 hn; have := (b p).toNat_lt; grind [U, take]
  | _ => simp at h

theorem read_complete {b : Nat → UInt8} {stop n p v l : Nat} (h : U n (take b p l) v) (hs : p + l ≤ stop) :
    read b stop n p = some (v, l) := by
  generalize hb : take b p l = bytes at h
  induction h generalizing p l <;> cases l <;> grind [read, take, take_length]

/-- The ids of the sections from `p` up to `stop`. -/
def walk (b : Nat → UInt8) (stop p : Nat) : Option (List UInt8) :=
  if p = stop then some []
  else match read b stop 32 (p + 1) with
    | some (size, k) => if p + 1 + k + size ≤ stop then (walk b stop (p + 1 + k + size)).map (b p :: ·) else none
    | none => none
termination_by stop - p

theorem walk_sound {b : Nat → UInt8} {stop p : Nat} {ids : List UInt8} (h : walk b stop p = some ids) :
    p ≤ stop ∧ Sections (take b p (stop - p)) ids := by
  fun_induction walk generalizing ids with
  | case1 => simp at h; subst h; simp [take, Sections.none]
  | case2 p _ size k hr hfit ih =>
    obtain ⟨rest, hrest, rfl⟩ := by simpa using h
    obtain ⟨_, _, _, hu⟩ := read_sound hr
    rw [show stop - p = k + size + (stop - (p + 1 + k + size)) + 1 by omega, take, take_add, take_add]
    exact ⟨by omega, .one (by simpa using hu) (by simpa [Nat.add_assoc] using (ih hrest).2)⟩
  | _ => simp at h

theorem walk_complete {b : Nat → UInt8} {stop p : Nat} {bytes ids : List UInt8} (h : Sections bytes ids)
    (hb : bytes = take b p bytes.length) (hs : p + bytes.length = stop) : walk b stop p = some ids := by
  induction h generalizing p with
  | none => grind [walk]
  | @one id size content rest ids hsize _ ih =>
    simp only [List.length_cons, take, List.cons.injEq] at hb hs
    obtain ⟨h1, h2⟩ := take_split hb.2
    simp only [List.length_append] at h2 hs
    have hn := (take_split h1).1
    have := read_complete (stop := stop) (hn ▸ hsize : U 32 (take b (p + 1) size.length) _) (by omega)
    have := ih (p := p + 1 + size.length + content.length) (by rw [h2]; simp [Nat.add_assoc]) (by omega)
    rw [walk, ite_eq_right (by omega), ‹read _ _ _ _ = _›]
    simp only []
    rw [ite_eq_left (by omega), ‹walk _ _ _ = _›]; simp [hb.1]

end Watertight
