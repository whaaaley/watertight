import Watertight.U32

/-! # `sealed` gives the answer the specification asks for -/

namespace Watertight
open Wasm Wasm.SmallStep

/-- The answer in plain numbers, for the section ids that `walk` finds. -/
def answer (verdict : UInt32) : Option (List UInt8) → UInt32
  | none => 0
  | some ids => if importId ∈ ids then 1 else verdict

/-- One more section in front counts as the program counts it. -/
theorem answer_cons (x : UInt8) (v : UInt32) (r : Option (List UInt8)) :
    answer v (r.map (x :: ·)) = answer (if x.toUInt32 = 2 then 1 else v) r := by
  have : x.toUInt32 = 2 ↔ x = importId := by simp [importId, ← UInt32.toNat_inj, ← UInt8.toNat_inj]
  cases r <;> by_cases h : x = importId <;> simp [answer, this, h, Ne.symm, show importId.toUInt32 = 2 from rfl]

theorem loop_walks {α : Type} {store : MachineStore α} (hmodule : store.runtime.currentModule = program)
    {len : UInt32} (hlen : len.toNat ≤ store.wasm.mem.pages * 65536) (pos size id verdict : UInt32)
    (hpos : pos.toNat ≤ len.toNat) (hv : verdict = 1 ∨ verdict = 2) :
    Reaches ⟨.running ⟨⟨[.i32 len], [.i32 pos, .i32 size, .i32 id, .i32 verdict], []⟩, sealedLoop, 1, [],
        [⟨.loop, 0, 0, sealedLoop, [.unreachable], []⟩], []⟩, store⟩
      ⟨.done [.i32 (answer verdict (walk store.wasm.mem.bytes len.toNat pos.toNat))], store⟩ := by
  rw [walk]
  unfold sealedLoop
  by_cases hend : pos = len
  · go
    exact ret_one (by simp [hend, answer])
  have hne : pos.toNat ≠ len.toNat := fun h => hend (UInt32.toNat_inj.mp h)
  have := len.toNat_lt
  have hnext : (1 + pos).toNat = pos.toNat + 1 := by simp; omega
  go
  refine .head (.call (fn := u32Function) (by rw [hmodule]; decide) (by rw [hmodule]; rfl)) ?_
  refine .trans (u32_reaches (by simp [Local]) hlen) ?_
  simp only [Mem.read8, UInt32.add_zero, hnext, hne, ite_false]
  generalize store.wasm.mem.bytes pos.toNat = x
  rcases hread : read store.wasm.mem.bytes len.toNat 32 (pos.toNat + 1) with _ | ⟨n, k⟩ <;>
    simp only [results, after, List.take, List.nil_append, List.cons_append, pow_zero, one_mul, zero_add]
  · go
    exact ret_one rfl
  · obtain ⟨_, _, _, -⟩ := read_sound hread
    obtain ⟨size', hn⟩ : ∃ w : UInt32, w.toNat = n := ⟨.ofNat n, by simp; omega⟩
    obtain ⟨pos', hq⟩ : ∃ w : UInt32, w.toNat = pos.toNat + 1 + k := ⟨.ofNat (pos.toNat + 1 + k), by simp; omega⟩
    rw [word_of hn, word_of hq]
    have hq0 : pos' ≠ 0 := by rintro rfl; have : (0 : UInt32).toNat = 0 := rfl; omega
    have hleft : (len - pos').toNat = len.toNat - pos'.toNat :=
      UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; omega)
    by_cases hfit : pos'.toNat + size'.toNat ≤ len.toNat
    case neg =>
      go
      exact ret_one (by simp [← hq, ← hn, hfit, answer])
    have hnew : (size' + pos').toNat = pos'.toNat + size'.toNat := by simp; omega
    rw [← hq, ← hn, ite_eq_left hfit, ← hnew, answer_cons]
    by_cases hx : x.toUInt32 = 2 <;> simp only [hx, ite_true, ite_false] <;> go
    · exact .head (.br rfl) (loop_walks hmodule hlen (size' + pos') size' 2 1 (by omega) (.inl rfl))
    · exact .head (.br rfl) (loop_walks hmodule hlen (size' + pos') size' x.toUInt32 verdict (by omega) hv)
termination_by len.toNat - pos.toNat

/-! ## The header -/

/-- The two words of the header are right. -/
theorem headed_iff (mem : Mem) : mem.read32 0 = 1836278016 ∧ mem.read32 4 = 1 ↔ header = take mem.bytes 0 8 := by
  have word (a b c d : UInt8) : (a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)).toNat =
      a.toNat + 2 ^ 8 * b.toNat + 2 ^ 16 * c.toNat + 2 ^ 24 * d.toNat := by
    have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
    have h1 := next_value (value := a.toUInt32) (shift := 8) (digit := b.toUInt32) (by decide) (by simp; omega) (by simp; omega)
    have h2 := next_value (value := a.toUInt32 ||| (b.toUInt32 <<< (8 % 32))) (shift := 16) (digit := c.toUInt32) (by decide)
      (by rw [h1]; simp; omega) (by simp; omega)
    have h3 := next_value (value := a.toUInt32 ||| (b.toUInt32 <<< (8 % 32)) ||| (c.toUInt32 <<< (16 % 32))) (shift := 24)
      (digit := d.toUInt32) (by decide) (by rw [h2, h1]; simp; omega) (by simp; omega)
    rw [h2, h1] at h3
    simpa using h3
  have lt := fun i => (mem.bytes i).toNat_lt
  have := lt 0; have := lt 1; have := lt 2; have := lt 3; have := lt 4; have := lt 5; have := lt 6; have := lt 7
  simp only [← UInt32.toNat_inj, Mem.read32, word, header, take, List.cons.injEq, ← UInt8.toNat_inj]
  simp
  omega

/-- What `sealed` works out, in plain numbers. -/
def found (mem : Mem) (len : Nat) : Option (List UInt8) :=
  if 8 ≤ len ∧ header = take mem.bytes 0 8 then walk mem.bytes len 8 else none

theorem found_iff {mem : Mem} {len : Nat} {ids : List UInt8} : found mem len = some ids ↔ Framed (take mem.bytes 0 len) ids := by
  constructor <;> intro h
  · obtain ⟨⟨h8, hh⟩, h⟩ : (8 ≤ len ∧ header = take mem.bytes 0 8) ∧ walk mem.bytes len 8 = some ids := by simpa [found] using h
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h8
    exact ⟨take mem.bytes 8 l, by rw [hh, take_add], by simpa using (walk_sound h).2⟩
  · obtain ⟨sections, hbytes, hs⟩ := h
    obtain ⟨h1, h2⟩ := take_split hbytes.symm
    have hlen : len = 8 + sections.length := by have := congrArg List.length hbytes; simp [header] at this; omega
    rw [found, ite_eq_left ⟨by omega, h1⟩]
    exact walk_complete hs (by simpa [header] using h2) hlen.symm

theorem sealed_reaches {α : Type} {store : MachineStore α} (hmodule : store.runtime.currentModule = program)
    {len : UInt32} (hlen : len.toNat ≤ store.wasm.mem.pages * 65536) :
    Reaches ⟨.running ⟨⟨[.i32 len], [.i32 0, .i32 0, .i32 0, .i32 0], []⟩, sealedFunction.body, 1, [], [], []⟩, store⟩
      ⟨.done [.i32 (answer 2 (found store.wasm.mem len.toNat))], store⟩ := by
  unfold sealedFunction found
  simp only [← headed_iff]
  by_cases hshort : 8 ≤ len.toNat
  case neg => go; exact ret_one (by simp [hshort, answer])
  by_cases h0 : store.wasm.mem.read32 0 = 1836278016
  case neg => go; exact ret_one (by simp [h0, answer])
  by_cases h4 : store.wasm.mem.read32 4 = 1
  case neg => go; exact ret_one (by simp [h4, answer])
  go
  simp only [hshort, h0, h4, and_self, ite_true]
  exact .head .loop (loop_walks hmodule hlen 8 0 0 2 (by simpa using hshort) (.inr rfl))

end Watertight
