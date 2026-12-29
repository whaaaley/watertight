import Watertight.U32

/-! # `sealed` gives the answer the specification asks for -/

namespace Watertight
open Wasm Wasm.SmallStep

/-- The answer in plain numbers, for the section ids that `walk` finds. -/
def answer (verdict : UInt32) : Option (List UInt8) → UInt32
  | none => 0
  | some ids => if importId ∈ ids then 1 else verdict

def sealedFrame : ControlFrame := ⟨.loop, 0, 0, sealedLoop, [.unreachable], []⟩

/-- The machine at the start of a turn of the loop in `sealed`. -/
def sectionTurn {α : Type} (store : MachineStore α) (len pos size id verdict : UInt32) : Config α :=
  ⟨.running ⟨⟨[.i32 len], [.i32 pos, .i32 size, .i32 id, .i32 verdict], []⟩,
    sealedLoop, 1, [], [sealedFrame], []⟩, store⟩

def answered {α : Type} (store : MachineStore α) (value : UInt32) : Config α := ⟨.done [.i32 value], store⟩

theorem is_import (x : UInt8) : x.toUInt32 = 2 ↔ x = importId := by
  rw [← UInt32.toNat_inj, ← UInt8.toNat_inj]
  simp [importId]

theorem loop_walks {α : Type} {store : MachineStore α} (hmodule : store.runtime.currentModule = program)
    {len : UInt32} (hlen : len.toNat ≤ store.wasm.mem.pages * 65536) (k : Nat) :
    ∀ (pos size id verdict : UInt32), pos.toNat ≤ len.toNat → len.toNat - pos.toNat = k →
      verdict = 1 ∨ verdict = 2 →
      Reaches (sectionTurn store len pos size id verdict)
        (answered store (answer verdict (walk store.wasm.mem.bytes len.toNat pos.toNat))) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro pos size id verdict hpos hk hverdict
    unfold sectionTurn sealedLoop
    go
    by_cases hend : pos = len
    · refine .head (iff_true (by simp [hend])) ?_
      go
      rw [walk, ite_eq_left (by rw [hend])]
      exact reaches_ret (calls := []) (by simp [Local])
    have hend' : pos.toNat ≠ len.toNat := fun h => hend (UInt32.toNat_inj.mp h)
    refine .head (iff_false (by simp [hend])) ?_
    refine .head (.exitControl rfl) ?_
    go
    refine .head (.load8U rfl (by simp; omega)) ?_
    go
    rw [UInt32.add_comm 1 pos]
    have hstop := len.toNat_lt
    have hnext : (pos + 1).toNat = pos.toNat + 1 := by
      rw [UInt32.toNat_add]; simp; omega
    have hread : store.wasm.mem.read8 (pos + 0) = store.wasm.mem.bytes pos.toNat := by simp [Mem.read8]
    rw [hread, walk, ite_eq_right hend']
    generalize store.wasm.mem.bytes pos.toNat = x
    refine .head (.call (fn := u32Function) (by rw [hmodule]; decide) (by rw [hmodule]; rfl)) ?_
    refine .trans (u32_reaches (by simp [Local]) hlen) ?_
    rw [hnext]
    cases hnumber : read store.wasm.mem.bytes len.toNat 32 (pos.toNat + 1) with
    | none =>
      simp only [results, after, List.take, List.nil_append, List.cons_append]
      go
      refine .head (iff_true (by decide)) ?_
      go
      exact reaches_ret (calls := []) (by simp [Local])
    | some number =>
      obtain ⟨n, q⟩ := number
      obtain ⟨h1, h2, h3⟩ := read_sound hnumber
      have hn : (UInt32.ofNat n).toNat = n := by
        have := h3.lt; simp; omega
      have hq : (UInt32.ofNat q).toNat = q := by simp; omega
      simp only [results, after, List.take, List.nil_append, List.cons_append]
      generalize UInt32.ofNat n = size' at hn ⊢
      generalize UInt32.ofNat q = pos' at hq ⊢
      go
      have hq0 : pos' ≠ 0 := by
        intro h; rw [h] at hq; simp at hq; omega
      refine .head (iff_false (by simp [hq0])) ?_
      refine .head (.exitControl rfl) ?_
      go
      have hleft : (len - pos').toNat = len.toNat - q := by
        rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; omega), hq]
      have hmore : size' > len - pos' ↔ len.toNat - q < n := by
        rw [gt_iff_lt, UInt32.lt_iff_toNat_lt, hleft, hn]
      by_cases hfit : n ≤ len.toNat - q
      case neg =>
        refine .head (iff_true (by rw [ite_eq_left (hmore.mpr (by omega))]; decide)) ?_
        go
        simp only
        rw [dite_eq_right (by omega)]
        exact reaches_ret (calls := []) (by simp [Local])
      refine .head (iff_false (by rw [ite_eq_right (fun h => by have := hmore.mp h; omega)])) ?_
      refine .head (.exitControl rfl) ?_
      go
      have hnew : (pos' + size').toNat = q + n := by
        rw [UInt32.toNat_add, hq, hn]; exact Nat.mod_eq_of_lt (by omega)
      simp only
      rw [dite_eq_left (by omega), ← hnew]
      by_cases himport : x.toUInt32 = 2
      · refine .head (iff_true (by simp [himport])) ?_
        go
        refine .head (.exitControl rfl) ?_
        go
        rw [UInt32.add_comm size' pos']
        refine .head (.br rfl) ?_
        have next := ih (len.toNat - (q + n)) (by omega) (pos' + size') size' x.toUInt32 1
          (by omega) (by omega) (.inl rfl)
        have hsame : answer 1 (walk store.wasm.mem.bytes len.toNat (pos' + size').toNat) =
            answer verdict ((walk store.wasm.mem.bytes len.toNat (pos' + size').toNat).map (x :: ·)) := by
          have := (is_import x).mp himport
          cases walk store.wasm.mem.bytes len.toNat (pos' + size').toNat <;> simp [answer, this]
        rw [← hsame]
        exact next
      · refine .head (iff_false (by simp [himport])) ?_
        refine .head (.exitControl rfl) ?_
        go
        rw [UInt32.add_comm size' pos']
        refine .head (.br rfl) ?_
        have next := ih (len.toNat - (q + n)) (by omega) (pos' + size') size' x.toUInt32 verdict
          (by omega) (by omega) hverdict
        have hsame : answer verdict (walk store.wasm.mem.bytes len.toNat (pos' + size').toNat) =
            answer verdict ((walk store.wasm.mem.bytes len.toNat (pos' + size').toNat).map (x :: ·)) := by
          have : importId ≠ x := fun h => himport ((is_import x).mpr h.symm)
          cases walk store.wasm.mem.bytes len.toNat (pos' + size').toNat <;> simp [answer, this]
        rw [← hsame]
        exact next

/-! ## The header -/

/-- Four bytes read as one word are the number they spell, lowest byte first. -/
theorem word (a b c d : UInt8) :
    (a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)).toNat =
      a.toNat + 2 ^ 8 * b.toNat + 2 ^ 16 * c.toNat + 2 ^ 24 * d.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  have h1 := next_value (value := a.toUInt32) (shift := 8) (digit := b.toUInt32) (k := 8) rfl (by omega)
    (by simpa using ha) (by simp; omega)
  have h2 := next_value (value := a.toUInt32 ||| (b.toUInt32 <<< (8 % 32))) (shift := 16) (digit := c.toUInt32)
    (k := 16) rfl (by omega) (by rw [h1]; simp; omega) (by simp; omega)
  have h3 := next_value (value := a.toUInt32 ||| (b.toUInt32 <<< (8 % 32)) ||| (c.toUInt32 <<< (16 % 32)))
    (shift := 24) (digit := d.toUInt32) (k := 24) rfl (by omega) (by rw [h2, h1]; simp; omega) (by simp; omega)
  rw [h2, h1] at h3
  simpa using h3

/-- The two words of the header are right. -/
def Headed (mem : Mem) : Prop := mem.read32 0 = 1836278016 ∧ mem.read32 4 = 1

theorem headed_iff (mem : Mem) : Headed mem ↔ header = take mem.bytes 0 8 := by
  have h0 := word (mem.bytes 0) (mem.bytes 1) (mem.bytes 2) (mem.bytes 3)
  have h4 := word (mem.bytes 4) (mem.bytes 5) (mem.bytes 6) (mem.bytes 7)
  have lt := fun i => (mem.bytes i).toNat_lt
  have l0 := lt 0; have l1 := lt 1; have l2 := lt 2; have l3 := lt 3
  have l4 := lt 4; have l5 := lt 5; have l6 := lt 6; have l7 := lt 7
  have e0 : mem.read32 0 = 1836278016 ↔ (mem.read32 0).toNat = 1836278016 := by rw [← UInt32.toNat_inj]; rfl
  have e4 : mem.read32 4 = 1 ↔ (mem.read32 4).toNat = 1 := by rw [← UInt32.toNat_inj]; rfl
  unfold Headed
  rw [e0, e4]
  change _ = _ at h0
  have r0 : (mem.read32 0).toNat = _ := h0
  have r4 : (mem.read32 4).toNat = _ := h4
  rw [r0, r4]
  simp only [header, take, List.cons.injEq, ← UInt8.toNat_inj, and_true]
  simp only [Nat.zero_add, Nat.reduceAdd, UInt8.reduceToNat]
  omega

/-- What `sealed` works out, in plain numbers. -/
def found (mem : Mem) (len : Nat) : Option (List UInt8) :=
  if 8 ≤ len ∧ header = take mem.bytes 0 8 then walk mem.bytes len 8 else none

theorem found_iff {mem : Mem} {len : Nat} {ids : List UInt8} :
    found mem len = some ids ↔ Framed (take mem.bytes 0 len) ids := by
  unfold found
  constructor
  · intro h
    split at h
    case isFalse => simp at h
    rename_i hh
    refine ⟨take mem.bytes 8 (len - 8), ?_, walk_sound hh.1 h⟩
    rw [hh.2, show len = 8 + (len - 8) by omega, take_add]
    simp
  · rintro ⟨sections, hbytes, hsections⟩
    obtain ⟨h1, h2⟩ := take_split hbytes.symm
    have hlen := congrArg List.length hbytes
    simp only [take_length, List.length_append] at hlen
    have h8 : header.length = 8 := rfl
    rw [h8] at h1 h2 hlen
    rw [ite_eq_left ⟨by omega, h1⟩]
    exact walk_complete hsections (by simpa using h2) (by omega)

theorem sealed_reaches {α : Type} {store : MachineStore α} (hmodule : store.runtime.currentModule = program)
    {len : UInt32} (hlen : len.toNat ≤ store.wasm.mem.pages * 65536) :
    Reaches ⟨.running ⟨⟨[.i32 len], [.i32 0, .i32 0, .i32 0, .i32 0], []⟩, sealedFunction.body, 1, [], [], []⟩, store⟩
      (answered store (answer 2 (found store.wasm.mem len.toNat))) := by
  unfold sealedFunction
  simp only
  go
  by_cases hshort : 8 ≤ len.toNat
  case neg =>
    refine .head (iff_true (by
      rw [ite_eq_left (by rw [UInt32.lt_iff_toNat_lt]; simpa using hshort)]; decide)) ?_
    go
    rw [found, ite_eq_right (fun h => hshort h.1)]
    exact reaches_ret (calls := []) (by simp [Local])
  refine .head (iff_false (by
    rw [ite_eq_right (by rw [UInt32.lt_iff_toNat_lt]; simpa using hshort)])) ?_
  refine .head (.exitControl rfl) ?_
  go
  refine .head (.load32 rfl (by simp; omega)) ?_
  go
  by_cases h0 : store.wasm.mem.read32 0 = 1836278016
  case neg =>
    refine .head (iff_true (by simp [h0])) ?_
    go
    rw [found, ite_eq_right (fun h => h0 ((headed_iff _).mpr h.2).1)]
    exact reaches_ret (calls := []) (by simp [Local])
  refine .head (iff_false (by simp [h0])) ?_
  refine .head (.exitControl rfl) ?_
  go
  refine .head (.load32 rfl (by simp; omega)) ?_
  go
  by_cases h4 : store.wasm.mem.read32 4 = 1
  case neg =>
    refine .head (iff_true (by simp [h4])) ?_
    go
    rw [found, ite_eq_right (fun h => h4 ((headed_iff _).mpr h.2).2)]
    exact reaches_ret (calls := []) (by simp [Local])
  refine .head (iff_false (by simp [h4])) ?_
  refine .head (.exitControl rfl) ?_
  go
  refine .head .loop ?_
  rw [found, ite_eq_left ⟨hshort, (headed_iff _).mp ⟨h0, h4⟩⟩]
  exact loop_walks hmodule hlen _ 8 0 0 2 (by simpa using hshort) rfl (.inr rfl)

end Watertight
