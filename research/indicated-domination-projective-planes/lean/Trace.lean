import Geometry
open Finset
namespace Indicated.Plane
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {q : ℕ} (D : Plane A B q)

/-- A fresh list on the A side, tracking the remaining B vertices.
    We may also lose B vertices through selections on their own side. -/
inductive Trace : Finset B → ℕ → Prop
  | start : Trace univ 0
  | shrink {Y Z n} : Trace Y n → Z ⊆ Y → Trace Z n
  | take {Y n} (a : A) : Trace Y n → 0 < (Y ∩ D.star a).card → Trace (Y \ D.star a) (n+1)

variable {D} {Y : Finset B} {n : ℕ}

lemma Trace.rep (h : D.Trace Y n) : ∃ S : Finset A, S.card = n ∧ Y ⊆ D.avoid S := by
  induction h with
  | start =>
    refine ⟨∅, card_empty, ?_⟩
    intro l _
    simp [mem_avoid]
  | shrink _ sub ih =>
    obtain ⟨S, hs, h⟩ := ih
    exact ⟨S,hs,sub.trans h⟩
  | @take Y n a _ hp ih =>
    obtain ⟨S, hs, h⟩ := ih
    obtain ⟨l, hl⟩ := card_pos.mp hp
    obtain ⟨hl1,hl2⟩ := mem_inter.mp hl
    have ha : a ∉ S := fun h' => (mem_avoid D).mp (h hl1) a h' hl2
    refine ⟨insert a S, by rw [card_insert_of_notMem ha, hs], ?_⟩
    intro b hb
    obtain ⟨hb1,hb2⟩ := mem_sdiff.mp hb
    rw [mem_avoid]
    intro p h'
    rcases mem_insert.mp h' with rfl|h'
    · exact hb2
    · exact (mem_avoid D).mp (h hb1) p h'

lemma Trace.at_boundary (h : D.Trace Y n) (hn : n = q ∨ n = q+1) :
    2*(Y.card+n) ≤ v q+1 := by
  obtain ⟨S, hs, sub⟩ := h.rep
  have hb := D.union_bound S
  have hle := card_le_card sub
  unfold v at *
  rcases hn with rfl | h' <;> nlinarith

lemma Trace.bound (h : D.Trace Y n) (hn : q ≤ n) : 2*(Y.card+n) ≤ v q+1 := by
  induction h with
  | start => have hh := D.lines; simp [show q = 0 by omega, v] at hh ⊢; omega
  | shrink _ sub ih => have := card_le_card sub; specialize ih hn; omega
  | @take Y n a h hp ih =>
    by_cases he : q ≤ n
    · have := card_sdiff_add_card_inter Y (D.star a)
      specialize ih he
      omega
    · exact (h.take a hp).at_boundary (.inl (by omega))

lemma Trace.strict (h : D.Trace Y n) (hq : 4 ≤ q) (hn : q+2 ≤ n) :
    2*(Y.card+n) < v q+1 := by
  induction h with
  | start => omega
  | shrink _ sub ih => have := card_le_card sub; specialize ih hn; omega
  | @take Y n a h hp ih =>
    have hpart := card_sdiff_add_card_inter Y (D.star a)
    by_cases he : q+2 ≤ n
    · specialize ih he
      omega
    by_contra! hge
    have nb : n = q+1 := by omega
    obtain ⟨S, hs, sub⟩ := h.rep
    have hc := card_le_card sub
    have hbd : 2*((D.avoid S).card + S.card) ≤ v q+1 := by
      have hu := D.union_bound S
      unfold v at *
      nlinarith
    have ey : Y = D.avoid S := eq_of_subset_of_card_le sub (by omega)
    have hArc := D.arc (hs.trans nb) (by omega)
    obtain ⟨l, hl⟩ := card_pos.mp hp
    obtain ⟨hl1,hl2⟩ := mem_inter.mp hl
    have ha : a ∉ S := fun h' => (mem_avoid D).mp (sub hl1) a h' hl2
    exact D.no_next hq (hs.trans nb) hArc a ha (by rw [← ey]; omega)

/-- Append singleton replies for a set of remaining targets. -/
lemma Trace.append (h : D.Trace Y n) (W : Finset B) (sub : W ⊆ Y)
    (hw : ∀ l ∈ W, ∃ a, Y ∩ D.star a = {l}) :
    D.Trace (Y \ W) (n+W.card) := by
  induction W using Finset.induction_on with
  | empty => simpa
  | @insert l W hl ih =>
    have hs : W ⊆ Y := (subset_insert l W).trans sub
    specialize ih hs (fun b hb => hw b (mem_insert_of_mem hb))
    obtain ⟨a,ha⟩ := hw l (mem_insert_self ..)
    have ha' : (Y \ W) ∩ D.star a = {l} := by
      rw [← show Y ∩ D.star a = {l} from ha]
      ext b
      simp only [mem_inter, mem_sdiff]
      refine ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
      have hb : b ∈ Y ∩ D.star a := mem_inter.mpr h
      rw [ha, mem_singleton] at hb
      exact hb.symm ▸ hl
    have he : Y \ insert l W = (Y \ W) \ D.star a := by
      ext b
      have hb := Finset.ext_iff.mp ha b
      simp only [mem_sdiff, mem_insert, mem_inter, mem_singleton] at *
      tauto
    rw [he, card_insert_of_notMem hl, ← add_assoc]
    exact ih.take a (by rw [ha',card_singleton]; decide)

end Indicated.Plane
