import Graph

open Finset
noncomputable section
namespace Gasket
open scoped Classical

variable {A : Type} [DecidableEq A] [Fintype A]

/-- Number of independent sets with the prescribed, exact outer pattern. -/
def pinned (n : ℕ) (s : Finset A) : ℝ :=
  ((univ : Finset (Set (V A n))).filter fun U =>
    (SG A n).IsIndepSet U ∧ ∀ i : A, Sum.inl i ∈ U ↔ i ∈ s).card

def count (A : Type) [DecidableEq A] [Fintype A] (n : ℕ) : ℝ :=
  ((univ : Finset (Set (V A n))).filter (SG A n).IsIndepSet).card

def score (n : ℕ) (s : Finset A) (u : Set (Inside A n)) : ℝ :=
  if (SG A n).IsIndepSet (join n (s,u)) then 1 else 0

lemma pinned_sum (n : ℕ) (s : Finset A) : pinned n s = ∑ u, score n s u := by
  unfold pinned
  rw [← sum_boole, ← Equiv.sum_comp (join n), Fintype.sum_prod_type]
  rw [sum_eq_single s]
  · refine sum_congr rfl fun u _ => ?_
    have he : ∀ i : A, Sum.inl i ∈ join n (s,u) ↔ i ∈ s := fun i => Iff.rfl
    simp [he,score]
  · intro t _ hne
    apply sum_eq_zero
    intro u _
    apply if_neg
    exact fun h => hne (Finset.ext (fun i => h.2 i))
  · simp

lemma count_total (n : ℕ) : count A n = total (pinned n (A := A)) := by
  unfold count total
  rw [← sum_boole, ← Equiv.sum_comp (join n), Fintype.sum_prod_type]
  simp_rw [pinned_sum]
  rfl

lemma pinned_zero : pinned (A := A) 0 = clique := by
  ext s
  have : Subsingleton (Set (Inside A 0)) := inferInstanceAs (Subsingleton (Set Empty))
  rw [pinned_sum, Fintype.sum_subsingleton _ ∅]
  have he : (SG A 0).IsIndepSet (join 0 (s,∅)) ↔ s.card ≤ 1 := by
    rw [SG,card_le_one]
    constructor
    · intro h a ha b hb
      by_contra hn
      have hne : (Sum.inl a : V A 0) ≠ Sum.inl b := fun eq => hn (Sum.inl.inj eq)
      exact h (show Sum.inl a ∈ join 0 (s,∅) from ha)
        (show Sum.inl b ∈ join 0 (s,∅) from hb) hne ((SimpleGraph.top_adj _ _).mpr hne)
    · rintro h (a|x) ha (b|y) hb hn
      · exact (hn (congrArg Sum.inl (h a ha b hb))).elim
      · exact Empty.elim y
      · exact Empty.elim x
      · exact Empty.elim x
  simp [score,he,clique]

lemma score_prod (n : ℕ) (s : Finset A) (t : Finset (Edge A)) (u : A → Set (Inside A n)) :
    score (n+1) s (fill n (t,u)) = ∏ i, score n (row i s t) (u i) := by
  unfold score
  simp_rw [indep_step n, restrict_copy]
  split
  · rename_i h
    exact (prod_eq_one (fun i _ => if_pos (h i))).symm
  · rename_i h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

theorem pinned_step (n : ℕ) : pinned (A := A) (n+1) = glue (pinned n) := by
  ext s
  rw [pinned_sum, ← Equiv.sum_comp (fill n), Fintype.sum_prod_type]
  unfold glue term
  refine sum_congr rfl fun t _ => ?_
  simp_rw [score_prod, pinned_sum]
  rw [Fintype.prod_sum]

theorem positive_stages (n : ℕ) : pinned (A := A) (n+1) = seq base n := by
  induction n with
  | zero => rw [pinned_step, pinned_zero, first_stage, seq]
  | succ n ih => rw [pinned_step, ih, seq]

end Gasket
