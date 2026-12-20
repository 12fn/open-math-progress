import Glue

open Finset
noncomputable section
namespace Gasket
variable {A : Type} [DecidableEq A] [Fintype A]

def incident (i : A) (t : Finset (Edge A)) := t.filter fun e => i ∈ e.val

lemma card_row (i : A) (s : Finset A) (t : Finset (Edge A)) :
    (row i s t).card = (if i ∈ s then 1 else 0) + (incident i t).card := by
  have h : ((row i s t).erase i).card = (incident i t).card := by
    have memE (j : A) (hj : j ∈ (row i s t).erase i) : ∃ e ∈ t, e.val = {i,j} := by
      have ⟨hn,hy⟩ := mem_erase.mp hj
      simpa [hn] using hy
    choose f hf hg using memE
    refine card_bij f ?_ ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨hf j hj, by simp [hg j hj]⟩
    · intro j hj k hk heq
      have h₁ := (mem_erase.mp hj).1
      have eq : ({i,j} : Finset A) = {i,k} := by rw [← hg j hj, heq, hg]
      have : j ∈ ({i,k} : Finset A) := eq ▸ (by simp : j ∈ ({i,j} : Finset A))
      simpa [h₁] using this
    · intro e he
      obtain ⟨ht,hi⟩ := mem_filter.mp he
      have h₁ : (e.val.erase i).card = 1 := by rw [card_erase_of_mem hi, size_two]
      obtain ⟨j,hj⟩ := card_eq_one.mp h₁
      have hn : j ≠ i := by
        have : j ∈ e.val.erase i := by simp [hj]
        exact (mem_erase.mp this).1
      have eq : e.val = {i,j} := by rw [← hj, insert_erase hi]
      have hj' : j ∈ (row i s t).erase i := mem_erase.mpr
        ⟨hn, mem_row.mpr (by rw [if_neg hn]; exact ⟨e,ht,eq⟩)⟩
      exact ⟨j,hj',Subtype.ext ((hg _ _).trans eq.symm)⟩
  by_cases hi : i ∈ s
  · have hi' : i ∈ row i s t := by simp [hi]
    rw [if_pos hi, ← h, add_comm, ← card_insert_of_notMem (notMem_erase i _), insert_erase hi']
  · have hi' : i ∉ row i s t := by simp [hi]
    rw [if_neg hi, zero_add, ← h, erase_eq_of_notMem hi']

lemma total_card (s : Finset A) (t : Finset (Edge A)) :
    ∑ i, (row i s t).card = s.card + 2 * t.card := by
  simp_rw [card_row, incident, card_filter]
  rw [sum_add_distrib, sum_comm (s := univ) (t := t)]
  simp [size_two, mul_comm]

def geom (a r : ℝ) (s : Finset A) := a * r ^ s.card

lemma glue_geom (a r : ℝ) :
    glue (A := A) (geom a r) =
    geom (a ^ Fintype.card A * (1 + r^2) ^ (Fintype.card A).choose 2) r := by
  ext s
  have eq (t : Finset (Edge A)) :
      term (geom a r) s t = a ^ Fintype.card A * (r^2)^t.card * r^s.card := by
    unfold term geom
    rw [prod_mul_distrib, prod_const, card_univ, prod_pow_eq_pow_sum, total_card, pow_add, pow_mul]
    ring
  have hp := prod_one_add (f := fun _ : Edge A => r^2) univ
  simp only [prod_const, card_univ, card_edge, powerset_univ] at hp
  unfold glue
  conv_rhs => unfold geom
  simp_rw [eq]
  rw [← sum_mul, ← mul_sum, hp]

end Gasket
