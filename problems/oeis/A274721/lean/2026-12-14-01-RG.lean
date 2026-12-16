import RF
namespace OMA.A274721.Interpolation.Layers
noncomputable section
open Polynomial OMA.A274721.Interpolation.PrimeFactor
variable {n p l k D r t e h : ℕ}

section
variable {α : Type} [Fintype α]

def classSize (f : α → ℕ) (j : ℕ) := (Finset.univ.filter fun i => f i = j).card

def excess (f : α → ℕ) (u : ℕ) :=
  ∑ j ∈ Finset.univ.image f, (classSize f j - u)

theorem excess_bound (f : α → ℕ) (u : ℕ) (s : Finset α) :
    s.card - (s.image f).card * u ≤ excess f u := by
  have he : s.card ≤ ∑ j ∈ s.image f, ((classSize f j - u) + u) := by
    conv_lhs => rw [Finset.card_eq_sum_card_image f s]
    apply Finset.sum_le_sum
    intro i _
    have h : (s.filter fun a => f a = i).card ≤ classSize f i :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    omega
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at he
  apply le_trans (Nat.sub_le_iff_le_add.mpr he)
  exact Finset.sum_le_sum_of_subset (Finset.image_mono f (Finset.subset_univ _))

theorem excess_eq (f : α → ℕ) (u : ℕ) :
    ∃ s : Finset α, s.card - (s.image f).card * u = excess f u := by
  let t := (Finset.univ.image f).filter fun j => u < classSize f j
  let s := Finset.univ.filter fun i => f i ∈ t
  have he : excess f u = ∑ j ∈ t, (classSize f j - u) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj he
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h => he (Finset.mem_filter.mpr ⟨hj,h⟩))
  have hf : excess f u + t.card*u = s.card := by
    rw [he,← smul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
    rw [show s.card = ∑ j ∈ t, classSize f j from
      (Finset.sum_card_fiberwise_eq_card_filter Finset.univ t f).symm]
    exact Finset.sum_congr rfl fun _ hj => Nat.sub_add_cancel (Finset.mem_filter.mp hj).2.le
  have hu : s.image f ⊆ t := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_filter.mp hi).2
  refine ⟨s,le_antisymm (excess_bound f u s) ?_⟩
  have := Nat.mul_le_mul_right u (Finset.card_le_card hu)
  omega

end

end
end OMA.A274721.Interpolation.Layers
