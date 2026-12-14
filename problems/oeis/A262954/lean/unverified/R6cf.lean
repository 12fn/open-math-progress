import R6ce
open OMA.S_oeis_a262954
namespace A262954
namespace Spectrum
open Finset Sift Bilinear Wave MainWeight LowFreq
open SplitSieve (point)
open Divide (branch interval)
open scoped Classical ComplexConjugate
noncomputable section
variable {n m r p k i j h d a b H D X Y Z W L A K B q c : ℕ}
variable {S : Finset ℕ} {T : ℕ → Finset ℕ} {u v w t : ℝ}

variable {α : Type*} {P : Finset α} {x : α → ℝ} {F : α → ℂ}

theorem abel (h : ∀ a ∈ P, u ≤ x a ∧ x a ≤ v)
    (hF : ∀ a ∈ P, ‖∑ j ∈ P with x j ≤ x a, F j‖ ≤ w)
    (hu : u ≤ v) (hw : 0 ≤ w) (ht : 0 ≤ t) :
    ‖∑ j ∈ P, F j * (e (t*x j) - e (t*v))‖ ≤ w*(8*t*(v-u)) := by
  induction P using Finset.strongInductionOn generalizing v with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with rfl|hp
    · rw [sum_empty,norm_zero]
      exact mul_nonneg hw (mul_nonneg (by positivity) (sub_nonneg.mpr hu))
    obtain ⟨a,ha,hx⟩ := exists_max_image P x hp
    let Q := P.filter fun j => x j < x a
    have hs : Q ⊂ P := ⟨filter_subset ..,fun hh => (lt_irrefl _ (mem_filter.mp (hh ha)).2)⟩
    have h₁ : ∀ j ∈ Q, u ≤ x j ∧ x j ≤ x a := fun j hj =>
      ⟨(h j (hs.1 hj)).1,(mem_filter.mp hj).2.le⟩
    have h₂ : ∀ j ∈ Q, ‖∑ k ∈ Q with x k ≤ x j, F k‖ ≤ w := by
      intro j hj
      have he : Q.filter (fun k => x k ≤ x j) = P.filter (fun k => x k ≤ x j) := by
        ext k
        simp only [Q,mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_lt (mem_filter.mp hj).2⟩,h.2⟩⟩
      rw [he]
      exact hF j (hs.1 hj)
    have hl := ih Q hs h₁ h₂ (h a ha).1
    have he : ∑ j ∈ P, F j * (e (t*x j) - e (t*v)) =
        (∑ j ∈ Q, F j * (e (t*x j)-e (t*x a))) +
        (∑ j ∈ P, F j) * (e (t*x a)-e (t*v)) := by
      rw [sum_subset hs.1 (fun j hj hq => by
        have hh := le_antisymm (hx j hj) (le_of_not_gt (fun hv => hq (mem_filter.mpr ⟨hj,hv⟩)))
        rw [hh,sub_self,mul_zero]),sum_mul,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    have hm := hF a ha
    rw [filter_true_of_mem hx] at hm
    have ht' := e_lip (t*x a) (t*v)
    rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_left (h a ha).2 ht))] at ht'
    rw [he]
    apply (norm_add_le ..).trans
    rw [_root_.norm_mul]
    exact (add_le_add hl (mul_le_mul hm ht' (norm_nonneg _) hw)).trans_eq (by ring)

theorem abel_est (h : ∀ a ∈ P, u ≤ x a ∧ x a ≤ v)
    (hF : ∀ a ∈ P, ‖∑ j ∈ P with x j ≤ x a, F j‖ ≤ w)
    (hu : u ≤ v) (hw : 0 ≤ w) (ht : 0 ≤ t) :
    ‖∑ j ∈ P, F j * e (t*x j)‖ ≤ w*(8*t*(v-u)+1) := by
  rcases P.eq_empty_or_nonempty with rfl|hp
  · rw [sum_empty,norm_zero]
    have := sub_nonneg.mpr hu
    positivity
  obtain ⟨a,ha,hx⟩ := exists_max_image P x hp
  have hm := hF a ha
  rw [filter_true_of_mem hx] at hm
  have hl := abel h hF hu hw ht
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at hl
  rw [mul_add,mul_one]
  apply (norm_le_norm_sub_add _ ((∑ j ∈ P, F j)*e (t*v))).trans
  rw [_root_.norm_mul,e_norm,mul_one]
  exact add_le_add (hl.trans_eq (by ring)) hm

end
end Spectrum

end A262954
