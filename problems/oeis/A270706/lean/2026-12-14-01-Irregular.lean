import Orders
namespace A270706.Level
open Finset Real Filter Moment
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

open Grid Fine

def outliers (t H j : ℕ) := (range (t^(400000*H+1))).filter fun n =>
    501/1000 < (∑ p ∈ panel t j, rate n p)*(j:ℝ)

lemma outlier_bound {H j : ℕ} (hH : 10000000 ≤ H) (hj : j ∈ Ico H (100000*H+2)) :
    ∀ᶠ t : ℕ in atTop, (outliers t H j).card ≤ t^(249800*H+1) := by
  let r : ℝ := 1/(2000*(j:ℝ))
  have hj0 : 0 < j := by have := (mem_Ico.mp hj).1;omega
  have hr : 0 < r := by unfold r;positivity
  have h1 : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1,h1.eventually (eventually_ge_atTop
      (18*Fine.constant (ord H j)/r^ord H j)),
      (Real.tendsto_log_atTop.comp h1).eventually (eventually_ge_atTop 166000)]
    with t ht hC hlog
  have hv : panel t j ⊆ Icc (t^j) (t^(j+1)) :=
    fun p h => mem_Icc.mpr ⟨(panel_spec h).1.le,(panel_spec h).2.1⟩
  obtain ⟨h2,hw,h3,_⟩ := ord_props hH hj
  have hpos : 0 < t := by omega
  have h4 := Fourier.even_rare (pow_pos hpos _) hv
    (fun p h => prime_thick (panel_spec h).2.2.1) h2 (pow_pos hpos (width H j))
    (by rw [←pow_mul]; exact Nat.pow_le_pow_right hpos h3)
    (E := outliers t H j)
    ((filter_subset _ _).trans (range_mono (Nat.pow_le_pow_right hpos hw))) hr.le
    (fun n h => by
      have hh := (mem_filter.mp h).2
      have he : ∑ p ∈ panel t j, coeffMean n p =
          ∑ p ∈ panel t j, (1/(p:ℝ)-rate n p) :=
        sum_congr rfl fun p hp => coeff_inert n (panel_spec hp).2.2
      rw [he,sum_sub_distrib]
      apply le_trans _ (neg_le_abs _)
      rw [show r = 1/2000/(j:ℝ) by unfold r;ring,div_le_iff₀ (by positivity)]
      linarith [Grid.inverse ht hlog (show 40 ≤ j by have := (mem_Ico.mp hj).1;omega)])
  rw [Nat.cast_pow,le_div_iff₀ (by unfold push;positivity)] at h4
  have h5 := (mul_le_mul_of_nonneg_left (save hpos hH hj) (by positivity :
    0 ≤ ((outliers t H j).card:ℝ)*r^ord H j)).trans h4
  rw [div_le_iff₀ (by positivity)] at hC
  rw [←Nat.cast_le (α := ℝ),Nat.cast_pow]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < r^ord H j*(t:ℝ)^(width H j-249800*H))
  rw [←mul_assoc]
  apply h5.trans
  have h6 := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (t:ℝ)^width H j)
  apply le_trans (le_trans (le_of_eq (by ring)) h6)
  have e : (t:ℝ)^(width H j) = (t:ℝ)^(249800*H) * (t:ℝ)^(width H j-249800*H) := by
      rw [←pow_add,Nat.add_sub_of_le (by omega)]
  rw [e,pow_succ]
  exact le_of_eq (by ring)


def atypical (t H : ℕ) := (Ico H (100000*H+2)).biUnion (outliers t H)

lemma atypical_bound {H : ℕ} (hH : 10000000 ≤ H) :
    ∀ᶠ t : ℕ in atTop, (atypical t H).card ≤ t^(249800*H+2) := by
  have h : ∀ᶠ t : ℕ in atTop, ∀ j ∈ Ico H (100000*H+2),
      (outliers t H j).card ≤ t^(249800*H+1) :=
    (Filter.eventually_all_finset _).mpr (fun _ hj => outlier_bound hH hj)
  filter_upwards [h,eventually_ge_atTop (100000*H+2)] with t ht hl
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ _ ht).trans
  rw [smul_eq_mul,Nat.card_Ico,pow_succ' t (249800*H+1)]
  exact Nat.mul_le_mul_right _ (by omega)

lemma regular_of {t H n : ℕ} (hn : n < t^(400000*H+1))
    (h : n ∉ atypical t H) : Regular t H (100000*H+2) n := by
  intro j hj
  exact le_of_not_gt fun he => h (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_range.mpr hn,he⟩⟩)

end
end A270706.Level
