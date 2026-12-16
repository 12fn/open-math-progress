import Dgrowth
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma fraction_charge {R : ℕ} {A B : Finset ℕ} {b : ℝ} (hb : 0 < b) (hr : b ≤ R)
    (h : mass (A ∩ B) ≤ overlapCap) :
    fraction b A * fraction b B * (4 * (countCost * Real.exp (-mass (A ∪ B)) + 1/(R:ℝ)^2)) +
      2 * (1/(R:ℝ)^2) ≤ stepCost * (1 / b^2) := by
  have h1 := mul_le_mul (fraction_bounds hb A).2 (fraction_bounds hb B).2
    (fraction_bounds hb B).1 (show (0:ℝ) ≤ 1 by norm_num)
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / (R:ℝ)^2)
  have h3 := mul_le_mul_of_nonneg_right (intersection_discount h)
    (by have := countCost_pos; positivity : 0 ≤ countCost * (1 / b^2))
  have h4 : 1 / (R:ℝ)^2 ≤ 1 / b^2 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ hb.le hr _)
  have ha := subsetSum_nonneg A
  have h5 : fraction b A * fraction b B ≤ (10000 * subsetSum A / b) * (10000 * subsetSum B / b) :=
    mul_le_mul (min_le_right _ _) (min_le_right _ _) (fraction_bounds hb B).1 (by positivity)
  have h6 := mul_le_mul_of_nonneg_right h5 (mul_nonneg countCost_pos.le
    (Real.exp_pos (-mass (A ∪ B))).le)
  unfold stepCost
  simp only [div_eq_mul_inv,← inv_pow] at h2 h3 h4 h6 ⊢
  linarith only [h2,h3,h4,h6]

lemma fraction_overlap {w : ℕ → ℕ} {W : Finset ℕ} {T : ℕ} (h : Protected w W T)
    {R : ℕ} (hr : Ready R) {I : Finset ℕ} {F D : ℕ → Finset ℕ}
    {b : ℝ} (hb : 0 < b) (hbr : b ≤ R)
    (hf : Balanced (universeAt R) I F (tolerance debit))
    (hD : Thinned I I (fun i => choicesAt w (sliceAt W R) (F i)) D
      (fun i => fraction b (F i)) (1/(R:ℝ)^2))
    {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (hm : mass (F i ∩ F j) ≤ overlapCap) :
    mass (D i ∩ D j) ≤ stepCost * (1 / b^2) := by
  have hu := Finset.subset_sdiff.mp (union_subset (hf.sub i hi) (hf.sub j hj))
  refine (hD.pair i hi j hj hne).trans (le_trans ?_ (fraction_charge hb hbr hm))
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (fraction_bounds hb _).1 (fraction_bounds hb _).1)
  apply avoiding_mass hr hu.1 hu.2
  intro p hp
  obtain ⟨h1,h2⟩ := mem_inter.mp hp
  obtain ⟨hV,hdi⟩ := mem_filter.mp h1
  obtain ⟨hp,he⟩ := mem_filter.mp hV
  exact ⟨h.prime p hp,he,w p,h.lt p hp,h.eq p hp,
    disjoint_union_right.mpr ⟨hdi,(mem_filter.mp h2).2⟩⟩
#print axioms fraction_overlap
end OMA.A277312
