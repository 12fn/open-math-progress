import Cmass
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

noncomputable def overlapCap := Real.log (1 + tolerance debit)
lemma overlapCap_pos : 0 < overlapCap :=
  Real.log_pos (by linarith [tolerance_pos debit_pos] : 1 < 1 + tolerance debit)

noncomputable def stepCost := 4 * 10000^2 * countCost * Real.exp overlapCap + 6
lemma stepCost_pos : 0 < stepCost := by
  have := countCost_pos
  unfold stepCost; positivity

lemma intersection_discount {A B : Finset ℕ} (h : mass (A ∩ B) ≤ overlapCap) :
    subsetSum A * subsetSum B * Real.exp (-mass (A ∪ B)) ≤ Real.exp overlapCap := by
  have he : mass (A ∪ B) + mass (A ∩ B) = mass A + mass B := sum_union_inter
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (subsetSum_bound (le_refl (mass A)))
    (subsetSum_bound (le_refl (mass B))) (subsetSum_nonneg _) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

lemma overlap_numeric {R : ℕ} {A B : Finset ℕ} (ha : share R A ≤ 1) (hb : share R B ≤ 1)
    (h : mass (A ∩ B) ≤ overlapCap) :
    share R A * share R B * (4 * (countCost * Real.exp (-mass (A ∪ B)) + 1/(R:ℝ)^2)) +
      2 * (1/(R:ℝ)^2) ≤ stepCost * (1 / (R:ℝ)^2) := by
  have h1 := mul_le_mul ha hb (share_nonneg _ _) (show (0:ℝ) ≤ 1 by norm_num)
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / (R:ℝ)^2)
  have h3 := mul_le_mul_of_nonneg_right (intersection_discount h)
    (by have := countCost_pos; positivity : 0 ≤ countCost * (1 / (R:ℝ)^2))
  unfold stepCost
  unfold share at *
  simp only [div_eq_mul_inv,← inv_pow] at h2 h3 ⊢
  linarith only [h2,h3]

lemma pair_control {w : ℕ → ℕ} {W : Finset ℕ} {T : ℕ} (h : Protected w W T)
    {R : ℕ} (hr : Ready R) {I : Finset ℕ} {F D : ℕ → Finset ℕ}
    (hf : Balanced (universeAt R) I F (tolerance debit))
    (hD : Thinned I I (fun i => choicesAt w (sliceAt W R) (F i)) D
      (fun i => share R (F i)) (1/(R:ℝ)^2))
    {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (ha : share R (F i) ≤ 1) (hb : share R (F j) ≤ 1)
    (hm : mass (F i ∩ F j) ≤ overlapCap) :
    mass (D i ∩ D j) ≤ stepCost * (1 / (R:ℝ)^2) := by
  have hu := Finset.subset_sdiff.mp (union_subset (hf.sub i hi) (hf.sub j hj))
  refine (hD.pair i hi j hj hne).trans (le_trans ?_ (overlap_numeric ha hb hm))
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (share_nonneg _ _) (share_nonneg _ _))
  apply avoiding_mass hr hu.1 hu.2
  intro p hp
  obtain ⟨h1,h2⟩ := mem_inter.mp hp
  obtain ⟨hV,hdi⟩ := mem_filter.mp h1
  obtain ⟨hp,he⟩ := mem_filter.mp hV
  exact ⟨h.prime p hp,he,w p,h.lt p hp,h.eq p hp,
    disjoint_union_right.mpr ⟨hdi,(mem_filter.mp h2).2⟩⟩

#print axioms pair_control
