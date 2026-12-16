import Clower
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def fraction (b : ℝ) (S : Finset ℕ) :=
  min 1 (10000 * subsetSum S / b)

lemma fraction_bounds {b : ℝ} (hb : 0 < b) (S : Finset ℕ) :
    0 ≤ fraction b S ∧ fraction b S ≤ 1 := by
  have := subsetSum_nonneg S
  exact ⟨le_min (by norm_num) (by positivity),min_le_left _ _⟩

noncomputable def energy (b : ℝ) (S : Finset ℕ) :=
  b * mass S + 10000 * Real.exp (mass S)

lemma energy_step {A B D : Finset ℕ} {b e : ℝ} (hb : 0 < b) (had : Disjoint A D)
    (ha : fraction b A * mass B - e ≤ mass D)
    (he : (b + 10000 * Real.exp (mass A)) * e ≤ 1) :
    energy b A + (10000 * (subsetSum A * mass B) - 1) ≤ energy b (A ∪ D) := by
  let c := b + 10000 * Real.exp (mass A)
  have hx : 10000 * subsetSum A ≤ c * fraction b A := by
    have hz := subsetSum_bound (le_refl (mass A))
    have hn := subsetSum_nonneg A
    unfold fraction
    rcases min_choice (1:ℝ) (10000 * subsetSum A / b) with h|h <;> rw [h]
    · unfold c; linarith
    · rw [← mul_div_assoc,le_div_iff₀ hb]
      exact (mul_comm ..).le.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (by positivity))
  have hc : 0 < c := by unfold c; positivity
  have h1 := mul_le_mul_of_nonneg_left ha hc.le
  have h2 := mul_le_mul_of_nonneg_right hx (mass_nonneg B)
  have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (mass D))
    (Real.exp_pos (mass A)).le
  have hm : mass (A ∪ D) = mass A + mass D := sum_union had
  unfold energy
  rw [hm,Real.exp_add]
  unfold c at h1 h2
  linarith only [h1,h2,h3,he]

lemma energy_gain {R : ℕ} (hr : Ready R) (hr' : 1000 ≤ R)
    {w : ℕ → ℕ} {W : Finset ℕ} {T : ℕ} (h : Protected w W T)
    {I : Finset ℕ} {F D : ℕ → Finset ℕ} {b : ℝ} (hb : 0 < b)
    (hf : Balanced (universeAt R) I F (tolerance debit)) (hsub : ∀ i ∈ I, F i ⊆ W)
    (hD : Thinned I I (fun i => choicesAt w (sliceAt W R) (F i)) D
      (fun i => fraction b (F i)) (1/(R:ℝ)^2))
    (hd : ∀ i ∈ I, Disjoint (F i) (D i))
    (he : ∀ i ∈ I, b + 10000 * Real.exp (mass (F i)) ≤ (R:ℝ)^2) :
    (∑ i ∈ I, energy b (F i)) + I.card * (5000 * mass (sliceAt W R) - 2) ≤
      ∑ i ∈ I, energy b (F i ∪ D i) := by
  refine le_trans ?_ (sum_le_sum (fun i hi => energy_step hb (hd i hi) (hD.lower i hi) ?_))
  · rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    have hh := weighted_choices hr hr' h hf hsub
    linarith only [hh,Nat.cast_nonneg (α:=ℝ) I.card]
  · rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact he i hi
#print axioms energy_gain
end OMA.A277312
