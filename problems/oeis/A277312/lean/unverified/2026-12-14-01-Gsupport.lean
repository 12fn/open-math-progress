import Gcost
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma tilt_range {R : ℕ} (hR : 1 ≤ Real.log R) : 0 ≤ tiltR R ∧ tiltR R ≤ 1/10 := by
  have hx : 0 < Real.log R := by linarith
  unfold tiltR
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

lemma tilt_total {R m : ℕ} (hr : 1 < R) (hx : 1 ≤ Real.log R)
    (hs : (shortPrimes R m).card ≤ baseCap R)
    (ha : (m.primeFactors.card:ℝ) ≤ 2 * 2^(5*R)) :
    tiltCost (tiltR R) m ≤ 243 := by
  have ht := (tilt_range hx).2
  have hr0 : 0 < R := by omega
  have hr1 : (1:ℝ) ≤ R := by exact_mod_cast hr0
  let S := m.primeFactors.filter fun l => ¬l ≤ R^10
  let f := fun l : ℕ => (tilt (tiltR R) l - 1) / l
  have h1 : ∑ l ∈ S with l ≤ Z R, f l ≤ 240 := by
    refine (sum_le_sum (g:=fun _ => 1 / (R:ℝ)^9) ?_).trans ?_
    · intro l hl
      exact tilt_large (n:=10) ht hr0
        (le_of_not_ge (mem_filter.mp (mem_filter.mp hl).1).2) (by decide)
    rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_iff₀ (by positivity)]
    have he : (S.filter fun l => l ≤ Z R).card ≤ baseCap R :=
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans hs
    refine (Nat.cast_le.mpr he).trans ?_
    unfold baseCap smallExp J
    push_cast
    calc
      _ = 240 * (R:ℝ)^7 := by ring
      _ ≤ _ := by gcongr; norm_num
  have h2 : ∑ l ∈ S with ¬l ≤ Z R, f l ≤ 2 := by
    refine (sum_le_sum (g:=fun _ => 1 / (2:ℝ)^(5*R)) ?_).trans ?_
    · intro l hl
      exact tilt_large (n:=6*R) (b:=2) ht (by decide)
        (le_of_not_ge (mem_filter.mp hl).2) (by omega)
    rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_iff₀ (by positivity)]
    exact le_trans (Nat.cast_le.mpr (card_le_card
      ((filter_subset _ _).trans (filter_subset _ _)))) ha
  have hh := sum_filter_add_sum_filter_not S (fun l => l ≤ Z R) f
  have he : tiltCost (tiltR R) m =
      (∑ l ∈ m.primeFactors with l ≤ R^10, f l) + ∑ l ∈ S, f l :=
    (sum_filter_add_sum_filter_not _ (fun l => l ≤ R^10) f).symm
  have h0 : ∑ l ∈ m.primeFactors with l ≤ R^10, f l ≤ 1 := tilt_small hr m
  linarith

lemma Ordinary.tilt_bound {R Y k m : ℕ} (ho : Ordinary R Y k)
    (hr : 1 < R) (hx : 1 ≤ Real.log R)
    (hu : Real.log (sizeR R) ≤ (2:ℝ)^(5*R)) (hy : Y ≤ sizeR R) (hd : m ∣ k) :
    tiltCost (tiltR R) (carmichael m) ≤ 243 := by
  have hm := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero ho.hs.ne_zero)
  have hp := lam_pos hm
  apply tilt_total hr hx (ho.lam_support hd)
  have he := (lam_le_self hm).trans ((Nat.le_of_dvd (by exact ho.hs.ne_zero.bot_lt) hd).trans
    (ho.hy.trans hy))
  have hl := Real.log_le_log (by positivity)
    (show (carmichael m:ℝ) ≤ sizeR R by exact_mod_cast he)
  nlinarith [primeCard hp,Real.log_two_gt_d9,
    Nat.cast_nonneg (α:=ℝ) (carmichael m).primeFactors.card]
#print axioms Ordinary.tilt_bound

end OMA.A277312
