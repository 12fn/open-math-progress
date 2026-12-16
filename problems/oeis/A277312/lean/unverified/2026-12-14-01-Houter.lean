import Hprice
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma tilt_major {t : ℝ} (ht : t ≤ 1/10) {l b n j : ℕ} (hb : 0 < b)
    (hle : b^n ≤ l) (hj : 10*j ≤ 9*n) :
    tilt t l / l ≤ 1 / (b:ℝ)^j := by
  have h0 : 0 < l := lt_of_lt_of_le (by positivity) hle
  have hu := Real.log_le_log (by positivity) (show (b:ℝ)^n ≤ (l:ℝ) by exact_mod_cast hle)
  rw [Real.log_pow] at hu
  have hx : (10:ℝ)*j ≤ 9*n := by exact_mod_cast hj
  have hl := Real.log_nonneg (show (1:ℝ) ≤ l by exact_mod_cast h0)
  have hy := Real.log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast hb)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,tilt,
    ← Real.exp_log (show 0 < (b:ℝ)^j by positivity),← Real.exp_add,
    ← Real.le_log_iff_exp_le (by positivity), Real.log_pow]
  nlinarith

lemma outer_sum {R m : ℕ} (hr : 1 < R) {t : ℝ} (ht : t ≤ 1/10)
    (hs : (shortPrimes R m).card ≤ baseCap R)
    (ha : (m.primeFactors.card:ℝ) ≤ 2 * 2^(5*R)) :
    ∑ l ∈ m.primeFactors with ¬l ≤ R^10, tilt t l / l ≤ 242 := by
  have hr0 : 0 < R := by omega
  have hr1 : (1:ℝ) ≤ R := by exact_mod_cast hr0
  let S := m.primeFactors.filter fun l => ¬l ≤ R^10
  let f := fun l : ℕ => tilt t l / l
  have h1 : ∑ l ∈ S with l ≤ Z R, f l ≤ 240 := by
    refine (sum_le_sum (g:=fun _ => 1 / (R:ℝ)^9) ?_).trans ?_
    · intro l hl
      exact tilt_major (n:=10) ht hr0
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
      exact tilt_major (n:=6*R) (b:=2) ht (by decide)
        (le_of_not_ge (mem_filter.mp hl).2) (by omega)
    rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_iff₀ (by positivity)]
    exact le_trans (Nat.cast_le.mpr (card_le_card
      ((filter_subset _ _).trans (filter_subset _ _)))) ha
  have hh := sum_filter_add_sum_filter_not S (fun l => l ≤ Z R) f
  change ∑ l ∈ S, f l ≤ 242
  linarith

def Supported (R n : ℕ) :=
  (shortPrimes R n).card ≤ baseCap R ∧ (n.primeFactors.card:ℝ) ≤ 2 * 2^(5*R)

lemma Ordinary.supported {R Y k m : ℕ} (h : Ordinary R Y k)
    (hu : Real.log (sizeR R) ≤ (2:ℝ)^(5*R)) (hy : Y ≤ sizeR R) (hd : m ∣ k) :
    Supported R (carmichael m) := by
  have hm := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h.hs.ne_zero)
  have hp := lam_pos hm
  refine ⟨h.lam_support hd,?_⟩
  have he := (lam_le_self hm).trans ((Nat.le_of_dvd (Nat.pos_of_ne_zero h.hs.ne_zero) hd).trans
    (h.hy.trans hy))
  have hl := Real.log_le_log (by positivity)
    (show (carmichael m:ℝ) ≤ sizeR R by exact_mod_cast he)
  nlinarith [primeCard hp,Real.log_two_gt_d9,
    Nat.cast_nonneg (α:=ℝ) (carmichael m).primeFactors.card]

lemma tilt_inner {R : ℕ} {K : ℝ} (hr : 1 < R) (hk : 0 ≤ K) (m : ℕ) :
    ∑ l ∈ m.primeFactors with l ≤ R^10, (tilt (K/Real.log R) l - 1) / l ≤
      20*K*Real.exp (10*K) := by
  have hr1 : (1:ℝ) < R := by exact_mod_cast hr
  have hr0 := Real.log_pos hr1
  let t := K / Real.log R
  have ht : 0 ≤ t := by unfold t; positivity
  have he : t * Real.log ((R^10:ℕ):ℝ) = 10*K := by
    rw [Nat.cast_pow,Real.log_pow]
    norm_num
    unfold t
    field_simp
  let F := fun l : ℕ => Real.log l / l
  let S := m.primeFactors.filter (· ≤ R^10)
  have hsub : S ⊆ Nat.primesLE (R^10) := fun l hl => Nat.mem_primesLE.mpr
    ⟨(mem_filter.mp hl).2,Nat.prime_of_mem_primeFactors (mem_filter.mp hl).1⟩
  have hf : ∑ l ∈ S, F l ≤ 2*Real.log ((R^10:ℕ):ℝ) :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => div_nonneg (log_nat_nonneg _) (by positivity))).trans
      (OMA.TotientPrimePairs.sum_log_prime_div_le _)
  refine (sum_le_sum (g:=fun l => Real.exp (10*K)*t * F l) ?_).trans ?_
  · intro l hl
    have h0 := (Nat.mem_primesLE.mp (hsub hl)).2.pos
    have hu := Real.log_le_log (by positivity)
      (show (l:ℝ) ≤ ((R^10:ℕ):ℝ) by exact_mod_cast (mem_filter.mp hl).2)
    have h1 := Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hu ht).trans_eq he)
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(t*Real.log l)))
      (Real.exp_pos (t*Real.log l)).le
    rw [← Real.exp_add, add_neg_cancel,Real.exp_zero] at h2
    unfold F
    rw [← mul_div_assoc,mul_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    change Real.exp (t*Real.log l) - 1 ≤ _
    linarith only [h2,mul_le_mul_of_nonneg_right h1 (mul_nonneg ht (log_nat_nonneg l))]
  · rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq ?_
    linear_combination 2 * Real.exp (10*K) * he
#print axioms tilt_inner

end OMA.A277312
