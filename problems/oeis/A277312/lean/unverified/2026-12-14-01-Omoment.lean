import Oprod
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def costOffset := 14 * ∑' i : ℕ, 1 / (i:ℝ)^2

lemma costOffset_nn : 0 ≤ costOffset := by
  unfold costOffset
  exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)

lemma costFactorial (X : ℕ) :
    ∑ l ∈ X.factorial.primeFactors, omegaCost l ≤ primeRank X + costOffset := by
  have he : X.factorial.primeFactors = Nat.primesLE X := by
    ext l
    rw [Nat.mem_primeFactors,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2.1,h.1⟩,fun h =>
      ⟨h.2,h.2.dvd_factorial.mpr h.1,(Nat.factorial_pos _).ne'⟩⟩
  simp only [he,omegaCost,sum_add_distrib,primeRank,mass,costOffset]
  apply add_le_add le_rfl
  have hs := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  have hh := mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum (Nat.primesLE X) (fun _ _ => by positivity)) (by norm_num : (0:ℝ) ≤ 14)
  simpa only [mul_sum,mul_one_div] using hh

lemma omega_mgf {X : ℕ} {t A : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/10) (ha : 0 ≤ A)
    (h : ProgressionBound X 1 A (fun q => 1/(q:ℝ))) :
    (∑ q ∈ Nat.primesLE X, 1/(q:ℝ) * Real.exp (t * cardFactors (q-1))) ≤
      A * Real.exp ((Real.exp t-1)*(primeRank X+costOffset)) := by
  have h1 := boost_product ht ht' (Nat.factorial_pos X) h ha (Nat.coprime_one_right _)
  have h2 := h1 1 one_pos (Nat.coprime_one_left _)
  simp only [apPrimes,one_dvd,filter_true,Nat.totient_one,Nat.cast_one,div_one] at h2
  refine le_trans ?_ (h2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (costFactorial X)
      (sub_nonneg.mpr (Real.one_le_exp ht)))) ha))
  apply sum_le_sum
  intro q hq
  obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hq
  have := hp.one_lt
  rw [Nat.gcd_eq_left (Nat.dvd_factorial (by omega : 0 < q-1) (by omega))]
  exact le_rfl

lemma omega_tail {X : ℕ} {t A T : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/10) (ha : 0 ≤ A)
    (h : ProgressionBound X 1 A (fun q => 1/(q:ℝ))) {S : Finset ℕ} (hs : S ⊆ Nat.primesLE X)
    (hc : ∀ q ∈ S, T ≤ (cardFactors (q-1):ℝ)) :
    mass S ≤ A * Real.exp ((t+t^2)*(primeRank X+costOffset)-t*T) := by
  rw [Real.exp_sub,← mul_div_assoc,le_div_iff₀ (Real.exp_pos _),mass,sum_mul]
  have he := mul_le_mul_of_nonneg_right (small_exp ht ht').1
    (add_nonneg (rank_nonneg X) costOffset_nn)
  refine le_trans ?_ ((omega_mgf ht ht' ha h).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) ha))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  exact sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hc _ hq) ht)) (by positivity)
#print axioms omega_tail
end OMA.A277312
