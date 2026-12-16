import Opower
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma boost_power {X D l a : ℕ} {w : ℕ → ℝ} {A t : ℝ}
    (h : ProgressionBound X D A w) (hA : 0 ≤ A)
    (hl : l.Prime) (ha : 0 < a) (hld : (l^a).Coprime D) (ht : 0 ≤ t) (ht' : t ≤ 1/10) :
    ProgressionBound X (D*l^a) (A * Real.exp ((Real.exp t - 1)*omegaCost l))
      (fun q => w q * boostOmega t ((q-1).gcd (l^a))) := by
  intro d hd hc
  rw [Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff ha] at hc
  rw [Nat.coprime_pow_left_iff ha] at hld
  simp only [boost_gcd t hl,mul_add,mul_one,mul_sum,sum_add_distrib]
  rw [sum_comm (s:=apPrimes X d) (t:=range a)]
  refine (add_le_add (h d hd hc.1) (sum_le_sum fun j _ =>
    boost_step h hd hc.1 hl hld hc.2 ht j)).trans ?_
  rw [← mul_sum,mul_assoc,← mul_one_add,mul_div_right_comm A]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hb := cost_geom (by exact_mod_cast hl.two_le : (2:ℝ) ≤ l)
    (Real.one_le_exp ht) (small_exp ht ht').2 a
  unfold omegaCost
  linarith only [hb,Real.add_one_le_exp ((Real.exp t-1)*(1/(l:ℝ)+14/(l:ℝ)^2))]

lemma boost_mul (t : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    boostOmega t (m*n) = boostOmega t m * boostOmega t n := by
  unfold boostOmega
  rw [cardFactors_mul hm.ne' hn.ne',Nat.cast_add,mul_add,Real.exp_add]

lemma boost_product {X n : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/10)
    (hn : 0 < n) {D : ℕ} {w : ℕ → ℝ} {A : ℝ}
    (h : ProgressionBound X D A w) (hA : 0 ≤ A) (hc : n.Coprime D) :
    ProgressionBound X (D*n) (A * Real.exp ((Real.exp t-1)*∑ l ∈ n.primeFactors, omegaCost l))
      (fun q => w q * boostOmega t ((q-1).gcd n)) := by
  induction n using Nat.recOnPosPrimePosCoprime generalizing D w A with
  | zero => omega
  | one => simpa [boostOmega] using h
  | prime_pow l a hl ha =>
    rw [Nat.primeFactors_prime_pow ha.ne' hl,sum_singleton]
    exact boost_power h hA hl ha hc ht ht'
  | coprime a b ha hb hab ia ib =>
    rw [Nat.coprime_mul_iff_left] at hc
    have h' := ia (by omega) h hA hc.1
    have h'' := ib (by omega) h' (by positivity) (hc.2.mul_right hab.symm)
    rw [Nat.primeFactors_mul (by omega) (by omega),sum_union hab.disjoint_primeFactors]
    have he (q : ℕ) : boostOmega t ((q-1).gcd (a*b)) =
        boostOmega t ((q-1).gcd a) * boostOmega t ((q-1).gcd b) := by
      rw [hab.gcd_mul,boost_mul t (Nat.gcd_pos_of_pos_right _ (by omega))
        (Nat.gcd_pos_of_pos_right _ (by omega))]
    simpa only [he,mul_add,Real.exp_add,mul_assoc] using h''
#print axioms boost_product
end OMA.A277312
