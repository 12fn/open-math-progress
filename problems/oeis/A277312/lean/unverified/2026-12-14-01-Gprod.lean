import Gpow
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def tiltCost (t : ℝ) (m : ℕ) :=
  ∑ l ∈ m.primeFactors, (tilt t l - 1) / l

lemma ap_product {X n : ℕ} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/10)
    (hn : 0 < n) {D : ℕ} {w : ℕ → ℝ} {A : ℝ}
    (h : ProgressionBound X D A w) (hA : 0 ≤ A) (hc : n.Coprime D) :
    ProgressionBound X (D*n) (A * Real.exp (8*tiltCost t n))
      (fun q => w q * tilt t ((q-1).gcd n)) := by
  induction n using Nat.recOnPosPrimePosCoprime generalizing D w A with
  | zero => omega
  | one => simpa [tiltCost,tilt] using h
  | prime_pow l a hl ha =>
    rw [tiltCost,Nat.primeFactors_prime_pow ha.ne' hl,sum_singleton]
    exact ap_power h hA hl ha hc ht ht'
  | coprime a b ha hb hab ia ib =>
    rw [Nat.coprime_mul_iff_left] at hc
    have h' := ia (by omega) h hA hc.1
    have h'' := ib (by omega) h' (by positivity) (hc.2.mul_right hab.symm)
    have hm : tiltCost t (a*b) = tiltCost t a + tiltCost t b := by
      unfold tiltCost
      rw [Nat.primeFactors_mul (by omega) (by omega),sum_union hab.disjoint_primeFactors]
    have he (q : ℕ) : tilt t ((q-1).gcd (a*b)) =
        tilt t ((q-1).gcd a) * tilt t ((q-1).gcd b) := by
      rw [hab.gcd_mul,tilt_mul t (Nat.gcd_pos_of_pos_right _ (by omega))
        (Nat.gcd_pos_of_pos_right _ (by omega))]
    simpa only [he,hm,mul_add,Real.exp_add,mul_assoc] using h''

lemma count_bands {B X R : ℕ} (hu : Real.log (Real.log X) ≤ 5*R)
    (hx : 1 ≤ Real.log X) (hr : 1 ≤ R) (hb : (2:ℝ) ≤ B) :
    1 + Real.log ((Nat.log B X+1:ℕ):ℝ) ≤ 10*R := by
  have hx0 : X ≠ 0 := by intro he; norm_num [he] at hx
  have hx1 : 0 < Real.log (X) := by linarith
  have hb0 : (0:ℝ) < B := by linarith
  have hn : (B:ℝ)^(Nat.log B (X)) ≤ (X:ℝ) :=
    by exact_mod_cast Nat.pow_log_le_self B hx0
  have hl := Real.log_le_log (by positivity) hn
  rw [Real.log_pow] at hl
  have hc : ((Nat.log B (X)+1:ℕ):ℝ) ≤ 4*Real.log (X) := by
    rw [Nat.cast_add_one]
    nlinarith [Real.log_le_log (by norm_num) hb,Real.log_two_gt_d9,
      Nat.cast_nonneg (α:=ℝ) (Nat.log B (X))]
  have he := Real.log_le_log (by positivity) hc
  rw [Real.log_mul (by norm_num) hx1.ne'] at he
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

set_option maxRecDepth 5000 in
lemma ap_initial :
    ∀ᶠ R : ℕ in atTop, ProgressionBound (sizeR R) 1
      (100 * (bandBase:ℝ) * R) (fun q => 1 / (q:ℝ)) := by
  filter_upwards [loglog_upper,log_size_top.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with R hu hx hr d hd _
  change 1 ≤ Real.log (sizeR R) at hx
  have hle := count_bands hu hx hr (B:=bandBase) (by exact_mod_cast base_ge)
  refine (ap_bound (X:=sizeR R) hd).trans ?_
  exact (mul_le_mul_of_nonneg_left hle (by positivity :
    (0:ℝ) ≤ 10 * (bandBase:ℝ) / d.totient)).trans_eq (by ring)
#print axioms ap_product
#print axioms ap_initial

end OMA.A277312
