import Nupper
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def boostOmega (t : ℝ) (m : ℕ) := Real.exp (t * cardFactors m)
noncomputable def omegaCost (l : ℕ) := 1 / (l:ℝ) + 14 / (l:ℝ)^2

lemma boost_gcd (t : ℝ) {l : ℕ} (hl : l.Prime) (n a : ℕ) :
    boostOmega t (n.gcd (l^a)) = 1 + ∑ j ∈ range a,
      if l^(j+1) ∣ n then (Real.exp t - 1) * Real.exp t ^ j else 0 := by
  have hl0 : 0 < Real.log l := Real.log_pos (by exact_mod_cast hl.one_lt)
  have he : tilt (t / Real.log l) l = Real.exp t := by
    rw [tilt,div_mul_cancel₀ _ hl0.ne']
  rw [← he,← tilt_pow_gcd _ hl]
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hl).mp (Nat.gcd_dvd_right n (l^a))
  rw [hi,boostOmega,tilt,Nat.cast_pow,Real.log_pow,cardFactors_pow,
    cardFactors_apply (n:=l),Nat.primeFactorsList_prime hl,List.length_singleton,mul_one]
  congr 1
  field_simp

lemma boost_step {X D d l : ℕ} {w : ℕ → ℝ} {A t : ℝ}
    (h : ProgressionBound X D A w) (hd : 0 < d) (hc : d.Coprime D)
    (hl : l.Prime) (hld : l.Coprime D) (hdl : d.Coprime l) (ht : 0 ≤ t) (j : ℕ) :
    (∑ q ∈ apPrimes X d, w q * (if l^(j+1) ∣ q-1 then
      (Real.exp t - 1) * Real.exp t ^ j else 0)) ≤
    A / (d.totient:ℝ) * ((Real.exp t - 1) / (l-1:ℝ)) * (Real.exp t / l)^j := by
  have hl0 : 0 < Real.log l := Real.log_pos (by exact_mod_cast hl.one_lt)
  have he : tilt (t / Real.log l) l = Real.exp t := by
    rw [tilt,div_mul_cancel₀ _ hl0.ne']
  rw [← he]
  exact ap_step h hd hc hl hld hdl (div_nonneg ht hl0.le) j

lemma small_exp {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/10) :
    Real.exp t - 1 ≤ t + t^2 ∧ Real.exp t ≤ 3/2 := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (x:=t) (by rw [abs_of_nonneg ht]; linarith))).2
  constructor <;> nlinarith

lemma cost_geom {l z : ℝ} (hl : 2 ≤ l) (hz : 1 ≤ z) (hz' : z ≤ 3/2) (a : ℕ) :
    (z-1)/(l-1) * (∑ j ∈ range a, (z/l)^j) ≤ (z-1) * (1/l + 14/l^2) := by
  have hl0 : 0 < l := by linarith
  have h1 : 0 < l-1 := by linarith
  have hr : z/l ≤ 3/4 := by rw [div_le_iff₀ hl0]; linarith
  have h0 : 0 ≤ z/l := div_nonneg (by linarith) hl0.le
  have hgeom : ∑ j ∈ range a, (z/l)^j ≤ 1 + 6/l := by
    have hn : 0 ≤ ∑ j ∈ range a, (z/l)^j := sum_nonneg fun j _ => pow_nonneg h0 _
    have ht := geom_sum_mul (z/l) a
    have hb : ∑ j ∈ range a, (z/l)^j ≤ 4 := by nlinarith [pow_nonneg h0 a]
    have he : z/l * 4 ≤ 6/l := by field_simp; linarith
    nlinarith [pow_nonneg h0 a]
  refine (mul_le_mul_of_nonneg_left hgeom (div_nonneg (by linarith) h1.le)).trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  field_simp
  linarith
#print axioms cost_geom
end OMA.A277312
