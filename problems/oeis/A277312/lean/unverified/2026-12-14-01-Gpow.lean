import Gtel
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma ap_step {X D d l : ℕ} {w : ℕ → ℝ} {A t : ℝ}
    (h : ProgressionBound X D A w) (hd : 0 < d) (hc : d.Coprime D)
    (hl : l.Prime) (hld : l.Coprime D) (hdl : d.Coprime l) (ht : 0 ≤ t) (j : ℕ) :
    (∑ q ∈ apPrimes X d, w q * (if l^(j+1) ∣ q-1 then
      (tilt t l - 1) * tilt t l ^ j else 0)) ≤
    A / (d.totient:ℝ) * ((tilt t l - 1) / (l-1:ℝ)) * (tilt t l / l)^j := by
  have he : (apPrimes X d).filter (fun q => l^(j+1) ∣ q-1) =
      apPrimes X (d*l^(j+1)) := by
    ext q
    simp only [apPrimes,mem_filter,and_assoc]
    exact and_congr_right fun _ => ⟨fun h => (hdl.pow_right _).mul_dvd_of_dvd_of_dvd h.1 h.2,
      fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩⟩
  have hlp := hl.pos
  have hd' := Nat.totient_pos.mpr hd
  have hl' : 1 < (l:ℝ) := by exact_mod_cast hl.one_lt
  have hu := h (d*l^(j+1)) (by positivity) (hc.mul_left (hld.pow_left _))
  simp only [mul_ite,mul_zero,← sum_filter,he,← sum_mul]
  refine (mul_le_mul_of_nonneg_right hu (mul_nonneg (sub_nonneg.mpr (tilt_ge ht hlp))
    (pow_nonneg (show 0 ≤ tilt t l from (Real.exp_pos _).le) j))).trans_eq ?_
  rw [Nat.totient_mul (hdl.pow_right _),Nat.totient_prime_pow hl (by omega),
    Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hl.one_lt.le,
    Nat.cast_one,div_pow]
  have h0 : (l:ℝ)-1 ≠ 0 := by linarith
  field_simp
  <;> ring

lemma ap_power {X D l a : ℕ} {w : ℕ → ℝ} {A t : ℝ}
    (h : ProgressionBound X D A w) (hA : 0 ≤ A)
    (hl : l.Prime) (ha : 0 < a) (hld : (l^a).Coprime D) (ht : 0 ≤ t) (ht' : t ≤ 1/10) :
    ProgressionBound X (D*l^a) (A * Real.exp (8*((tilt t l - 1)/l)))
      (fun q => w q * tilt t ((q-1).gcd (l^a))) := by
  intro d hd hc
  rw [Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff ha] at hc
  rw [Nat.coprime_pow_left_iff ha] at hld
  simp only [tilt_pow_gcd t hl,mul_add,mul_one,mul_sum,sum_add_distrib]
  rw [sum_comm (s:=apPrimes X d) (t:=range a)]
  refine (add_le_add (h d hd hc.1) (sum_le_sum fun j _ =>
    ap_step h hd hc.1 hl hld hc.2 ht j)).trans ?_
  rw [← mul_sum]
  have h2 : (2:ℝ) ≤ l := by exact_mod_cast hl.two_le
  have h1 : 0 < (l:ℝ)-1 := by linarith
  have hg : 0 ≤ tilt t l - 1 := sub_nonneg.mpr (tilt_ge ht hl.pos)
  have hz : 0 ≤ tilt t l / l := div_nonneg (Real.exp_pos _).le (by positivity)
  have hgeom : ∑ j ∈ range a, (tilt t l / l)^j ≤ 4 := by
    have hn : 0 ≤ ∑ j ∈ range a, (tilt t l / l)^j := sum_nonneg fun j _ => pow_nonneg hz _
    nlinarith [geom_sum_mul (tilt t l / l) a,tilt_ratio ht' hl,pow_nonneg hz a]
  have hf : (tilt t l - 1) / (l-1:ℝ) * 4 ≤ 8*((tilt t l - 1)/l) := by
    have hlp : 0 < (l:ℝ) := by linarith
    field_simp
    nlinarith
  rw [mul_assoc,← mul_one_add, mul_div_right_comm A]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (add_le_add_right ((mul_le_mul_of_nonneg_left hgeom (div_nonneg hg h1.le)).trans hf)
    _).trans (by linarith [Real.add_one_le_exp (8*((tilt t l - 1)/l))])

end OMA.A277312
