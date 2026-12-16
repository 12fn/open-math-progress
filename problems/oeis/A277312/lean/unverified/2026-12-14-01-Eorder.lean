import Emultiplicity
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def deviation (p : ℕ) :=
  |Real.log ((successful p).card + 1 : ℝ) - Real.log 2 * Real.log (Real.log p)|

lemma order_estimate {p R : ℕ} (hp : p.Prime) (hp2 : 2 < p) {ε : ℝ} (hε : 0 < ε)
    (hR : 1 ≤ R) (hL : (R:ℝ) ≤ Real.log (Real.log p))
    (he : 10 * Real.log R + 1 ≤ ε/2 * R)
    (hw : ∀ k < p^2, k - carmichael k = p →
      |(k.primeFactors.card:ℝ) - Real.log (Real.log p)| ≤ ε/2 * Real.log (Real.log p))
    (hm : (belowSquare p).card ≤ R^3) (hn : (belowSquare p).Nonempty) :
    deviation p ≤ ε * Real.log (Real.log p) := by
  let L := Real.log (Real.log p)
  have hL0 : 0 ≤ L := (Nat.cast_nonneg R).trans hL
  have hlog : 0 ≤ Real.log R := log_nat_nonneg _
  have h2 := Real.log_two_lt_d9
  have h2' := Real.log_two_gt_d9
  have he' : 10 * Real.log R + 1 ≤ ε/2 * L :=
    he.trans (mul_le_mul_of_nonneg_left hL (by positivity))
  have ha (k : ℕ) (hk : k ∈ belowSquare p) :
      |Real.log ((2:ℝ)^k.primeFactors.card) - Real.log 2 * L| ≤ ε/2 * L := by
    obtain ⟨hk,heq⟩ := mem_filter.mp hk
    rw [Real.log_pow,mul_comm (Real.log 2),← sub_mul,abs_mul,abs_of_pos
      (by linarith : 0 < Real.log 2)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith : Real.log 2 ≤ 1)).trans
      (hw k (mem_range.mp hk) heq)
  obtain ⟨k,hk,hmax⟩ := exists_max_image (belowSquare p) (fun j => 2^j.primeFactors.card : ℕ → ℕ) hn
  have hw' := abs_le.mp (ha k hk)
  have hb : (successful p).card + 1 ≤ R^3 * 2^k.primeFactors.card := by
    have hs := sum_le_sum hmax
    rw [sum_const,smul_eq_mul,inverse_count hp hp2] at hs
    have hmp := card_pos.mpr hn
    exact (show (successful p).card + 1 ≤ 2 * ((successful p).card + (belowSquare p).card) by omega).trans
      (hs.trans (Nat.mul_le_mul_right _ hm))
  have hc := count_lb hp hp2 (mem_range.mp (mem_filter.mp hk).1) (mem_filter.mp hk).2
  have h1 := Real.log_le_log (by positivity : 0 < (2:ℝ)^k.primeFactors.card)
    (by exact_mod_cast hc : (2:ℝ)^k.primeFactors.card ≤ 2 * ((successful p).card + 1 : ℝ))
  rw [Real.log_mul (by norm_num) (by positivity)] at h1
  have h3 := Real.log_le_log (by positivity : 0 < ((successful p).card + 1 : ℝ))
    (by exact_mod_cast hb : ((successful p).card + 1 : ℝ) ≤ (R:ℝ)^3 * (2:ℝ)^k.primeFactors.card)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at h3
  norm_num only [Nat.cast_ofNat] at h3
  unfold L at *
  unfold deviation
  rw [abs_le]
  constructor <;> linarith only [h1,h3,hw'.1,hw'.2,he',hlog,h2]

theorem inverse_order {ε : ℝ} (hε : 0 < ε) :
    Regular fun _ p => (belowSquare p).Nonempty →
      deviation p ≤ ε * Real.log (Real.log p) := by
  apply ((omega_normal (ε:=ε/2) (by positivity)).and multiplicity_regular).imp
  filter_upwards [eventually_ge_atTop 1,log_error (c:=ε/2) (by positivity) 1] with
    R hR he p hp hs h
  exact order_estimate hp ((level_ge R).trans_lt (scale_prime hs hR)) hε hR
    (mass_compare hR hs).1 he h.1 h.2

theorem main_of_deviation {ε : ℝ} (hε : 0 < ε)
    (h : ¬ Summable (weightOn fun p => ε * Real.log (Real.log p) < deviation p)) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨N,hN⟩ := witness_if_finite hf
  obtain ⟨p,hpr,hh,hc,ha⟩ := ((inverse_order hε).and (band_regular 0 0 0 N)).pick h
  obtain ⟨k,hk,he⟩ := hN p ha.1 hpr
  exact hh.not_ge (hc ⟨k,mem_filter.mpr ⟨mem_range.mpr hk,he⟩⟩)
#print axioms main_of_deviation
end OMA.A277312
