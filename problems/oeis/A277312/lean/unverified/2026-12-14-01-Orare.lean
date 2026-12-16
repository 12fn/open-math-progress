import Omoment
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma primeRank_lower {p : ℕ} (hp : p.Prime) :
    Real.log (Real.log p) ≤ primeRank p + 2 := by
  have hx : Real.log p ≤ Real.exp (2+mass (Nat.primesLE p)) :=
    (OMA.TotientPrimePairs.primeEulerProduct_ge p).trans
      (fee_upper fun q hq => (Nat.mem_primesLE.mp hq).2)
  have h := Real.log_le_log (Real.log_pos (by exact_mod_cast hp.one_lt)) hx
  rw [Real.log_exp,add_comm] at h
  exact h

def tameShift (t : ℝ) (_ q : ℕ) : Prop :=
  (cardFactors (q-1):ℝ) ≤ (1+2*t) * (primeRank q+18)

lemma tame_omitted {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :
    ∀ᶠ R : ℕ in atTop, mass (omitted (tameShift t) R) ≤ 1/(R:ℝ)^2 := by
  classical
  obtain ⟨A,hA,ha⟩ := ap_mass_exists
  filter_upwards [ha,log_size_top.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1,log_error (c:=t^2) (by positivity)
      (Real.log A+(t+t^2)*(7+costOffset))] with R hb hx hr he
  have hs : omitted (tameShift t) R ⊆ Nat.primesLE (sizeR R) := filter_subset _ _
  have ht0 (q : ℕ) (hq : q ∈ omitted (tameShift t) R) :
      (1+2*t)*logScale R ≤ (cardFactors (q-1):ℝ) := by
    obtain ⟨hp,hm,hn⟩ := mem_filter.mp hq
    exact (mul_le_mul_of_nonneg_left
      (show logScale R ≤ primeRank q+18 by linarith [logScale_le hr hm, primeRank_lower (Nat.mem_primesLE.mp hp).2]) (by positivity : 0 ≤ 1+2*t)).trans (le_of_not_ge hn)
  refine (omega_tail ht.le ht' (by positivity) hb hs ht0).trans ?_
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_div
    (by norm_num) (by positivity),Real.log_one,Real.log_pow]
  push_cast
  linarith only [he,log_nat_nonneg R,mul_le_mul_of_nonneg_left (rank_size_bound hx)
    (show 0 ≤ t+t^2 by positivity),mul_le_mul_of_nonneg_left (le_logScale R) (sq_nonneg t)]

lemma tame_summable {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10) :
    Summable (fun R => mass (omitted (tameShift t) R)) := by
  apply Summable.of_norm_bounded_eventually
    (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [tame_omitted ht ht'] with R h
  rwa [Real.norm_eq_abs,abs_of_nonneg (mass_nonneg _)]
#print axioms tame_summable
end OMA.A277312
