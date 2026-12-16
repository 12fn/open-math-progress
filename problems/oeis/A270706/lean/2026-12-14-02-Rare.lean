import Slices
import Saving
namespace A270706
namespace Moment
open Finset Real Filter
noncomputable section

lemma cost_power {j t : ℕ} (ht : 160 ≤ t) (hw : penalty (t^400) ≤ t) :
    (160*penalty (t^400))^order j ≤ (magnify t:ℝ)^4 := by
  have ht' : 160 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht0 : (1:ℝ) ≤ t := by linarith
  have hp := penalty_pos (show 2 ≤ t^400 from le_trans (by omega : 2 ≤ t)
    (Nat.le_self_pow (by decide) t))
  apply (pow_le_pow_left₀ (by positivity) (mul_le_mul ht' hw hp.le (by positivity)) (order j)).trans
  rw [←sq,←pow_mul,magnify,Nat.cast_pow,←pow_mul]
  apply pow_le_pow_right₀ ht0
  have h : (2:ℕ)^(39-j) ≤ 2^39 := Nat.pow_le_pow_right (by decide) (by omega)
  unfold order depth
  omega

lemma constants_small :
    ∀ᶠ t : ℕ in atTop, ∀ j ∈ range depth, constant (order j) ≤ (magnify t:ℝ) := by
  have ht : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (∑ i ∈ range depth, constant (order i)))]
    with t h
  intro j hj
  have hc : constant (order j) ≤ ∑ i ∈ range depth, constant (order i) :=
    single_le_sum (f := fun i => constant (order i)) (fun i _ => (Real.exp_pos _).le) hj
  exact (hc.trans h).trans (by exact_mod_cast magnify_ge t)

set_option exponentiation.threshold 5000 in
lemma rare_arith {r c : ℝ} (hr : 1 ≤ r) (hc : c ≤ r) :
    r^4110*c/r^20 + r^3200 ≤ 2*r^4091 := by
  have hr0 : 0 < r := by linarith
  rw [two_mul]
  apply add_le_add
  · rw [div_le_iff₀ (by positivity),←pow_add]
    change r^4110*c ≤ r^4111
    rw [show r^4111 = r^4110*r by rw [←pow_succ]]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  · exact pow_le_pow_right₀ hr (by decide)

def badPiece (t j : ℕ) (v : Finset ℕ) :=
  (range (magnify t ^ 4110)).filter fun n =>
    1/(160*penalty (t^400)) ≤ |∑ q ∈ piece t j v, coeffMean n q|

set_option exponentiation.threshold 5000 in
theorem rare_piece {t j : ℕ} (ht : 160 ≤ t) (hw : penalty (t^400) ≤ t)
    (hj : j ∈ range depth) (hc : constant (order j) ≤ (magnify t:ℝ)) (v : Finset ℕ) :
    (badPiece t j v).card ≤ 2*magnify t^4095 := by
  have ht0 : 0 < t := by omega
  have hb : 0 < level t j := by unfold level; positivity
  have hp := penalty_pos (show 2 ≤ t^400 from le_trans (by omega : 2 ≤ t)
    (Nat.le_self_pow (by decide) t))
  have hv : piece t j v ⊆ Icc (level t j) (level t (j+1)) :=
    fun q h => Ioc_subset_Icc_self (mem_inter.mp h).2
  have hh := rare hb hv (order_even j) (show badPiece t j v ⊆ range (magnify t^4110)
    from filter_subset ..) (by positivity : 0 ≤ 1/(160*penalty (t^400)))
    (fun n h => (mem_filter.mp h).2)
  have hr : (1:ℝ) ≤ magnify t := by exact_mod_cast ht0.trans_le (magnify_ge t)
  rw [main_scale (mem_range.mp hj),edge_scale (mem_range.mp hj),Nat.cast_pow,
    div_pow,one_pow,mul_one_div] at hh
  have ha := (div_le_iff₀ (by positivity)).mp (hh.trans (rare_arith hr hc))
  have hh' := ha.trans (mul_le_mul_of_nonneg_left (cost_power (j := j) ht hw) (by positivity))
  rw [mul_assoc,←pow_add] at hh'
  exact_mod_cast hh'

def noisy (t : ℕ) (v : Finset ℕ) := (range depth).biUnion (fun j => badPiece t j v)

theorem rare_all {t : ℕ} (ht : 160 ≤ t) (hw : penalty (t^400) ≤ t)
    (hc : ∀ j ∈ range depth, constant (order j) ≤ (magnify t:ℝ)) (v : Finset ℕ) :
    (noisy t v).card ≤ 80*magnify t^4095 := by
  have hh := sum_le_sum (s := range depth) fun j hj => rare_piece ht hw hj (hc j hj) v
  rw [sum_const,smul_eq_mul,card_range,←mul_assoc,show depth*2=80 by decide] at hh
  exact card_biUnion_le.trans hh

end
end Moment
end A270706
