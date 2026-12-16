import Strong
namespace A270706.Fine
open Finset Real Filter
open A270706.Moment (depth magnify magnify_ge level level_top level_base order order_id order_even
  piece partition_abs)
noncomputable section
set_option exponentiation.threshold 5000

lemma main_scale {j : ℕ} (hj : j < depth) (t : ℕ) :
    push (level t j) ^ order j = (magnify t:ℝ)^384 := by
  unfold push level magnify
  rw [Nat.cast_pow,Nat.cast_pow,←Real.rpow_mul_natCast (by positivity),
    ←Real.rpow_natCast_mul (by positivity),←pow_mul]
  rw [show ((400*2^j:ℕ):ℝ) * ((12/25:ℝ) * order j) = ((2^depth * 384:ℕ):ℝ) by
    have hh := congrArg (Nat.cast : ℕ → ℝ) (order_id hj)
    push_cast at hh ⊢
    linarith,Real.rpow_natCast]

lemma edge_scale {j : ℕ} (hj : j < depth) (t : ℕ) (C : ℝ) :
    (level t (j+1):ℝ) ^ order j * (C*edge (level t (j+1)))^order j =
    C^order j * (magnify t:ℝ)^1632 := by
  have hh : (level t (j+1):ℝ) ^ order j = (magnify t:ℝ)^1600 := by
    rw [level,magnify,Nat.cast_pow,Nat.cast_pow,←pow_mul,←pow_mul]
    congr 1
    rw [pow_succ]
    nlinarith [order_id hj]
  have h₁ : edge (level t (j+1)) ^ order j = (magnify t:ℝ)^32 := by
    rw [edge,←Real.rpow_mul_natCast (by positivity),mul_comm,Real.rpow_natCast_mul (by positivity),
      hh,←Real.rpow_natCast_mul (by positivity),show ((1600:ℕ):ℝ)*(1/50)=↑(32:ℕ) by norm_num,
      Real.rpow_natCast]
  rw [mul_pow,hh,h₁,mul_left_comm,←pow_add]

lemma cost_power {j t : ℕ} (ht : 320 ≤ t) (hw : penalty (t^400) ≤ t) :
    (320*penalty (t^400))^order j ≤ (magnify t:ℝ)^4 := by
  have ht' : 320 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht0 : (1:ℝ) ≤ t := by linarith
  have hp := penalty_pos (show 2 ≤ t^400 from le_trans (by omega : 2 ≤ t)
    (Nat.le_self_pow (by decide) t))
  apply (pow_le_pow_left₀ (by positivity) (mul_le_mul ht' hw hp.le (by positivity)) (order j)).trans
  rw [←sq,←pow_mul,magnify,Nat.cast_pow,←pow_mul]
  apply pow_le_pow_right₀ ht0
  have h : (2:ℕ)^(39-j) ≤ 2^39 := Nat.pow_le_pow_right (by decide) (by omega)
  unfold order depth
  omega

lemma constants_small (C : ℝ) (hc : 0 < C) :
    ∀ᶠ t : ℕ in atTop, ∀ j ∈ range depth, constant (order j) ≤ (magnify t:ℝ) ∧
      C^order j ≤ (magnify t:ℝ) := by
  have ht : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (∑ i ∈ range depth,
      (constant (order i)+C^order i)))] with t h
  intro j hj
  have ha (k) : 0 < constant (order k) := Real.exp_pos _
  have hh : constant (order j) + C^order j ≤ (magnify t:ℝ) :=
    le_trans (single_le_sum (f := fun i => constant (order i)+C^order i)
      (fun i _ => add_nonneg (ha i).le (by positivity)) hj)
      (h.trans (by exact_mod_cast magnify_ge t))
  constructor <;> linarith [ha j,pow_pos hc (order j)]

lemma rare_arith {r c d : ℝ} (hr : 1 ≤ r) (hc : c ≤ r) (hd : d ≤ r) :
    r^2020*c/r^384 + d*r^1632 ≤ 2*r^1637 := by
  have hr0 : 0 < r := by linarith
  rw [two_mul]
  apply add_le_add
  · rw [div_le_iff₀ (by positivity),←pow_add]
    change r^2020*c ≤ r^2021
    rw [show r^2021 = r^2020*r by rw [←pow_succ]]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  · apply (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ r^1632)).trans
    rw [←pow_succ']
    exact pow_le_pow_right₀ hr (by decide)

def badPiece (t j : ℕ) (v : Finset ℕ) :=
  (range (magnify t ^ 2020)).filter fun n =>
    1/(320*penalty (t^400)) ≤ |∑ q ∈ piece t j v, coeffMean n q|

set_option exponentiation.threshold 5000 in
theorem rare_piece {t j : ℕ} {C : ℝ} (hC : 0 < C) (hE : edgeBound C) (ht : 320 ≤ t) (hw : penalty (t^400) ≤ t)
    (hj : j ∈ range depth) (hc : constant (order j) ≤ (magnify t:ℝ) ∧ C^order j ≤ (magnify t:ℝ)) (v : Finset ℕ) (hn : ∀ q ∈ v, ¬thin q) :
    (badPiece t j v).card ≤ 2*magnify t^1641 := by
  have ht0 : 0 < t := by omega
  have hb : 0 < level t j := by unfold level; positivity
  have hp := penalty_pos (show 2 ≤ t^400 from le_trans (by omega : 2 ≤ t)
    (Nat.le_self_pow (by decide) t))
  have hv : piece t j v ⊆ Icc (level t j) (level t (j+1)) :=
    fun q h => Ioc_subset_Icc_self (mem_inter.mp h).2
  have hh := rare hC hE hb hv (fun q h => hn q (mem_inter.mp h).1) (order_even j) (show badPiece t j v ⊆ range (magnify t^2020)
    from filter_subset ..) (by positivity : 0 ≤ 1/(320*penalty (t^400)))
    (fun n h => (mem_filter.mp h).2)
  have hr : (1:ℝ) ≤ magnify t := by exact_mod_cast ht0.trans_le (magnify_ge t)
  rw [main_scale (mem_range.mp hj),edge_scale (mem_range.mp hj),Nat.cast_pow,
    div_pow,one_pow,mul_one_div] at hh
  have ha := (div_le_iff₀ (by positivity)).mp (hh.trans (rare_arith hr hc.1 hc.2))
  have hh' := ha.trans (mul_le_mul_of_nonneg_left (cost_power (j := j) ht hw) (by positivity))
  rw [mul_assoc,←pow_add] at hh'
  exact_mod_cast hh'

def noisy (t : ℕ) (v : Finset ℕ) := (range depth).biUnion (fun j => badPiece t j v)

theorem rare_all {t : ℕ} {C : ℝ} (hC : 0 < C) (hE : edgeBound C) (ht : 320 ≤ t) (hw : penalty (t^400) ≤ t)
    (hc : ∀ j ∈ range depth, constant (order j) ≤ (magnify t:ℝ) ∧ C^order j ≤ (magnify t:ℝ)) (v : Finset ℕ) (hn : ∀ q ∈ v, ¬thin q) :
    (noisy t v).card ≤ 80*magnify t^1641 := by
  have hh := sum_le_sum (s := range depth) fun j hj => rare_piece hC hE ht hw hj (hc j hj) v hn
  rw [sum_const,smul_eq_mul,card_range,←mul_assoc,show depth*2=80 by decide] at hh
  exact card_biUnion_le.trans hh

end
end A270706.Fine
