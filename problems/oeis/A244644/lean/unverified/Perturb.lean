import Radical

namespace ArchimedesCount

theorem transition_at_index (n : ℕ) :
    transition n (K n) = Real.pi * Real.exp (((K n:ℝ)+1-((n:ℝ)*α+c₀))*Real.log 4 / 3) := by
  let Δ : ℝ := (K n:ℝ)+1-((n:ℝ)*α+c₀)
  have he : A*10^n * Real.exp (Δ*Real.log 4) = (4:ℝ)^(K n) := by
    rw [← phase_power, mul_comm Δ, ← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4),
      ← Real.rpow_add (by norm_num), show (n:ℝ)*α+c₀-1+Δ = (K n:ℝ) by dsimp [Δ]; ring,
      Real.rpow_natCast]
  let x := Δ*Real.log 4/3
  have he3 : Real.exp x ^3 = Real.exp (Δ*Real.log 4) := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp [x]; ring
  have hc : transition n (K n)^3 = (Real.pi * Real.exp x)^3 := by
    rw [transition_cube, ← he, mul_pow, he3]
    unfold A
    field_simp
  change transition n (K n) = Real.pi*Real.exp x
  exact (Odd.strictMono_pow (by decide : Odd 3)).injective hc

theorem arbitrarily_close_transitions {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n ≥ N, Real.pi < transition n (K n) ∧ transition n (K n) < Real.pi + ε := by
  let l := 3*Real.log (1+ε/Real.pi)/Real.log 4
  have h4 := Real.log_pos (by norm_num : 1 < (4:ℝ))
  have hp := Real.pi_pos
  have hl : 0 < l := div_pos (mul_pos (by norm_num) (Real.log_pos (by
    linarith [div_pos hε hp] : 1 < 1+ε/Real.pi))) h4
  let w := min l 1
  have hw : 0 < w := lt_min hl zero_lt_one
  obtain ⟨n,hn,hv⟩ := visit_open_interval N c₀ (1-w) 1 (by linarith [show w ≤ 1 from min_le_right ..]) le_rfl (by linarith)
  refine ⟨n,hn,(transition_above_iff ..).mpr (bracket n).2,?_⟩
  have hf : (K n:ℝ)+1-((n:ℝ)*α+c₀) < l := by
    linarith [hv.1,phase_sub n,show w ≤ l from min_le_left ..]
  have hh : ((K n:ℝ)+1-((n:ℝ)*α+c₀))*Real.log 4/3 < Real.log (1+ε/Real.pi) := by
    have h := (lt_div_iff₀ h4).mp hf
    linarith
  have hh' := Real.exp_lt_exp.mpr hh
  rw [Real.exp_log (by positivity)] at hh'
  rw [transition_at_index]
  apply (mul_lt_mul_of_pos_left hh' hp).trans_eq
  field_simp [hp.ne']

theorem rational_perturbation {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ (n k : ℕ) (r : ℚ), N ≤ n ∧ Real.pi < (r:ℝ) ∧ (r:ℝ) < Real.pi+ε ∧
      0 < (4:ℝ)^k-(r:ℝ)^3/108*10^n ∧ (4:ℝ)^k-(r:ℝ)^3/108*10^n < (r:ℝ)^2/90 := by
  obtain ⟨n,hn,hp,he⟩ := arbitrarily_close_transitions hε N
  let z := transition n (K n)
  let t := (10:ℝ)^n
  have hz : 0 < z := transition_pos .. 
  have ht : 0 < t := by dsimp [t]; positivity
  have hmax : max Real.pi (z-1/(3*z^2*t)) < z := max_lt hp (sub_lt_self _ (by positivity))
  obtain ⟨r,hr,hrz⟩ := exists_rat_btwn hmax
  have hrp : Real.pi < (r:ℝ) := (le_max_left ..).trans_lt hr
  have hr' : z-1/(3*z^2*t) < (r:ℝ) := (le_max_right ..).trans_lt hr
  have hr0 : 0 < (r:ℝ) := Real.pi_pos.trans hrp
  have hd := (lt_div_iff₀ (by positivity : 0 < 3*z^2*t)).mp (show z-(r:ℝ) < 1/(3*z^2*t) by linarith)
  have heq : z^3*t = 108*(4:ℝ)^(K n) := (eq_div_iff ht.ne').1 (transition_cube ..)
  have h₁ : (r:ℝ)^2 ≤ z^2 := by gcongr
  have h₂ : (r:ℝ)*z ≤ z*z := by gcongr
  have hsum : (r:ℝ)^2+(r:ℝ)*z+z^2 ≤ 3*z^2 := by linarith
  have hlt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hrz.le)) ht.le
  have hpos := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hrz hr0.le (by decide : 3 ≠ 0)) ht
  have hlarge : (3:ℝ)^2 < (r:ℝ)^2 := by gcongr; exact Real.pi_gt_three.trans hrp
  refine ⟨n,K n,r,hn,hrp,hrz.trans he,?_,?_⟩
  · change 0 < (4:ℝ)^(K n) - (r:ℝ)^3/108*t
    nlinarith only [heq,hpos]
  · change (4:ℝ)^(K n) - (r:ℝ)^3/108*t < (r:ℝ)^2/90
    nlinarith only [heq,hd,hlt,hlarge]

end ArchimedesCount
