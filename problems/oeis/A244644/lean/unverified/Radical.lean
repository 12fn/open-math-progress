import Smooth

namespace ArchimedesCount
open OMA.S_oeis_a244644

noncomputable def transition (n k : ℕ) : ℝ :=
  3 * ((4:ℝ)^(k+1)/(10:ℝ)^n)^(1/3:ℝ)

theorem transition_pos (n k : ℕ) : 0 < transition n k := by
  unfold transition
  positivity

theorem transition_cube (n k : ℕ) :
    transition n k ^ 3 = 108 * (4:ℝ)^k / 10^n := by
  unfold transition
  rw [mul_pow, ← Real.rpow_natCast (((4:ℝ)^(k+1)/10^n)^(1/3:ℝ)) 3,
    ← Real.rpow_mul (by positivity)]
  norm_num
  rw [pow_succ]
  ring

theorem transition_above_iff (n k : ℕ) :
    Real.pi < transition n k ↔ A*10^n < (4:ℝ)^k := by
  have ht := transition_pos n k
  have he := transition_cube n k
  have hp := Real.pi_pos
  have hpow : Real.pi < transition n k ↔ Real.pi^3 < transition n k^3 :=
    ⟨fun h => by gcongr, fun h => lt_of_not_ge fun hh => h.not_ge (pow_le_pow_left₀ ht.le hh 3)⟩
  rw [hpow,he,lt_div_iff₀ (by positivity)]
  unfold A
  constructor <;> intro h <;> linarith

theorem good_of_transition {n k : ℕ} (h : Real.pi + (2/5)/(10:ℝ)^n ≤ transition n k) :
    Good n k := by
  let t : ℝ := 1/(10:ℝ)^n
  have ht : 0 < t := by dsimp [t]; positivity
  have h' : Real.pi + (2/5)*t ≤ transition n k := by simpa [t,div_eq_mul_inv] using h
  have hp := Real.pi_pos
  have ha : 0 < A := by positivity
  have hz : 0 < (4:ℝ)^k := by positivity
  have hA : A*10^n < (4:ℝ)^k := (transition_above_iff n k).mp (by linarith)
  have hAt : A < (4:ℝ)^k*t := by
    dsimp [t]; rwa [mul_one_div,lt_div_iff₀ (by positivity)]
  have hD : D < (Real.pi/225)*((4:ℝ)^k*t) := by
    have hsmall : D < Real.pi/225*A := by
      unfold D A; nlinarith only [pow_pos hp 4]
    exact hsmall.trans (mul_lt_mul_of_pos_left hAt (by positivity))
  have hDz : D/(4:ℝ)^k < (Real.pi/225)*t := by
    apply (div_lt_iff₀ hz).mpr
    linarith only [hD]
  have hc := pow_le_pow_left₀ (by positivity) h' 3
  have hc' : transition n k ^3 = 108 * (4:ℝ)^k * t := by
    simpa [t,div_eq_mul_inv] using transition_cube n k
  have hgap : A + (b+Real.pi/225*t)*t ≤ (4:ℝ)^k*t := by
    unfold A b
    nlinarith only [hc,hc',pow_pos ht 3]
  have hA' : (A*(10:ℝ)^n)*t = A := by dsimp [t]; field_simp
  apply good_of_margin
  apply (mul_le_mul_iff_left₀ ht).1
  rw [hA']
  nlinarith only [hgap,mul_lt_mul_of_pos_right hDz ht]

theorem exceptional_radical {n : ℕ} (he : a n ≠ K n) :
    0 < transition n (K n) - Real.pi ∧
      transition n (K n) - Real.pi < (2/5)/(10:ℝ)^n := by
  refine ⟨sub_pos.mpr ((transition_above_iff ..).mpr (bracket n).2), ?_⟩
  by_contra! hh
  exact he ((count_eq_iff_good n).mpr (good_of_transition (by linarith)))

theorem disproof_of_radical {n k : ℕ} (hl : Real.pi < transition n k)
    (hu : transition n k ≤ Real.pi + (2/5)/(10:ℝ)^n - (3/50)/((10:ℝ)^n)^2) :
    ¬ (type_of% @OMA.S_oeis_a244644.main) := by
  let t : ℝ := 1/(10:ℝ)^n
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  let d := transition n k - Real.pi
  have hd : 0 < d := sub_pos.mpr hl
  have hu' : d ≤ 2/5*t - 3/50*t^2 := by
    dsimp [d,t]
    simp only [div_eq_mul_inv,inv_pow,one_mul] at *
    linarith
  have hd' : d ≤ 2/5*t := by nlinarith only [hu',sq_nonneg t]
  have hd2 := pow_le_pow_left₀ hd.le hd' 2
  have hd3 := pow_le_pow_left₀ hd.le hd' 3
  have ht3 : t^3 ≤ t^2 := by nlinarith only [mul_le_mul_of_nonneg_right ht1 (sq_nonneg t)]
  have hw := mul_le_mul_of_nonneg_left hd2 Real.pi_pos.le
  have hw' := mul_le_mul_of_nonneg_left hu' (sq_nonneg Real.pi)
  have hcoef : (12/25:ℝ)*Real.pi + 8/125 ≤ 9/50*Real.pi^2 := by
    nlinarith only [sq_nonneg (Real.pi-3), Real.pi_gt_three]
  have hcost := mul_le_mul_of_nonneg_right hcoef (sq_nonneg t)
  have hh : transition n k ^3 ≤ Real.pi^3 + (6/5)*Real.pi^2*t := by
    rw [show transition n k = d + Real.pi by dsimp [d]; ring]
    nlinarith only [hcost,hw,hw',hd3,ht3]
  intro hmain
  have hb := transition_necessary hmain n k ((transition_above_iff n k).mp hl)
  have hc : transition n k ^3 = 108 * (4:ℝ)^k * t := by
    simpa [t,div_eq_mul_inv] using transition_cube n k
  have hA : (A*(10:ℝ)^n)*t = A := by dsimp [t]; field_simp
  have hg := mul_lt_mul_of_pos_right hb ht
  unfold A b at *
  nlinarith only [hc,hh,hg,hA]

end ArchimedesCount
