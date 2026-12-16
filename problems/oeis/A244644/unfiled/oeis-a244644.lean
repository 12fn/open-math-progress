import OMAStatements.S_oeis_a244644

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1751c502e584d17e6c0bd53a6de6c57fe607e006/reductions/oeis-a244644.R1.lean (via LTS Wiki)
namespace OMA.R_oeis_a244644_R1
private theorem harmonic_half {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hlt : 2*t < Real.pi/2) :
    2 * (s * Real.tan (2*t)) * (s * Real.sin (2*t)) /
      (s * Real.tan (2*t) + s * Real.sin (2*t)) = (2*s)*Real.tan t := by
  have hp := Real.pi_pos
  have hc := Real.cos_pos_of_mem_Ioo (x := t) (show t ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith,by linarith⟩)
  have hc2 := Real.cos_pos_of_mem_Ioo (x := 2*t) (show 2*t ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith,hlt⟩)
  have hsin := Real.sin_pos_of_pos_of_lt_pi (show 0 < 2*t by linarith) (by linarith : 2*t < Real.pi)
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  apply (div_eq_iff (by positivity)).2
  field_simp [hc.ne', hc2.ne']
  rw [Real.sin_two_mul, Real.cos_two_mul]
  ring

private theorem geometric_half {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hlt : 2*t < Real.pi/2) :
    Real.sqrt (((2*s)*Real.tan t)*(s*Real.sin (2*t))) = (2*s)*Real.sin t := by
  have hp := Real.pi_pos
  have hc := Real.cos_pos_of_mem_Ioo (x := t) (show t ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith,by linarith⟩)
  have hsin := Real.sin_pos_of_pos_of_lt_pi ht (by linarith : t < Real.pi)
  rw [Real.tan_eq_sin_div_cos,Real.sin_two_mul]
  have he : 2*s*(Real.sin t / Real.cos t)*(s*(2*Real.sin t*Real.cos t)) = ((2*s)*Real.sin t)^2 := by field_simp
  rw [he,Real.sqrt_sq (by positivity)]

open OMA.S_oeis_a244644

theorem polygon_formula (k : ℕ) : pairSeq k =
    ((6*(2:ℝ)^k)*Real.tan (Real.pi/(6*2^k)),
     (6*(2:ℝ)^k)*Real.sin (Real.pi/(6*2^k))) := by
  induction k with
  | zero =>
    simp only [pairSeq, Function.iterate_zero_apply, pow_zero, mul_one, Real.tan_pi_div_six, Real.sin_pi_div_six, Prod.mk.injEq]
    constructor
    · have hp : Real.sqrt 3 ≠ 0 := by positivity
      field_simp; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    · norm_num
  | succ k ih =>
    let s : ℝ := 6*2^k
    let t : ℝ := Real.pi/(2*s)
    have hs : 0 < s := by dsimp [s]; positivity
    have ht : 0 < t := by dsimp [t]; positivity
    have h6 : 6 ≤ s := by dsimp [s]; linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k)]
    have hold : Real.pi / (6*2^k) = 2*t := by dsimp [t,s]; ring
    have hlt : 2*t < Real.pi/2 := by
      rw [← hold]; change Real.pi/s < Real.pi/2
      exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
    have hnew : (6:ℝ)*2^(k+1) = 2*s := by dsimp [s]; ring
    have hstep : pairSeq (k+1) = step (pairSeq k) := Function.iterate_succ_apply' _ _ _
    rw [hstep, ih, hold, hnew]
    change step (s*Real.tan (2*t), s*Real.sin (2*t)) = ((2*s)*Real.tan t,(2*s)*Real.sin t)
    unfold step
    simp only [harmonic_half hs ht hlt, geometric_half hs ht hlt]


/-- Residual in the differential equation of the tangent. -/
theorem residual (c t : ℝ) (h : 1 - c * t ^ 2 ≠ 0) :
    (1 - c * t ^ 2)^2 * (1 + ((t + t^3 / (3*(1-c*t^2))))^2 - deriv (fun u : ℝ => u + u^3 / (3*(1-c*u^2))) t) =
      t^4 * ((3*c-1)^2 * t^2 - 15*c + 6) / 9 := by
  have den : 3 * (1-c*t^2) ≠ 0 := mul_ne_zero (by norm_num) h
  have hd := (hasDerivAt_id t).add (((hasDerivAt_id t).pow 3).div
    ((hasDerivAt_const t (3:ℝ)).mul ((hasDerivAt_const t (1:ℝ)).sub
      ((hasDerivAt_const t c).mul ((hasDerivAt_id t).pow 2)))) den)
  change (1 - c * t ^ 2)^2 * (1 + ((t + t^3 / (3*(1-c*t^2))))^2 - _) = _
  rw [show deriv (fun u : ℝ => u + u^3 / (3*(1-c*u^2))) t = _ from hd.deriv]
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
  field_simp [h]; ring

theorem lower_residual_positive (t : ℝ) (ht : 0 < t) :
    0 < t^4 * ((3*(2/5:ℝ)-1)^2 * t^2 - 15*(2/5:ℝ) + 6) / 9 := by
  ring_nf
  positivity

theorem upper_residual_negative (x t : ℝ) (ht : 0 < t) (htx : t ≤ x)
    (hx : x ≤ Real.pi / 6) :
    t^4 * ((3*(2/5+x^2/350)-1)^2*t^2 - 15*(2/5+x^2/350)+6)/9 < 0 := by
  have hp := Real.pi_lt_d2
  have hx0 : 0 < x := lt_of_lt_of_le ht htx
  have hx1 : x < 0.53 := by linarith
  have xbound : x^2 < (0.53:ℝ)^2 := by nlinarith [mul_pos (sub_pos.mpr hx1) (show 0 < 0.53 + x by linarith)]
  have coeffUp : 3*(2/5+x^2/350)-1 < (0.203:ℝ) := by linarith
  have coeffPos : 0 ≤ 3*(2/5+x^2/350)-1 := by nlinarith [sq_nonneg x]
  have coeffSq : (3*(2/5+x^2/350)-1)^2 < (15/350:ℝ) := by
    nlinarith [mul_pos (sub_pos.mpr coeffUp) (show 0 < 0.203+(3*(2/5+x^2/350)-1) by linarith)]
  have mulLt := mul_lt_mul_of_pos_right coeffSq (sq_pos_of_pos ht)
  have sqLe : t^2 ≤ x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr htx) (show 0 ≤ x+t by linarith)]
  have sign : (3*(2/5+x^2/350)-1)^2*t^2 - 15*(2/5+x^2/350)+6 < 0 := by linarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos ht _) sign) (by norm_num)


private theorem denom_pos {x t c : ℝ} (hx : x ≤ Real.pi/6) (ht : t ∈ Set.Icc 0 x)
    (hc : c ≤ 2/5+x^2/350) : 0 < 1-c*t^2 := by
  have hx0 := ht.1.trans ht.2
  have hx1 : x < 1 := by linarith [Real.pi_lt_d2]
  have hxs : x^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hx1) (by linarith : 0 < 1+x)]
  have hts : t^2 ≤ x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (add_nonneg ht.1 hx0)]
  have hle := mul_le_mul_of_nonneg_right (show c ≤ 1 by linarith) (sq_nonneg t)
  linarith

private theorem endpoint_slope {x c : ℝ} (hx : 0 < x) (hpi : x ≤ Real.pi/6)
    (hc : c ≤ 2/5+x^2/350) : ∃ t ∈ Set.Ioo 0 x,
      deriv (fun u : ℝ => u + u^3 / (3*(1-c*u^2))) t / (1+((t + t^3 / (3*(1-c*t^2))))^2) = Real.arctan ((x + x^3 / (3*(1-c*x^2)))) / x := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 x) : DifferentiableAt ℝ (fun u : ℝ => u + u^3 / (3*(1-c*u^2))) t := by
    fun_prop (disch := exact mul_ne_zero (by norm_num) (denom_pos hpi ht hc).ne')
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun t => Real.arctan ((t + t^3 / (3*(1-c*t^2)))))
    (fun t => deriv (fun u : ℝ => u + u^3 / (3*(1-c*u^2))) t / (1+((t + t^3 / (3*(1-c*t^2))))^2)) hx
    (fun t ht => (Real.continuous_arctan.continuousAt.comp (hd t ht).continuousAt).continuousWithinAt)
    (fun t ht => by rw [div_eq_inv_mul]; exact
      (Real.hasDerivAt_arctan' ((t + t^3 / (3*(1-c*t^2))))).comp t (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt)
  exact ⟨t, ht, by simpa using he⟩

theorem tangent_envelope {x : ℝ} (hx : 0 < x) (hpi : x ≤ Real.pi/6) :
    (x + x^3 / (3*(1-(2/5)*x^2))) < Real.tan x ∧ Real.tan x < (x + x^3 / (3*(1-(2/5+x^2/350)*x^2))) := by
  have hat := Real.arctan_tan (by linarith [Real.pi_pos] : -(Real.pi/2) < x) (by linarith [Real.pi_pos] : x < Real.pi/2)
  constructor
  · let c : ℝ := 2/5
    have hc : c ≤ 2/5+x^2/350 := by dsimp [c]; nlinarith [sq_nonneg x]
    obtain ⟨t, ht, he⟩ := endpoint_slope hx hpi hc
    have hR := residual c t (denom_pos hpi ⟨ht.1.le,ht.2.le⟩ hc).ne'
    have hs := lower_residual_positive t ht.1
    have hp : 0 < (1-c*t^2)^2*(1+((t + t^3 / (3*(1-c*t^2))))^2-deriv (fun u : ℝ => u + u^3 / (3*(1-c*u^2))) t) := hR.trans_gt hs
    have hh := pos_of_mul_pos_right hp (sq_nonneg _)
    have hr : deriv (fun u : ℝ => u + u^3 / (3*(1-c*u^2))) t / (1+((t + t^3 / (3*(1-c*t^2))))^2) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    apply Real.arctan_lt_arctan_iff.mp
    rw [hat]; exact (div_lt_one hx).mp (he ▸ hr)
  · let c : ℝ := 2/5+x^2/350
    obtain ⟨t, ht, he⟩ := endpoint_slope (c:=c) hx hpi le_rfl
    have hR := residual c t (denom_pos hpi ⟨ht.1.le,ht.2.le⟩ (c:=c) le_rfl).ne'
    have hs := upper_residual_negative x t ht.1 ht.2.le hpi
    have hp : (1-c*t^2)^2*(1+((t + t^3 / (3*(1-c*t^2))))^2-deriv (fun u : ℝ => u + u^3 / (3*(1-c*u^2))) t) < 0 := hR.trans_lt hs
    have hh := neg_of_mul_neg_right hp (sq_nonneg _)
    have hr : 1 < deriv (fun u : ℝ => u + u^3 / (3*(1-c*u^2))) t / (1+((t + t^3 / (3*(1-c*t^2))))^2) := (one_lt_div (by positivity)).2 (by linarith)
    apply Real.arctan_lt_arctan_iff.mp
    rw [hat]; exact (one_lt_div hx).mp (he ▸ hr)


private theorem model_scaled {s x z c : ℝ} (hx : s*x = Real.pi)
    (hz : z*x^2 = Real.pi^2/36) (hd : 1-c*x^2 ≠ 0) :
    (s*(x + x^3 / (3*(1-c*x^2)))-Real.pi) * (z-c*(Real.pi^2/36)) = Real.pi^3/108 := by
  have hfac : z-c*(Real.pi^2/36) = z*(1-c*x^2) := by rw [← hz]; ring
  calc
    _ = (s*x^3 / (3*(1-c*x^2))) * (z*(1-c*x^2)) := by rw [hfac,←hx]; ring
    _ = (s*x)*(z*x^2)/3 := by
      generalize h : 1-c*x^2 = u at hd ⊢
      field_simp
    _ = _ := by rw [hx,hz]; ring

/-- A two-sided error estimate for the actual perimeter defined by the recurrence. -/
theorem error_products (k : ℕ) :
    (Real.pi^3/108 < (upp k-Real.pi) * ((4:ℝ)^k-Real.pi^2/90)) ∧
    ((upp k-Real.pi) * ((4:ℝ)^k-Real.pi^2/90-(Real.pi^2/36)^2/(350*(4:ℝ)^k)) < Real.pi^3/108) ∧
    0 < upp k-Real.pi := by
  let s : ℝ := 6*2^k
  let x : ℝ := Real.pi/s
  let z : ℝ := 4^k
  let q : ℝ := Real.pi^2/36
  let c : ℝ := 2/5+x^2/350
  have hs : 0 < s := by dsimp [s]; positivity
  have h6 : 6 ≤ s := by dsimp [s]; linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k)]
  have hx : 0 < x := by dsimp [x]; positivity
  have hpi : x ≤ Real.pi/6 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h6
  have hz : 0 < z := by dsimp [z]; positivity
  have hsx : s*x = Real.pi := by dsimp [x]; field_simp
  have hzx : z*x^2 = q := by
    dsimp [z,x,s,q]; rw [show (4:ℝ)^k = ((2:ℝ)^k)^2 by rw [←pow_mul, Nat.mul_comm, pow_mul]; norm_num]
    field_simp; norm_num
  have hc : (2:ℝ)/5 ≤ c := by dsimp [c]; nlinarith [sq_nonneg x]
  have hh := tangent_envelope hx hpi
  have hu : upp k = s*Real.tan x := congrArg Prod.fst (polygon_formula k)
  have eq1 := model_scaled (c:=(2:ℝ)/5) hsx hzx (denom_pos hpi ⟨hx.le, le_rfl⟩ hc).ne'
  have eq2 := model_scaled (c:=c) hsx hzx (denom_pos hpi ⟨hx.le, le_rfl⟩ (c:=c) le_rfl).ne'
  have p1 : 0 < z-2/5*q := by
    have iden : z-2/5*q = z*(1-2/5*x^2) := by rw [←hzx]; ring
    rw [iden]; exact mul_pos hz (denom_pos hpi ⟨hx.le,le_rfl⟩ hc)
  have p2 : 0 < z-c*q := by
    have iden : z-c*q = z*(1-c*x^2) := by rw [←hzx]; ring
    rw [iden]; exact mul_pos hz (denom_pos hpi ⟨hx.le,le_rfl⟩ (c:=c) le_rfl)
  have e1 := mul_lt_mul_of_pos_right (sub_lt_sub_right (mul_lt_mul_of_pos_left hh.1 hs) Real.pi) p1
  have e2 := mul_lt_mul_of_pos_right (sub_lt_sub_right (mul_lt_mul_of_pos_left hh.2 hs) Real.pi) p2
  change _ < (s*Real.tan x-Real.pi)*(z-2/5*(Real.pi^2/36)) at e1
  rw [eq1] at e1
  change _ < (s*(x + x^3 / (3*(1-c*x^2)))-Real.pi)*(z-c*(Real.pi^2/36)) at e2
  rw [eq2] at e2
  have hd1 : 2/5*q = Real.pi^2/90 := by dsimp [q]; ring
  have hd2 : c*q = Real.pi^2/90 + q^2/(350*z) := by
    rw [←hd1]; dsimp [c]; field_simp; nlinarith [congrArg (fun u : ℝ => u*q) hzx]
  change Real.pi^3/108 < (s*Real.tan x-Real.pi)*(z-2/5*q) at e1
  change (s*Real.tan x-Real.pi)*(z-c*q) < Real.pi^3/108 at e2
  have hpos : 0 < s*Real.tan x-Real.pi := pos_of_mul_pos_left (lt_trans (by positivity : 0 < Real.pi^3/108) e1) p1.le
  rw [hd1] at e1
  rw [hd2,←sub_sub] at e2
  rw [hu]; exact ⟨e1,e2,hpos⟩


open OMA.S_oeis_a244644

theorem intercept_interval :
    0.08554 ≤ 3 * Real.log (Real.pi/3) / Real.log 4 ∧
    3 * Real.log (Real.pi/3) / Real.log 4 ≤ 0.10264 := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hp : 0 < Real.pi/3 := by positivity
  have hl : 4 < (Real.pi / 3)^33 := calc
    (4:ℝ) < (3.14/3)^33 := by norm_num
    _ ≤ _ := by gcongr; exact Real.pi_gt_d2.le
  have hh : (Real.pi / 3)^30 < 4 := calc
    _ ≤ ((3.1416:ℝ)/3)^30 := by gcongr; exact Real.pi_lt_d4.le
    _ < 4 := by norm_num
  have hL := (Real.log_lt_log_iff (by norm_num) (pow_pos hp 33)).2 hl
  have hU := (Real.log_lt_log_iff (pow_pos hp 30) (by norm_num)).2 hh
  rw [Real.log_pow] at hL hU
  constructor
  · apply (le_div_iff₀ h4).2; linarith
  · apply (div_le_iff₀ h4).2; linarith

theorem floor_bracket (n : ℕ) :
    let c := 3 * Real.log (Real.pi/3) / Real.log 4
    let k := ⌊(n:ℝ) * Real.log 10 / Real.log 4 + c⌋₊
    (4:ℝ)^k ≤ 4*(Real.pi^3/108)*10^n ∧ (Real.pi^3/108)*10^n < (4:ℝ)^k := by
  dsimp only
  let c := 3 * Real.log (Real.pi/3) / Real.log 4
  let u := (n:ℝ) * Real.log 10 / Real.log 4 + c
  let k := ⌊u⌋₊
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hc : 0 ≤ c := (by norm_num : (0:ℝ) ≤ 0.08554).trans intercept_interval.1
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hm : u * Real.log 4 = Real.log (4*(Real.pi^3/108)*10^n) := by
    rw [show 4*(Real.pi^3/108)*(10:ℝ)^n = (Real.pi/3)^3*10^n by ring,
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    dsimp [u,c]; field_simp; ring
  have hk : (k:ℝ) ≤ u := Nat.floor_le hu
  have hku : u < (k:ℝ)+1 := Nat.lt_floor_add_one _
  constructor
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [← hm,Real.log_pow]
    exact mul_le_mul_of_nonneg_right hk h4.le
  · have hh : 4*(Real.pi^3/108)*(10:ℝ)^n < 4^(k+1) := by
      apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
      rw [← hm,Real.log_pow,Nat.cast_add_one]
      exact mul_lt_mul_of_pos_right hku h4
    rw [pow_succ (4:ℝ) k] at hh
    change Real.pi^3/108*(10:ℝ)^n < (4:ℝ)^k
    linarith


end OMA.R_oeis_a244644_R1

namespace ArchimedesCount

open OMA.S_oeis_a244644 OMA.R_oeis_a244644_R1

noncomputable abbrev A := Real.pi^3 / 108
noncomputable abbrev b := Real.pi^2 / 90
noncomputable abbrev D := (Real.pi^2 / 36)^2 / 350
noncomputable abbrev α := Real.log 10 / Real.log 4
noncomputable abbrev c₀ := 3 * Real.log (Real.pi/3) / Real.log 4
noncomputable def K (n : ℕ) := ⌊(n:ℝ)*α + c₀⌋₊
def Good (n k : ℕ) := upp k - Real.pi < 1 / (10:ℝ)^n

theorem bracket (n : ℕ) :
    (4:ℝ)^(K n) ≤ 4*A*10^n ∧ A*10^n < (4:ℝ)^(K n) := by
  simpa [K,α,mul_div_assoc] using floor_bracket n

theorem margin_lt (k : ℕ) : b+D/(4:ℝ)^k < 1/9 := by
  have hp := Real.pi_lt_d4
  have hp0 := Real.pi_pos
  have hps : Real.pi^2 < (3.1416:ℝ)^2 := by gcongr
  have hps' : (Real.pi^2/36)^2 < ((3.1416:ℝ)^2/36)^2 := by gcongr
  have hd : D / (4:ℝ)^k ≤ D := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  unfold b D at *
  linarith

theorem good_of_margin {n k : ℕ} (h : A*10^n ≤ (4:ℝ)^k - b - D/4^k) : Good n k := by
  obtain ⟨_, he, hp⟩ := error_products k
  have hh := mul_le_mul_of_nonneg_left h hp.le
  apply (lt_div_iff₀ (by positivity : 0 < (10:ℝ)^n)).2
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < A)).1
  rw [← div_div] at he
  change (upp k - Real.pi) * ((4:ℝ)^k-b-D/4^k) < A at he
  nlinarith only [hh,he]

theorem gap_of_good {n k : ℕ} (h : Good n k) : b < (4:ℝ)^k-A*10^n := by
  obtain ⟨he, _, hp⟩ := error_products k
  have hE := (lt_div_iff₀ (by positivity : 0 < (10:ℝ)^n)).1 h
  have ha := mul_lt_mul_of_pos_left hE (by positivity : 0 < A)
  change A < (upp k - Real.pi) * ((4:ℝ)^k-b) at he
  by_contra! hn
  have hb := mul_le_mul_of_nonneg_left (show (4:ℝ)^k-b ≤ A*10^n by linarith) hp.le
  nlinarith only [ha,hb,he]

theorem succ_good (n : ℕ) : Good n (K n + 1) := by
  apply good_of_margin
  have h := (bracket n).2
  have h' := margin_lt (K n+1)
  have h₁ : 1 ≤ (4:ℝ)^(K n) := one_le_pow₀ (by norm_num)
  rw [pow_succ] at *
  linarith

theorem first_good (n : ℕ) : Good n (a n) :=
  Nat.sInf_mem (s := {k | Good n k}) ⟨K n+1, succ_good n⟩

theorem floor_le_count (n : ℕ) : K n ≤ a n := by
  by_contra! h
  have hs := pow_le_pow_right₀ (by norm_num : 1 ≤ (4:ℝ)) (show a n+1 ≤ K n by omega)
  rw [pow_succ] at hs
  have hb : 0 ≤ b := by positivity
  linarith [(bracket n).1, gap_of_good (first_good n)]

theorem count_le_succ (n : ℕ) : a n ≤ K n+1 := Nat.sInf_le (succ_good n)

theorem floor_or_succ (n : ℕ) : a n = K n ∨ a n = K n+1 := by
  have := floor_le_count n
  have := count_le_succ n
  omega

theorem count_eq_iff_good (n : ℕ) : a n = K n ↔ Good n (K n) :=
  ⟨fun h => h ▸ first_good n, fun h => le_antisymm (Nat.sInf_le h) (floor_le_count n)⟩

theorem exceptional_window {n : ℕ} (h : a n ≠ K n) :
    0 < (4:ℝ)^(K n)-A*10^n ∧ (4:ℝ)^(K n)-A*10^n < b + D/4^(K n) := by
  refine ⟨sub_pos.mpr (bracket n).2, ?_⟩
  by_contra! hgap
  exact h ((count_eq_iff_good n).2 (good_of_margin (by linarith)))

end ArchimedesCount

namespace ArchimedesCount

theorem alpha_pos : 0 < α := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem alpha_irrational : Irrational α := by
  rintro ⟨q,hq⟩
  have hqpos : 0 ≤ q := Rat.cast_nonneg.mp (hq.trans_ge alpha_pos.le)
  have hnum := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hqpos)
  have hn : (q.num.toNat:ℝ) = (q.num:ℝ) := by exact_mod_cast hnum
  rw [Rat.cast_def] at hq
  have hd : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hl : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have he : (q.den:ℝ)*Real.log 10 = (q.num.toNat:ℝ)*Real.log 4 := by
    change (q.num:ℝ)/(q.den:ℝ) = Real.log 10 / Real.log 4 at hq
    rw [div_eq_div_iff hd hl] at hq
    rw [hn]
    linarith
  have hp := congrArg Real.exp he
  rw [Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by norm_num),Real.exp_log (by norm_num)] at hp
  have hnat : (10:ℕ)^q.den = 4^q.num.toNat := by exact_mod_cast hp
  have hdiv : 5 ∣ (10:ℕ)^q.den := dvd_trans (by decide : 5 ∣ 10) (dvd_pow_self _ q.den_ne_zero)
  rw [hnat] at hdiv
  exact (by decide : ¬ 5 ∣ 4) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hdiv)

theorem visit_open_interval (N : ℕ) (t l u : ℝ) (hl : 0 ≤ l) (hu : u ≤ 1) (hlu : l < u) :
    ∃ n ≥ N, Int.fract ((n:ℝ)*α+t) ∈ Set.Ioo l u := by
  let T := AddCircle (1:ℝ)
  let φ : ℝ → T := fun x => (x : AddCircle (1:ℝ))
  have hD : DenseRange (fun m : ℕ => m • φ α) := denseRange_zsmul_iff_nsmul.mp
    (AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using alpha_irrational))
  let e := Homeomorph.addRight (φ ((N:ℝ)*α+t))
  have hT := e.surjective.denseRange.comp hD e.continuous
  have hopen : IsOpen (φ '' Set.Ioo l u) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨m,x,hx,he⟩ := hT.exists_mem_open hopen ((Set.nonempty_Ioo.mpr hlu).image φ)
  refine ⟨m+N, by omega, ?_⟩
  have heq : φ x = φ ((↑(m+N:ℕ):ℝ)*α+t) := by
    change φ x = m • φ α + φ ((N:ℝ)*α+t) at he
    rw [← AddCircle.coe_nsmul, ← AddCircle.coe_add] at he
    convert he using 2 <;> push_cast <;> simp [φ,nsmul_eq_mul] <;> ring
  let y := ((m+N:ℕ):ℝ)*α+t
  have hxy : φ x = φ (Int.fract y) := heq.trans (AddCircle.coe_fract y).symm
  have hx0 : x ∈ Set.Ico 0 (0+(1:ℝ)) := ⟨hl.trans hx.1.le, by simpa using hx.2.trans_le hu⟩
  have hy0 : Int.fract y ∈ Set.Ico 0 (0+(1:ℝ)) :=
    ⟨Int.fract_nonneg _,by simpa using Int.fract_lt_one y⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hx0 hy0).mp hxy ▸ hx

end ArchimedesCount

namespace ArchimedesCount

open OMA.S_oeis_a244644 OMA.R_oeis_a244644_R1

theorem intercept_pos : 0 < c₀ := lt_of_lt_of_le (by norm_num) intercept_interval.1

theorem phase_nonneg (n : ℕ) : 0 ≤ (n:ℝ)*α+c₀ :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) alpha_pos.le) intercept_pos.le

theorem phase_sub (n : ℕ) : (n:ℝ)*α+c₀-(K n:ℝ) = Int.fract ((n:ℝ)*α+c₀) := by
  unfold K
  simpa only [← Int.natCast_floor_eq_floor (phase_nonneg n), Int.cast_natCast] using
    Int.self_sub_floor ((n:ℝ)*α+c₀)

theorem phase_power (n : ℕ) : (4:ℝ)^((n:ℝ)*α+c₀-1) = A*10^n := by
  have hp : 0 < Real.pi/3 := by positivity
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  apply (Real.log_injOn_pos (show 0 < (4:ℝ)^((n:ℝ)*α+c₀-1) by positivity) (show 0 < A*10^n by positivity))
  rw [Real.log_rpow (by norm_num),Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have he : A = (Real.pi/3)^3 / 4 := by unfold A; ring
  rw [he,Real.log_div (by positivity) (by norm_num), Real.log_pow]
  unfold α c₀
  field_simp
  <;> ring

theorem count_eq_away {u : ℝ} (hu : u < 1) :
    ∃ N : ℕ, ∀ n ≥ N, Int.fract ((n:ℝ)*α+c₀) ≤ u → a n = K n := by
  let r : ℝ := (4:ℝ)^(1-u)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by linarith)
  have hA : 0 < A := by positivity
  have hd : 0 < A*(r-1) := mul_pos hA (sub_pos.mpr hr)
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (1/(A*(r-1))) (by norm_num : 1 < (10:ℝ))
  refine ⟨N,fun n hn hfrac => ?_⟩
  have hpow : 1 < (10:ℝ)^n*(A*(r-1)) := (div_lt_iff₀ hd).mp
    (hN.trans_le (pow_le_pow_right₀ (by norm_num) hn))
  have he : (n:ℝ)*α+c₀-1+(1-u) ≤ (K n:ℝ) := by linarith [phase_sub n]
  have hz := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (4:ℝ)) he
  rw [Real.rpow_natCast, Real.rpow_add (by norm_num), phase_power] at hz
  change A*10^n*r ≤ (4:ℝ)^(K n) at hz
  apply (count_eq_iff_good n).2
  apply good_of_margin
  nlinarith only [hz,hpow,margin_lt (K n)]

theorem intercept_unique {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ n : ℕ, a n = ⌊(n:ℝ)*α+c⌋₊) : c = c₀ := by
  rcases lt_trichotomy c c₀ with hlt | he | hgt
  · let u := min (1/2:ℝ) (c₀-c)
    have hu : 0 < u := lt_min (by norm_num) (sub_pos.mpr hlt)
    obtain ⟨n,_,hn⟩ := visit_open_interval 0 c₀ 0 u le_rfl ((min_le_left ..).trans (by norm_num)) hu
    have hk : (K n:ℝ) ≤ (n:ℝ)*α+c :=
      (Nat.cast_le.mpr (floor_le_count n)).trans (ha n ▸ Nat.floor_le (add_nonneg (by positivity) hc))
    have hu' : u ≤ c₀-c := min_le_right .. 
    linarith [hn.2,phase_sub n]
  · exact he
  · let l := max 0 (1-(c-c₀))
    let u := (1+l)/2
    have hl : l < 1 := max_lt (by norm_num) (by linarith)
    have hu : u < 1 := by dsimp [u]; linarith
    have hlu : l < u := by dsimp [u]; linarith
    obtain ⟨N,hN⟩ := count_eq_away hu
    obtain ⟨n,hn,hf⟩ := visit_open_interval N c₀ l u (le_max_left ..) hu.le hlu
    have heq := (hN n hn hf.2.le).symm.trans (ha n)
    have hh := Nat.lt_floor_add_one ((n:ℝ)*α+c)
    rw [← heq] at hh
    have hlow : 1-(c-c₀) ≤ l := le_max_right ..
    linarith [hf.1,phase_sub n]

theorem main_iff_all_good : (type_of% @OMA.S_oeis_a244644.main) ↔ ∀ n, Good n (K n) := by
  constructor
  · rintro ⟨c,hc,_,ha⟩
    have he := intercept_unique ((by norm_num : (0:ℝ) ≤ 0.08554).trans hc)
      (by simpa [α,mul_div_assoc] using ha)
    subst c
    exact fun n => (count_eq_iff_good n).1 (by simpa [K,α,mul_div_assoc] using ha n)
  · intro hg
    refine ⟨c₀,intercept_interval.1,intercept_interval.2,fun n => ?_⟩
    simpa [K,α,mul_div_assoc] using (count_eq_iff_good n).2 (hg n)

end ArchimedesCount

namespace ArchimedesCount
open OMA.S_oeis_a244644

theorem exceptional_phase {n : ℕ} (h : a n ≠ K n) :
    0 < (K n:ℝ)+1-((n:ℝ)*α+c₀) ∧ (K n:ℝ)+1-((n:ℝ)*α+c₀) < 1/(10:ℝ)^n := by
  let Δ := (K n:ℝ)+1-((n:ℝ)*α+c₀)
  have hp : 0 < Δ := sub_pos.mpr (Nat.lt_floor_add_one _)
  refine ⟨hp, ?_⟩
  have h4 : 1 < Real.log 4 := by
    apply (Real.lt_log_iff_exp_lt (by norm_num)).2
    linarith [Real.exp_one_lt_d9]
  have hA : 1/4 < A := by
    have hcube : (3:ℝ)^3 < Real.pi^3 := by gcongr; exact Real.pi_gt_three
    unfold A
    linarith
  have hE : A*10^n * Real.exp (Δ * Real.log 4) = (4:ℝ)^(K n) := by
    rw [← phase_power, mul_comm Δ, ← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4),
      ← Real.rpow_add (by norm_num), show (n:ℝ)*α+c₀-1+Δ = (K n:ℝ) by dsimp [Δ]; ring,
      Real.rpow_natCast]
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Δ*Real.log 4))
    (by positivity : 0 ≤ A*(10:ℝ)^n)
  rw [hE] at he
  have hab : 1/9 < A*Real.log 4 := by nlinarith [mul_pos (by positivity : 0 < A) (sub_pos.mpr h4)]
  have hg := (exceptional_window h).2.trans (margin_lt (K n))
  change Δ < 1/(10:ℝ)^n
  apply (lt_div_iff₀ (by positivity)).2
  by_contra! hn
  have hm := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ A*Real.log 4)
  nlinarith only [he,hg,hm,hab]

theorem block_of_approx (N M q : ℕ) (p r : ℤ) (ε s : ℝ)
    (hε : 0 ≤ ε) (hα : |(q:ℝ)*α-p| ≤ ε)
    (hl : (r:ℝ)+s < (q:ℝ)*c₀) (hu : (q:ℝ)*c₀ < (r:ℝ)+1-s)
    (hbudget : (q:ℝ)/(10:ℝ)^N + M*ε ≤ s) :
    ∀ n, N ≤ n → n ≤ M → a n = K n := by
  intro n hN hM
  by_contra h
  obtain ⟨h0,h1⟩ := exceptional_phase h
  let j : ℤ := q*((K n:ℤ)+1)-n*p
  have hn : (n:ℝ)*ε ≤ M*ε := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hM) hε
  have hp := (abs_le.mp hα)
  have he1 := mul_le_mul_of_nonneg_left hp.1 (Nat.cast_nonneg (α:=ℝ) n)
  have he2 := mul_le_mul_of_nonneg_left hp.2 (Nat.cast_nonneg (α:=ℝ) n)
  have hN' : (1:ℝ)/(10:ℝ)^n ≤ 1/10^N :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hN)
  have hq₁ := mul_le_mul_of_nonneg_left (h1.le.trans hN') (Nat.cast_nonneg (α:=ℝ) q)
  have hq₀ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) h0.le
  have hj : (j:ℝ) = (q:ℝ)*((K n:ℝ)+1) - (n:ℝ)*p := by simp [j]
  have h₁ : (r:ℝ) < (j:ℝ) := by
    nlinarith only [hj,hl,hq₀,he1,hn,hbudget,show 0 ≤ (q:ℝ)/10^N by positivity]
  have h₂ : (j:ℝ) < (r:ℝ)+1 := by
    rw [div_eq_mul_inv] at hbudget
    rw [one_div] at hq₁
    nlinarith only [hj,hu,hq₁,he2,hn,hbudget]
  have hj₁ : r < j := by exact_mod_cast h₁
  have hj₂ : j < r+1 := by exact_mod_cast h₂
  omega

end ArchimedesCount

namespace ArchimedesCount
open OMA.S_oeis_a244644

private def indexGuess (n : ℕ) : ℕ := (166096404744*n+9980044312) / 100000000000

private def smallTest (n : ℕ) : Bool :=
  let w := 4^(indexGuess n)
  let t := 10^n
  decide (1000000*w ≤ 4*287090*t ∧ 9*287100*t+1000000 ≤ 9000000*w)

theorem small_prefix (n : ℕ) (hn : n < 1001) : a n = K n := by
  have hc : ∀ i : Fin 1001, smallTest i = true := by decide +kernel
  have H := hc ⟨n,hn⟩
  change decide (_ ∧ _) = true at H
  obtain ⟨hl,hu⟩ := of_decide_eq_true H
  change 1000000*4^(indexGuess n) ≤ 4*287090*10^n at hl
  change 9*287100*10^n+1000000 ≤ 9000000*4^(indexGuess n) at hu
  have hL : (1000000:ℝ)*4^(indexGuess n) ≤ 4*287090*10^n := by exact_mod_cast hl
  have hU : (9:ℝ)*287100*10^n+1000000 ≤ 9000000*4^(indexGuess n) := by exact_mod_cast hu
  have h₁ : (287090:ℝ) / 1000000 ≤ A := by
    have h : (3.141592:ℝ)^3 < Real.pi^3 := by gcongr; exact Real.pi_gt_d6
    unfold A
    linarith
  have h₂ : A ≤ 287100 / 1000000 := by
    have h : Real.pi^3 < (3.141593:ℝ)^3 := by gcongr; exact Real.pi_lt_d6
    unfold A
    linarith
  have ht : 0 ≤ (10:ℝ)^n := by positivity
  have hlt : (4:ℝ)^(indexGuess n) ≤ 4*(A*10^n) := by
    linarith [mul_le_mul_of_nonneg_right h₁ ht]
  have hle : indexGuess n ≤ K n := by
    by_contra! h
    have hh := pow_le_pow_right₀ (by norm_num : 1 ≤ (4:ℝ)) (show K n+1 ≤ indexGuess n by omega)
    rw [pow_succ] at hh
    linarith [(bracket n).2]
  apply (count_eq_iff_good n).2
  apply good_of_margin
  linarith [mul_le_mul_of_nonneg_right h₂ ht, margin_lt (K n),
    pow_le_pow_right₀ (by norm_num : 1 ≤ (4:ℝ)) hle]

end ArchimedesCount

namespace ArchimedesCount

structure LogState where
  bits : ℕ
  lower : ℕ
  upper : ℕ

def logStep (M : ℕ) (s : LogState) : LogState :=
  let bit := if 2*M^2 ≤ s.lower^2 then 1 else 0
  let d := M*2^bit
  ⟨2*s.bits+bit, s.lower^2/d, s.upper^2/d+1⟩

def logRun (M L U : ℕ) : ℕ → LogState
  | 0 => ⟨0,L,U⟩
  | k+1 => logStep M (logRun M L U k)

private theorem log_invariant {M L U : ℕ} (hM : 0 < M) {x : ℝ} (hx : 0 < x)
    (hL : L ≤ (M:ℝ)*x) (hU : (M:ℝ)*x ≤ U) (k : ℕ) :
    let s := logRun M L U k
    ∃ y : ℝ, 0 < y ∧ s.lower ≤ (M:ℝ)*y ∧ (M:ℝ)*y ≤ s.upper ∧
      2^k*Real.log x = s.bits*Real.log 2 + Real.log y := by
  induction k with
  | zero => exact ⟨x,hx,hL,hU,by simp [logRun]⟩
  | succ k ih =>
    obtain ⟨y,hy,hlo,hhi,he⟩ := ih
    let s := logRun M L U k
    let bit : ℕ := if 2*M^2 ≤ s.lower^2 then 1 else 0
    let f : ℕ := 2^bit
    have hf : 0 < (f:ℝ) := by dsimp [f]; positivity
    have hm : 0 < (M:ℝ) := by exact_mod_cast hM
    have hd : 0 < M*f := by dsimp [f]; positivity
    have h1 : ((s.lower^2/(M*f):ℕ):ℝ)*((M:ℝ)*f) ≤ (s.lower:ℝ)^2 := by
      exact_mod_cast Nat.div_mul_le_self (s.lower^2) (M*f)
    have h2 : (s.upper:ℝ)^2 < ((M:ℝ)*f)*(((s.upper^2/(M*f):ℕ):ℝ)+1) := by
      exact_mod_cast Nat.lt_mul_div_succ (s.upper^2) hd
    refine ⟨y^2/f,by positivity,?_,?_,?_⟩
    · change ((s.lower^2/(M*f):ℕ):ℝ) ≤ (M:ℝ)*(y^2/f)
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hf).mpr
      apply (mul_le_mul_iff_right₀ hm).mp
      have hsq : (s.lower:ℝ)^2 ≤ ((M:ℝ)*y)^2 := by gcongr
      nlinarith only [h1,hsq]
    · change (M:ℝ)*(y^2/f) ≤ ((s.upper^2/(M*f)+1:ℕ):ℝ)
      push_cast
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hf).mpr
      apply (mul_le_mul_iff_right₀ hm).mp
      have hsq : ((M:ℝ)*y)^2 ≤ (s.upper:ℝ)^2 := by gcongr
      nlinarith only [h2,hsq]
    · change _ = ((2*s.bits+bit:ℕ):ℝ)*Real.log 2+Real.log (y^2/f)
      rw [Real.log_div (by positivity) hf.ne', Real.log_pow, pow_succ, Nat.cast_add, Nat.cast_mul]
      have hlog : Real.log (f:ℝ) = (bit:ℝ)*Real.log 2 := by simp [f,Real.log_pow]
      rw [hlog]
      change (2:ℝ)^k*Real.log x = s.bits*Real.log 2+Real.log y at he
      push_cast
      linarith

theorem logRun_bounds {M L U k v : ℕ} {x : ℝ} (hM : 0 < M) (hx : 0 < x)
    (hL : L ≤ (M:ℝ)*x) (hU : (M:ℝ)*x ≤ U)
    (check : let s := logRun M L U k
             s.bits = v ∧ M ≤ s.lower ∧ s.upper ≤ 2*M) :
    (v:ℝ)*Real.log 2 ≤ (2:ℝ)^k*Real.log x ∧
    (2:ℝ)^k*Real.log x ≤ (v+1:ℝ)*Real.log 2 := by
  obtain ⟨y,hy,hlo,hhi,he⟩ := log_invariant hM hx hL hU k
  obtain ⟨hb,hl,hu⟩ := check
  rw [hb] at he
  have hl' : (M:ℝ) ≤ ((logRun M L U k).lower:ℝ) := by exact_mod_cast hl
  have hu' : ((logRun M L U k).upper:ℝ) ≤ 2*M := by exact_mod_cast hu
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hy' : 1 ≤ y := by nlinarith only [hlo,hl',hm,mul_pos hm (show 0 < (1:ℝ) by norm_num)]
  have hy'' : y ≤ 2 := by nlinarith only [hhi,hu',hm]
  constructor <;> linarith [Real.log_nonneg hy',Real.log_le_log hy hy'']

end ArchimedesCount

namespace ArchimedesCount

private def termDen (m i : ℕ) := (2*i+1)*m^(2*i+1)

private def scaledAtan (S m : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => scaledAtan S m i + (-1)^i * (S / termDen m i : ℕ)

private theorem atan_rounding (S m : ℕ) (hm : 0 < m) (n : ℕ) :
    |(S:ℝ)*(∑ i ∈ Finset.range n, (-1:ℝ)^i * (1/(termDen m i:ℝ))) -
      (scaledAtan S m n:ℝ)| ≤ n := by
  induction n with
  | zero => simp [scaledAtan]
  | succ n ih =>
    let d := termDen m n
    have hd : 0 < d := by dsimp [d,termDen]; positivity
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    have h₁ : ((S/d:ℕ):ℝ) ≤ (S:ℝ)/d := Nat.cast_div_le
    have h₂ : (S:ℝ) < (d:ℝ)*(((S/d:ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ S hd
    have herr : |(S:ℝ)/d-((S/d:ℕ):ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
      have := (div_lt_iff₀ hd').mpr (show (S:ℝ) < (((S/d:ℕ):ℝ)+1)*d by linarith)
      linarith
    have hs : |(-1:ℝ)^n*((S:ℝ)/d-((S/d:ℕ):ℝ))| ≤ 1 := by simpa [abs_mul] using herr
    rw [Finset.sum_range_succ,scaledAtan]
    simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,Nat.cast_succ]
    calc
      _ = |((S:ℝ)*(∑ i ∈ Finset.range n, (-1:ℝ)^i * (1/(termDen m i:ℝ))) -
          (scaledAtan S m n:ℝ)) + (-1:ℝ)^n*((S:ℝ)/d-((S/d:ℕ):ℝ))| := by
        congr 1
        dsimp [d]
        ring
      _ ≤ _ := (abs_add_le ..).trans (add_le_add ih hs)

theorem scaled_atan_bounds (S m k : ℕ) (hm : 1 < m)
    (tail : S ≤ termDen m (2*k)) :
    (scaledAtan S m (2*k):ℝ) - (2*k:ℕ) ≤ S*Real.arctan (m:ℝ)⁻¹ ∧
    (S:ℝ)*Real.arctan (m:ℝ)⁻¹ ≤ (scaledAtan S m (2*k):ℝ) + (2*k:ℕ)+1 := by
  let f := fun i => 1/(termDen m i:ℝ)
  have hm0 : 0 < m := by omega
  have hm1 : 1 < (m:ℝ) := by exact_mod_cast hm
  have hfl : Antitone f := by
    intro i j hij
    apply one_div_le_one_div_of_le (by unfold termDen; positivity)
    exact_mod_cast (show termDen m i ≤ termDen m j by
      unfold termDen
      gcongr)
  have hser := (Real.hasSum_arctan (x:=(m:ℝ)⁻¹)
    (by rw [Real.norm_eq_abs,abs_of_pos (by positivity)]; exact inv_lt_one_of_one_lt₀ hm1)).tendsto_sum_nat
  have hs : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, (-1:ℝ)^i*f i)
      Filter.atTop (nhds (Real.arctan (m:ℝ)⁻¹)) := by
    simpa [f,termDen,one_div,mul_inv_rev,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hser
  have hLo := mul_le_mul_of_nonneg_left (hfl.alternating_series_le_tendsto hs k) (Nat.cast_nonneg (α:=ℝ) S)
  have hHi := mul_le_mul_of_nonneg_left (hfl.tendsto_le_alternating_series hs k) (Nat.cast_nonneg (α:=ℝ) S)
  rw [Finset.sum_range_succ] at hHi
  simp only [even_two,Even.mul_right,Even.neg_pow,one_pow,one_mul] at hHi
  have ht : (S:ℝ)*f (2*k) ≤ 1 := by
    change (S:ℝ)*(1/(termDen m (2*k):ℝ)) ≤ 1
    rw [mul_one_div,div_le_one (by unfold termDen; positivity)]
    exact_mod_cast tail
  have hh := abs_le.mp (atan_rounding S m hm0 (2*k))
  change _ ≤ (S:ℝ)*(∑ i ∈ Finset.range (2*k), (-1:ℝ)^i*f i) - (scaledAtan S m (2*k):ℝ) ∧ _ at hh
  constructor <;> nlinarith only [hh.1,hh.2,hLo,hHi,ht]

theorem machin_bounds (s k l : ℕ) (L U : ℤ)
    (check : s ≤ termDen 5 (2*k) ∧ s ≤ termDen 239 (2*l) ∧
      L ≤ 16*(scaledAtan s 5 (2*k)-2*k)-4*(scaledAtan s 239 (2*l)+2*l+1) ∧
      16*(scaledAtan s 5 (2*k)+2*k+1)-4*(scaledAtan s 239 (2*l)-2*l) ≤ U) :
    (L:ℝ) ≤ s*Real.pi ∧ (s:ℝ)*Real.pi ≤ U := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := check
  obtain ⟨a,b⟩ := scaled_atan_bounds s 5 k (by decide) h₁
  obtain ⟨c,d⟩ := scaled_atan_bounds s 239 l (by decide) h₂
  have e := congrArg ((s:ℝ)*·) Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  push_cast at a b c d
  have h₃' : (L:ℝ) ≤ 16*((scaledAtan s 5 (2*k):ℝ)-2*k)-4*((scaledAtan s 239 (2*l):ℝ)+2*l+1) := by exact_mod_cast h₃
  have h₄' : 16*((scaledAtan s 5 (2*k):ℝ)+2*k+1)-4*((scaledAtan s 239 (2*l):ℝ)-2*l) ≤ U := by exact_mod_cast h₄
  norm_num only [Nat.cast_ofNat] at a b c d
  constructor <;> nlinarith only [a,b,c,d,e,h₃',h₄']

end ArchimedesCount

namespace ArchimedesCount

theorem alpha_dyadic {k v : ℕ}
    (lo : (v:ℝ)*Real.log 2 ≤ (2:ℝ)^k*Real.log (5/4))
    (hi : (2:ℝ)^k*Real.log (5/4) ≤ ((v:ℝ)+1)*Real.log 2) :
    (3*(2:ℝ)^k+v)/(2*(2:ℝ)^k) ≤ α ∧ α ≤ (3*(2:ℝ)^k+v+1)/(2*(2:ℝ)^k) := by
  have h := Real.log_mul (by norm_num : (2:ℝ)^3 ≠ 0) (by norm_num : (5/4:ℝ) ≠ 0)
  rw [show (2:ℝ)^3*(5/4) = 10 by norm_num, Real.log_pow] at h
  have h4 : Real.log 4 = 2*Real.log 2 := by
    convert Real.log_pow (2:ℝ) 2 using 1 <;> norm_num
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : α*(2*Real.log 2) = 3*Real.log 2 + Real.log (5/4) := by
    rw [← h4, show α*Real.log 4 = Real.log 10 by unfold α; field_simp]
    simpa using h
  have hh := congrArg ((2:ℝ)^k * ·) he
  constructor
  · apply (div_le_iff₀ (by positivity)).2
    apply (mul_le_mul_iff_left₀ hl).mp
    nlinarith only [hh,lo]
  · apply (le_div_iff₀ (by positivity)).2
    apply (mul_le_mul_iff_left₀ hl).mp
    nlinarith only [hh,hi]

theorem intercept_dyadic {k v : ℕ}
    (lo : (v:ℝ)*Real.log 2 ≤ (2:ℝ)^k*Real.log (Real.pi/3))
    (hi : (2:ℝ)^k*Real.log (Real.pi/3) ≤ ((v:ℝ)+1)*Real.log 2) :
    3*(v:ℝ)/(2*(2:ℝ)^k) ≤ c₀ ∧ c₀ ≤ 3*((v:ℝ)+1)/(2*(2:ℝ)^k) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : Real.log 4 = 2*Real.log 2 := by convert Real.log_pow (2:ℝ) 2 using 1 <;> norm_num
  have he : c₀*(2*Real.log 2) = 3*Real.log (Real.pi/3) := by rw [← h4]; unfold c₀; field_simp
  have hh := congrArg ((2:ℝ)^k * ·) he
  constructor
  · apply (div_le_iff₀ (by positivity)).2
    apply (mul_le_mul_iff_left₀ hl).mp
    nlinarith only [hh,lo]
  · apply (le_div_iff₀ (by positivity)).2
    apply (mul_le_mul_iff_left₀ hl).mp
    nlinarith only [hh,hi]

end ArchimedesCount

namespace ArchimedesCount

open OMA.S_oeis_a244644

private theorem realPow2_6141 : (2:ℝ)^6141 = 4218940227679820148113896811085330059685306586326692973748389388558312547308426655206288727969989401826693286885794016889650759077587850651723303728407648811911901215629526857680569030658875235555291417057980147957378644573397304880593881446256797025472042762138862205014915989751542178039169489919954956570983972660846158838878338644669115543597189446814072400928765620093127214226434454195045218280028921523373454160236250496890564676304529093973256657253863031123723042921697502553633049965497703651254960774976502132495255111768206201642737421682248767013765504135283555662469901783819627587229680591203558805694199672929404058232265541484911365337122527841958416549195152039037577873728603706070854922070718487159229531251096612445298770023731539835397062472309431191862162768885431066911045891699024805551280501612883827442309502890135876477700340891292757795036586774614378844184446380898452697209716751996382660783280097000024970182433930617557911636706650262341169707358391875504013824934413452292053648477779916857954583607542189509503127975940541109895267768725644266022437925673838874296722937743526466340357544979718761291909076980988480890508642649916840282756941797212381797671357667167183946818558592999082559471878571535033499266963124229419497211930329429118274195227627136217078422383891435491335566577869049862214436418117777021243067601418328511177732960492240057124609169238598152573840314823238638325726441514654867709918323498016545869736419722719974402504322646684184965779462540191186942472055086580569785558668608833881999498400382841315659549503370364589794828730690069561894064199733865997848221834366220634060643710307849301115765908452007577990421354919882304355826312691519277641203008291962283256371985349019494375744307512427484642343249056692800249208396061771030715262100134474288624040948576190030556649647767552 := by
  exact_mod_cast (by decide +kernel : (2:ℕ)^6141 = 4218940227679820148113896811085330059685306586326692973748389388558312547308426655206288727969989401826693286885794016889650759077587850651723303728407648811911901215629526857680569030658875235555291417057980147957378644573397304880593881446256797025472042762138862205014915989751542178039169489919954956570983972660846158838878338644669115543597189446814072400928765620093127214226434454195045218280028921523373454160236250496890564676304529093973256657253863031123723042921697502553633049965497703651254960774976502132495255111768206201642737421682248767013765504135283555662469901783819627587229680591203558805694199672929404058232265541484911365337122527841958416549195152039037577873728603706070854922070718487159229531251096612445298770023731539835397062472309431191862162768885431066911045891699024805551280501612883827442309502890135876477700340891292757795036586774614378844184446380898452697209716751996382660783280097000024970182433930617557911636706650262341169707358391875504013824934413452292053648477779916857954583607542189509503127975940541109895267768725644266022437925673838874296722937743526466340357544979718761291909076980988480890508642649916840282756941797212381797671357667167183946818558592999082559471878571535033499266963124229419497211930329429118274195227627136217078422383891435491335566577869049862214436418117777021243067601418328511177732960492240057124609169238598152573840314823238638325726441514654867709918323498016545869736419722719974402504322646684184965779462540191186942472055086580569785558668608833881999498400382841315659549503370364589794828730690069561894064199733865997848221834366220634060643710307849301115765908452007577990421354919882304355826312691519277641203008291962283256371985349019494375744307512427484642343249056692800249208396061771030715262100134474288624040948576190030556649647767552)

private theorem realPow2_6143 : (2:ℝ)^6143 = 16875760910719280592455587244341320238741226345306771894993557554233250189233706620825154911879957607306773147543176067558603036310351402606893214913630595247647604862518107430722276122635500942221165668231920591829514578293589219522375525785027188101888171048555448820059663959006168712156677959679819826283935890643384635355513354578676462174388757787256289603715062480372508856905737816780180873120115686093493816640945001987562258705218116375893026629015452124494892171686790010214532199861990814605019843099906008529981020447072824806570949686728995068055062016541134222649879607135278510348918722364814235222776798691717616232929062165939645461348490111367833666196780608156150311494914414824283419688282873948636918125004386449781195080094926159341588249889237724767448651075541724267644183566796099222205122006451535309769238011560543505910801363565171031180146347098457515376737785523593810788838867007985530643133120388000099880729735722470231646546826601049364678829433567502016055299737653809168214593911119667431818334430168758038012511903762164439581071074902577064089751702695355497186891750974105865361430179918875045167636307923953923562034570599667361131027767188849527190685430668668735787274234371996330237887514286140133997067852496917677988847721317716473096780910508544868313689535565741965342266311476199448857745672471108084972270405673314044710931841968960228498436676954392610295361259292954553302905766058619470839673293992066183478945678890879897610017290586736739863117850160764747769888220346322279142234674435335527997993601531365262638198013481458359179314922760278247576256798935463991392887337464882536242574841231397204463063633808030311961685419679529217423305250766077110564812033167849133025487941396077977502977230049709938569372996226771200996833584247084122861048400537897154496163794304760122226598591070208 := by
  exact_mod_cast (by decide +kernel : (2:ℕ)^6143 = 16875760910719280592455587244341320238741226345306771894993557554233250189233706620825154911879957607306773147543176067558603036310351402606893214913630595247647604862518107430722276122635500942221165668231920591829514578293589219522375525785027188101888171048555448820059663959006168712156677959679819826283935890643384635355513354578676462174388757787256289603715062480372508856905737816780180873120115686093493816640945001987562258705218116375893026629015452124494892171686790010214532199861990814605019843099906008529981020447072824806570949686728995068055062016541134222649879607135278510348918722364814235222776798691717616232929062165939645461348490111367833666196780608156150311494914414824283419688282873948636918125004386449781195080094926159341588249889237724767448651075541724267644183566796099222205122006451535309769238011560543505910801363565171031180146347098457515376737785523593810788838867007985530643133120388000099880729735722470231646546826601049364678829433567502016055299737653809168214593911119667431818334430168758038012511903762164439581071074902577064089751702695355497186891750974105865361430179918875045167636307923953923562034570599667361131027767188849527190685430668668735787274234371996330237887514286140133997067852496917677988847721317716473096780910508544868313689535565741965342266311476199448857745672471108084972270405673314044710931841968960228498436676954392610295361259292954553302905766058619470839673293992066183478945678890879897610017290586736739863117850160764747769888220346322279142234674435335527997993601531365262638198013481458359179314922760278247576256798935463991392887337464882536242574841231397204463063633808030311961685419679529217423305250766077110564812033167849133025487941396077977502977230049709938569372996226771200996833584247084122861048400537897154496163794304760122226598591070208)

private theorem realPow2_6063 : (2:ℝ)^6063 = 13959302247427214698808025395487995643673121116653256228781477497961523623928855818793459583278414686866479110116305319728588327592225267188364019293023177112115723506582482691713996770858642043284731810950164865736110000619350990668602075887115933354314478535505667936375428183872880105118108298500512684659715332701123561444945412610368597495925389924406556266597967502579372095117317680033834901249434328336244287147343856396532004445245733381487097284504236080392107282897171787925130271625269703503427196646813601012667430759398180074354436421029485858945721134735502679214597301020870381859868557539264927531151012026841707296987740744227854221583106081025759795176373243336314162638414198142845893093237331115124286145088180974263727225373209560815475294842030123820902640328188032345234527076769138867487066386057671609987262255096365055534627727910679995924288457139930086665853422747657140308811488591864619423344191529883368002681574900533337188781825138839126327656926222540811879377257915085653554172904343415672293031106378431758305946749046408880256722555537980394815359948584411932546078369880542950886241390147181257853357297725715991667602252610722750985020703630359652651161299773584948057166813392274702227336369313619102203646217950825930820611860248490739475613111655415303785005265105542880376778180132049622582350599862054823501074649770505329549465077500374193077443613935573227806054637298997085661370225662214663452984712791571291143596668864656710207924922948406861041267335324421309297539394511615255978416055972156130021138687910877401051092959396879753614839919242071143971127901650486411845043422286612433775256863816977139590505094723117844852446826782526683047471837957058413263379810827634969556012023921655699409589166698327191716604249162700020315645485352957681661780817617355907748855808 := by
  exact_mod_cast (by decide +kernel : (2:ℕ)^6063 = 13959302247427214698808025395487995643673121116653256228781477497961523623928855818793459583278414686866479110116305319728588327592225267188364019293023177112115723506582482691713996770858642043284731810950164865736110000619350990668602075887115933354314478535505667936375428183872880105118108298500512684659715332701123561444945412610368597495925389924406556266597967502579372095117317680033834901249434328336244287147343856396532004445245733381487097284504236080392107282897171787925130271625269703503427196646813601012667430759398180074354436421029485858945721134735502679214597301020870381859868557539264927531151012026841707296987740744227854221583106081025759795176373243336314162638414198142845893093237331115124286145088180974263727225373209560815475294842030123820902640328188032345234527076769138867487066386057671609987262255096365055534627727910679995924288457139930086665853422747657140308811488591864619423344191529883368002681574900533337188781825138839126327656926222540811879377257915085653554172904343415672293031106378431758305946749046408880256722555537980394815359948584411932546078369880542950886241390147181257853357297725715991667602252610722750985020703630359652651161299773584948057166813392274702227336369313619102203646217950825930820611860248490739475613111655415303785005265105542880376778180132049622582350599862054823501074649770505329549465077500374193077443613935573227806054637298997085661370225662214663452984712791571291143596668864656710207924922948406861041267335324421309297539394511615255978416055972156130021138687910877401051092959396879753614839919242071143971127901650486411845043422286612433775256863816977139590505094723117844852446826782526683047471837957058413263379810827634969556012023921655699409589166698327191716604249162700020315645485352957681661780817617355907748855808)

private theorem realPow2_3057 : (2:ℝ)^3057 = 177295104839171083461288529458757762777312474864590308736007267831030387298495795463175538468417920143167912529143692548949906298661500461476528493413910900910403797598463149989137263518952991552741844659638727184897756364136477808470965099163254464488562279633934628074439262443178618761255227953464523661288245957017632593271068773808650518806380998792973335037698500048131945927015037188140569230699888127021967479443539886501148795533850664271012734713986319666492741046129956258860045157629011449251084619293588568409393669151268311068584006782072319257088409266846109271757767637887715992340673266421158701936684749264473625593789516709797329087961169904981882635475292429810067506625083959214291020566375344714097031759603921272817549606855405144983616786030114143679897818543472149538422909530197565036834024276091585536408804648320011026486878190819068641327305692129850966443065778897550708445956662428667215872 := by
  exact_mod_cast (by decide +kernel : (2:ℕ)^3057 = 177295104839171083461288529458757762777312474864590308736007267831030387298495795463175538468417920143167912529143692548949906298661500461476528493413910900910403797598463149989137263518952991552741844659638727184897756364136477808470965099163254464488562279633934628074439262443178618761255227953464523661288245957017632593271068773808650518806380998792973335037698500048131945927015037188140569230699888127021967479443539886501148795533850664271012734713986319666492741046129956258860045157629011449251084619293588568409393669151268311068584006782072319257088409266846109271757767637887715992340673266421158701936684749264473625593789516709797329087961169904981882635475292429810067506625083959214291020566375344714097031759603921272817549606855405144983616786030114143679897818543472149538422909530197565036834024276091585536408804648320011026486878190819068641327305692129850966443065778897550708445956662428667215872)

private theorem realPow10_1000 : (10:ℝ)^1000 = 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  exact_mod_cast (by decide +kernel : (10:ℕ)^1000 = 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

private theorem realPow10_900 : (10:ℝ)^900 = 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  exact_mod_cast (by decide +kernel : (10:ℕ)^900 = 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)



set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem piScaled900 :
    (673358381987543799095906823096396157043443250687511858251595816964004817322647658395422182089295694031080568983875887661953068277118227327607872692437530611589655596117484540492692206681459727202554126141883269720667931895588474085464177247847386322908023284779622037881439716018561453681716369527668385144445962660490015892741927445882076027279408904947954180286526705966658016535785089396151529773896749851884064975570034135329597557284365387271153662802379659885973879155546516637077559725227573627713244278215944249164621259371188299057792972015525811815091114531410250996804502296110142849923165809827952353514664134490252784727161706077009344855392453532309558920190844296560808407155077679196688981201320899781968321666354541850526607340337755067691827004201740259967962270287990661510174895567072898918680795831468577818877743836216934524796363184269905460335179154184617124504103186409736795975101119038694442973833991413329141122393224:ℝ) ≤ (2:ℝ)^3137 * Real.pi ∧
    (2:ℝ)^3137 * Real.pi ≤ 673358381987543799095906823096396157043443250687511858251595816964004817322647658395422182089295694031080568983875887661953068277118227327607872692437530611589655596117484540492692206681459727202554126141883269720667931895588474085464177247847386322908023284779622037881439716018561453681716369527668385144445962660490015892741927445882076027279408904947954180286526705966658016535785089396151529773896749851884064975570034135329597557284365387271153662802379659885973879155546516637077559725227573627713244278215944249164621259371188299057792972015525811815091114531410250996804502296110142849923165809827952353514664134490252784727161706077009344855392453532309558920190844296560808407155077679196688981201320899781968321666354541850526607340337755067691827004201740259967962270287990661510174895567072898918680795831468577818877743836216934524796363184269905460335179154184617124504103186409736795975101119038694442973833991413329141122416396 := by
  exact_mod_cast machin_bounds (2^3137) 337 99 673358381987543799095906823096396157043443250687511858251595816964004817322647658395422182089295694031080568983875887661953068277118227327607872692437530611589655596117484540492692206681459727202554126141883269720667931895588474085464177247847386322908023284779622037881439716018561453681716369527668385144445962660490015892741927445882076027279408904947954180286526705966658016535785089396151529773896749851884064975570034135329597557284365387271153662802379659885973879155546516637077559725227573627713244278215944249164621259371188299057792972015525811815091114531410250996804502296110142849923165809827952353514664134490252784727161706077009344855392453532309558920190844296560808407155077679196688981201320899781968321666354541850526607340337755067691827004201740259967962270287990661510174895567072898918680795831468577818877743836216934524796363184269905460335179154184617124504103186409736795975101119038694442973833991413329141122393224 673358381987543799095906823096396157043443250687511858251595816964004817322647658395422182089295694031080568983875887661953068277118227327607872692437530611589655596117484540492692206681459727202554126141883269720667931895588474085464177247847386322908023284779622037881439716018561453681716369527668385144445962660490015892741927445882076027279408904947954180286526705966658016535785089396151529773896749851884064975570034135329597557284365387271153662802379659885973879155546516637077559725227573627713244278215944249164621259371188299057792972015525811815091114531410250996804502296110142849923165809827952353514664134490252784727161706077009344855392453532309558920190844296560808407155077679196688981201320899781968321666354541850526607340337755067691827004201740259967962270287990661510174895567072898918680795831468577818877743836216934524796363184269905460335179154184617124504103186409736795975101119038694442973833991413329141122416396 (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem alphaBits900 :
    (3*(2:ℝ)^6063+4493891578471118848624491602331049752369570417135371223351653341422222331098072562202577173164122181026859517459610290711472007415984981741807554154908355901762015841820448539542880600089841974492782355181086693301970685715114149828935308691351329494536350587050637615682519307575996846597840744130558924989355964427569587562046790378982055892992161979899211290423499997724659198070766269817843880656379881043107142453479334694325835247706225438698480479109834714569862575005305789549433646312720111041414676510199476407382171202592482887286873370007313580905975155689372515798776542153230928878903679809357942736185499542142519434806381297001036767133439681033079885677960949530293463317550962571920898211175754648236661263599181621924487278312079551201118624216712976071900821133035507617213115406070001568322081483287318292442282602837858463960043292991225156126235241630563370353945133278643308789705735682575847070023640085289380804829682466118618483789678678130915571830548639129719458512839185647190712164923430969874860689040923607257434813260181707770671713789562828672772353583199563057629732916274201735029935311332248199133066972920592826702235998117898073148694931147553335822639604884484673745746186949977923527941052927521587225901737715101949295726150795227290393064383882429297920820672685830360251671416432927251474040346085634919903707076732392089830574915139784532854567774980741515113275307986369762106184568222180873832925592531346452875953963278873801206837546492333351200596182926100027510326683372804899073919144001120569384927124558489612126349986665414591467745954357719102200155979295827165991085140979724435579979440428021039224858079517610958095131313907303504387785723817024733358885232765134355353305996967731500879165522716607326930582145233555752788853420003154549654154165097525894728107270)/(2*2^6063) ≤ α ∧
    α ≤ (3*(2:ℝ)^6063+4493891578471118848624491602331049752369570417135371223351653341422222331098072562202577173164122181026859517459610290711472007415984981741807554154908355901762015841820448539542880600089841974492782355181086693301970685715114149828935308691351329494536350587050637615682519307575996846597840744130558924989355964427569587562046790378982055892992161979899211290423499997724659198070766269817843880656379881043107142453479334694325835247706225438698480479109834714569862575005305789549433646312720111041414676510199476407382171202592482887286873370007313580905975155689372515798776542153230928878903679809357942736185499542142519434806381297001036767133439681033079885677960949530293463317550962571920898211175754648236661263599181621924487278312079551201118624216712976071900821133035507617213115406070001568322081483287318292442282602837858463960043292991225156126235241630563370353945133278643308789705735682575847070023640085289380804829682466118618483789678678130915571830548639129719458512839185647190712164923430969874860689040923607257434813260181707770671713789562828672772353583199563057629732916274201735029935311332248199133066972920592826702235998117898073148694931147553335822639604884484673745746186949977923527941052927521587225901737715101949295726150795227290393064383882429297920820672685830360251671416432927251474040346085634919903707076732392089830574915139784532854567774980741515113275307986369762106184568222180873832925592531346452875953963278873801206837546492333351200596182926100027510326683372804899073919144001120569384927124558489612126349986665414591467745954357719102200155979295827165991085140979724435579979440428021039224858079517610958095131313907303504387785723817024733358885232765134355353305996967731500879165522716607326930582145233555752788853420003154549654154165097525894728107270+1)/(2*2^6063) := by
  have h := logRun_bounds (M := 2^6143) (L := 5*2^6141) (U := 5*2^6141) (k := 6063)
    (v := 4493891578471118848624491602331049752369570417135371223351653341422222331098072562202577173164122181026859517459610290711472007415984981741807554154908355901762015841820448539542880600089841974492782355181086693301970685715114149828935308691351329494536350587050637615682519307575996846597840744130558924989355964427569587562046790378982055892992161979899211290423499997724659198070766269817843880656379881043107142453479334694325835247706225438698480479109834714569862575005305789549433646312720111041414676510199476407382171202592482887286873370007313580905975155689372515798776542153230928878903679809357942736185499542142519434806381297001036767133439681033079885677960949530293463317550962571920898211175754648236661263599181621924487278312079551201118624216712976071900821133035507617213115406070001568322081483287318292442282602837858463960043292991225156126235241630563370353945133278643308789705735682575847070023640085289380804829682466118618483789678678130915571830548639129719458512839185647190712164923430969874860689040923607257434813260181707770671713789562828672772353583199563057629732916274201735029935311332248199133066972920592826702235998117898073148694931147553335822639604884484673745746186949977923527941052927521587225901737715101949295726150795227290393064383882429297920820672685830360251671416432927251474040346085634919903707076732392089830574915139784532854567774980741515113275307986369762106184568222180873832925592531346452875953963278873801206837546492333351200596182926100027510326683372804899073919144001120569384927124558489612126349986665414591467745954357719102200155979295827165991085140979724435579979440428021039224858079517610958095131313907303504387785723817024733358885232765134355353305996967731500879165522716607326930582145233555752788853420003154549654154165097525894728107270) (x := 5/4) (by positivity) (by norm_num)
    (by push_cast; norm_num [realPow2_6141,realPow2_6143])
    (by push_cast; norm_num [realPow2_6141,realPow2_6143]) (by decide +kernel)
  exact alpha_dyadic h.1 h.2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem interceptBits900 :
    3*(11796086684767863554878952109879625278392846261461214152832939132226107850546640631069877922319905576307306612874326340922244432135777607620397728008307696414506895151303091361138149361123877618276992743997247897618481261023179688904264519479678137980849699547653824187825022342122858936114097083549811144012095408309866222452665090271146782017533915642429671989515427326665268159990721344418579552433698854915240613189266642499590754124835357476113060610731897013339897117064173431058401371264036093200156576940518677227283866382266519882930372838978806592494181365536747759337089600016702208558654817934721065456681618213392074928393025163294110397528690509834449636940054605630254301922467771502244056481149013139116234561244189316814668589722546436866317948985739418043528575890566049054282542489445977804456063808901405748086002743727997848354212278739221233768437583161758615402179279155882093943974217090337917035:ℝ)/(2*2^3057) ≤ c₀ ∧ c₀ ≤ 3*((11796086684767863554878952109879625278392846261461214152832939132226107850546640631069877922319905576307306612874326340922244432135777607620397728008307696414506895151303091361138149361123877618276992743997247897618481261023179688904264519479678137980849699547653824187825022342122858936114097083549811144012095408309866222452665090271146782017533915642429671989515427326665268159990721344418579552433698854915240613189266642499590754124835357476113060610731897013339897117064173431058401371264036093200156576940518677227283866382266519882930372838978806592494181365536747759337089600016702208558654817934721065456681618213392074928393025163294110397528690509834449636940054605630254301922467771502244056481149013139116234561244189316814668589722546436866317948985739418043528575890566049054282542489445977804456063808901405748086002743727997848354212278739221233768437583161758615402179279155882093943974217090337917035:ℝ)+1)/(2*2^3057) := by
  have h := logRun_bounds (M := 3*2^3137) (L := 673358381987543799095906823096396157043443250687511858251595816964004817322647658395422182089295694031080568983875887661953068277118227327607872692437530611589655596117484540492692206681459727202554126141883269720667931895588474085464177247847386322908023284779622037881439716018561453681716369527668385144445962660490015892741927445882076027279408904947954180286526705966658016535785089396151529773896749851884064975570034135329597557284365387271153662802379659885973879155546516637077559725227573627713244278215944249164621259371188299057792972015525811815091114531410250996804502296110142849923165809827952353514664134490252784727161706077009344855392453532309558920190844296560808407155077679196688981201320899781968321666354541850526607340337755067691827004201740259967962270287990661510174895567072898918680795831468577818877743836216934524796363184269905460335179154184617124504103186409736795975101119038694442973833991413329141122393224) (U := 673358381987543799095906823096396157043443250687511858251595816964004817322647658395422182089295694031080568983875887661953068277118227327607872692437530611589655596117484540492692206681459727202554126141883269720667931895588474085464177247847386322908023284779622037881439716018561453681716369527668385144445962660490015892741927445882076027279408904947954180286526705966658016535785089396151529773896749851884064975570034135329597557284365387271153662802379659885973879155546516637077559725227573627713244278215944249164621259371188299057792972015525811815091114531410250996804502296110142849923165809827952353514664134490252784727161706077009344855392453532309558920190844296560808407155077679196688981201320899781968321666354541850526607340337755067691827004201740259967962270287990661510174895567072898918680795831468577818877743836216934524796363184269905460335179154184617124504103186409736795975101119038694442973833991413329141122416396) (k := 3057)
    (v := 11796086684767863554878952109879625278392846261461214152832939132226107850546640631069877922319905576307306612874326340922244432135777607620397728008307696414506895151303091361138149361123877618276992743997247897618481261023179688904264519479678137980849699547653824187825022342122858936114097083549811144012095408309866222452665090271146782017533915642429671989515427326665268159990721344418579552433698854915240613189266642499590754124835357476113060610731897013339897117064173431058401371264036093200156576940518677227283866382266519882930372838978806592494181365536747759337089600016702208558654817934721065456681618213392074928393025163294110397528690509834449636940054605630254301922467771502244056481149013139116234561244189316814668589722546436866317948985739418043528575890566049054282542489445977804456063808901405748086002743727997848354212278739221233768437583161758615402179279155882093943974217090337917035) (x := Real.pi/3) (by positivity) (by positivity)
    (by push_cast; linarith [piScaled900.1])
    (by push_cast; linarith [piScaled900.2])
    (by decide +kernel)
  exact intercept_dyadic h.1 h.2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floor_through_ten_pow_900 (n : ℕ) (hn : n ≤ 10^900) : a n = K n := by
  by_cases hs : n < 1000
  · exact small_prefix n (by omega)
  obtain ⟨al,au⟩ := alphaBits900
  obtain ⟨cl,cu⟩ := interceptBits900
  rw [realPow2_6063] at al au
  rw [realPow2_3057] at cl cu
  apply block_of_approx 1000 (10^900) 231251400851629899177000447379779190670295037176267542950976191361961547193158489874503969727001366462309311305567586790826247126768242469374265044212954707137939382830395018159730892247879029478932413327255438030808611682696897817957120849167760317649969970394161303323543318463256371587455449865272602384269254692333666033904487686257017901939044817125712354316140535169948310110362599513314636481756454142506843525741967506585566556867974925029373878911213531468819076085990846785009405187549775223766988181075039829218967015654136846986119478567219903302990657400615656346834080865809713728160324015996118660226593376382933818370868842389655610048519754596999262474087715267022337228038920346368975020344464137435110904287723921339915728494373743314399398054847781054360375705569926704224502183033775638535309146975988300767834703739998533426374410588958668872321526393012176941065729192700180717191 384100262735544336887233979084173238857014507033375218823026977924983284811253967772289292909472556005853151044736539184003705499603175879918170172543575933543090362116157678140896127835100568249370749753716987104721760495006170345616757299256306004397754661616501347161334760809729683048421603913292466613506235566079188904094961140656636787846445821206302730237824326388516570742614119382948697160245230929738655324210844535336214210320197683637051026425771245910011868895615019862922241788117701846926305487565607487164948303089300134936451966923262913313712196241238578365365832846552102394038155744884424018701609225064858173448944828563380702051224166732044973415170889604331986897054232253986541802013020483103448066321351802442796029404104618207995670776590481948731253096950238510103666713905004869566056820203312123346555416734703517847043017259250203455626924241667625435967299983264878555271 23078992278672951388840543373651473709944477160646880879842930764483125881930806623623482701660299333890624060903604253564549809331870260116029211658053567183858156617828628163486954042736672902274835647110987346536651661295333283600321526241414715622394577507613359935371847985254234470215849219503782682449831961350164415948708138211827693968831849567371720639998887520200154637358744562704641596790289104373381053104558177035236404318754554242208293178255169833802648552545506065287437634413383199899214025084354412897798047865090958993692927472198277870850003816098310007545914974867229355611007809744710577288309720163909151775333347660651284801387619657994270125056329395757523087697177571147001586397068541687744104749885353253954922239710051652987505674846852876509973104433128044515434506737907717575760195115127649053050569832557522542209198379655641635379997021225583098691099648697791767787
    (1/(100*10^900)) (1/20) (by positivity) _ _ _ _ n (by omega) hn
  · apply abs_le.mpr
    norm_num only [Int.cast_ofNat, Nat.cast_ofNat, realPow10_900]
    constructor
    · have h := mul_le_mul_of_nonneg_left al (by positivity : (0:ℝ) ≤ 231251400851629899177000447379779190670295037176267542950976191361961547193158489874503969727001366462309311305567586790826247126768242469374265044212954707137939382830395018159730892247879029478932413327255438030808611682696897817957120849167760317649969970394161303323543318463256371587455449865272602384269254692333666033904487686257017901939044817125712354316140535169948310110362599513314636481756454142506843525741967506585566556867974925029373878911213531468819076085990846785009405187549775223766988181075039829218967015654136846986119478567219903302990657400615656346834080865809713728160324015996118660226593376382933818370868842389655610048519754596999262474087715267022337228038920346368975020344464137435110904287723921339915728494373743314399398054847781054360375705569926704224502183033775638535309146975988300767834703739998533426374410588958668872321526393012176941065729192700180717191)
      linarith only [h]
    · have h := mul_le_mul_of_nonneg_left au (by positivity : (0:ℝ) ≤ 231251400851629899177000447379779190670295037176267542950976191361961547193158489874503969727001366462309311305567586790826247126768242469374265044212954707137939382830395018159730892247879029478932413327255438030808611682696897817957120849167760317649969970394161303323543318463256371587455449865272602384269254692333666033904487686257017901939044817125712354316140535169948310110362599513314636481756454142506843525741967506585566556867974925029373878911213531468819076085990846785009405187549775223766988181075039829218967015654136846986119478567219903302990657400615656346834080865809713728160324015996118660226593376382933818370868842389655610048519754596999262474087715267022337228038920346368975020344464137435110904287723921339915728494373743314399398054847781054360375705569926704224502183033775638535309146975988300767834703739998533426374410588958668872321526393012176941065729192700180717191)
      linarith only [h]
  · have h := mul_le_mul_of_nonneg_left cl (by positivity : (0:ℝ) ≤ 231251400851629899177000447379779190670295037176267542950976191361961547193158489874503969727001366462309311305567586790826247126768242469374265044212954707137939382830395018159730892247879029478932413327255438030808611682696897817957120849167760317649969970394161303323543318463256371587455449865272602384269254692333666033904487686257017901939044817125712354316140535169948310110362599513314636481756454142506843525741967506585566556867974925029373878911213531468819076085990846785009405187549775223766988181075039829218967015654136846986119478567219903302990657400615656346834080865809713728160324015996118660226593376382933818370868842389655610048519754596999262474087715267022337228038920346368975020344464137435110904287723921339915728494373743314399398054847781054360375705569926704224502183033775638535309146975988300767834703739998533426374410588958668872321526393012176941065729192700180717191)
    norm_num only [Int.cast_ofNat, Nat.cast_ofNat, realPow10_900]
    linarith only [h]
  · have h := mul_le_mul_of_nonneg_left cu (by positivity : (0:ℝ) ≤ 231251400851629899177000447379779190670295037176267542950976191361961547193158489874503969727001366462309311305567586790826247126768242469374265044212954707137939382830395018159730892247879029478932413327255438030808611682696897817957120849167760317649969970394161303323543318463256371587455449865272602384269254692333666033904487686257017901939044817125712354316140535169948310110362599513314636481756454142506843525741967506585566556867974925029373878911213531468819076085990846785009405187549775223766988181075039829218967015654136846986119478567219903302990657400615656346834080865809713728160324015996118660226593376382933818370868842389655610048519754596999262474087715267022337228038920346368975020344464137435110904287723921339915728494373743314399398054847781054360375705569926704224502183033775638535309146975988300767834703739998533426374410588958668872321526393012176941065729192700180717191)
    norm_num only [Int.cast_ofNat, Nat.cast_ofNat, realPow10_900]
    linarith only [h]
  · push_cast
    norm_num [realPow10_900, realPow10_1000]

end ArchimedesCount

namespace ArchimedesCount
open OMA.S_oeis_a244644

theorem one_le_alpha : 1 ≤ α := by
  apply (le_div_iff₀ (Real.log_pos (by norm_num))).2
  simpa using Real.log_le_log (by norm_num : (0:ℝ)<4) (by norm_num : (4:ℝ) ≤ 10)

theorem le_index (n : ℕ) : n ≤ K n := by
  apply (Nat.le_floor_iff (phase_nonneg n)).mpr
  nlinarith [mul_le_mul_of_nonneg_left one_le_alpha (Nat.cast_nonneg (α:=ℝ) n),intercept_pos]

theorem index_add_lower (n d : ℕ) : K n+d ≤ K (n+d) := by
  apply (Nat.le_floor_iff (phase_nonneg (n+d))).mpr
  push_cast
  have h : (K n:ℝ) ≤ (n:ℝ)*α+c₀ := Nat.floor_le (phase_nonneg n)
  nlinarith [mul_le_mul_of_nonneg_left one_le_alpha (Nat.cast_nonneg (α:=ℝ) d)]

noncomputable def mExp (n : ℕ) := 2*K n - n
theorem mExp_add (n : ℕ) : mExp n+n = 2*K n := by
  unfold mExp; have := le_index n; omega
theorem mExp_mono : Monotone mExp := by
  intro n m h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have := index_add_lower n d
  unfold mExp; omega

theorem power_factor (n : ℕ) : (4:ℝ)^(K n) = 2^(mExp n)*(2:ℝ)^n := by
  rw [← pow_add, mExp_add, pow_mul]; norm_num

theorem smooth_window {n : ℕ} (he : a n ≠ K n) :
    0 < (2:ℝ)^(mExp n)-A*5^n ∧ (2:ℝ)^(mExp n)-A*5^n < 1/(9*2^n) := by
  have h := exceptional_window he
  have hu := h.2.trans (margin_lt (K n))
  have hf : (4:ℝ)^(K n)-A*10^n = ((2:ℝ)^(mExp n)-A*5^n)*2^n := by
    rw [power_factor,show (10:ℝ) = 5*2 by norm_num,mul_pow]; ring
  rw [hf] at hu
  have hlo := hf ▸ h.1
  have ht : 0 < (2:ℝ)^n := by positivity
  constructor
  · exact (mul_pos_iff_of_pos_right ht).mp hlo
  · apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [hu]

theorem transition_necessary (h : type_of% @OMA.S_oeis_a244644.main)
    (n k : ℕ) (hk : A*10^n < (4:ℝ)^k) : b < (4:ℝ)^k - A*10^n := by
  have hg := main_iff_all_good.mp h n
  have hle : K n ≤ k := by
    by_contra! hh
    have hpow := pow_le_pow_right₀ (by norm_num : 1 ≤ (4:ℝ)) (show k+1 ≤ K n by omega)
    rw [pow_succ] at hpow
    linarith [(bracket n).1]
  linarith [gap_of_good hg, pow_le_pow_right₀ (by norm_num : 1 ≤ (4:ℝ)) hle]

end ArchimedesCount

namespace ArchimedesCount
open OMA.S_oeis_a244644

noncomputable def theta (i r : ℕ) : ℝ :=
  Real.pi/3 * ((5:ℝ)^i/(2:ℝ)^r)^(1/3:ℝ)

theorem theta_cube (i r : ℕ) :
    (theta i r)^3 = (Real.pi/3)^3 * (5:ℝ)^i/2^r := by
  have hb : 0 ≤ (5:ℝ)^i / 2^r := by positivity
  rw [theta,mul_pow]
  have h : ((((5:ℝ)^i)/2^r)^(1/3:ℝ))^((3:ℕ):ℝ) = ((5:ℝ)^i)/2^r := by
    rw [← Real.rpow_mul hb]
    norm_num
  rw [← Real.rpow_natCast ((((5:ℝ)^i)/2^r)^(1/3:ℝ)) 3,h]; ring

theorem theta_half {i r : ℕ} (hr : r < 3) : 1/2 < theta i r := by
  have hr' : (2:ℝ)^r ≤ (2:ℝ)^2 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hi := one_le_pow₀ (by norm_num : 1 ≤ (5:ℝ)) (n := i)
  have hp : (1:ℝ)^3 < (Real.pi/3)^3 := by gcongr; linarith [Real.pi_gt_three]
  have hpos : 0 ≤ theta i r := by unfold theta; positivity
  have hp' := mul_lt_mul_of_pos_right hp (by positivity : 0 < (5:ℝ)^i)
  have h : (1/2:ℝ)^3 < (theta i r)^3 := by
    rw [theta_cube]
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith
  exact lt_of_not_ge fun hn => h.not_ge (pow_le_pow_left₀ hpos hn 3)

theorem exceptional_approx {n : ℕ} (he : a n ≠ K n) :
    let h := n/3
    let j := (mExp n+2)/3
    let θ := theta (n%3) ((mExp n+2)%3)
    let x := (2:ℝ)^j/(5:ℝ)^h
    0 < x-θ ∧ x-θ < 1/((5:ℝ)^h)^4 := by
  let h := n/3
  let i := n%3
  let j := (mExp n+2)/3
  let r := (mExp n+2)%3
  let P := (2:ℝ)^j
  let Q := (5:ℝ)^h
  let x := P/Q
  let θ := theta i r
  change 0 < x-θ ∧ x-θ < 1/Q^4
  have hn : 3*h+i = n := by dsimp [h,i]; omega
  have hm : 3*j+r = mExp n+2 := by dsimp [j,r]; omega
  have hq : 0 < Q := by dsimp [Q]; positivity
  have hx : 0 < x := by dsimp [x,P]; positivity
  have ht : 1/2 < θ := theta_half (Nat.mod_lt _ (by decide))
  have hp : P^3*(2:ℝ)^r = 4*(2:ℝ)^(mExp n) := by
    dsimp [P]; rw [← pow_mul, ← pow_add, Nat.mul_comm j 3, hm,pow_add]; ring
  have h5 : Q^3*(5:ℝ)^i = (5:ℝ)^n := by
    dsimp [Q]; rw [← pow_mul,← pow_add,Nat.mul_comm h 3,hn]
  have hid : (x^3-θ^3)*(Q^3*2^r) = 4*((2:ℝ)^(mExp n)-A*5^n) := by
    dsimp only [x,θ]
    rw [theta_cube,div_pow]
    have hc : (Real.pi/3)^3 = 4*A := by unfold A; ring
    rw [hc,mul_sub,←hp,←h5]
    field_simp
    <;> ring
  have hwin := smooth_window he
  have hd : 0 < Q^3*(2:ℝ)^r := by positivity
  have hcube : 0 < x^3-θ^3 := (mul_pos_iff_of_pos_right hd).mp (hid ▸ (mul_pos (by norm_num) hwin.1))
  have hxt : θ < x := lt_of_not_ge fun hh => (sub_pos.mp hcube).not_ge (pow_le_pow_left₀ hx.le hh 3)
  have hfac : (3/4:ℝ) < x^2+x*θ+θ^2 := by
    have hsq : (1/2:ℝ)^2 < θ^2 := by gcongr
    nlinarith [sq_nonneg (x-θ),mul_pos (sub_pos.mpr hxt) (by linarith : 0 < θ)]
  have hs : (x-θ)*(3/4) < x^3-θ^3 := by
    nlinarith only [mul_lt_mul_of_pos_left hfac (sub_pos.mpr hxt)]
  have hupper : 9*((2:ℝ)^n)*(x^3-θ^3)*(Q^3*2^r) < 4 := by
    have hu := (lt_div_iff₀ (by positivity)).mp hwin.2
    have h := congrArg ((9*(2:ℝ)^n)*·) hid
    nlinarith only [hu,h]
  have hqle : Q ≤ (2:ℝ)^n := calc
    (5:ℝ)^h ≤ ((2:ℝ)^3)^h := by gcongr <;> norm_num
    _ = (2:ℝ)^(3*h) := (pow_mul ..).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
  have hsmall : (x^3-θ^3)*Q^4*9 < 4 := calc
    _ = 9*Q*(x^3-θ^3)*(Q^3*1) := by ring
    _ ≤ 9*(2:ℝ)^n*(x^3-θ^3)*(Q^3*2^r) := by gcongr
    _ < 4 := hupper
  refine ⟨sub_pos.mpr hxt,(lt_div_iff₀ (by positivity)).mpr ?_⟩
  nlinarith only [hsmall,mul_lt_mul_of_pos_right hs (by positivity : 0 < Q^4)]

end ArchimedesCount

namespace ArchimedesCount
open OMA.S_oeis_a244644

private theorem fraction_den (j h : ℕ) : ((2:ℚ)^j/5^h).den = 5^h := by
  have hh : (0:ℤ) < 5^h := by positivity
  have hc : Nat.Coprime (2^j) (5^h) := ((by decide : Nat.Coprime 2 5).pow_left j).pow_right h
  have hcop : Nat.Coprime ((2:ℤ)^j).natAbs ((5:ℤ)^h).natAbs := by simpa using hc
  have e := Rat.den_div_eq_of_coprime hh hcop
  push_cast at e
  exact_mod_cast e

theorem exceptional_convergent {n : ℕ} (he : a n ≠ K n) :
    ∃ l, (2:ℚ)^((mExp n+2)/3) / 5^(n/3) = (theta (n%3) ((mExp n+2)%3)).convergent l := by
  have hn : 3 ≤ n := by by_contra! h; exact he (small_prefix n (by omega))
  let h := n/3
  let j := (mExp n+2)/3
  let x := (2:ℚ)^j/5^h
  let θ := theta (n%3) ((mExp n+2)%3)
  have ha := exceptional_approx he
  change 0 < (2:ℝ)^j/5^h-θ ∧ (2:ℝ)^j/5^h-θ < 1/((5:ℝ)^h)^4 at ha
  have hx : (x:ℝ) = (2:ℝ)^j/5^h := by simp [x]
  have hd : x.den = 5^h := fraction_den j h
  have hp : (5:ℝ)^1 ≤ 5^h := pow_le_pow_right₀ (by norm_num) (by dsimp [h]; omega)
  apply Real.exists_rat_eq_convergent
  rw [abs_sub_comm, hx,abs_of_pos ha.1,hd,Nat.cast_pow,Nat.cast_ofNat]
  exact ha.2.trans_le (one_div_le_one_div_of_le (by positivity) (by
    have hq : 2 ≤ ((5:ℝ)^h)^2 := by nlinarith [sq_nonneg ((5:ℝ)^h-1)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg ((5:ℝ)^h))]))

end ArchimedesCount

namespace ArchimedesCount
open OMA.S_oeis_a244644

theorem exception_spacing {n d : ℕ} (hd : 0 < d) (he : a n ≠ K n) (he' : a (n+d) ≠ K (n+d)) :
    9*(4:ℝ)^(K n) < 5^d := by
  let j := mExp (n+d)-mExp n
  let e (v : ℕ) := (2:ℝ)^(mExp v)-A*5^v
  have hj : mExp n+j = mExp (n+d) := Nat.add_sub_of_le (mExp_mono (by omega))
  have hid : (5:ℝ)^d * e n - e (n+d) = (2:ℝ)^(mExp n)*(5^d-2^j) := by
    dsimp [e]
    rw [← hj,pow_add,pow_add]
    ring
  have hne : (5:ℕ)^d ≠ 2^j := by
    intro h
    have hh : 5 ∣ (5:ℕ)^d := dvd_pow_self _ hd.ne'
    rw [h] at hh
    exact (by decide : ¬5 ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hh)
  have h₀ := smooth_window he
  have h₁ := smooth_window he'
  change 0 < e n ∧ e n < _ at h₀
  change 0 < e (n+d) ∧ e (n+d) < _ at h₁
  have hpos : 0 < (2:ℝ)^n := by positivity
  have hg : (2:ℝ)^(mExp n) ≤ 5^d*e n-e (n+d) := by
    rw [hid]
    rcases lt_or_gt_of_ne hne with h | h
    · have hh : (5:ℝ)^d+1 ≤ 2^j := by exact_mod_cast h
      have hz : 1 ≤ (2:ℝ)^(mExp n) := one_le_pow₀ (by norm_num)
      have hz' : 1 ≤ (2:ℝ)^(n+d) := one_le_pow₀ (by norm_num)
      have hu : e (n+d) < 1 := h₁.2.trans_le ((div_le_one (by positivity)).2 (by linarith))
      have hh' := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^(mExp n))
      have hp := mul_pos (by positivity : 0 < (5:ℝ)^d) h₀.1
      exfalso
      nlinarith only [hh',hid,hu,hz,hp]
    · have hh : (2:ℝ)^j+1 ≤ 5^d := by exact_mod_cast h
      exact le_mul_of_one_le_right (by positivity) (by linarith)
  have h2 := mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity)).mp h₀.2) (by positivity : 0 < (5:ℝ)^d)
  have h3 := mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ 9*(2:ℝ)^n)
  rw [power_factor]
  nlinarith only [h2,h3,mul_pos h₁.1 hpos]

theorem double_lt_next_exception {n d : ℕ} (hd : 0 < d)
    (he : a n ≠ K n) (he' : a (n+d) ≠ K (n+d)) : 2*n < n+d := by
  have h := exception_spacing hd he he'
  have hA : 1/4 < A := by
    have hh : (3:ℝ)^3 < Real.pi^3 := by gcongr; exact Real.pi_gt_three
    unfold A; linarith
  by_contra! hn
  have hd' : (5:ℝ)^d ≤ (5:ℝ)^n := pow_le_pow_right₀ (by norm_num) (by omega)
  have hN : (5:ℝ)^n ≤ 10^n := by gcongr <;> norm_num
  have hmul := mul_lt_mul_of_pos_right hA (by positivity : 0 < (10:ℝ)^n)
  linarith [(bracket n).2, show (0:ℝ) < 10^n by positivity]

end ArchimedesCount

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

namespace ArchimedesCount
open OMA.S_oeis_a244644 OMA.R_oeis_a244644_R1

noncomputable def cutoff (k : ℕ) := (4:ℝ)^k - A/(upp k - Real.pi)

theorem cutoff_bounds (k : ℕ) : b < cutoff k ∧ cutoff k < b+D/(4:ℝ)^k := by
  obtain ⟨hlo,hhi,hpos⟩ := error_products k
  change A < (upp k-Real.pi)*((4:ℝ)^k-b) at hlo
  rw [←div_div] at hhi
  change (upp k-Real.pi)*((4:ℝ)^k-b-D/4^k) < A at hhi
  have h₁ := (div_lt_iff₀ hpos).mpr (by linarith only [hlo] : A < ((4:ℝ)^k-b)*(upp k-Real.pi))
  have h₂ := (lt_div_iff₀ hpos).mpr (by linarith only [hhi] :
    ((4:ℝ)^k-b-D/4^k)*(upp k-Real.pi) < A)
  unfold cutoff
  constructor <;> linarith

theorem cutoff_tendsto :
    Filter.Tendsto cutoff Filter.atTop (nhds b) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (f := cutoff) (g := fun _ => b)
    (h := fun k => b+D/(4:ℝ)^k) tendsto_const_nhds
  · simpa using (tendsto_const_nhds (x := b)).add
      ((tendsto_const_nhds (x := D)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4)))
  · exact fun k => (cutoff_bounds k).1.le
  · exact fun k => (cutoff_bounds k).2.le

theorem good_iff_cutoff (n k : ℕ) : Good n k ↔ cutoff k < (4:ℝ)^k-A*10^n := by
  have hpos := (error_products k).2.2
  have hp : 0 < (10:ℝ)^n := by positivity
  have hA : 0 < A := by positivity
  unfold Good cutoff
  rw [lt_div_iff₀ hp,sub_lt_sub_iff_left,lt_div_iff₀ hpos]
  constructor <;> intro h
  · nlinarith only [mul_lt_mul_of_pos_left h hA]
  · apply (mul_lt_mul_iff_right₀ hA).mp
    linarith

theorem all_good_iff_cutoffs : (∀ n, Good n (K n)) ↔
    ∀ n k, A*10^n < (4:ℝ)^k → cutoff k < (4:ℝ)^k-A*10^n := by
  constructor
  · intro h n k hp
    rcases lt_trichotomy k (K n) with hk | rfl | hk
    · have hh := pow_le_pow_right₀ (by norm_num : 1 ≤ (4:ℝ)) (show k+1 ≤ K n by omega)
      rw [pow_succ] at hh
      linarith [(bracket n).1]
    · exact (good_iff_cutoff n _).mp (h n)
    · have hh := pow_le_pow_right₀ (by norm_num : 1 ≤ (4:ℝ)) (show K n+1 ≤ k by omega)
      rw [pow_succ] at hh
      linarith [(bracket n).2, one_le_pow₀ (by norm_num : 1 ≤ (4:ℝ)) (n:=K n),
        (cutoff_bounds k).2.trans (margin_lt k)]
  · exact fun h n => (good_iff_cutoff n (K n)).mpr (h n (K n) (bracket n).2)

theorem main_iff_tail_cutoffs : (type_of% @OMA.S_oeis_a244644.main) ↔
    ∀ n k : ℕ, 10^900 < n → A*10^n < (4:ℝ)^k → cutoff k < (4:ℝ)^k-A*10^n := by
  rw [main_iff_all_good]
  constructor
  · exact fun h n k _ => all_good_iff_cutoffs.mp h n k
  · intro ht n
    rcases le_or_gt n (10^900) with hn | hn
    · exact (count_eq_iff_good n).mp (floor_through_ten_pow_900 n hn)
    · exact (good_iff_cutoff n _).mpr (ht _ _ hn (bracket n).2)

end ArchimedesCount

namespace ArchimedesCount
open OMA.S_oeis_a244644

def fitsBlock (N M q : ℕ) (p r : ℤ) (al au cl cu : ℚ) : Prop :=
  let e : ℚ := 1/(100*(M:ℚ));
  -(e) ≤ q*al-p ∧ q*au-p ≤ e ∧ (r:ℚ)+1/20 < q*cl ∧ q*cu < (r:ℚ)+1-1/20 ∧
    (q:ℚ)/10^N + M*e ≤ 1/20
instance (N M q : ℕ) (p r : ℤ) (al au cl cu : ℚ) : Decidable (fitsBlock N M q p r al au cl cu) := by
  unfold fitsBlock
  infer_instance

theorem rational_block (N M q : ℕ) (p r : ℤ) (al au cl cu : ℚ)
    (aL : (al:ℝ) ≤ α) (aU : α ≤ (au:ℝ)) (cL : (cl:ℝ) ≤ c₀) (cU : c₀ ≤ (cu:ℝ))
    (check : fitsBlock N M q p r al au cl cu) :
    ∀ n, N ≤ n → n ≤ M → a n = K n := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := check
  apply block_of_approx N M q p r (1/(100*M)) (1/20) (by positivity)
  · apply abs_le.mpr
    constructor
    · have h : -(1/(100*(M:ℝ))) ≤ q*(al:ℝ)-p := by simpa using (Rat.cast_le (K:=ℝ)).mpr h₁
      exact h.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left aL (Nat.cast_nonneg q)) _)
    · have h : q*(au:ℝ)-p ≤ 1/(100*(M:ℝ)) := by simpa using (Rat.cast_le (K:=ℝ)).mpr h₂
      exact (sub_le_sub_right (mul_le_mul_of_nonneg_left aU (Nat.cast_nonneg q)) _).trans h
  · have h : (r:ℝ)+1/20 < q*(cl:ℝ) := by simpa using (Rat.cast_lt (K:=ℝ)).mpr h₃
    exact h.trans_le (mul_le_mul_of_nonneg_left cL (Nat.cast_nonneg q))
  · have h : q*(cu:ℝ) < (r:ℝ)+1-1/20 := by simpa using (Rat.cast_lt (K:=ℝ)).mpr h₄
    exact (mul_le_mul_of_nonneg_left cU (Nat.cast_nonneg q)).trans_lt h
  · simpa using (Rat.cast_le (K:=ℝ)).mpr h₅

def alphaRun (k : ℕ) := logRun (4*2^(k+80)) (5*2^(k+80)) (5*2^(k+80)) k
def alVal (k : ℕ) : ℚ := (3*2^k+(alphaRun k).bits:ℚ)/(2*2^k)
def auVal (k : ℕ) : ℚ := (3*2^k+(alphaRun k).bits+1:ℚ)/(2*2^k)
def alphaCheck (k : ℕ) : Prop :=
  4*2^(k+80) ≤ (alphaRun k).lower ∧ (alphaRun k).upper ≤ 2*(4*2^(k+80))
instance (k : ℕ) : Decidable (alphaCheck k) := by unfold alphaCheck; infer_instance

theorem al_au (k : ℕ) (hc : alphaCheck k) : ((alVal k:ℚ):ℝ) ≤ α ∧ α ≤ ((auVal k:ℚ):ℝ) := by
  have h := logRun_bounds (M:=4*2^(k+80)) (L:=5*2^(k+80)) (U:=5*2^(k+80))
    (k:=k) (v:=(alphaRun k).bits) (x:=5/4) (by positivity) (by norm_num)
    (by push_cast; linarith) (by push_cast; linarith) ⟨rfl,hc⟩
  simpa [alVal,auVal] using alpha_dyadic h.1 h.2

def cRun (k L U : ℕ) := logRun (3*2^(k+80)) L U k
def clVal (k L U : ℕ) : ℚ := 3*((cRun k L U).bits:ℚ)/(2*2^k)
def cuVal (k L U : ℕ) : ℚ := 3*((cRun k L U).bits+1:ℚ)/(2*2^k)
def cCheck (k L U : ℕ) : Prop :=
  3*2^(k+80) ≤ (cRun k L U).lower ∧ (cRun k L U).upper ≤ 2*(3*2^(k+80))
instance (k L U : ℕ) : Decidable (cCheck k L U) := by unfold cCheck; infer_instance

theorem cl_cu (k L U : ℕ) (hπ : (L:ℝ) ≤ (2:ℝ)^(k+80)*Real.pi ∧
    (2:ℝ)^(k+80)*Real.pi ≤ U) (hc : cCheck k L U) :
    ((clVal k L U:ℚ):ℝ) ≤ c₀ ∧ c₀ ≤ ((cuVal k L U:ℚ):ℝ) := by
  have h := logRun_bounds (M:=3*2^(k+80)) (L:=L) (U:=U) (k:=k) (v:=(cRun k L U).bits)
    (x:=Real.pi/3) (by positivity) (by positivity)
    (by push_cast; linarith [hπ.1]) (by push_cast; linarith [hπ.2]) ⟨rfl,hc⟩
  simpa [clVal,cuVal] using intercept_dyadic h.1 h.2

def useQ (N M q ka kc L U : ℕ) : Prop :=
  let al := alVal ka
  let au := auVal ka
  let cl := clVal kc L U
  let cu := cuVal kc L U
  fitsBlock N M q ⌊q*al+1/2⌋ ⌊q*cl⌋ al au cl cu
instance (N M q ka kc L U : ℕ) : Decidable (useQ N M q ka kc L U) := by unfold useQ; infer_instance

theorem block_by_q (N M q ka kc L U : ℕ)
    (hπ : (L:ℝ) ≤ (2:ℝ)^(kc+80)*Real.pi ∧ (2:ℝ)^(kc+80)*Real.pi ≤ U)
    (ha : alphaCheck ka) (hc : cCheck kc L U) (hb : useQ N M q ka kc L U) :
    ∀ n, N ≤ n → n ≤ M → a n = K n :=
  rational_block N M q ⌊q*alVal ka+1/2⌋ ⌊q*clVal kc L U⌋ _ _ _ _ (al_au ka ha).1 (al_au ka ha).2
    (cl_cu kc L U hπ hc).1 (cl_cu kc L U hπ hc).2 hb

end ArchimedesCount

namespace ArchimedesCount
open OMA.S_oeis_a244644

private def lo10000 : ℕ := 4613018508380590579844368781160633515691503190066641986987757489915263841392604882983590366956645633094424345261259206427712900181471716597655869003129305083717262699116845542666807849864268179905158695441446232783798896377515433849106068783854719090150468497480108177534180104869698408467023709170730956942515199495563560996289675332917650796947927225288178031505281386928565434637372582851445535283812928861430050740574466944250925323859019062327672224582191384679084676037691452666537142388519027171579183575523368184317955159342359768854048785022407101868309299750789717954360278813838020119022358014135959569870907950886316331313543947902462611852960322927887521711194001676494289448092642347890865815579262021770430577991052872606347898165417983981167743896870086536417414888995074172546699801325653201383897236943966302893222391545360959283699531498926177647549378819116282866848377749034975503518868401126722151254565337687905461510800359735990832313329373985189269404756507755098084407716439918906802229095755089421071410248720526383410583636637411653408080437971066729282845176182637511373188761118813772942783469498829410329605968149142714687481378817061622285905523078119536355722605247718970087026583024864936280981010336001778281581438108379016646351636551179193749718912353264782968362257518659266661872448071397747074188247935145048110900015712033635160085046961698979553800510278340498491508870475091638139260568383376165484987102620231338117939104204977743373690498311020085692179412371385657265489837871010646292552026063051483122812527093817075309692659843477874229151251632380638891918957161554386543519169198305240722682266282592417277809381805258168505864878180743069316386541379362662270489939621390493667653086968931335257529674332149291829971663957741248874416079270330059423939990167494097617204690711880232048544389762587221890773397738635285709311987243849310686284385505720283089077796206762282770912415456038757078514831059739999044690411128816256505025517328138221275167607744027615122562491914020149793608128244974247984507216708177590833582327829625949744494705391230759864239180625584124642419663164033821340241460260902185238470610765343413309315483192029919332934294899113934511609376666068830268349770877118078327323973242833297586062172172577358532934757545214049190279910929211651263487365368427945276937872762345497793408734042905206114685345620538906223851112026565001949046194817017674765886158825316948382988983059441711788702169786320105388648094447546593203558517961320787039088788329085424070572130404694949532098750588073977470851397796588170544629071811765460154598446501067380625242064453434006942287655027411407831612589376114994993594743257358882795693180040649213741136903830146113813358609580967660703549672296555104475218397599082321724464746192269995180255370602261221773922707862251544445778018188337194274397276384524284208134619107666042314903570282732561001308981319107442506045654047456847605467447344702143608381860531005643288898853734056919820886008390079413148921171685116989241752266449712723208820532418192375153655189985363951934955518504459655973531698307077117756369924132739827040572657018903199599461317067769049064340192145578906460036419930496748250768490864253172745860951417236314460709312251731590470540715950638996305413777524189843279398258477643888997056871867794416946994322574702139746479390754136218853188498690402179093851551066234939533863925840367800956844798124747285955819436025195303768751625884173739346682480842245592536654219725018572687913865799494136825174819022963995669829978939756430796910547245990309538135610124101513172451292648861577372985615432180492395497118302577638129047552227781706411596819364467250856614915759135159012705444369004828833208961831044696479618117103725035563855602335905137222370762337756384390892171474370712586596769515515290125075843420981371582242075178990314333139354556302670511044294565333742679189633312197749149376877446720341956577609994130891294267254537519314022647142950648801685974894968781435156144523436504844299068523347480188010331522329882204549047469423407441155638354027484366593291686548572390268403840109376360714724102537357432776774093215351939185985689896954298372356254624361219242954570876563802122500060951698105277900119650751726890793247997843982934623495784772428326257154276779061140615848942755712497829095620732995238113927432606085366870140315696376470837779720551375179512765661303462444105496936878996206862815072282373224059431266396107066957611697664897256154921512949264231743413768915868615920882488497329028810339681260276849561025696724235763274474193619938581189831194836043752595393906444725032885488497926857969872216462551965695785718623878372404940040913137609126020191489629439199064007467382769275517675778832446495709654831197772416151259314038834628416610678029082315461450799213676501762152788320517134068469593093606812660518582503539778126759899525427292037081778914714629047625450294061695646292180809426884814865449258909620892748384783905410368124233652316945339171988420774458779022858324667743329419536733739245106692003752697789700610431134530740083714929035949702464126746084757720839971088851117996297769329118926006416250957276440056723383116987669322663321956111995646495221606881891400772947251167084391334494537620994875597413910715635717740157746261447466211615672304152373290499008665489984189445595596635982456403116488866985517740814981010510973455109114170914931391435413442659560764371309125190513846176715941533240511688573880463063469541118912521197189005364186170472304909203618793240823490749842707142827011722564801269097419733421769049883191216413626303698354808480744861805749912924015184609775731802951983528054675183094963836147595824122778403974035357015559178192880287475160589702059322446996922038257993292272737828978734876980318939802826877579414812102855464040699177923463607296946238786962297503051716121334260325357795324213668087969913746389132449478089299625438138540780792010361722827891079624283036574446240421315087152422944814622257180485099179916214936439472985449865591940561124730183962542030429196829572635974086330015788474350220311844321002542716515438916415891428937865948428017155215666287087131239631030959961073615484135851698825377857513830785083355408409283943727002261665332874412561711049904417985753031267447964815139389659786393159238391786519714432822302422771119358744826195635805896880524219871398010269080482069321185769627912857467591199828963187956164115419850553500630118043368408011281992464923611345023439561862665011986234666106740981074466685262681313288831017610491856179864760814825280288856283575577425631689977233519913634412157832722000447094284147183323518986464573752975409747439700821774455381516930596002012573687527930657827625653230829525001845011197488063882397753097978485283736929158748632160576496443058069256283257002455673176910536424593187396249104340620890224657451503990839859408139489386078134289013261710304827400599430142237653023325230247939278303713413510811689172499093259768152096670339506713687190864610060639937836766379588830184156020617456154952520768097400613356779085169583122049239552394808270774291838067398468341702073973771591411475126221770507656751932178460615263586456320995269644923048719728633212775328450150577400349975296693091674031655173692250695680830275738815528677425539365189782486888408753909566906569553884474096289204243734563720341225608418213953226497346767338101347680833205069194068433783807361988377830014467827990914433469005126212142236288361396660717936292486439753674061464799645403995101749159470364195492332599198800793159918914416669239039191601241269406410749587821777669072818219177238686718850045361952549385631549155832448212046986618959202079705481538507645063506999487878861980097463503834059746991301714087647900235836508102787926859268290144713723359825440931616552722038389580621477504728367301254081113456180596450515208860674969757744111967037673528377521294287733831355405749780330902331515868350990812717779385514840749496747561339141893994083011419043966707135660064412480944121274044759804599704975599692045981454902844157453703912274042473582390061107088108316133750488972027000690162059545809783448336579842008707290407743528521113279592837548253580973976648668104828621297425279961728375877988990505633172889465801839684702775448262167960634733552942427592956781323226260260450159905217421054472898780468068939079179370699036710015905699700894682085972930643797644195694649380833411506507110520818991261321735998259633891556847866516970755374120749269097336484482304444160541325176305239698195115091356357748873847639593712118541126353125486311821989510153440984548300279753929853073314089474123034800769419346128509936496970107867495359611065523835721846742865607031921854648664621328532511274095142193017479692895915786899907175626060971632085047246131463235879025636310139899025608302806361975299000956590920382613421680530496547157798708294417603033374660456639938481517856188145446948922549665385252962926242956232046619886642624238721763965883424981443160323121555607123113714026406821285273811453194655922222136626262645377110591030272246915284018905420287190386984103795932249108744400634863433200745476537635592921050775304482915053047679133320628724452922108010949270130909336251291158738581035440223348167223079149902314529428082973635270436880742531964539968591437993493926524769985296278656439679603139302979028749880516759561974410244490926921906864467113790173396909650741115329118961968808554265764424868960070128866576780968822668938099562669623322980020839838340858243953684056110609036475992101652854308019810001090174307249764863331558407972259262332296153663610011365297000318773692075784172973809914439575780164287438136847721893290405879121462972891872421788668741174032085097821429911233549810549948206137678395208892309800647398896994517378379769134202392554861709602917649075392292020615126757439406108904199364354071883666234062511366623529399033067906235802878920035586874877594043165936
private def hi10000 : ℕ := 4613018508380590579844368781160633515691503190066641986987757489915263841392604882983590366956645633094424345261259206427712900181471716597655869003129305083717262699116845542666807849864268179905158695441446232783798896377515433849106068783854719090150468497480108177534180104869698408467023709170730956942515199495563560996289675332917650796947927225288178031505281386928565434637372582851445535283812928861430050740574466944250925323859019062327672224582191384679084676037691452666537142388519027171579183575523368184317955159342359768854048785022407101868309299750789717954360278813838020119022358014135959569870907950886316331313543947902462611852960322927887521711194001676494289448092642347890865815579262021770430577991052872606347898165417983981167743896870086536417414888995074172546699801325653201383897236943966302893222391545360959283699531498926177647549378819116282866848377749034975503518868401126722151254565337687905461510800359735990832313329373985189269404756507755098084407716439918906802229095755089421071410248720526383410583636637411653408080437971066729282845176182637511373188761118813772942783469498829410329605968149142714687481378817061622285905523078119536355722605247718970087026583024864936280981010336001778281581438108379016646351636551179193749718912353264782968362257518659266661872448071397747074188247935145048110900015712033635160085046961698979553800510278340498491508870475091638139260568383376165484987102620231338117939104204977743373690498311020085692179412371385657265489837871010646292552026063051483122812527093817075309692659843477874229151251632380638891918957161554386543519169198305240722682266282592417277809381805258168505864878180743069316386541379362662270489939621390493667653086968931335257529674332149291829971663957741248874416079270330059423939990167494097617204690711880232048544389762587221890773397738635285709311987243849310686284385505720283089077796206762282770912415456038757078514831059739999044690411128816256505025517328138221275167607744027615122562491914020149793608128244974247984507216708177590833582327829625949744494705391230759864239180625584124642419663164033821340241460260902185238470610765343413309315483192029919332934294899113934511609376666068830268349770877118078327323973242833297586062172172577358532934757545214049190279910929211651263487365368427945276937872762345497793408734042905206114685345620538906223851112026565001949046194817017674765886158825316948382988983059441711788702169786320105388648094447546593203558517961320787039088788329085424070572130404694949532098750588073977470851397796588170544629071811765460154598446501067380625242064453434006942287655027411407831612589376114994993594743257358882795693180040649213741136903830146113813358609580967660703549672296555104475218397599082321724464746192269995180255370602261221773922707862251544445778018188337194274397276384524284208134619107666042314903570282732561001308981319107442506045654047456847605467447344702143608381860531005643288898853734056919820886008390079413148921171685116989241752266449712723208820532418192375153655189985363951934955518504459655973531698307077117756369924132739827040572657018903199599461317067769049064340192145578906460036419930496748250768490864253172745860951417236314460709312251731590470540715950638996305413777524189843279398258477643888997056871867794416946994322574702139746479390754136218853188498690402179093851551066234939533863925840367800956844798124747285955819436025195303768751625884173739346682480842245592536654219725018572687913865799494136825174819022963995669829978939756430796910547245990309538135610124101513172451292648861577372985615432180492395497118302577638129047552227781706411596819364467250856614915759135159012705444369004828833208961831044696479618117103725035563855602335905137222370762337756384390892171474370712586596769515515290125075843420981371582242075178990314333139354556302670511044294565333742679189633312197749149376877446720341956577609994130891294267254537519314022647142950648801685974894968781435156144523436504844299068523347480188010331522329882204549047469423407441155638354027484366593291686548572390268403840109376360714724102537357432776774093215351939185985689896954298372356254624361219242954570876563802122500060951698105277900119650751726890793247997843982934623495784772428326257154276779061140615848942755712497829095620732995238113927432606085366870140315696376470837779720551375179512765661303462444105496936878996206862815072282373224059431266396107066957611697664897256154921512949264231743413768915868615920882488497329028810339681260276849561025696724235763274474193619938581189831194836043752595393906444725032885488497926857969872216462551965695785718623878372404940040913137609126020191489629439199064007467382769275517675778832446495709654831197772416151259314038834628416610678029082315461450799213676501762152788320517134068469593093606812660518582503539778126759899525427292037081778914714629047625450294061695646292180809426884814865449258909620892748384783905410368124233652316945339171988420774458779022858324667743329419536733739245106692003752697789700610431134530740083714929035949702464126746084757720839971088851117996297769329118926006416250957276440056723383116987669322663321956111995646495221606881891400772947251167084391334494537620994875597413910715635717740157746261447466211615672304152373290499008665489984189445595596635982456403116488866985517740814981010510973455109114170914931391435413442659560764371309125190513846176715941533240511688573880463063469541118912521197189005364186170472304909203618793240823490749842707142827011722564801269097419733421769049883191216413626303698354808480744861805749912924015184609775731802951983528054675183094963836147595824122778403974035357015559178192880287475160589702059322446996922038257993292272737828978734876980318939802826877579414812102855464040699177923463607296946238786962297503051716121334260325357795324213668087969913746389132449478089299625438138540780792010361722827891079624283036574446240421315087152422944814622257180485099179916214936439472985449865591940561124730183962542030429196829572635974086330015788474350220311844321002542716515438916415891428937865948428017155215666287087131239631030959961073615484135851698825377857513830785083355408409283943727002261665332874412561711049904417985753031267447964815139389659786393159238391786519714432822302422771119358744826195635805896880524219871398010269080482069321185769627912857467591199828963187956164115419850553500630118043368408011281992464923611345023439561862665011986234666106740981074466685262681313288831017610491856179864760814825280288856283575577425631689977233519913634412157832722000447094284147183323518986464573752975409747439700821774455381516930596002012573687527930657827625653230829525001845011197488063882397753097978485283736929158748632160576496443058069256283257002455673176910536424593187396249104340620890224657451503990839859408139489386078134289013261710304827400599430142237653023325230247939278303713413510811689172499093259768152096670339506713687190864610060639937836766379588830184156020617456154952520768097400613356779085169583122049239552394808270774291838067398468341702073973771591411475126221770507656751932178460615263586456320995269644923048719728633212775328450150577400349975296693091674031655173692250695680830275738815528677425539365189782486888408753909566906569553884474096289204243734563720341225608418213953226497346767338101347680833205069194068433783807361988377830014467827990914433469005126212142236288361396660717936292486439753674061464799645403995101749159470364195492332599198800793159918914416669239039191601241269406410749587821777669072818219177238686718850045361952549385631549155832448212046986618959202079705481538507645063506999487878861980097463503834059746991301714087647900235836508102787926859268290144713723359825440931616552722038389580621477504728367301254081113456180596450515208860674969757744111967037673528377521294287733831355405749780330902331515868350990812717779385514840749496747561339141893994083011419043966707135660064412480944121274044759804599704975599692045981454902844157453703912274042473582390061107088108316133750488972027000690162059545809783448336579842008707290407743528521113279592837548253580973976648668104828621297425279961728375877988990505633172889465801839684702775448262167960634733552942427592956781323226260260450159905217421054472898780468068939079179370699036710015905699700894682085972930643797644195694649380833411506507110520818991261321735998259633891556847866516970755374120749269097336484482304444160541325176305239698195115091356357748873847639593712118541126353125486311821989510153440984548300279753929853073314089474123034800769419346128509936496970107867495359611065523835721846742865607031921854648664621328532511274095142193017479692895915786899907175626060971632085047246131463235879025636310139899025608302806361975299000956590920382613421680530496547157798708294417603033374660456639938481517856188145446948922549665385252962926242956232046619886642624238721763965883424981443160323121555607123113714026406821285273811453194655922222136626262645377110591030272246915284018905420287190386984103795932249108744400634863433200745476537635592921050775304482915053047679133320628724452922108010949270130909336251291158738581035440223348167223079149902314529428082973635270436880742531964539968591437993493926524769985296278656439679603139302979028749880516759561974410244490926921906864467113790173396909650741115329118961968808554265764424868960070128866576780968822668938099562669623322980020839838340858243953684056110609036475992101652854308019810001090174307249764863331558407972259262332296153663610011365297000318773692075784172973809914439575780164287438136847721893290405879121462972891872421788668741174032085097821429911233549810549948206137678395208892309800647398896994517378379769134202392554861709602917649075392292020615126757439406108904199364354071883666234062511366623529399033067906235802878920035586874877594043412676
private def sep10000 : ℕ := 2646142983044351187292547609630305832585951356581314179340187447462298047431346999092409021258720723604471585994150964400042320805709803632306878106000163024047112334358255970564734052038333063274761592259807864357965674993092135030493108551966167878315886036591192372731672948210274357289232680364029706589454641266839842221186710992004314547731863434492547969944153706598170477612754728558655006042557351910697725344976094186786928707631096530473968334864644032084670537663487122117051507839642202512771632535322233388073427839172514036450104605346836741208368181702074362060708509824200872102023527786494289396838432564974225631280310171831123081531465590853365872026319725697243300408131389476499102160284522181468463487688962332193320974974430597017171602030072697200257734898592254127110940172927984726188467922559080835761341502254685787924855376510411362328413604457885188814635779943539588762382556166086561858366683999737689173052457851327534307105870143277127207114285686655605101288678806822335398312160810053403452078762613001724526871879233223529386090531512461416949023364148457589317901040591672404753009853373605318295274865110364984554668706061988549466430168535200290305106191931532446675718356112110155060191778392599718273424194759782734723065641596436412920823458306203842005314997023817207585445095551191101095167814006458687149861260663568927784618113144360087688679520728354322774235108113026813658110458061050411139167597503528279490024208835270052646739926169516134703019413250857864241122816315459782056502582686961300302248584930323094737353234088353342149893665468954210326293962371994937444888431207552778458962612727883585022240662496401191051414733314242469738448386695362130803576879983611065990707806416633586538586250575430581093475488417976287984569802541953716074355580507377679706600077982986205228171390422078308975312029274526442960562254360534984746710105874979250282200412357103819121714779681401455117272490841753036344755936784791156804798322033847838850577770862285209723129398684687655298650437570661719514905449837469788589466999732938076820781518752612109920573205257223606582763507623688391270273529052305837863663751278974292470427928135544824598825820884001126549031674849476240363741359564137458983207094183385093184257725687506314138066677909351963716776241063222132530148285255058851672419877633713006286407493932338046135269417688102228199070061915149357149783636584640855208596140605215720065588988711245809030346869360466351035853959885484503374644811665864813770293443306670529674445964027658550519655398894130419457691895153741913814475784512684075432770053897236995080228658600807340490848977558105791709600212732945881494073029590790751647479927930446524037372960255641294542439184329664232449079568335085955953747082579254694480708779385110637170882626208428673443373699402698378137540004233153465375457632302676378563602628749512175391168437420047256997326266357706333106777236078834449533144094899079376018741298263615921576375929520012266368794876077061164080209642469819657877080287513040360204935364845775970174420535910070671919594570386192754737960236534682993378859334984535302720019085827941230278106304345622879869554231081200019303563841793912105479082422444336043184550830705509090314265440266760829871680743490503785468733218988756767761393160399480550271527598345022137439032038484057909260414875111805012957844092132932682934287061957073863686584856521167388372660924155255057722403333502235141420332807120062044249730755680382075121580808531960311777623207377319764610227160983364080831082887407911625943899782806916262250162948170924458613812881960670068478077522398610069542806058094674559852018770113954085812669911024314241461221549193288982218623798708430741499406191649677898992016584317957906368605365837377008735180700309890872722458183510571992027769347478751199164242945344205965279929201899120754142124660972012385111660951904977336058093887625102244268077266746826347605491095086283063022474854558101985700154782019220927112097279069033611614217788472583122105771824882513081151625570549332640221706199224222953342299994034578872160816295857938641871813915016548925884503915272004975142557885845623083885427425471274392352227249664272987156030547207908686594039632191576627995878664327443940748664742672226239649484420564025478637401974350544529366005630306198389712214836301050366308647278139948278047302846172627953549898167783252469964770400579892021710176783498408856615342473317297868124144895337478579675307837911597402458188538777796355403459666112946746520567155014559737617086449031920866383834624704484075422807171838721757948702156103140523568619076881056636111915038595043336282630723639396891485454320443569071692665142983171749890839900354872306353825652654744816947010500210936746172994764981899988068067918415871059602163057230812871854140091191587662346970682404099576814593049521941482211654360468746999356653370817118791029899002972058740615628793486355366011499689997990889986099422918376586973767460439365386675039754257666143980386685252981324325316288014030578083519047227387514266359627617365891145715157885554944554898498014006069993348082508607397142853003564487085818580215543359020898109204089218939827139514926224239201080521770690972021613443338049904951302051258938314806513718792027058442404181873196671120282126316913865958699227682272804142704294545233104850918680681410561346851862200792728646406772154036149455487953115006885761332627138246623883107530020746063747604915750062195290247787242805818666766404563566308740979738311044425486163356221176952560205854959616856035669023912495548022724101705687085392468562441206505462847478140454870301058825596541667114702519422920238730334978613386119327862674219930573534795940955058014326185090003399974761740727369873432634126983706300579393175713899149684172107307618226170483350451100313478881491069244691413063960023785881215744340187593697652234504932050432258634035265928449342983117491813689272507870395209059999861912803553684133446550320793674566787309854270793863734426052646038253443430356983507537589941637136257372158021745806234783003647690858332735232590323528750310013880569249733486587772734832418816279914937897884218863999392766876177850481257890742651576024990409931323711020252107081517744089457483456278674434136051600542401482663209176120502114241876496710845347140266142831456191658788558484900045176882685868183013240870941708362350970843338658267409408838583093445785494641900478030502718908652382686289771863003801321308042589019558476819767635448531874523212224958136322458987590251036079188308861864995904248643527548699008883388907953355523482754608207517823924559282252897866614602091936070653964933571440417247477224866370559336867166902488826101974190155690740936570747369894315940669200458116453070277707655085455485905410819519298411016427083324762357328773226816987097373493109750341358548090769300896960197485466629316257094025906853511071697949704404962931614668559794600197520709516770030382189248964837676850943123013271810121824564558786871235131918065959856556013170637019135827547513052492242862283943769727538930798709886306181744105556591401506548996094395830078687289423652015276120101235232853922591626525918758234082891836033040599849153328183861808877125714041420673857390998978743396880932449178470048734075172490699075451208739446653619834722997845971816748851929344456572943069858428354081832680766306669083880786158156213259381718450971627824327378251134518428558344439437470042919564412294297972687121706358476842404971860105677996401723732110198463544128822475343463892851285360770814319421246438542374513945771588384435233673955525843302094088122240363349136918209884302577201515562715234564289808320216332788720208512172354843190734072942324526667083451554722675060628724389087910548981315658448280424124415094641463035723365530125547247408992218411397497206312453755308991713838948417475450468639443688565437183181613001822752788642834748716825208030911300794982156355152803816783219149228137565793634782634709628075357665393955604065334723449751221829487496349611669046841797500675672296328112520867587118366140974228144732096453393024378540382598270979504037851391341417191205110566363180334511094452507708417048682767006392121887588589311579810995980836487646529782427138121469864899409949440901098637760626057033568916425832610224999945793482478468216545592621916289130441370879166902795727022260280921958421341757250009497503270863235649338500694992820870561157266627258933874416984436569487521605933408947709351304766910247940702562946515471240046900035139360764906470847586039908031529620135492758957342106179550187481831860427581091369351330917882769797447300895766811182994009681089529690347005601964763526601598656833209507500651748887797780538714701265440413767776131095467332930710823460559943516290689585914942176181590418730383523487515863762165681238808159926091278258957420676797532876705120736899263733419828852015995889473675121698604943599946855106322186635614498290432457985735359006964605036540345485145733722440026441452693651709862771756544463980253415831215482764688501258864721459713962572252831482179855529614506451770517235444756687753115286467560504279634314340543621749005954862345057132980305102444389984480751356750011568398974973485323909965971080492212596375008629977375954017417864489372409752293203500833138096777874109285382450916555634557540097260018303331372400045913176518195710382446419578167717837460197107907967376144847495824780795077383826612706312991657403108077799595409359450816123276933028966434953176624459018877266063273462955423986336813337184373558730802760980402463666312067077434437800857850065165453133401505695411690965824597799249674422312781866638357125195487096000113959969487561848531528741611967127972973873741344932356209328873156594071456708313696901926028986601190774105144350250624914740533556255423819701861966924096447551677641143498555542904291388132795846471904784367230267490547327439963644218475636845

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem largePi10000 : (lo10000:ℝ) ≤ (2:ℝ)^(33286+80)*Real.pi ∧
    (2:ℝ)^(33286+80)*Real.pi ≤ hi10000 := by
  exact_mod_cast machin_bounds (2^(33286+80)) 3591 1056 lo10000 hi10000 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem largeAlpha10000 : alphaCheck 66522 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem largeC10000 : cCheck 33286 lo10000 hi10000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
private theorem largeFit10000 :
    useQ 10020 (10^10000) sep10000 66522 33286 lo10000 hi10000 := by decide +kernel

theorem floor_through_ten_pow_10000 (n : ℕ) (hn : n ≤ 10^10000) : a n = K n := by
  by_cases h : n < 10020
  · exact floor_through_ten_pow_900 n (h.le.trans (by decide +kernel))
  exact block_by_q 10020 (10^10000) sep10000 66522 33286 lo10000 hi10000 largePi10000
    largeAlpha10000 largeC10000 largeFit10000 n (by omega) hn

end ArchimedesCount

namespace ArchimedesCount
open OMA.S_oeis_a244644

theorem main_iff_remaining_crossings : (type_of% @OMA.S_oeis_a244644.main) ↔
    ∀ n : ℕ, 10^10000 < n → cutoff (K n) < (4:ℝ)^(K n)-A*10^n := by
  rw [main_iff_all_good]
  constructor
  · exact fun h n _ => (good_iff_cutoff n _).mp (h n)
  · intro h n
    rcases le_or_gt n (10^10000) with hn | hn
    · exact (count_eq_iff_good n).mp (floor_through_ten_pow_10000 n hn)
    · exact (good_iff_cutoff n _).mpr (h n hn)

end ArchimedesCount

theorem OMA.solution : type_of% @OMA.S_oeis_a244644.main := by
  apply ArchimedesCount.main_iff_remaining_crossings.mpr
  intro n hn
  done
