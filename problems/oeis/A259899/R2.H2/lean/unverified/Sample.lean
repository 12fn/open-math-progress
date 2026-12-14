import Ratios
namespace HeightSwitch.Discrete
open Real Bounds Endpoints OMA.S_oeis_a259899

def stretch (t h : ℕ) := t*(h+2)-2

lemma interp_zero {a b C y n R : ℝ} (ha : 0 ≤ a) (hb : b < 0)
    (hC : 1/2 ≤ C) (hR : 0 < R)
    (hl : |a-C*(y-n)| ≤ 4404 / R) (hr : |b-C*(y-(n+1))| ≤ 4404 / R) :
    |n+a/(a-b)-y| ≤ 10000/R := by
  let p := a/(a-b)
  have hd : 0 < a-b := by linarith
  have hp : 0 ≤ p := div_nonneg ha hd.le
  have hq : 0 ≤ 1-p := sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by linarith))
  have hz : (1-p)*a+p*b = 0 := by
    unfold p
    field_simp
    ring
  have he : C*(n+p-y) = (1-p)*(a-C*(y-n))+p*(b-C*(y-(n+1))) := by
    linear_combination -hz
  have hu : |C*(n+p-y)| ≤ 4404 / R := by
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hq]
    refine (add_le_add (mul_le_mul_of_nonneg_left hl hq)
      (mul_le_mul_of_nonneg_left hr hp)).trans ?_
    exact le_of_eq (by ring)
  rw [abs_mul,abs_of_pos (by linarith : 0 < C)] at hu
  change |n+p-y| ≤ 10000/R
  have ht := mul_le_mul_of_nonneg_right hC (abs_nonneg (n+p-y))
  rw [div_eq_mul_inv] at hu ⊢
  linarith only [hu,ht,inv_pos.mpr hR]

variable {K : ℝ} {h n t u v : ℕ}

lemma sample_est (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 100 < h) (hc : Cross h n) :
    |(J h n:ℝ) - x (K^2) h| ≤ 10000/X h := by
  have hn := hc.1
  have h₁ := le_of_not_gt (mt (V_sign (by omega : 1 ≤ h) hn).mp hc.2.1.not_gt)
  have h₂ := (V_sign (by omega : 1 ≤ h) (by omega : h < n+1)).mpr hc.2.2
  have hr := cross_est hk hm hh hc (t := n+1) (.inr rfl)
  rw [Nat.cast_add,Nat.cast_one] at hr
  unfold J
  push_cast
  exact interp_zero h₁ h₂ (c_pos hk hm) (Xpos _) (cross_est hk hm hh hc (.inl rfl)) hr

lemma stretch_ge (ht : 1 ≤ t) (h : ℕ) : h ≤ stretch t h := by
  have := Nat.mul_le_mul_right (h+2) ht
  unfold stretch
  omega

lemma stretch_X (ht : 1 ≤ t) (h : ℕ) : X (stretch t h) = (t:ℝ)^2 * X h := by
  have := Nat.mul_le_mul_right (h+2) ht
  rw [X,X,stretch,Nat.cast_sub (by omega)]
  push_cast; ring

lemma samples (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 100 < h) (ht : 1 ≤ t)
    (hu : Cross (stretch t h) u) (hv : Cross (stretch (t^2) h) v) :
    |((t:ℝ)^2+1)*(J (stretch t h) u : ℝ) - ((v:ℝ)+1) - (t:ℝ)^2*x (K^2) h| ≤ 3 := by
  have ht' := one_le_pow₀ (n := 2) ht
  have ht₁ : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hq := one_le_pow₀ (n := 2) ht₁
  have he := sample_est hk hm (hh.trans_le (stretch_ge ht h)) hu
  have hf := cross_coarse hk hm (hh.trans_le (stretch_ge ht' h)) hv
  have hx : 10000 ≤ X h := by
    unfold X
    nlinarith [show (100:ℝ) < h by exact_mod_cast hh]
  have hd : ((t:ℝ)^2+1)*(10000/X (stretch t h)) ≤ 2 := by
    rw [← mul_div_assoc,div_le_iff₀ (Xpos _),stretch_X ht]
    nlinarith
  have eq : ((t:ℝ)^2+1)*x (K^2) (stretch t h) - x (K^2) (stretch (t^2) h) =
      (t:ℝ)^2*x (K^2) h := by
    unfold x
    rw [stretch_X ht,stretch_X ht',Nat.cast_pow]
    ring
  rw [← eq,sub_sub_sub_comm,← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by positivity : 0 < (t:ℝ)^2+1),abs_sub_comm ((v:ℝ)+1)]
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (t:ℝ)^2+1),hd,hf]
