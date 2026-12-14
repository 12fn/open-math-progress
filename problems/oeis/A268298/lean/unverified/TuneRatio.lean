import TuneMain
open Finset OMA.S_oeis_a268298
namespace A268298


structure Tight (R : ℕ) (L : ℝ) (q : ℝ) : Prop where
  lo : 1 < q
  hi : q ≤ 36
  near : |bellSlope q| * (R:ℝ)^4 ≤ L+16

lemma Tight.span {R : ℕ} {L x y : ℝ} (hx : Tight R L x) (hy : Tight R L y) (hxy : x ≤ y) :
    (y-x)*(R:ℝ)^4 ≤ 72*(L+16) := by
  have hh := mul_le_mul_of_nonneg_right (bell_gap hx.lo hxy hy.hi) (by positivity : 0 ≤ (R:ℝ)^4)
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self (bellSlope y)) (by positivity : 0 ≤ (R:ℝ)^4)
  have h2 := mul_le_mul_of_nonneg_right (neg_le_abs (bellSlope x)) (by positivity : 0 ≤ (R:ℝ)^4)
  linarith only [hh,h1,h2,hx.near,hy.near]

lemma EntPair.tight {R g h x y : ℕ} {L : ℝ} (e : EntPair (R^30) L g h x y)
    (hr : 2 ≤ R) (hl : L < (R:ℝ)^6)
    (ha : R^13 < g*x) (hd : R^9 < g*(y-x)) (hu : g*(y-x) ≤ R^11) :
    Tight R L ((h:ℝ)/g) := by
  have hg : (0:ℝ) < g := by exact_mod_cast e.gpos
  have hx : (0:ℝ) < x := by exact_mod_cast e.xpos
  have hh : (g:ℝ) < h := by exact_mod_cast e.height.2.1
  have hr0 : 0<R := by omega
  have hr1 : 1 ≤ (R:ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  have hf : R^2*(y-x) ≤ x := by
    apply (Nat.mul_le_mul_left_iff e.gpos).mp
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ hu).trans (by rw [← pow_add];exact ha.le)
  have hy : y ≤ 2*x := by
    have h := Nat.le_mul_of_pos_left (y-x) (by positivity : 0<R^2)
    omega
  have hb : h ≤ 36*g := by
    apply (Nat.mul_le_mul_right_iff e.xpos).mp
    have h1 := e.height.2.2.2.2.1
    nlinarith
  have hd' : (R:ℝ)^9 < g*((y:ℝ)-x) := by rw [← Nat.cast_sub e.xy.le];exact_mod_cast hd
  refine ⟨(one_lt_div hg).mpr hh,(div_le_iff₀ hg).mpr (by exact_mod_cast hb),
    tune_main hg hh hx (by exact_mod_cast e.xy) (by exact_mod_cast e.low) (by exact_mod_cast hr) e.near
      (hl.trans_le ((pow_le_pow_right₀ hr1 (by decide : 6 ≤ 9)).trans hd'.le))
      ((pow_le_pow_right₀ hr1 (by decide : 4 ≤ 9)).trans hd'.le) ?_⟩
  rw [← Nat.cast_sub e.xy.le];exact_mod_cast hf

