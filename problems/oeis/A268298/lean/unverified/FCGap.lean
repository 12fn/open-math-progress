import FCScale
open Finset OMA.S_oeis_a268298
namespace A268298

lemma fc_gap {C N g h x y : ℕ} {R L : ℝ} (hr : fixedScale C R) (hl : 1≤L)
    (e : EntPair N L g h x y) (hgc : g≤C) :
    (g:ℝ)*(y-(x:ℝ)) ≤ L*R^4 ∨ (x:ℝ) ≤ R^2*((y:ℝ)-x) := by
  by_contra! hn
  have hg : (0:ℝ)<g := by exact_mod_cast e.gpos
  have hx : (0:ℝ)<x := by exact_mod_cast e.xpos
  have hxy : (x:ℝ)<y := by exact_mod_cast e.xy
  have hgy : (g:ℝ)*y < h*x := by exact_mod_cast e.low
  have hh : (g:ℝ)<h := by exact_mod_cast e.height.2.1
  have hR := hr.1
  have hL : 0<L := by linarith
  have hy : y ≤ 2*x := by
    have hxy' := mul_le_mul_of_nonneg_right (by nlinarith : 1 ≤ R^2) (sub_nonneg.mpr hxy.le)
    exact_mod_cast (show (y:ℝ) ≤ 2*x by linarith [hn.2])
  have hhu : h ≤ 36*g := by
    apply (Nat.mul_le_mul_right_iff e.xpos).mp
    nlinarith [e.high]
  have hs : |entDiff (L⁻¹*g) (L⁻¹*h) x y| ≤ 1 := by
    rw [ent_scale_gh hg hx hxy hgy (by positivity),abs_mul,abs_of_pos (by positivity : 0<L⁻¹)]
    exact (mul_le_mul_of_nonneg_left e.near (by positivity)).trans (inv_mul_cancel₀ hL.ne').le
  have hd : R^4 < L⁻¹*g*((y:ℝ)-x) := by
    rw [mul_assoc,lt_inv_mul_iff₀ hL];exact hn.1
  have hm := tune_main (by positivity) (mul_lt_mul_of_pos_left hh (by positivity)) hx hxy
    (by rw [mul_assoc,mul_assoc];gcongr) hR hs
    ((one_le_pow₀ (by linarith : 1≤R) (n:=4)).trans_lt hd) hd.le hn.2.le
  rw [mul_div_mul_left _ _ (by positivity : L⁻¹≠0)] at hm
  linarith [hr.2.2 g h e.gpos hgc e.height.2.1 hhu]

lemma fc_g_size {N a b h x y : ℕ} {L : ℝ}
    (e : EntPair N L a h x y) (e' : EntPair N L b h x y) (hab : a ≤ b) :
    (b:ℝ) ≤ a+72*L := by
  have ha : (0:ℝ)<a := by exact_mod_cast e.gpos
  have hb : (0:ℝ)<b := by exact_mod_cast e'.gpos
  have hx : (0:ℝ)<x := by exact_mod_cast e.xpos
  have hxy : (x:ℝ)<y := by exact_mod_cast e.xy
  have hh : (b:ℝ)<h := by exact_mod_cast e'.height.2.1
  let t := (a:ℝ)/b
  have ht : 0<t := by unfold t;positivity
  have ht' : t ≤ 1 := (div_le_one hb).mpr (by exact_mod_cast hab)
  have h0 : t*b=a := div_mul_cancel₀ _ hb.ne'
  have h1 : (b:ℝ)*y<h*x := by exact_mod_cast e'.low
  have h2 := mul_lt_mul_of_pos_left h1 ht
  rw [← mul_assoc,h0,← mul_assoc] at h2
  have h3 := ent_scale_gh hb hx hxy h1 ht
  rw [h0] at h3
  have h4 : |entDiff a (t*h) x y| ≤ L := by
    rw [h3,abs_mul,abs_of_pos ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans e'.near
  have h5 : (h:ℝ) ≤ 36*a*((y:ℝ)-x) := by
    rw [← Nat.cast_sub e.xy.le];exact_mod_cast e.height.2.2.2.2.2
  have h6 := ent_span ha hx hxy h2 h5 (mul_le_of_le_one_left (by positivity) ht')
    (abs_le.mp h4).2 (abs_le.mp e.near).1
  nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hh.le)]
