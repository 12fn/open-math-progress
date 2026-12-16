import LocalBranch
open Finset OMA.S_oeis_a268298
namespace A268298

lemma local_close {R g h x y n c : ℕ} {L : ℝ} (hr : 0<R)
    (hl : 1 ≤ L) (hp : 0 < 3*n) (hu : 3*n ≤ R^48) (hl' : Real.log (2*↑(3*n):ℝ) ≤ L)
    (he : 3*n=g*y*(h*x)) (e : EntPair (R^48) L g h x y)
    (hm : magClose (3*n) (g*x) (g*y)) (hh : magThird (3*n) (g*x) (g*y) c)
    (hd : R^12 < g*(y-x)) (hne : y ≤ 2*x)
    (ht : Tight (R^3) L ((h:ℝ)/g)) (hn : ¬localBox g h L ((g:ℝ)*R^12) y x) :
    localCluster R L n := by
  obtain ⟨D,hD,hg,hw,ha⟩ := local_branch hr e hne hn
  have hx := Nat.mul_le_mul_left g e.xy.le
  have hb : g*y ≤ R^24 := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    (by rw [← pow_mul];exact e.height.2.2.2.1)
  have hR : (0:ℝ)<R := by positivity
  have hg0 := e.gpos
  have hD' : 0 < D := (by positivity : 0 < (g:ℝ)*R^12).trans_le hD
  rw [Nat.mul_sub] at hd
  have hd0 : (R:ℝ)^12 < ↑(g*y:ℕ)-↑(g*x:ℕ) := by rw [← Nat.cast_sub hx];exact_mod_cast hd
  have hd1 : (↑(g*y:ℕ)-↑(g*x:ℕ) : ℝ) ≤ (R:ℝ)^24 := by
    rw [← Nat.cast_sub hx];exact_mod_cast (Nat.sub_le _ _).trans hb
  have hP : (↑(3*n):ℝ) ≤ ((R:ℝ)^24)^2 := by rw [← pow_mul];exact_mod_cast hu
  have ht' : (R:ℝ)^24 ≤ (↑(g*y:ℕ)-↑(g*x:ℕ) : ℝ)^2 := by
    rw [show (R:ℝ)^24=(R^12)^2 by ring]
    gcongr
  have hw' := local_spread_radius hR hl ((by positivity : (0:ℝ)<R^12).trans hd0) hd1 hD' hw
  have hz := mag_spread hp hm hh hP (by positivity) ht' hl' hw'.1 hw'.2
  have hy : c ≤ R^24 := by
    obtain ⟨_,_,_,hc,hc',_⟩ := hh
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [← pow_mul,sq]
    exact (Nat.mul_le_mul_left c hc'.le).trans ((Nat.mul_div_cancel' hc).le.trans hu)
  have ht2 : Tight (R^2) L ((h:ℝ)/g) := by
    refine ⟨ht.lo,ht.hi,le_trans ?_ ht.near⟩
    have h23 := Nat.pow_le_pow_right hr (by decide : 2≤3)
    gcongr
  rw [← mul_div_assoc,show (2:ℝ)*(7*L*R^36)=14*L*R^36 by ring] at hz
  exact local_reduce he hg0 e.height.2.1 hg ht2 hh.2.2.2.1 hh.1 hy hh.2.1 hh.2.2.1
    (hx.trans hb) hb ((le_div_iff₀ hD').mp hz.1) ((le_div_iff₀ hD').mp hz.2) hD ha
