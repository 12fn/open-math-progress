import LocalWeight
open Finset OMA.S_oeis_a268298
namespace A268298

lemma local_branch {R g h x y : ℕ} {L : ℝ} (hR : 0 < R)
    (e : EntPair (R^48) L g h x y) (hne : y ≤ 2*x)
    (hn : ¬localBox g h L ((g:ℝ)*R^12) y x) :
    ∃ D, (g:ℝ)*R^12 ≤ D ∧ g ≤ (R^2)^2 ∧ (↑(g*y:ℕ)-↑(g*x:ℕ) : ℝ)*D^2 ≤ (R:ℝ)^48 ∧
      LocalWing g h L D x y := by
  have hg : (0:ℝ)<g := by exact_mod_cast e.gpos
  have hx : (0:ℝ)<x := by exact_mod_cast e.xpos
  have hxy : (x:ℝ)<y := by exact_mod_cast e.xy
  have hy : (y:ℝ) ≤ 2*x := by exact_mod_cast hne
  have hlow : (g:ℝ)*y<h*x := by exact_mod_cast e.low
  have ha : ¬((g:ℝ)*((y:ℝ)-x) ≤ g*R^12 ∨ (y:ℝ)^2 ≤ g*R^12*((y:ℝ)-x)^2) :=
    fun hh => hn (.inr ⟨hx,hxy,hy,hlow,e.near,hh⟩)
  push Not at ha
  have hh : (g:ℝ)*R^12*(g*((y:ℝ)-x))^2 < ((g:ℝ)*y)^2 := by
    rw [mul_pow,mul_pow,mul_left_comm]
    exact mul_lt_mul_of_pos_left ha.2 (by positivity)
  have hb : ((g:ℝ)*y)^2 ≤ (R:ℝ)^48 := by exact_mod_cast e.height.2.2.2.1
  obtain ⟨D,hD,hD',hw,hh'⟩ := local_weight (by positivity) ha.1 hh hb
  refine ⟨D,hD,?_,by push_cast;rw [← mul_sub];exact hw,hx,hxy,hy,hlow,e.near,?_⟩
  · have ht : (g:ℝ)*R^12 ≤ ((R:ℝ)^2)^2*R^12 :=
      hD.trans (hD'.trans (le_of_eq (by ring)))
    exact_mod_cast (mul_le_mul_iff_left₀ (by positivity : 0<(R:ℝ)^12)).mp ht
  rcases hh' with h1|h1
  · exact .inl h1
  rw [mul_pow,mul_pow,mul_left_comm D] at h1
  exact .inr ((mul_le_mul_iff_right₀ (by positivity : 0<(g:ℝ)^2)).mp h1)
