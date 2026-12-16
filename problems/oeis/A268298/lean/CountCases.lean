import CountRatio
open Finset OMA.S_oeis_a268298
namespace A268298

lemma ent_from_pair {P N a b : ℕ} {L : ℝ} (hp : 0 < P) (hN : P ≤ N)
    (hL : 4*Real.log (2*P:ℝ) ≤ L) (h : magClose P a b) :
    ∃ g h x y : ℕ, P=g*y*(h*x) ∧ a=g*x ∧ b=g*y ∧ EntPair N L g h x y := by
  obtain ⟨g,v,x,y,he,rfl,rfl,hg,hx,hxy⟩ := mag_factor hp h
  obtain ⟨ha,hab,_,_,hb,hp',hm,hm'⟩ := h
  have hb0 : 0 < g*y := by omega
  rw [he,Nat.mul_div_cancel_left _ hb0] at hb
  have hu : v*x < 18*(g*y) := by
    apply (Nat.mul_lt_mul_left hb0).mp
    rw [← he];nlinarith
  have ha' := hab.trans (hb.trans (Nat.mul_lt_mul_of_pos_left hxy (by
    exact Nat.pos_of_mul_pos_right (hb0.trans hb))))
  have he' : P=g*x*(v*y) := by rw [he];ring
  refine ⟨g,v,x,y,he,rfl,rfl,hg,hx,hxy,hb,hu,he ▸ hN,?_⟩
  unfold entDiff
  rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul]
  exact abs_le.mpr ⟨by linarith [(ent_rate_cmp hb0 hb ha ha' he he' hm').trans hL],
    (ent_rate_cmp ha ha' hb0 hb he' he hm).trans hL⟩



lemma short_choice {R g h x y : ℕ} {L : ℝ} (hr : 0<R)
    (e : EntPair (R^30) L g h x y)
    (hu : R^6 ≤ g ∨ g*(y-x) ≤ R^9 ∨ (g*x ≤ R^13 ∧ g*(y-x) ≤ R^11)) :
    g*(x*(y-x)) ≤ R^24 := by
  have hh := e.height
  have hg := e.gpos
  have hb : g*y ≤ R^15 := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    (by rw [← pow_mul];exact hh.2.2.2.1)
  rcases hu with hu|h|⟨h,h'⟩
  · apply (Nat.mul_le_mul_left_iff (by positivity : 0 < R^6)).mp
    rw [← pow_add]
    apply le_trans _ e.bound
    calc
      _ ≤ h * (g*(x*y)) := by exact Nat.mul_le_mul (hu.trans hh.2.1.le) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
      _ = _ := by ring
  · rw [mul_left_comm]
    have h1 := (Nat.le_mul_of_pos_left y hg).trans hb
    exact (Nat.mul_le_mul (e.xy.le.trans h1) h).trans (by rw [← pow_add])
  rw [mul_left_comm]
  exact (Nat.mul_le_mul ((Nat.le_mul_of_pos_left x hg).trans h) h').trans (by rw [← pow_add])
