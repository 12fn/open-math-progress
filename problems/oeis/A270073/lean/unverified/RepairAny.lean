import Repair
namespace FourSquareRefinement.Path
open Point

lemma repairOrient {p : Point} (hx : 0 < p.x) (hy : p.y < 0) (ht : 4*p.t^2 ≤ p.x^2) :
    ∃ s : Orient, let u := rotate p s
      0 < u.x ∧ u.x ≤ -u.y ∧ |u.w| ≤ u.z ∧ 4*u.t^2 ≤ (-u.y)^2 := by
  obtain ⟨b,hb⟩ := sortLast p.z p.w
  rcases le_total p.x (-p.y) with h|h
  · refine ⟨⟨(false,false),b,false⟩,hx,h,hb,?_⟩
    change 4*p.t^2 ≤ (-p.y)^2
    nlinarith
  refine ⟨⟨(true,true),b,false⟩,neg_pos.mpr hy,?_,hb,?_⟩ <;> simp [rotate,turn] <;> omega

lemma repair {p : Point} (hq : p.Q=0) (hx : 0 < p.x) (ht : 4*p.t^2 ≤ p.x^2) :
    ∃ q, Walk p.N 2 p q ∧ 0 ≤ q.x*q.y ∧ q.N ≤ p.N := by
  rcases le_or_gt 0 p.y with hy|hy
  · exact ⟨p,stay p,mul_nonneg hx.le hy,le_rfl⟩
  obtain ⟨s,hs⟩ := repairOrient hx hy ht
  have hn : 0 ≤ p.N := by unfold N; positivity
  let u := rotate p s
  have hu : u.Q=0 := (invariants p s).1.trans hq
  have hp : u.N=p.N := (invariants p s).2.2.1
  obtain ⟨hl,hm,hz,ht'⟩ := hs
  change 0 < u.x at hl
  change u.x ≤ -u.y at hm
  change |u.w| ≤ u.z at hz
  have hW : 0 < u.w := by
    unfold Q at hu
    by_contra! hf
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ((abs_nonneg _).trans hz) hf,
      mul_neg_of_pos_of_neg hl (show u.y<0 by omega)]
  have he : 2*u.z*u.w=u.t^2+u.x*(-u.y) := by unfold Q at hu; linarith
  have hs' := repairSorted hl hm hW ((le_abs_self _).trans hz) he ht'
  rw [neg_neg,show Point.mk u.x u.y u.z u.w u.t=u from rfl,hp] at hs'
  obtain ⟨q,hw,h₁,h₂⟩ := hs'
  exact ⟨q,(pose p s hn).trans hw,h₁,h₂⟩

end FourSquareRefinement.Path
