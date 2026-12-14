import GramBound5
namespace FourSquareRefinement.Collision
open Point
variable {u v w : Point} {p m k d b j c : ℤ}

namespace Link
variable (h : Link p m k c v u w)
include h

lemma same_multiple (hu : u.t^2≤u.N) (hl : 36*m*k^2<p) :
    v.comb v (err c p v w) 0=u.comb u (v.polar w) 0 := by
  have he := h.refl_eq
  rw [h.refl_zero hu hl] at he
  simp only [comb,Point.mk.injEq,zero_mul,mul_zero,add_zero,neg_mul] at he ⊢
  obtain ⟨a,b,c,d,e⟩ := he
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem force (hm : 0 < m) (hk : 0<k) (hu : u.t^2≤u.N) (hl : 36*m*k^2<p) :
    u.Q=0 ∧ v.polar u=0 := by
  have he := h.same_multiple hu hl
  have hq := congrArg Q he
  have hn := congrArg N he
  simp only [norm_comb,h.vnorm,h.unorm,cone_expand,h.cone,h.q_eq,
    mul_zero,zero_mul,add_zero,zero_pow (by decide : 2≠0)] at hq hn
  have hb : v.polar w=0 := by
    by_contra hne
    have hj := (mul_eq_zero.mp ((mul_eq_zero.mp hq.symm).resolve_left
      (pow_ne_zero 2 hne))).resolve_left h.pos.ne'
    rw [hj,zero_pow (by decide),zero_mul] at hn
    exact (mul_ne_zero (pow_ne_zero 2 hne) (mul_ne_zero h.pos.ne' hk.ne')) hn.symm
  rw [hb,zero_pow (by decide),zero_mul] at hn
  have hj := sq_eq_zero_iff.mp ((mul_eq_zero.mp hn).resolve_right (mul_ne_zero h.pos.ne' hm.ne'))
  simp only [h.q_eq,h.b_eq,hj,hb,mul_zero,and_self]

end Link
end FourSquareRefinement.Collision
