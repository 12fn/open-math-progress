import GramRel5
namespace FourSquareRefinement.Collision
open Point
variable {u v w : Point} {p m k d b j c : ℤ}

namespace Link
variable (h : Link p m k c v u w)
include h

lemma refl_cone : (refl v w).Q=0 := by
  rw [refl,cone_expand,h.cone]; ring

lemma refl_eq : v.comb u (err c p v w) (-v.polar w)=
    (refl v w).comb (refl v w) p 0 := by
  rw [h.rel]
  simp only [comb,err,refl,Point.mk.injEq]
  constructor <;> first | ring1 | (repeat' apply And.intro) <;> ring

lemma refl_norm : p*(refl v w).N =
    m*(err c p v w)^2 - 2*gram m c v w*err c p v w*v.polar w + k*(v.polar w)^2 := by
  have he := congrArg N h.refl_eq
  rw [norm_comb,norm_comb,h.dot_eq,h.vnorm,h.unorm] at he
  apply mul_left_cancel₀ h.pos.ne'
  linear_combination -he

lemma b_bound (hu : u.t^2≤u.N) : (v.polar w)^2 ≤ 16*m*k := by
  have e := polar_square (v:=v) (by simpa [h.cone] using (square_le v).2) hu
  rw [h.b_eq,h.vnorm,h.unorm] at e
  apply le_of_mul_le_mul_left _ (pow_pos h.pos 2)
  linear_combination e

lemma j_bound (hu : u.t^2≤u.N) : (err c p v w)^2 ≤ 4*k^2 := by
  have e := error_square hu
  rw [h.q_eq,h.unorm] at e
  apply le_of_mul_le_mul_left _ (pow_pos h.pos 2)
  linear_combination e

end Link
end FourSquareRefinement.Collision
