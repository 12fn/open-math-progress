import Polar5
namespace FourSquareRefinement.Collision
open Point
variable {u v w : Point} {p m k d b j c : ℤ}

structure Link (p m k c : ℤ) (v u w : Point) : Prop where
  pos : 0<p
  vnorm : v.N=p*m
  unorm : u.N=p*k
  cone : v.Q=0
  rel : u=v.comb w c p

namespace Link
variable (h : Link p m k c v u w)
def gram (m c : ℤ) (v w : Point) := c*m+v.dot w
def err (c p : ℤ) (v w : Point) := c*v.polar w+p*w.Q
def refl (v w : Point) := v.comb w w.Q (-v.polar w)

include h

lemma dot_eq : v.dot u=p*gram m c v w := by
  rw [h.rel]
  have e := h.vnorm
  unfold gram dot comb
  unfold N at e
  dsimp
  linear_combination c * e

lemma q_eq : u.Q=p*err c p v w := by
  rw [h.rel,cone_expand,h.cone,err]; ring

lemma b_eq : v.polar u=p*v.polar w := by
  rw [h.rel]
  have e := h.cone
  unfold polar comb
  unfold Q at e
  dsimp
  linear_combination 2*c*e

lemma reduced : m*c^2-2*gram m c v w*c+k=p*w.N := by
  have e := h.unorm
  rw [h.rel,norm_comb,h.vnorm] at e
  apply mul_left_cancel₀ h.pos.ne'
  unfold gram
  linear_combination -e

lemma disc : (gram m c v w-m*c)^2=gram m c v w^2-m*k+p*m*w.N := by
  linear_combination m*h.reduced

lemma dot_le : gram m c v w^2≤ m*k := by
  have e := dot_square v u
  rw [h.dot_eq,h.vnorm,h.unorm] at e
  apply le_of_mul_le_mul_left _ (pow_pos h.pos 2)
  linear_combination e

end Link

end FourSquareRefinement.Collision
