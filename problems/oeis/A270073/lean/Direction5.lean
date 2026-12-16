import SmallGram5
namespace FourSquareRefinement.Collision
open Point
variable {u v w : Point} {p m k d b j c : ℤ}

namespace Link
variable {n : ℕ} [Fact n.Prime] (h : Link n m k c v u w)
include h

theorem direction (hr : n%40=31 ∨ n%40=39) (hc : ¬(n:ℤ) ∣ c) (hq : u.Q=0)
    (hl : m*k≤10) :
    ∃ d : ℤ, d^2=m*k ∧ v.comb u d (-m)=⟨0,0,0,0,0⟩ := by
  have hz := h.rigid hr hc hq hl
  have h₀ : (30:ℤ)<n := by omega
  obtain ⟨hb,_⟩ := h.shared Fact.out hc hq (by nlinarith)
  refine ⟨_,hz,vanishing ?_ (cone_comb h.cone hq (by rw [h.b_eq,hb,mul_zero]) _ _)⟩
  rw [norm_comb,h.dot_eq,h.vnorm,h.unorm]
  linear_combination -(n:ℤ)*m*hz

theorem same (hr : n%40=31 ∨ n%40=39) (hc : ¬(n:ℤ) ∣ c) (hq : u.Q=0)
    (hm : 0 < m) (hl : m*m≤10) (he : k=m) :
    u=v ∨ u=v.comb v (-1) 0 := by
  subst k
  obtain ⟨d,hd,he⟩ := h.direction hr hc hq hl
  rw [← sq] at hd
  cases u; cases v
  simp only [comb,Point.mk.injEq,neg_mul,zero_mul,add_zero,one_mul] at he ⊢
  obtain ⟨a,b,c,d,e⟩ := he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with hh|hh
  · left; rw [hh] at a b c d e; and_intros <;> apply mul_left_cancel₀ hm.ne' <;> linarith
  right
  rw [hh] at a b c d e
  and_intros <;> apply mul_left_cancel₀ hm.ne' <;> linarith
end Link

end FourSquareRefinement.Collision
