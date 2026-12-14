import Mathlib
namespace FourSquares13
def Good (n : ℕ) : Prop :=
  ∃ x y z w : ℕ, 0 < x ∧ z ≤ y ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    IsSquare ((x + 3 * y + 13 * z) * x * y * z)

end FourSquares13

namespace FourSquares13

/-- The ordered four-square question in Conjecture 4.13(ii) of
Z.-W. Sun, Refining Lagrange's four-square theorem, J. Number Theory
175 (2017), 167–190, https://arxiv.org/pdf/1604.06723#page=22. -/
def Sun413ii : Prop :=
  ∀ n : ℤ, 0 < n → ∃ x y z w r : ℤ, 0 < x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ w ∧
    y ≥ z ∧ n = x^2+y^2+z^2+w^2 ∧ x*y*z*(x+3*y+13*z) = r^2

theorem sun_equivalence : (∀ n : ℕ, 0 < n → Good n) ↔ Sun413ii := by
  constructor
  · intro h n hn
    lift n to ℕ using hn.le
    obtain ⟨x,y,z,w,hx,hzy,he,r,hr⟩ := h n (by omega)
    refine ⟨x,y,z,w,r,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
    · exact_mod_cast he
    · have e : x*y*z*(x+3*y+13*z) = r^2 := by rw [sq,← hr]; ring
      exact_mod_cast e
  · intro h n hn
    obtain ⟨x,y,z,w,r,hx,hy,hz,hw,hzy,he,hr⟩ := h n (by omega)
    lift x to ℕ using hx.le
    lift y to ℕ using hy
    lift z to ℕ using hz
    lift w to ℕ using hw
    refine ⟨x,y,z,w,by omega,by omega,?_,r.natAbs,?_⟩
    · exact_mod_cast he
    · rw [← sq]
      zify
      rw [Int.natCast_natAbs,sq_abs,← hr]
      ring

end FourSquares13
#print axioms FourSquares13.sun_equivalence
