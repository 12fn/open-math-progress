import RayIff5
namespace FourSquareRefinement.Collision
open Point
variable {u v w : Point} {p m k d b j c : ℤ}

lemma norm_nonneg (v : Point) : 0≤v.N := by unfold N; positivity

lemma dot_square (v w : Point) : v.dot w ^ 2 ≤ v.N*w.N := by
  have e := norm_nonneg (v.comb w (w.N) (-(v.dot w)))
  rw [norm_comb] at e
  by_cases hw : w.N=0
  · unfold N at hw
    have hx : w.x=0 := by nlinarith [sq_nonneg w.y,sq_nonneg w.z,sq_nonneg w.w]
    have hy : w.y=0 := by nlinarith [sq_nonneg w.x,sq_nonneg w.z,sq_nonneg w.w]
    have hz : w.z=0 := by nlinarith [sq_nonneg w.y,sq_nonneg w.x,sq_nonneg w.w]
    have hu : w.w=0 := by nlinarith [sq_nonneg w.y,sq_nonneg w.z,sq_nonneg w.x]
    simp [N,dot,hx,hy,hz,hu]
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw))
  linarith only [e]

lemma cone_expand (v w : Point) (c p : ℤ) :
    (v.comb w c p).Q=c^2*v.Q+c*p*v.polar w+p^2*w.Q := by
  simp only [Q,comb,polar]; ring

lemma square_le (v : Point) :
    -v.N ≤ v.Q+v.t^2 ∧ v.Q+v.t^2≤v.N := by
  simp only [N,Q]
  constructor <;> nlinarith [sq_nonneg (v.x+v.y),sq_nonneg (v.x-v.y),
    sq_nonneg (v.z+v.w),sq_nonneg (v.z-v.w)]

end FourSquareRefinement.Collision
