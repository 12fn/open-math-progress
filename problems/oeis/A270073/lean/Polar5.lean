import Gram5
namespace FourSquareRefinement.Collision
open Point
variable {u v w : Point} {p m k d b j c : ℤ}

def dual (v : Point) : Point := ⟨v.y,v.x,2*v.w,2*v.z,0⟩

lemma polar_square (hv : v.t^2≤v.N) (hu : u.t^2≤u.N) :
    (v.polar u)^2≤16*v.N*u.N := by
  have hn : (dual v).N≤4*v.N := by
    unfold dual N; dsimp; nlinarith
  have e : v.polar u=(dual v).dot u-2*v.t*u.t := by
    unfold dual dot polar; dsimp; ring
  have h₁ := (dot_square (dual v) u).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg u))
  have h₂ := mul_le_mul hv hu (sq_nonneg _) (norm_nonneg _)
  rw [e]
  nlinarith only [h₁,h₂,sq_nonneg ((dual v).dot u+2*v.t*u.t)]

lemma error_square (hu : u.t^2≤u.N) : u.Q^2≤4*u.N^2 := by
  obtain ⟨h₁,h₂⟩ := square_le u
  have a : -2*u.N ≤ u.Q := by linarith
  have b : u.Q ≤ 2*u.N := by nlinarith [norm_nonneg u]
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

lemma vanishing (hn : v.N=0) (hq : v.Q=0) : v=⟨0,0,0,0,0⟩ := by
  cases v with
  | mk x y z w t =>
    simp only [N,Q] at hn hq
    have a : x=0 := by nlinarith [sq_nonneg y,sq_nonneg z,sq_nonneg w]
    have b : y=0 := by nlinarith [sq_nonneg x,sq_nonneg z,sq_nonneg w]
    have c : z=0 := by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg w]
    have d : w=0 := by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]
    simp [a,b,c,d] at hq
    simp [a,b,c,d,hq]

end FourSquareRefinement.Collision
