import OrMain6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

def best (a b c : ℤ) (u v : Point) : ℤ :=
  if 0≤u.x*u.y then a else if 0≤v.x*v.y then c else a+c-2*b

def InSpan (u v w : Point) := ∃ i j : ℤ, u.comb v i j=w

lemma lower_form (ha : 0<a) (hb : 0≤b) (hr : 2*b≤a) (hc : a≤c)
    (hi : i≠0) (hj : j≠0) : a+c-2*b≤a*i^2+2*b*i*j+c*j^2 := by
  have hi' := Int.add_one_le_of_lt (sq_pos_of_ne_zero hi)
  have hj' := Int.add_one_le_of_lt (sq_pos_of_ne_zero hj)
  linear_combination mul_le_mul_of_nonneg_left hi' (show 0≤a-b by omega) +
    mul_le_mul_of_nonneg_left hj' (show 0≤c-b by omega) +
    mul_nonneg hb (sq_nonneg (i+j))

lemma min_form (ha : 0<a) (hb : 0≤b) (hr : 2*b≤a) (hc : a≤c) (ht : i≠0 ∨ j≠0)
    (hx : 0≤(u.comb v i j).x*(u.comb v i j).y) :
    best a b c u v≤a*i^2+2*b*i*j+c*j^2 := by
  by_cases hi : i=0
  · subst i
    have hj := ht.resolve_left (not_not.mpr rfl)
    have hz := sq_pos_of_ne_zero hj
    have hv : 0≤v.x*v.y := by
      apply nonneg_of_mul_nonneg_right (a:=j^2) _ hz
      simp only [comb] at hx
      linear_combination hx
    simp only [best,if_pos hv]
    split <;> nlinarith
  by_cases hj : j=0
  · subst j
    have hz := sq_pos_of_ne_zero hi
    have hu : 0≤u.x*u.y := by
      apply nonneg_of_mul_nonneg_right (a:=i^2) _ hz
      simp only [comb] at hx
      linear_combination hx
    simp only [best,if_pos hu]
    nlinarith
  have he := lower_form ha hb hr hc hi hj
  unfold best
  split_ifs <;> omega
end FourSquareRefinement.Oriented
