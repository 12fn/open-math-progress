import OrSign6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v : Point} {n a b c K : ℤ}

lemma orient (hu : f.Contains u) (hv : f.Contains v)
    (hb : 0≤u.dot v) (ha : u.dot v<u.N) (hc : u.dot v<v.N) :
    0≤u.x*u.y ∨ 0≤v.x*v.y ∨
      (0< u.dot v ∧ 0≤(v.comb u 1 (-1)).x*(v.comb u 1 (-1)).y) := by
  by_cases pu : 0≤u.x*u.y
  · exact .inl pu
  by_cases pv : 0≤v.x*v.y
  · exact .inr (.inl pv)
  have neg {r s : Point} (hr : f.Contains r) (hs : f.Contains s)
      (pr : ¬0≤ r.x*r.y) (ps : ¬0≤ s.x*s.y) : 0< r.x*s.x*(r.dot s) :=
    forced (cone hr.choose_spec) (cone hs.choose_spec) (copolar hr hs)
      (lt_of_not_ge pr) (lt_of_not_ge ps)
  have he := neg hu hv pu pv
  have h := pos_of_mul_pos_left he hb
  have h' := pos_of_mul_pos_right he h.le
  refine .inr (.inr ⟨h',?_⟩)
  by_contra hdiff
  let z := v.comb u 1 (-1)
  have hz : f.Contains z := combine hv hu _ _
  have ua : u.dot z<0 := by
    simp only [z,comb,Point.dot];simp only [Point.dot,N] at ha
    linear_combination ha
  have va : 0< v.dot z := by
    simp only [z,comb,Point.dot];simp only [Point.dot,N] at hc
    linear_combination hc
  have a := neg_of_mul_pos_left (neg hu hz pu hdiff) ua.le
  have b := pos_of_mul_pos_left (neg hv hz pv hdiff) va.le
  have e := mul_neg_of_neg_of_pos a b
  nlinarith only [e,mul_nonneg h.le (sq_nonneg z.x)]

end FourSquareRefinement.Oriented
