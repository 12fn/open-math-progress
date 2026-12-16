import OrHNF6
namespace FourSquareRefinement.Oriented
open Point Spin
variable {f : Spin} {u v w : Point} {n a b c K i j : ℤ}

open Cornacchia
variable {A B C d e h m : ℤ}

lemma class_frame (hf : f.Fixed u v)
    (hs : Class n u.N (u.dot v) v.N d e h) (hk : 0< u.N*v.N-(u.dot v)^2) :
    Frame f n (u.N*v.N-(u.dot v)^2)
      (e*(u.N/d)) ((u.N/d)*h+u.dot v) (F u.N (u.dot v) v.N h d/n)
      (u.comb v e 0) (u.comb v h d) := by
  have ht : 0<n := by rw [hs.prod];exact mul_pos hs.hd hs.hN
  have hm := Int.mul_ediv_cancel' hs.divisor
  have hn := Int.mul_ediv_cancel' hs.root
  have hx : d*(u.N/d)=u.N := by exact hm
  have hy : n*(F u.N (u.dot v) v.N h d/n)=F u.N (u.dot v) v.N h d := by exact hn
  refine ⟨combine hf.full.1 hf.full.2.1 _ _,combine hf.full.1 hf.full.2.1 _ _,ht,?_,hk,?_,?_,?_⟩
  · generalize u.N/d = g at hx ⊢
    generalize F u.N (u.dot v) v.N h d/n = t at hy ⊢
    rw [hs.prod] at hy
    unfold F at hy
    apply mul_left_cancel₀ (pow_ne_zero 2 hs.hd.ne')
    linear_combination d*g*hy+(d^2*v.N-d*g*h^2)*hx
  · rw [norm_comb,hs.prod]
    linear_combination -e^2*hx
  · rw [norm_comb,hy];unfold F;ring
  rw [bilinear,hs.prod]
  linear_combination -e*h*hx
end FourSquareRefinement.Oriented
