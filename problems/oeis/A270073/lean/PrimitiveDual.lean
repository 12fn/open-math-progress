import Projection
namespace FourSquareRefinement.Spin
open Point

lemma primitiveDual {v : Point} (hs : Primitive v) :
    ∃ w : Point, v.polar w=2 := by
  obtain ⟨m,a,b,c,i,j,k,hx,hy,hz,hm⟩ := splitTriple v.x v.y v.z
  obtain ⟨d,r,s,u,t,hd,hw,ht⟩ := splitPair m v.w
  have hd' : d^2=1 := by
    apply hs
    · rw [hx,hd]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · rw [hy,hd]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · rw [hz,hd]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · exact ⟨s,hw⟩
  refine ⟨⟨2*d*u*j,2*d*u*i,d*t,d*u*k,0⟩,?_⟩
  simp only [polar,hx,hy,hz,hw,hd]
  linear_combination 2*d^2*u*r*hm+2*d^2*ht+2*hd'

def Box (v : Point) (M : ℤ) :=
  |v.x| ≤ M ∧ |v.y| ≤ M ∧ |v.z| ≤ M ∧ |v.w| ≤ M ∧ |v.t| ≤ M

lemma bounded {p : Point} (hq : p.Q=0) (hp : p.N ≤ 3000) : Box p 60 := by
  have hh (x : ℤ) (h : x^2 ≤ 3000) : |x| ≤ 60 := by nlinarith [sq_abs x]
  unfold N at hp
  unfold Q at hq
  refine ⟨hh _ ?_,hh _ ?_,hh _ ?_,hh _ ?_,hh _ ?_⟩ <;>
    nlinarith [sq_nonneg p.x,sq_nonneg p.y,sq_nonneg p.z,sq_nonneg p.w,
      sq_nonneg (p.x-p.y),sq_nonneg (p.z-p.w)]

lemma pairBound {p q : Point} {M L : ℤ} (hp : Box p M) (hq : Box q L) :
    |p.polar q| ≤ 8*M*L := by
  obtain ⟨ha,hb,hc,hd,he⟩ := hp
  obtain ⟨ha',hb',hc',hd',he'⟩ := hq
  have hu : 0 ≤ M := (abs_nonneg _).trans ha
  have prod (a b : ℤ) (ha : |a| ≤ M) (hb : |b| ≤ L) : |a*b| ≤ M*L := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hu
  rw [polar,mul_assoc (2:ℤ) p.z,mul_assoc (2:ℤ) p.w,mul_assoc (2:ℤ) p.t]
  apply abs_le.mpr
  obtain ⟨_,_⟩ := abs_le.mp (prod _ _ ha hb')
  obtain ⟨_,_⟩ := abs_le.mp (prod _ _ hb ha')
  obtain ⟨_,_⟩ := abs_le.mp (prod _ _ hc hd')
  obtain ⟨_,_⟩ := abs_le.mp (prod _ _ hd hc')
  obtain ⟨_,_⟩ := abs_le.mp (prod _ _ he he')
  constructor <;> linarith

end FourSquareRefinement.Spin
