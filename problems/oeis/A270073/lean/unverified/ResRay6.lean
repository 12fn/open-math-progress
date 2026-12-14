import LongSave6
namespace FourSquareRefinement.Ratios
open Point Collision
variable {v u w : Point} {p m k j l d b c : ℤ}

structure Pair (p m k j l d b c : ℤ) (v u w : Point) : Prop where
  hp : 0<p
  hm : 0< m
  hk : 0<k
  nv : v.N=p*m
  nu : u.N=p*k
  qv : v.Q=p*j
  qu : u.Q=p*l
  dv : v.dot u=p*d
  bv : v.polar u=p*b
  tv : v.t^2≤v.N
  tu : u.t^2≤u.N
  rel : u=v.comb w c p

lemma of_comb (hp : 0<p) (hm : 0< m) (hk : 0<k)
    (nv : v.N=p*m) (nu : u.N=p*k) (qv : v.Q=p*j) (qu : u.Q=p*l)
    (tv : v.t^2≤v.N) (tu : u.t^2≤u.N) (rel : u=v.comb w c p) :
    ∃ d b, Pair p m k j l d b c v u w := by
  refine ⟨c*m+v.dot w,2*c*j+v.polar w,hp,hm,hk,nv,nu,qv,qu,?_,?_,tv,tu,rel⟩
  · rw [rel]
    simp only [dot,comb]
    unfold N at nv
    linear_combination c*nv
  · rw [rel]
    simp only [polar,comb]
    unfold Q at qv
    linear_combination 2*c*qv

def res (m k j l d b : ℤ) :=
  (m*l-k*j)^2-(m*b-2*d*j)*(2*d*l-k*b)

lemma pair_rel (h : Pair p m k j l d b c v u w) :
    m*c^2-2*d*c+k=p*w.N ∧ j*c^2-b*c+l=p*w.Q := by
  have e : v.comb u (-c) 1 = w.comb w p 0 := by
    rw [h.rel]
    simp only [comb,Point.mk.injEq]
    repeat' apply And.intro <;> try ring1
  have a := congrArg N e
  have z := congrArg Q e
  rw [norm_comb,norm_comb,h.nv,h.nu,h.dv] at a
  rw [cone_expand,cone_expand,h.qv,h.qu,h.bv] at z
  constructor <;> apply mul_left_cancel₀ h.hp.ne'
  · linear_combination a
  · linear_combination z

lemma res_dvd (h : Pair p m k j l d b c v u w) : p ∣ res m k j l d b := by
  obtain ⟨a,z⟩ := pair_rel h
  have h₁ : m*l-k*j=c*(m*b-2*d*j)+p*(m*w.Q-j*w.N) := by
    linear_combination m*z-j*a
  have h₂ : 2*d*l-k*b=c*(m*l-k*j)+p*((2*d-c*m)*w.Q+(c*j-b)*w.N) := by
    linear_combination (2*d-c*m)*z+(c*j-b)*a
  use (m*l-k*j)*(m*w.Q-j*w.N)-(m*b-2*d*j)*((2*d-c*m)*w.Q+(c*j-b)*w.N)
  unfold res
  linear_combination (m*l-k*j)*h₁-(m*b-2*d*j)*h₂

end FourSquareRefinement.Ratios
