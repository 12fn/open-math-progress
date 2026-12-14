import Mathlib
namespace FourSquareRefinement

structure Point where
  x : ℤ
  y : ℤ
  z : ℤ
  w : ℤ
  t : ℤ

namespace Point

def N (v : Point) := v.x^2+v.y^2+v.z^2+v.w^2
def Q (v : Point) := v.x*v.y+2*v.z*v.w-v.t^2
def dot (v u : Point) := v.x*u.x+v.y*u.y+v.z*u.z+v.w*u.w
def polar (v u : Point) := v.x*u.y+v.y*u.x+2*v.z*u.w+2*v.w*u.z-2*v.t*u.t
def comb (v u : Point) (a b : ℤ) : Point :=
  ⟨a*v.x+b*u.x,a*v.y+b*u.y,a*v.z+b*u.z,a*v.w+b*u.w,a*v.t+b*u.t⟩

lemma norm_comb (v u : Point) (a b : ℤ) :
    (v.comb u a b).N = a^2*v.N + 2*a*b*(v.dot u) + b^2*u.N := by
  simp only [N,comb,dot]
  ring

lemma cone_comb {v u : Point} (hv : v.Q=0) (hu : u.Q=0) (hp : v.polar u=0)
    (a b : ℤ) : (v.comb u a b).Q=0 := by
  simp only [Q,comb,polar] at *
  linear_combination a^2*hv + b^2*hu + a*b*hp

def reflect (v u : Point) (n s : ℤ) :=
  v.comb u (u.N-n) (2*(s*n-v.dot u))

def denominator (v u : Point) (n s : ℤ) :=
  s*(n+u.N)-2*v.dot u

lemma norm_reflect {v : Point} (u : Point) {n s : ℤ} (h : v.N=n*s^2) :
    (v.reflect u n s).N=n*(v.denominator u n s)^2 := by
  rw [reflect,norm_comb,denominator,h]
  ring

lemma distance {v : Point} (u : Point) {n s : ℤ} (h : v.N=n*s^2) :
    (v.comb u 1 (-s)).N=s*(v.denominator u n s) := by
  rw [norm_comb,denominator,h]
  ring


def Rep (v : Point) (n s : ℤ) : Prop :=
  v.Q=0 ∧ v.N=n*s^2 ∧ 0 ≤ v.x*v.y

def CanReflect (v : Point) (n s : ℤ) : Prop :=
  ∃ u : Point, u.Q=0 ∧ v.polar u=0 ∧ 0 < (v.comb u 1 (-s)).N ∧
    (v.comb u 1 (-s)).N < s^2 ∧ 0 ≤ (v.reflect u n s).x*(v.reflect u n s).y

lemma decrease {v : Point} {n s : ℤ} (hs : 0 < s) (hv : v.Rep n s)
    (hc : v.CanReflect n s) : ∃ m : ℤ, 0 < m ∧ m < s ∧ ∃ w : Point, w.Rep n m := by
  obtain ⟨u,hu,hp,h₁,h₂,hsgn⟩ := hc
  rw [distance u hv.2.1] at h₁ h₂
  refine ⟨v.denominator u n s,pos_of_mul_pos_right h₁ hs.le,?_,v.reflect u n s,
    cone_comb hv.1 hu hp _ _, norm_reflect u hv.2.1,hsgn⟩
  rw [sq] at h₂
  exact lt_of_mul_lt_mul_left h₂ hs.le

lemma two_blocked {v : Point} (hx : Odd v.x) (hy : Odd v.y)
    (hz : Odd v.z) (hw : Odd v.w) (n : ℤ) : ¬v.CanReflect n 2 := by
  rintro ⟨u,_,_,_,h,_⟩
  have bound {a : ℤ} (ha : Odd a) (b : ℤ) : 1 ≤ (1*a+ -2*b)^2 := by
    obtain ⟨r,hr⟩ := ha
    rcases (show 1 ≤ 1*a + -2*b ∨ 1*a + -2*b ≤ -1 by omega) with h|h <;> nlinarith
  simp only [comb,N] at h
  linarith [bound hx u.x,bound hy u.y,bound hz u.z,bound hw u.w]

lemma no_universal_reflection :
    ∃ n : ℤ, 0 < n ∧ ∃ v : Point, v.Rep n 2 ∧ ¬v.CanReflect n 2 := by
  refine ⟨31,by decide,⟨1,11,1,-1,3⟩,?_,two_blocked ?_ ?_ ?_ ?_ _⟩
  · unfold Rep Q N
    norm_num
  · exact ⟨0,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨-1,rfl⟩

end Point

