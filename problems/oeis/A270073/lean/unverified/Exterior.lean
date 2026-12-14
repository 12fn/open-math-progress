import MinBase
namespace FourSquareRefinement

structure Spin where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace Spin

def H (f : Spin) : ℤ := 2*f.a^2+f.b^2+2*f.c^2+f.d^2
def dot (f g : Spin) : ℤ := 2*f.a*g.a+f.b*g.b+2*f.c*g.c+f.d*g.d
def omegaPair (f g : Spin) : ℤ := f.a*g.b-f.b*g.a+f.c*g.d-f.d*g.c
def addMul (f g : Spin) (u v : ℤ) :=
  Spin.mk (u*f.a+v*g.a) (u*f.b+v*g.b) (u*f.c+v*g.c) (u*f.d+v*g.d)

def X (f g : Spin) : ℤ := f.b*g.c-f.c*g.b
def Y (f g : Spin) : ℤ := f.a*g.d-f.d*g.a
def Z (f g : Spin) : ℤ := f.c*g.a-f.a*g.c
def W (f g : Spin) : ℤ := f.b*g.d-f.d*g.b
def T (f g : Spin) : ℤ := f.c*g.d-f.d*g.c

def Produces (f g : Spin) (p : Point) : Prop :=
  f.omegaPair g=0 ∧ f.X g=p.x ∧ f.Y g=p.y ∧ f.Z g=p.z ∧ f.W g=2*p.w ∧ f.T g=p.t

lemma cone {f g : Spin} {p : Point} (h : f.Produces g p) : p.Q=0 := by
  obtain ⟨h,hx,hy,hz,hw,ht⟩ := h
  unfold Point.Q
  rw [← hx,← hy,← hz,mul_right_comm 2,← hw,← ht]
  simp only [omegaPair,X,Y,Z,W,T] at *
  linear_combination -(f.c*g.d-f.d*g.c)*h

lemma splitPair (x y : ℤ) :
    ∃ m a b u v : ℤ, x=m*a ∧ y=m*b ∧ u*a+v*b=1 := by
  rcases Nat.eq_zero_or_pos (x.gcd y) with h|h
  · obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp h
    exact ⟨0,1,0,1,0,by decide⟩
  obtain ⟨a,b,hab,hx,hy⟩ := Int.exists_gcd_one h
  obtain ⟨u,v,huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hab
  exact ⟨x.gcd y,a,b,u,v,hx.trans (mul_comm _ _),hy.trans (mul_comm _ _),huv⟩

lemma splitTriple (x y z : ℤ) :
    ∃ m a b c u v w : ℤ, x=m*a ∧ y=m*b ∧ z=m*c ∧ u*a+v*b+w*c=1 := by
  obtain ⟨d,a,b,u,v,hx,hy,he⟩ := splitPair x y
  obtain ⟨m,j,c,i,w,hd,hz,hc⟩ := splitPair d z
  refine ⟨m,j*a,j*b,c,i*u,i*v,w,by rw [hx,hd,mul_assoc],by rw [hy,hd,mul_assoc],hz,?_⟩
  linear_combination i*j*he+hc

lemma decompose (p : Point) (hp : p.Q=0) : ∃ f g : Spin, f.Produces g p := by
  obtain ⟨m,x,z,t,A,B,C,hx,hz,ht,h⟩ := splitTriple p.x p.z p.t
  by_cases hm : m=0
  · exact ⟨⟨p.y,2*p.w,0,0⟩,⟨0,0,0,1⟩,by
      simp [Produces,omegaPair,X,Y,Z,W,T,hx,hz,ht,hm]⟩
  have he : x*p.y+2*z*p.w=t*p.t := by
    apply mul_left_cancel₀ hm
    unfold Point.Q at hp
    linear_combination hp - p.y*hx - 2*p.w*hz + p.t*ht
  refine ⟨⟨-z,x,0,-t⟩,⟨A*p.t+C*p.y,B*p.t+2*C*p.w,m,2*A*p.w-B*p.y⟩,?_⟩
  simp only [Produces,omegaPair,X,Y,Z,W,T]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination -p.t*h - C*he - ht
  · linear_combination -hx
  · linear_combination p.y*h - A*he
  · linear_combination -hz
  · linear_combination 2*p.w*h - B*he
  · linear_combination -ht

end Spin
end FourSquareRefinement
