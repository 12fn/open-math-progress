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


def left (p : Point) := p.x+p.y
def right (p : Point) := p.z+p.w

lemma zeroNorm {p : Point} (hq : p.Q=0) (hl : p.left=0) (hr : p.right=0) : p.N=0 := by
  unfold Q at hq
  unfold left at hl
  unfold right at hr
  unfold N
  nlinarith [sq_nonneg p.t,sq_nonneg p.x,sq_nonneg p.z,
    congrArg (fun a : ℤ => a^2) hl,congrArg (fun a : ℤ => a^2) hr,
    sq_nonneg p.y, sq_nonneg p.w]

lemma direction {p u : Point} (hq : p.Q=0) (hp : (p.comb u 1 1).Q=0)
    (hm : (p.comb u 1 (-1)).Q=0) : u.Q=0 := by
  unfold Q comb at *
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  linear_combination hp + hm - 2*hq

def triple (p q r : Point) (a b c : ℤ) := (p.comb q a b).comb r 1 c

lemma tripleLeft (p q r : Point) (a b c : ℤ) :
    (triple p q r a b c).left = a*p.left+b*q.left+c*r.left := by
  unfold triple comb left
  ring

lemma tripleRight (p q r : Point) (a b c : ℤ) :
    (triple p q r a b c).right = a*p.right+b*q.right+c*r.right := by
  unfold triple comb right
  ring

lemma projectedKernel (p q r : Point) :
    ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      (triple p q r a b c).left=0 ∧ (triple p q r a b c).right=0 := by
  simp only [tripleLeft,tripleRight]
  by_cases h : p.left*q.right-p.right*q.left = 0
  · by_cases h₁ : p.left = 0
    · by_cases h₂ : p.right = 0
      · exact ⟨1,0,0,by simp [h₁,h₂]⟩
      · exact ⟨q.right,-p.right,0,Or.inr (.inl (neg_ne_zero.mpr h₂)),
          by linear_combination h,by ring⟩
    · exact ⟨q.left,-p.left,0,Or.inr (.inl (neg_ne_zero.mpr h₁)),
        by ring,by linear_combination -h⟩
  exact ⟨q.left*r.right-q.right*r.left,r.left*p.right-r.right*p.left,
    p.left*q.right-p.right*q.left,Or.inr (.inr h),by ring,by ring⟩


theorem ternaryCone (base p q r : Point) (hb : base.Q=0)
    (h : ∀ a b c k : ℤ, (base.comb (triple p q r a b c) 1 k).Q=0) :
    ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ (triple p q r a b c).N=0 := by
  obtain ⟨a,b,c,hn,hl,hr⟩ := projectedKernel p q r
  exact ⟨a,b,c,hn,zeroNorm (direction hb (h a b c _) (h a b c _)) hl hr⟩

def cross (u : Point) := u.x*u.y+2*u.z*u.w

lemma kernelCross (u : Point) (hl : u.left=0) (hr : u.right=0) :
    u.N=0 ∨ u.cross ≤ -1 := by
  unfold left at hl
  unfold right at hr
  have h₁ : u.y = -u.x := by omega
  have h₂ : u.w = -u.z := by omega
  unfold N cross
  rw [h₁,h₂]
  by_cases h : u.x^2+2*u.z^2 = 0
  · left
    nlinarith [sq_nonneg u.x,sq_nonneg u.z]
  right
  have : 0 ≤ u.x^2+2*u.z^2 := by positivity
  have : 1 ≤ u.x^2+2*u.z^2 := by omega
  linarith

lemma crossSum (v u : Point) (k : ℤ) :
    (v.comb u 1 k).cross + (v.comb u 1 (-k)).cross = 2*v.cross+2*k^2*u.cross := by
  simp only [comb,cross]
  ring


lemma crossDirection (base u : Point) (h : ∀ k : ℤ, IsSquare (base.comb u 1 k).cross)
    (hl : u.left=0) (hr : u.right=0) : u.N=0 := by
  apply (kernelCross u hl hr).resolve_right
  intro hu
  let k := base.cross+1
  have h₁ : base.cross < k^2 := by
    unfold k
    nlinarith [sq_nonneg (2*base.cross+1)]
  obtain ⟨a,ha⟩ := h k
  obtain ⟨b,hb⟩ := h (-k)
  have h₂ := crossSum base u k
  rw [ha,hb] at h₂
  nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg k),sq_nonneg a,sq_nonneg b]

theorem rankBound (base p q r : Point)
    (h : ∀ a b c : ℤ, IsSquare (base.comb (triple p q r a b c) 1 1).cross) :
    ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ (triple p q r a b c).N=0 := by
  obtain ⟨a,b,c,hn,hl,hr⟩ := projectedKernel p q r
  refine ⟨a,b,c,hn,crossDirection base _ ?_ hl hr⟩
  intro k
  have he : (base.comb (triple p q r a b c) 1 k).cross =
      (base.comb (triple p q r (k*a) (k*b) (k*c)) 1 1).cross := by
    simp only [triple,comb,cross]
    ring
  rw [he]
  apply h

end Point

