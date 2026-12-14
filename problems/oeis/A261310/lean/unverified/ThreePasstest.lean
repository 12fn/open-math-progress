import Passage
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

namespace Passage
variable {f p m D : ℕ}
theorem eliminate {a c : ℕ} (h₁ : u*a+s=v*p) (h₂ : w*c=(v+1)*p+t)
    (h₃ : d*a+v*e=m*s) (h₄ : D*c+(v+1)*f=m*t) :
    v*w*t*d*p + u*w*v*e*t =
      (v+1)*u*s*D*p + u*w*(v+1)*f*s + s*t*(w*d+u*D) := by
  linarith only [congrArg (· * (w*t*d)) h₁,congrArg (· * (u*s*D)) h₂,
    congrArg (· * (u*w*t)) h₃,congrArg (· * (u*w*s)) h₄]

theorem coarse {A B x y : ℕ} (hl : A*p+x=B*p+y) (hy : x < y) : p+x ≤ y := by
  have hh : B < A := by
    by_contra! ha
    have := Nat.mul_le_mul_right p ha
    omega
  have ht := Nat.mul_le_mul_right p hh
  rw [Nat.succ_mul] at ht
  omega

theorem estimate
    (hh : v*w*t*d*p + u*w*v*e*t =
      (v+1)*u*s*D*p + u*w*(v+1)*f*s + s*t*(w*d+u*D))
    (hu : 0 < u) (hd : 0 < D) (hs : 0 < s) (ht : 0 < t)
    (hc : v*e*t ≤ (v+1)*f*s) :
    p + u*w*v*e*t ≤ u*w*(v+1)*f*s + s*t*(w*d+u*D) := by
  apply coarse (A:=v*w*t*d) (B:=(v+1)*u*s*D)
  · rwa [←add_assoc]
  · have hv : 0 < s*t*(w*d+u*D) := by positivity
    linarith only [hv,Nat.mul_le_mul_left (u*w) hc]

theorem clock_sign {α β : ℕ} (ha : s+1 = 11*α) (hb : t+1 = 11*β)
    (hc : β ≤ α ∨ v ≤ s) : v*(10*α)*t ≤ (v+1)*(10*β)*s := by
  have hh : α*t+α=β*s+β := by
    linarith only [congrArg (· * β) ha,congrArg (α * ·) hb]
  rcases hc with hc|hc
  · linarith only [Nat.mul_le_mul_left v (show α*t ≤ β*s by omega),Nat.zero_le (β*s)]
  · linarith only [Nat.mul_le_mul_right β hc,congrArg (v * ·) hh,Nat.zero_le (v*α)]

end Passage
end ZeroSpacing

