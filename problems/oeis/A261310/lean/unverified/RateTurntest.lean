import RateCube
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v : ℕ} {l : List ℕ}


theorem form_det {x y : ℕ} (hl : u*t ≤ s*v) :
    Nat.gcd (s*x+t*y) (u*x+v*y) ∣ (s*v-u*t)*Nat.gcd x y := by
  let d := Nat.gcd (s*x+t*y) (u*x+v*y)
  have h1 : d ∣ s*x+t*y := Nat.gcd_dvd_left _ _
  have h2 : d ∣ u*x+v*y := Nat.gcd_dvd_right _ _
  have hx := Nat.dvd_sub (dvd_mul_of_dvd_left h1 v) (dvd_mul_of_dvd_left h2 t)
  have hy := Nat.dvd_sub (dvd_mul_of_dvd_left h2 s) (dvd_mul_of_dvd_left h1 u)
  have he := Nat.sub_add_cancel hl
  have h3 : (s*x+t*y)*v = (s*v-u*t)*x + (u*x+v*y)*t := by
    linarith only [congrArg (· * x) he]
  have h4 : (u*x+v*y)*s = (s*v-u*t)*y + (s*x+t*y)*u := by
    linarith only [congrArg (· * y) he]
  rw [h3,Nat.add_sub_cancel] at hx
  rw [h4,Nat.add_sub_cancel] at hy
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd hx hy

namespace Cycle
variable (h : Cycle b n)
include h

theorem rate_factor (hi : b ≤ i) (hn : i < n) (s t : ℕ) :
    rateLevel s t i = (s*denom i+t*heightAfter i)*g i := by
  rw [rateLevel,denom_eq i,h.post_eq hi hn,heightAfter]
  ring

theorem rate_turn (hi : b ≤ i) (hn : i < n) (hl : u*t ≤ s*v) :
    Nat.gcd (rateLevel s t i) (rateLevel u v i) ∣
      (s*v-u*t)*postFactor i*g i := by
  rw [h.rate_factor hi hn,h.rate_factor hi hn,Nat.gcd_mul_right,←height_factor]
  exact mul_dvd_mul (form_det hl) (dvd_refl _)

theorem rate_post (hi : b ≤ i) (hn : i < n) (s t : ℕ) :
    Nat.gcd (rateLevel s t i) (C (i+1)-10) =
      Nat.gcd (s*denom i) (heightAfter i)*g i := by
  rw [h.rate_factor hi hn,h.candidate_post hi hn,Nat.add_sub_cancel,Nat.gcd_mul_right,
    Nat.gcd_add_mul_right_left]


theorem rate_pre (hi : b < i) (hn : i < n) (s t : ℕ) :
    Nat.gcd (rateLevel s t i+10*t*g i) (C i) = Nat.gcd s (heightBefore i)*g i := by
  have hc : (denom i).Coprime (heightBefore i) := by
    rw [heightBefore,heightAfter,add_assoc,show 10*postNum i+10=10*(postNum i+1) by omega,
      Nat.coprime_self_add_right]
    exact (denom_clean i).mul_right (pre_coprime (h.pre_eq hi hn))
  rw [h.rate_factor hi.le hn,h.candidate_pre hi hn,←add_mul,
    show s*denom i+t*heightAfter i+10*t=s*denom i+t*heightBefore i by unfold heightBefore;ring,
    Nat.gcd_mul_right,Nat.gcd_add_mul_right_left,hc.gcd_mul_right_cancel]

end Cycle
end ZeroSpacing

