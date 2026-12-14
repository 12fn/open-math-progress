import SizeCeiling
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

variable {N x : ℕ} {E : Finset ℕ}

theorem Fine.eligible.high (he : Fine.eligible E b x i) (hx : x ≤ 62) :
    1001*X b < 7000*g i := by
  have hh : 20^62*(21^23*X b) ≤ 21^62*(20^23*g i) := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hx
    rw [hd,pow_add,pow_add,mul_right_comm (20^x),mul_right_comm (21^x)]
    exact Nat.mul_le_mul he.2 (Nat.pow_le_pow_left (by decide) _)
  have hg := g_positive i
  have hp : 1001*(21^62*20^23) < 7000*(20^62*21^23) := by decide +kernel
  have := Nat.mul_lt_mul_of_pos_right hp hg
  rw [←mul_assoc,←mul_assoc] at hh
  omega

namespace Cycle
variable (h : Cycle b n)
include h

theorem third_unique (hi : b < i) (hj : j < n) (hij : i < j)
    (hd : denom i=3) (he : denom j=3) : False := by
  have hx := (h.size hi (hij.trans hj).le).1
  have hm : postNum i ≤ 1 := by
    by_contra! hp
    have hh := Nat.mul_le_mul_right (g i) (show 3 ≤ postNum i+1 by omega)
    rw [←h.pre_eq hi (hij.trans hj),←hd,←denom_eq] at hh
    omega
  have hg := (h.gap_equations hi.le hij hj).1
  rw [detGap,hd,he] at hg
  omega

theorem third_forced (hi : i ∈ bucket E (b+1) n) (hx : x ≤ 62)
    (he : Fine.eligible E b x i) (hh : 1000*expense E b n ≤ X b) :
    denom i=3 := by
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_bucket.mp hi
  have hv := (h.size hl hr.le).1
  have hg := Nat.gcd_le_left (X i) (Nat.pos_of_ne_zero (h.mid i hl hr))
  change g i ≤ a i at hg
  have h₁ : denom i ≠ 1 := by
    have ha := denom_eq i
    intro hu;rw [hu,one_mul] at ha;omega
  have h₅ : denom i ≠ 5 := by intro hd;have := denom_clean i;rw [hd] at this;exact absurd this (by decide)
  by_contra hn
  have hd : 7 ≤ denom i := by have := denom_mod_two i;omega
  have hq := Nat.mul_le_mul_right (g i) hd
  rw [←denom_eq] at hq
  have ht : X i ≤ X b + expense E b n := by unfold X expense;omega
  have := he.high hx
  omega

end Cycle
end ZeroSpacing
#check ZeroSpacing.Fine.ratio_small
