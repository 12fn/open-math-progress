import TurnMod
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v q r d e : ℕ}
variable {k f : ℕ}
namespace Nearest
variable (w : Nearest b n i j k)
include w

theorem outer_cap (h : Cycle b n) (he : j-i+e=g j) (hf : k-j+f=g k)
    (hd : q ∣ g k) (hm : e ≡ f [MOD q]) (hne : detGap i j ≠ 5*postNum i) :
    g i*q < jumpLevel i := by
  have ht := w.mod_last h he hf hd hm
  have ha := h.high_det (A:=1) w.mid (by rw [one_mul];exact (h.gap_control w.mid).1)
  rw [w.first,mul_one,heightAfter] at ha
  have hq : q < denom i+5*postNum i := by
    have := denom_strict i
    rcases lt_or_gt_of_ne hne with hh|hh
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hh) ((Nat.modEq_iff_dvd' hh.le).mp ht)
      omega
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hh) ((Nat.modEq_iff_dvd' hh.le).mp ht.symm)
    omega
  obtain ⟨hl,hi,hj,hk⟩ := w.indices
  rw [jumpLevel,h.post_eq hl (by omega),denom_eq i,←mul_assoc,←add_mul,mul_comm (g i)]
  exact Nat.mul_lt_mul_of_pos_right hq (g_positive _)

theorem straight (h : Cycle b n) (he : j-i+e=g j) (hf : k-j+e=g k)
    (hd : detGap i j = 5*postNum i) :
    detGap i k = heightAfter i := by
  have hv := w.change_loss h he hf
  rw [hd,←mul_assoc 2,show 2*5=10 by decide] at hv
  exact Nat.eq_of_mul_eq_mul_right (g_positive k) (by omega)

theorem straight_post (h : Cycle b n) (he : j-i+e=g j) (hf : k-j+e=g k)
    (hd : detGap i j = 5*postNum i) :
    10 < denom k ∧ denom i*(postNum k+2) = postNum i*(denom k-10) := by
  have hv := w.straight h he hf hd
  have hh := denom_strict i
  unfold detGap heightAfter at hv
  rw [mul_add,mul_one] at hv
  constructor
  · by_contra! hn
    have := Nat.mul_le_mul_left (postNum i) hn
    rw [mul_comm _ 10] at this
    omega
  rw [mul_add,Nat.mul_sub,mul_comm (postNum i) 10]
  omega

end Nearest
end ZeroSpacing
#check Nat.coprime_div_gcd_div_gcd
#check Nat.gcd_div_gcd_div_gcd
#check Nat.dvd_div_gcd_of_dvd_mul
#check Nat.dvd_of_dvd_mul_left_of_coprime
