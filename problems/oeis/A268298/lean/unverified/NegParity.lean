import NegExcept
open Finset OMA.S_oeis_a268298
namespace A268298


def twoDelta (p i j : ℕ) : ℤ :=
  3*↑((p*2^j).choose (3*2^i)) - ↑((3*p*2^j).choose (2^i))

def twoBase (i j : ℕ) : ℤ :=
  3*↑((2^j+3*2^i-1).choose (3*2^i)) - ↑((3*2^j+2^i-1).choose (2^i))

lemma two_parity {n : ℕ} :
    (n.choose 3:ℤ) ≡ (if n%4=3 then 1 else 0) [ZMOD 2] := by
  have h := lucasC_mod Nat.prime_two 2 n 3
  simp only [lucasC,← choose_short,Nat.cast_ofNat] at h
  apply h.trans
  norm_num
  have hu : (n:ℤ)%2 ≤ 1 := by omega
  have hv : ((n:ℤ)/2)%2 ≤ 1 := by omega
  have hu0 : 0 ≤ (n:ℤ)%2 := by omega
  have hv0 : 0 ≤ ((n:ℤ)/2)%2 := by omega
  interval_cases h1 : (n:ℤ)%2 <;> interval_cases h2 : ((n:ℤ)/2)%2 <;> split <;> first | omega | decide

lemma two_last {p u c : ℕ} (hu : 2 ≤ u) (hc : p+1=2^u*c) :
    twoDelta p (u+1) 1 ≡ twoBase (u+1) 1 + (if c%4=2 then 1 else 0) [ZMOD 2] := by
  have hx : 4 ≤ 2^u := Nat.pow_le_pow_right (by decide : 0 < 2) hu
  have hc0 : 0 < c := by by_contra! hn;rw [show c=0 by omega,mul_zero] at hc;omega
  have h1 := two_choose_scale 3 (p*2^1) (u+1)
  have h2 := two_choose_scale 1 (3*p*2^1) (u+1)
  rw [one_mul,Nat.choose_one_right] at h2
  have h3 := two_choose_scale 1 (3*2^1+2^(u+1)-1) (u+1)
  rw [one_mul,Nat.choose_one_right,show (3*2^1+2^(u+1)-1)/2^(u+1)=1 by
    rw [pow_succ 2 u];apply Nat.div_eq_of_lt_le <;> omega,Nat.cast_one] at h3
  have h4 := two_choose_scale 3 (2^1+3*2^(u+1)-1) (u+1)
  rw [show (2^1+3*2^(u+1)-1)/2^(u+1)=3 by
    rw [pow_succ 2 u];apply Nat.div_eq_of_lt_le <;> omega,Nat.choose_self,Nat.cast_one] at h4
  have e1 : p*2^1/2^(u+1)=c-1 := by
    rw [pow_succ 2 u]
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul,one_mul,mul_comm c,mul_right_comm (2^u) 2];omega
    rw [Nat.sub_add_cancel hc0,mul_comm c,mul_right_comm (2^u) 2];omega
  have e2 : 3*p*2^1/2^(u+1)=3*c-1 := by
    rw [pow_succ 2 u]
    have he : (3*c)*(2^u*2)=6*(2^u*c) := by ring
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul,one_mul,he];omega
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 3*c),he];omega
  rw [e1] at h1
  rw [e2] at h2
  apply (((h1.trans two_parity).mul_left 3).sub h2).trans
  apply Int.ModEq.trans _ (((h4.mul_left 3).sub h3).add_right _).symm
  split_ifs <;> simp only [Int.ModEq] <;> omega

