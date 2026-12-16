import OddSeven
open Finset OMA.S_oeis_a268298
namespace A268298

lemma dy_odd_delta {p : ℕ} (hp8 : p%8=3) :
    twoDelta p 1 2 ≡ 2 [ZMOD 4] := by
  have hh : 2^(2+3) ∣ (p-3)*2^2 := by norm_num;omega
  have h1 := choose_shift_pow (n:=3*2^2) Nat.prime_two hh
    (by decide : 3*2^1 ≤ 2^3) (by decide)
  have h2 := choose_shift_pow (n:=3*3*2^2) Nat.prime_two (dvd_mul_of_dvd_right hh 3)
    (by decide : 2^1 ≤ 2^3) (by decide)
  rw [show (p-3)*2^2+3*2^2=p*2^2 by omega] at h1
  rw [show 3*((p-3)*2^2)+3*3*2^2=3*p*2^2 by omega] at h2
  apply ((h1.mul_left 3).sub h2).trans
  decide +kernel

lemma dy_odd_last {p : ℕ} (hp8 : p%8=3) :
    twoDelta p 2 1 ≡ 0 [ZMOD 2] := by
  have h1 := two_choose_scale 3 (p*2^1) 2
  have h2 := two_choose_scale 1 (3*p*2^1) 2
  rw [Nat.choose_one_right] at h2
  apply (((h1.trans two_parity).mul_left 3).sub h2).trans
  rw [if_neg (by norm_num;omega : ¬p*2^1/2^2%4=3)]
  simp only [Int.ModEq]
  norm_num
  omega

lemma dy_odd_seed {p : ℕ} (hp : p.Prime) (hp8 : p%8=3) (hp7 : 7 ≤ p) :
    exactTwo (interior 2 1 3 p) 2 := by
  have hh := dy_interior (u:=1) hp (by omega)
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.sub_self,Nat.sub_zero] at hh
  have h1 := (dy_odd_delta hp8).mul_left' (c:=2)
  have h2 := (dy_odd_last hp8).mul_left' (c:=4)
  have hm : interior 2 1 3 p ≡ 4 [ZMOD 8] := hh.trans (h1.add h2)
  exact exactTwo_move (by unfold exactTwo;decide) hm.symm
