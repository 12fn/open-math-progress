import FiveUpper
open Finset OMA.S_oeis_a268298
namespace A268298

lemma five_high {x y : ℕ} (hx : 2000 ≤ x) (hy : 5*x ≤ 2*y) (ho : Odd x) :
    2*fiveA y x < fiveA x y := by
  obtain ⟨s,rfl⟩ := ho
  have hs : 1000 ≤ s := by omega
  have h := weight_lower (n:=25*s) (k:=2*s) (a:=2) (b:=23) (d:=1) (c:=1063) (p:=s)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by decide +kernel)
  have hu : fiveA y (2*s+1) ≤ 32*1024^s := by
    have hh := Nat.choose_le_two_pow (5*(2*s+1)) (y-1)
    rw [show 5*(2*s+1)=5+10*s by omega,pow_add,pow_mul] at hh
    unfold fiveA;rw [show 5*(2*s+1)=5+10*s by omega];exact hh
  have hv : 1063^s ≤ 23*(25*s+1)*fiveA (2*s+1) y := by
    rw [fiveA,Nat.add_sub_cancel]
    exact h.trans (by rw [mul_comm _ 23,mul_assoc 23]; exact
      Nat.mul_le_mul_left 23 (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))))
  have he := exp_poly (a:=1024) (b:=1063) (c:=23*2*32) (k:=25) (by decide : 0<1000)
    (by decide) hs (by decide +kernel) (by decide)
  apply (Nat.mul_lt_mul_left (by omega : 0 < 23*(25*s+1))).mp
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hu)) ?_
  convert! he.trans_le hv using 1
  ring
