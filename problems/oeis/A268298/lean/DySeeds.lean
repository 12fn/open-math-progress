import ExactShift
open Finset OMA.S_oeis_a268298
namespace A268298


lemma dy_seed_one {p : ℕ} (hp : p.Prime) (hp4 : p%4=1) (hp5 : 5 ≤ p) :
    exactTwo (interior 2 0 3 p) 1 := by
  have hh := dy_interior (u:=0) hp (by simp;omega)
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.sub_self,pow_one] at hh
  have h1 := two_choose_scale 3 (p*2^1) 1
  have h2 := two_choose_scale 1 (3*p*2^1) 1
  rw [Nat.mul_div_cancel _ (by decide)] at h1 h2
  rw [one_mul,Nat.choose_one_right] at h2
  have h := (((h1.trans two_parity).mul_left 3).sub h2)
  rw [if_neg (by omega : ¬p%4=3)] at h
  push_cast at h
  have hh' : exactTwo (twoDelta p 1 1) 0 := by
    apply exactTwo_unit
    unfold twoDelta
    rw [← one_mul (2^1:ℕ)] at h2
    intro hd
    have hd' := h.dvd_iff.mp hd
    omega
  apply exactTwo_move _ hh.symm
  exact exactTwo_scale hh' 1 rfl

lemma dy_seed_three {p : ℕ} (hp : p.Prime) (hp8 : p%8=3) (hp13 : 12 < p) :
    exactTwo (interior 2 2 3 p) 3 := by
  have hh := dy_interior (u:=2) hp hp13
  obtain ⟨c,hc⟩ := (by omega : 4 ∣ p+1)
  have hm := twoDelta_sum (by decide : 2 ≤ 2) hc
  have hh' := hh.trans hm
  apply exactTwo_move _ hh'.symm
  rw [if_neg (by omega : ¬c%4=2)]
  unfold exactTwo
  norm_num
  omega

