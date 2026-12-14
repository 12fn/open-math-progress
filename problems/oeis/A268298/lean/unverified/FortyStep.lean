import FortyGap
open Finset OMA.S_oeis_a268298
namespace A268298

def stepResidue : ℕ → ℕ
  | 1 => 82
  | 3 => 28
  | 4 => 109
  | 5 => 28
  | _ => 1

lemma step_update {h x y : ℕ} (hh : h < 5)
    (h1 : (81+(h+1))*x=y*(h+1)) (hx : x ≡ stepResidue h [MOD 243]) :
    y ≡ stepResidue (h+1) [MOD 243] := by
  interval_cases h <;> norm_num [stepResidue,Nat.ModEq] at * <;> omega

lemma forty_step {t b e : ℕ} (ht : t=3^(b+4)) (he : e<6*3^b) :
    (t+e).choose e ≡ stepResidue (e/3^b) [MOD 243] := by
  induction e with
  | zero => simp [stepResidue,Nat.ModEq]
  | succ i ih =>
    have hh := ih (by omega)
    by_cases hd : 3^b ∣ i+1
    · have hp := pow_pos (by decide : 0 < 3) b
      have heq := Nat.mul_div_cancel' hd
      rw [Nat.succ_div_of_dvd hd] at heq ⊢
      have hlt := (Nat.div_lt_iff_lt_mul hp).mpr he
      rw [Nat.succ_div_of_dvd hd] at hlt
      apply step_update (by omega) _ hh
      apply Nat.mul_left_cancel hp
      have h := Nat.add_one_mul_choose_eq (t+i) i
      have h1 : 3^b*(81+(i/3^b+1))=t+i+1 := by
        rw [mul_add,heq,ht,pow_add 3 b];ring
      rw [← mul_assoc,h1,h,← add_assoc,mul_left_comm (3^b),heq]
    rw [Nat.succ_div_of_not_dvd hd,← add_assoc,Nat.choose_succ_succ]
    have h := prime_split_aux Nat.prime_three b 4 (i+1) ((t+i).choose (i+1)) hd (by
      rw [mul_comm,Nat.choose_succ_right_eq,Nat.add_sub_cancel,← ht]
      exact dvd_mul_left _ _)
    exact (hh.add (show (t+i).choose (i+1) ≡ 0 [MOD 243] from Nat.modEq_zero_iff_dvd.mpr h)).trans
      (by rw [add_zero])
#print axioms forty_step
