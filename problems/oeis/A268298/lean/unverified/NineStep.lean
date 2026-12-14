import NineFar
open Finset OMA.S_oeis_a268298
namespace A268298

lemma nine_far {m D l : ℕ} (hm : 0 < m) (hl : 9*m ≤ l) (hl' : l < 9*m+9)
    (hd : 3*m ≤ D) (hd' : 3*D ≤ 2*l) :
    2*(l*D/m).choose (m-1) ≤ l.choose (D-1) := by
  have h : l*D/m ≤ 54*m+139 := by
    rw [Nat.div_le_iff_le_mul_add_pred hm]
    have hh := Nat.mul_le_mul_left l hd'
    nlinarith [Nat.pow_le_pow_left (by omega : l ≤ 9*m+8) 2]
  apply (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ h)).trans
  apply (nine_far_bin hm).trans
  apply (Nat.choose_le_choose _ hl).trans
  by_cases hh : 2*(D-1) ≤ l
  · exact bin_monotone_half (by omega) hh
  rw [← Nat.choose_symm (by omega : D-1 ≤ l)]
  exact bin_monotone_half (by omega) (by omega)

lemma nine_increment {m l D : ℕ} (hm : 8 ≤ m) (hl : 9*m ≤ l) (hl' : l < 9*m+9)
    (_hd : m ≤ D) :
    (l*(D+1)/m).choose (m-1) ≤ (l*D/m+10).choose (m-1) ∧ 9*D ≤ l*D/m := by
  have hm0 : 0 < m := by omega
  constructor
  · apply Nat.choose_le_choose
    rw [Nat.div_le_iff_le_mul_add_pred hm0,mul_add,mul_one,mul_add]
    have := Nat.mod_add_div (l*D) m
    have := Nat.mod_lt (l*D) hm0
    omega
  rw [Nat.le_div_iff_mul_le hm0]
  nlinarith [Nat.mul_le_mul_right D hl]

lemma nine_step_ratio {m n : ℕ} (hm : 0 < m) (hn : 9*m ≤ n) :
    2*(n+10).choose (m-1) ≤ 7*n.choose (m-1) := by
  have h := binom_iter_hi (n:=n) (k:=m-1) (x:=8) (y:=9) (by omega) 10
    (by intro i hi;omega)
  norm_num at h
  omega

lemma eighteen_step_ratio {m n : ℕ} (hm : 0 < m) (hn : 18*m ≤ n) :
    (n+10).choose (m-1) ≤ 2*n.choose (m-1) := by
  have h := binom_iter_hi (n:=n) (k:=m-1) (x:=17) (y:=18) (by omega) 10
    (by intro i hi;omega)
  norm_num at h
  omega
