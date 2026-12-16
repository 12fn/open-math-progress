import Transfer
open Finset OMA.S_oeis_a268298
namespace A268298

lemma choose_twice (m k : ℕ) (hk : k ≤ m) :
    2^k*m.choose k ≤ (2*m).choose k := by
  induction k with
  | zero => simp
  | succ j ih =>
    apply (Nat.mul_le_mul_right_iff (by omega : 0 < j+1)).mp
    rw [mul_assoc,Nat.choose_succ_right_eq,Nat.choose_succ_right_eq,pow_succ]
    calc
      _ = (2^j*m.choose j)*(2*(m-j)) := by ring
      _ ≤ _ := Nat.mul_le_mul (ih (by omega)) (by omega)

lemma square_interior {p : ℕ} (hp : 5 ≤ p) :
    4*(3*p).choose (2*p-1) ≤ (6*p).choose (p-1) := by
  have h := Nat.choose_succ_right_eq (3*p) (p-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p),show 3*p-(p-1)=2*p+1 by omega] at h
  have h1 := Nat.choose_succ_right_eq (3*p) p
  rw [show 3*p-p=2*p by omega] at h1
  have h2 : (3*p).choose (p+1) ≤ 4*(3*p).choose (p-1) := by
    apply (Nat.mul_le_mul_right_iff (by omega : 0 < p+1)).mp
    rw [h1]
    nlinarith
  have h3 := choose_twice (3*p) (p-1) (by omega)
  have h4 : 16 ≤ 2^(p-1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ p-1)
  rw [← Nat.choose_symm (by omega : 2*p-1 ≤ 3*p),show 3*p-(2*p-1)=p+1 by omega,
    show 6*p=2*(3*p) by omega]
  nlinarith

lemma square_outer {p : ℕ} (hp : 5 ≤ p) :
    2*((2*p^2).choose 2 + 3*p^2) < (6*p).choose (p-1) := by
  have ha : (6*p).choose 4 ≤ (6*p).choose (p-1) := by
    have aux (j : ℕ) (hj : 4 ≤ j) (hu : j ≤ p-1) : (6*p).choose 4 ≤ (6*p).choose j := by
      induction j,hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
    exact aux _ (by omega) le_rfl
  have h := Nat.descFactorial_eq_factorial_mul_choose (6*p) 4
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (2*p^2) 2
  rw [show Nat.factorial 4=24 by decide] at h
  rw [show Nat.factorial 2=2 by decide] at h2
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one] at h h2
  have hh : (5*p)^4 ≤ (6*p-3)*((6*p-2)*((6*p-1)*(6*p))) := by
    rw [show (5*p)^4=5*p*(5*p*(5*p*(5*p))) by ring]
    gcongr <;> omega
  have hu : 24*(2*((2*p^2).choose 2 + 3*p^2)) < (5*p)^4 := by
    have hp' : p^2 ≤ p^4 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith [Nat.mul_le_mul_right (2*p^2) (by omega : 2*p^2-1 ≤ 2*p^2)]
  omega

lemma G_F {d e : ℕ} (he : 1 < e) (h : e+1 < d) :
    G d e = F d e := by
  rw [G,B,if_neg he.ne',if_neg (by omega : d ≠ 1),
    show F e d = 0 by simp [F,Nat.choose_eq_zero_of_lt (by omega : e < d-1)]]
  ring

theorem twice_square {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    a (2*p^2) ≠ 1 := by
  have ho := hp.odd_of_ne_two (by omega)
  have h25 : 25 ≤ p^2 := by nlinarith
  have he := double_power_formula hp (by omega) (by omega) 0
  simp only [interior_two,inner,sum_range_one,Nat.sub_zero,pow_one,one_mul,Nat.zero_add] at he
  rw [G_F (by omega : 1 < p) (by omega : p+1 < 6*p),F_odd _ ho,
    G_F (by omega : 1 < 2*p) (by omega : 2*p+1 < 3*p), F_two _ (by omega),
    G_unit (by omega),G_swap 6,G_swap 3 (2*p^2),G_F (by decide : 1 < 6) (by omega),
    G_F (by decide : 1 < 2) (by omega),G_F (by decide : 1 < 3) (by omega),
    F_odd _ (by decide : Odd 3),F,F] at he
  norm_num [Nat.choose_one_right] at he
  simp only [← Nat.cast_pow] at he
  have h1 := square_interior hp5
  have h2 := square_outer hp5
  omega

theorem twice_prime_power {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (r : ℕ) :
    a (2*p^r) ≠ 1 := by
  by_cases hp2 : p=2
  · subst p; rw [← pow_succ']; exact power_two (r+1) (by omega)
  have hp5 : 5 ≤ p := by
    obtain ⟨v,hv⟩ := hp.odd_of_ne_two hp2
    have := hp.two_le
    omega
  match r with
  | 0 => simpa using prime_cofactor Nat.prime_two (by decide) 0
  | 1 => simpa using double_prime hp hp5
  | 2 => exact twice_square hp hp5
  | n+3 => exact twice_many hp hp5 (by omega)
#print axioms twice_prime_power
