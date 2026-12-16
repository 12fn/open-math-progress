import Mathlib

/-!
# A262954: Number of ordered pairs (x,y) with x >= 0 and y > 0 such that n - x^4 - y*(y+1)/2 has the form z^2 or 8*z^2.

Source: https://oeis.org/A262954
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A262954 (Zhi-Wei Sun, Oct 05 2015), part (i): a(n) > 0
for all n > 0, and a(n) = 1 only for n = 1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334.

Conventions:
* The sequence has offset 1 (data 1, 2, 2, 2, 2, 2, 3, 2, 1, 4, 5, 3, ...). `a n` is the number of
  pairs (x, y) of natural numbers with y > 0 such that n - x^4 - y*(y+1)/2 has the form z^2 or
  8*z^2, exactly as in the OEIS name.
* The condition is written without subtraction as an equation for n, with z a natural number (z
  and -z give the same value). The division by 2 is exact.
* Only part (i) of the conjecture is formalized; the other parts are different statements.
* The set of such tuples is finite for every n, so `Set.ncard` is its number of elements.
* The `a(n) = 1 only for` part is rendered literally as an only-if: a(n) = 1 implies that n is one
  of the listed values.
-/

namespace OMA.S_oeis_a262954

/-- The condition in the name of A262954 on a tuple, for a given n. -/
def P (n : ℕ) (x y : ℕ) : Prop :=
  0 < y ∧ ∃ z : ℕ, x ^ 4 + y * (y + 1) / 2 + z ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + 8 * z ^ 2 = n

/-- A262954: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ | P n t.1 t.2}

end OMA.S_oeis_a262954
open OMA.S_oeis_a262954
namespace A262954

def exceptions : Finset ℕ := {1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334}

def GoalAt (n : ℕ) := (0 < n → 0 < a n) ∧ (a n = 1 → n ∈ exceptions)

theorem finitePairs (n : ℕ) : Set.Finite {p : ℕ × ℕ | P n p.1 p.2} := by
  apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
  rintro ⟨x,y⟩ ⟨hy,z,hz⟩
  change x ≤ n ∧ y ≤ n
  change x ^ 4 + y * (y + 1) / 2 + z ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + 8 * z ^ 2 = n at hz
  have hx := Nat.le_self_pow (n := 4) (by decide) x
  have ht : 2 * y ≤ y * (y + 1) := by nlinarith
  omega

theorem ofTwo {n x y u v : ℕ} (h : P n x y) (k : P n u v) (d : x ≠ u ∨ y ≠ v) :
    GoalAt n := by
  have ha : 1 < a n := (Set.one_lt_ncard (finitePairs n)).mpr
    ⟨(x,y), h, (u,v), k, by simp; tauto⟩
  exact ⟨fun _ => by omega, fun _ => by omega⟩

theorem euler_nat {p : ℕ} [Fact p.Prime] (a : ℕ) :
    (a : ZMod p)^(p/2) = (jacobiSym a p : ZMod p) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow]
  simp

theorem jacobi_t {p t : ℕ} (ht : 0 < t) (he : p = 8*t^2+1) :
    jacobiSym (↑(2*t : ℕ)) p = 1 := by
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  have h : p % (4*(2*t)) = 1 := by
    rw [show p = 1+4*(2*t)*t by nlinarith, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  rw [jacobiSym.mod_right' (2*t) ho, h, jacobiSym.one_right]

theorem jacobi_ab {a b p : ℕ} (hp : p.Prime) (hp4 : p%4 = 1) (ha : Odd a) (hb : 4 ∣ b)
    (he : p = a^2+b^2) : jacobiSym a p = 1 ∧ jacobiSym (↑(a+b : ℕ)) p = ZMod.χ₈ (a+b : ℕ) := by
  have hc : b.Coprime a := by
    apply Nat.coprime_of_dvd
    intro q hq hd hf
    have h₁ : q^2 ∣ p := by
      rw [he]
      exact dvd_add (pow_dvd_pow_of_dvd hf _) (pow_dvd_pow_of_dvd hd _)
    have h₂ := hp.squarefree q (by simpa [sq] using h₁)
    exact hq.not_isUnit h₂
  have hs : Odd (a+b) := Nat.odd_iff.mpr (by rw [Nat.odd_iff] at ha; omega)
  constructor
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four' ha hp4]
    have hm : (p : ℤ) % a = (b : ℤ)^2 % a := by
      rw [he]
      push_cast
      rw [sq (a : ℤ), Int.add_emod, Int.mul_emod_right, zero_add, Int.emod_emod]
    rw [jacobiSym.mod_left' hm]
    exact jacobiSym.sq_one' (by rw [Int.gcd_natCast_natCast]; exact hc)
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four' hs hp4]
    have hm : (p : ℤ) % ↑(a+b : ℕ) = (2*(b : ℤ)^2) % ↑(a+b : ℕ) := by
      rw [he]
      push_cast
      rw [show (a : ℤ)^2+b^2 = 2*b^2+(a+b)*(a-b) by ring, Int.add_mul_emod_self_left]
    rw [jacobiSym.mod_left' hm, jacobiSym.mul_left, jacobiSym.at_two hs,
      jacobiSym.sq_one' (by rw [Int.gcd_natCast_natCast]; exact Nat.coprime_add_self_right.mpr hc),
      mul_one]

theorem quartic_id {K : Type*} [Field K] {a b t : K}
    (ha : a^2+b^2=0) (ht : 8*t^2+1=0) :
    (2*t*(a+b))^4 = -(a^4) := by
  have hh : (a+b)^2 = 2*a*b := by linear_combination ha
  have h₁ : (2*t*(a+b))^2 = -(a*b) := by
    rw [mul_pow,hh]
    linear_combination a*b * ht
  rw [show 4 = 2*2 by decide, pow_mul, h₁]
  linear_combination a^2 * ha

theorem quartic_sign {p t a b : ℕ} (hp : p.Prime) (ht : 0 < t)
    (he : p = 8*t^2+1) (ha : Odd a) (hb : 4 ∣ b) (hf : p = a^2+b^2) :
    (ZMod.χ₈ (↑(a+b : ℕ)) : ZMod p) = (-1 : ZMod p)^(p/8) := by
  have : Fact p.Prime := ⟨hp⟩
  have ht' : (8 : ZMod p)*(t:ZMod p)^2+1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (8*t^2+1) p).mpr (dvd_of_eq he)
  have ha' : (a : ZMod p)^2+b^2 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (a^2+b^2) p).mpr (dvd_of_eq hf)
  have h := congrArg (fun w : ZMod p => w^(p/8)) (quartic_id ha' ht')
  rw [← pow_mul, neg_eq_neg_one_mul (a^4 : ZMod p), mul_pow (-1 : ZMod p),
    ← pow_mul, show 4*(p/8) = p/2 by omega] at h
  have ⟨h₁,h₂⟩ := jacobi_ab hp (by omega) ha hb hf
  have h₃ := euler_nat (p := p) (2*t)
  have h₄ := euler_nat (p := p) (a+b)
  rw [jacobi_t ht he] at h₃
  rw [h₂] at h₄
  push_cast at h₃ h₄
  rw [mul_pow, h₃, h₄, euler_nat, h₁] at h
  simpa using h

theorem odd_square_sixteen {a : ℕ} (ha : Odd a) :
    (a^2 % 16 = 1 ∧ (a%8 = 1 ∨ a%8 = 7)) ∨
    (a^2 % 16 = 9 ∧ (a%8 = 3 ∨ a%8 = 5)) := by
  rw [Nat.odd_iff] at ha
  rw [Nat.pow_mod]
  have h := Nat.mod_lt a (by decide : 0 < 16)
  interval_cases e : a%16 <;> norm_num <;> omega

theorem eight_dvd {p t a b : ℕ} (hp : p.Prime) (ht : 0 < t)
    (he : p = 8*t^2+1) (ha : Odd a) (hb : 4 ∣ b) (hf : p = a^2+b^2) : 8 ∣ b := by
  have h := quartic_sign hp ht he ha hb hf
  have : Fact (2 < p) := ⟨by nlinarith⟩
  have hb2 : 16 ∣ b^2 := pow_dvd_pow_of_dvd hb 2
  rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (show (a+b)%2 ≠ 0 by
    rw [Nat.odd_iff] at ha; omega)] at h
  have h₁ := odd_square_sixteen ha
  split at h
  · rw [Int.cast_one] at h
    have he' := (neg_one_pow_eq_one_iff_even ZMod.neg_one_ne_one).mp h.symm
    rw [Nat.even_iff] at he'
    omega
  · rw [Int.cast_neg, Int.cast_one] at h
    have he' := (neg_one_pow_eq_neg_one_iff_odd ZMod.neg_one_ne_one).mp h.symm
    rw [Nat.odd_iff] at he'
    omega
#print axioms eight_dvd
