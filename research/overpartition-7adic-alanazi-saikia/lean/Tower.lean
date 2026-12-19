import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
The coefficient argument for Conjecture 7.2. This file proves a conditional
theorem. The hypotheses in `ModularInput` are proved on paper.
-/
namespace Tower

open Polynomial

/-- The local generating polynomial at part size d, truncated in multiplicity.
Only coefficients up to degree n are used. -/
noncomputable def factor (n d : ℕ) : ℤ[X] :=
  if 7 ∣ d then 1
  else (∑ j ∈ Finset.range (n+1), X^(d*j)) *
    (if 4 ∣ d then 1 else 1 + X^d)

/-- Restricted overpartition count via the finite product definition. -/
noncomputable def P74 (n : ℕ) : ℤ :=
  (∏ i ∈ Finset.range n, factor n (i+1)).coeff n

abbrev Idx := ℕ × Fin 6
abbrev Family := Idx → ℕ → ℤ
abbrev Start := Fin 12 × Fin 6

/-- Coefficients from the integer witness, proof section 7. -/
def cRows : List (List ℤ) := [
  [-42,-10458,3486,13944,6972,0],
  [-27580,13790,13790,0,0,0],
  [73794,849711,-283237,-1132948,-566474,0],
  [314010,-157005,-157005,0,0,0],
  [-519744,-1974519,658173,2632692,1316346,0],
  [-144618,72309,72309,0,0,0],
  [356022,589353,-196451,-785804,-392902,0],
  [-16184,8092,8092,0,0,0],
  [-37632,-25935,8645,34580,17290,0],
  [1552,-776,-776,0,0,0],
  [422,72,-24,-96,-48,0],
  [-2,1,1,0,0,0]]

def c (i : Start) : ℤ := (cRows.getD i.1.val []).getD i.2.val 0

def weight (i : Start) : ℤ := 7^i.1.val * c i

set_option maxHeartbeats 1000000 in
theorem startBound : ∀ a : Fin 12, ∀ i : Fin 6,
    (7:ℤ)^(1 + (a.val + 1)/2) ∣ weight (a,i) := by
  decide +kernel

def lin (K : Family) (s : Finset Idx) (u : Idx → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ s, u j * K j n

/-- Linear independence over the field with seven elements. -/
def Independent7 (K : Family) : Prop :=
  ∀ s u, (∀ n, 7 ∣ lin K s u n) → ∀ j ∈ s, 7 ∣ u j

/-- A reduction modulo 7 is in the span of the indicated blocks. -/
def Spanned (K : Family) (f : ℕ → ℤ) (p : ℕ → Prop) : Prop :=
  ∃ (t : Finset Idx) (v : Idx → ℤ), (∀ j ∈ t, p j.1) ∧
    ∀ n, 7 ∣ f n - lin K t v n

private theorem extend_lin (K : Family) (s r : Finset Idx) (u : Idx → ℤ)
    (h : s ⊆ r) (n : ℕ) :
    (∑ j ∈ r, (if j ∈ s then u j else 0) * K j n) = lin K s u n := by
  unfold lin
  rw [← Finset.sum_subset h (f := fun j => (if j ∈ s then u j else 0) * K j n)
    (by intro j _ hj; simp [hj])]
  exact Finset.sum_congr rfl (by intro j hj; simp [hj])

theorem forced {K : Family} {p : ℕ → Prop} {f : ℕ → ℤ}
    (ind : Independent7 K) (red : Spanned K f p)
    (s : Finset Idx) (u : Idx → ℤ) (D : ℤ)
    (eq : ∀ n, D * f n = lin K s u n)
    (j : Idx) (hj : j ∈ s) (hp : ¬ p j.1) : 7 ∣ u j := by
  obtain ⟨t,v,ht,hv⟩ := red
  let w : Idx → ℤ := fun l =>
    (if l ∈ s then u l else 0) - D * (if l ∈ t then v l else 0)
  have comb : ∀ n, 7 ∣ lin K (s ∪ t) w n := by
    intro n
    have h1 := extend_lin K s (s ∪ t) u (Finset.subset_union_left) n
    have h2 := extend_lin K t (s ∪ t) v (Finset.subset_union_right) n
    have hw : lin K (s ∪ t) w n = D * (f n - lin K t v n) := by
      rw [mul_sub, eq, ← h1, ← h2]
      unfold lin w
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    rw [hw]
    exact dvd_mul_of_dvd_right (hv n) _
  have h := ind (s ∪ t) w comb j (Finset.mem_union_left _ hj)
  have hjt : j ∉ t := fun h' => hp (ht _ h')
  simpa [w,hj,hjt] using h

def extract (x : ℕ → ℤ) (n : ℕ) := x (7*n)
def dilatePole (x : ℕ → ℤ) (n : ℕ) := if 7 ∣ n then x (n/7) else 0

/-- These hypotheses concern one application of U, independently of k.
B indexes ordinary q coefficients, and J indexes strictly negative powers
by positive pole order, padded with zero at index zero. -/
structure ModularInput (B J : Family) : Prop where
  independentB : Independent7 B
  independentJ : Independent7 J
  lower (i : Idx) : Spanned B (extract (B i)) (fun b => b < i.1)
  higher (i : Idx) : Spanned J (dilatePole (J i)) (fun b => 9 + 7*i.1 ≤ b)
  transition (i : Idx) : ∃ (s : Finset Idx) (u w : Idx → ℤ) (D : ℤ),
    ¬ (7 ∣ D) ∧
    (∀ n, D * extract (B i) n = lin B s u n) ∧
    (∀ n, D * dilatePole (J i) n = lin J s w n) ∧
    ∀ j ∈ s, 7^(i.1+1) * u j = 7^j.1 * w j
  initial (m : ℕ) (hm : 1 ≤ m) :
    8 * P74 (28*m-1) = ∑ i : Start, weight i * B (i.1.val,i.2) m

private theorem transitionDvd (a b : ℕ) (u w : ℤ)
    (h : (7:ℤ)^(a+1) * u = (7:ℤ)^b * w)
    (low : a ≤ b → 7 ∣ u) (high : b < 9 + 7*a → 7 ∣ w) :
    (7:ℤ)^((b+2-a)/2) ∣ u := by
  by_cases h0 : b < a
  · rw [show (b+2-a)/2 = 0 by omega, pow_zero]
    exact one_dvd _
  by_cases h1 : b ≤ a+1
  · rw [show (b+2-a)/2 = 1 by omega, pow_one]
    exact low (by omega)
  apply (mul_dvd_mul_iff_left (show (7:ℤ)^(a+1) ≠ 0 by positivity)).mp
  rw [h, ← pow_add]
  by_cases h2 : b = a+2
  · obtain ⟨z,hz⟩ := high (by omega)
    rw [hz, ← mul_assoc, ← pow_succ]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

private theorem prime7 : Prime (7:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)

/-- At every depth an input from block a gives twice the valuation at least depth - a. -/
theorem blockTower {B J : Family} (H : ModularInput B J) (depth : ℕ)
    (i : Idx) (m : ℕ) :
    (7:ℤ)^((depth + 1 - i.1)/2) ∣ B i (7^depth*m) := by
  induction depth generalizing i with
  | zero =>
    rw [show (0+1-i.1)/2 = 0 by omega, pow_zero]
    exact one_dvd _
  | succ d ih =>
    obtain ⟨s,u,w,D,hD,eqB,eqJ,scale⟩ := H.transition i
    apply prime7.pow_dvd_of_dvd_mul_left _ hD
    rw [pow_succ', mul_assoc, show B i (7 * (7^d*m)) = extract (B i) (7^d*m) from rfl,
        eqB]
    apply Finset.dvd_sum
    intro j hj
    have hu := transitionDvd i.1 j.1 (u j) (w j) (scale _ hj)
      (fun h => forced H.independentB (H.lower i) s u D eqB j hj (by omega))
      (fun h => forced H.independentJ (H.higher i) s w D eqJ j hj (by omega))
    have both := mul_dvd_mul hu (ih j)
    rw [← pow_add] at both
    exact (pow_dvd_pow _ (by omega)).trans both

theorem conjecture_of_modular_input {B J : Family} (H : ModularInput B J)
    (k n : ℕ) (hk : 1 ≤ k) :
    (7:ℤ)^(1+k/2) ∣ P74 (4*7^k*(n+1)-1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have he : 4*7^(d+1)*(n+1) = 28*(7^d*(n+1)) := by ring
  apply prime7.pow_dvd_of_dvd_mul_left _ (by decide : ¬ (7:ℤ) ∣ 8)
  rw [he, H.initial _ (Nat.succ_le_of_lt (by positivity))]
  apply Finset.dvd_sum
  intro i _
  have both := mul_dvd_mul (startBound i.1 i.2) (blockTower H d (i.1.val,i.2) (n+1))
  rw [← pow_add] at both
  exact (pow_dvd_pow _ (by dsimp; omega)).trans both

#print axioms startBound
#print axioms blockTower
#print axioms conjecture_of_modular_input

end Tower

