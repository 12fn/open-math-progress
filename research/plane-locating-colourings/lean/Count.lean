import Mathlib.Tactic.NormNum
import Large
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
open Finset
namespace Plane.OrderSeven

abbrev C := Fin 6
variable {A : Type} [Fintype A] [DecidableEq A]

structure Design (A : Type) [Fintype A] [DecidableEq A] where
  N : A → Finset A
  size : Fintype.card A = 57
  symm : ∀ x y, y ∈ N x ↔ x ∈ N y
  reg : ∀ x, #(N x) = 8
  uniq : ∀ x y, x ≠ y → #(N x ∩ N y) = 1

variable (G : Design A)

def deg (B : Finset A) (v : A) := ∑ x ∈ B, if v ∈ G.N x then 1 else 0
def hits (B : Finset A) := ∑ v, if deg G B v = 0 then 0 else 1

lemma mass (B : Finset A) : (∑ v, deg G B v) = #B * 8 := by
  unfold deg
  rw [sum_comm]
  simp [G.reg]

lemma squares (B : Finset A) :
    (∑ v, deg G B v * deg G B v) = #B * (#B + 7) := by
  have inner (x y : A) :
      (∑ v, (if v ∈ G.N x then 1 else 0 : ℕ) * (if v ∈ G.N y then 1 else 0)) =
        1 + if x = y then 7 else 0 := by
    have h : ∀ v : A, (if v ∈ G.N x then 1 else 0 : ℕ) * (if v ∈ G.N y then 1 else 0) =
        if v ∈ G.N x ∩ G.N y then 1 else 0 := by
      intro v
      by_cases h : v ∈ G.N x <;> simp [h]
    simp_rw [h]
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
    by_cases h : x = y
    · simp [h, G.reg]
    · simp [G.uniq x y h,h]
  unfold deg
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ x ∈ B, (#B + 7) := by
      refine sum_congr rfl ?_
      intro x hx
      rw [sum_comm]
      simp_rw [inner]
      simp [sum_add_distrib,hx]
    _ = _ := by simp

def big (x : ℕ) := if x ≥ 9 then 1 else 0
lemma row (B : Finset A) (h : 1 ≤ #B) (h' : #B ≤ 16) :
    4 * #B + 4 ≤ hits G B + 22 * big #B ∧
    3 * #B + 13 + 31 * big #B ≤ 2 * hits G B := by
  have h1 (d : ℕ) : 3*d ≤ d*d + 2 * (if d=0 then 0 else 1) := by
    split
    · subst d; decide
    · rcases (show d = 1 ∨ d≥2 by omega) with h|h
      · subst d; decide
      · nlinarith
  have h2 (d : ℕ) : 5*d ≤ d*d + 6 * (if d=0 then 0 else 1) := by
    split
    · subst d; decide
    · rcases (show d ≤ 2 ∨ 3 ≤ d by omega) with h|h
      · interval_cases d <;> decide
      · nlinarith
  have a := sum_le_sum (s := univ) (fun v _ => h1 (deg G B v))
  have b := sum_le_sum (s := univ) (fun v _ => h2 (deg G B v))
  rw [← mul_sum, sum_add_distrib, ← mul_sum, mass, squares] at a b
  unfold big hits
  generalize #B = x at *
  interval_cases x <;> norm_num at a b ⊢ <;> omega

def word (p : A → C) (v : A) := (G.N v).image p
def fibre (p : A → C) (i : C) := univ.filter (fun v => p v = i)
include G in
lemma total (p : A → C) : (∑ i, #(fibre p i)) = 57 := by
  unfold fibre
  rw [sum_card_fiberwise_eq_card_filter]
  simp [G.size]

lemma hit_sum (p : A → C) : (∑ i, hits G (fibre p i)) = ∑ v, #(word G p v) := by
  have aux (v : A) (i : C) : deg G (fibre p i) v ≠ 0 ↔ i ∈ word G p v := by
    unfold deg word
    rw [← card_filter, Nat.ne_zero_iff_zero_lt, card_pos]
    simp [Finset.Nonempty,fibre,mem_image, G.symm v, and_comm]
  unfold hits
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro v _
  conv_rhs => rw [← univ_inter (word G p v), ← filter_mem_eq_inter, card_filter]
  apply sum_congr rfl
  intro i _
  have := aux v i
  split <;> split <;> first | rfl | contradiction | grind

lemma bottom (p : A → C) (bounds : ∀ i, 1 ≤ #(fibre p i) ∧ #(fibre p i) ≤ 16) :
    186 ≤ ∑ v, #(word G p v) := by
  have h i := row G _ (bounds i).1 (bounds i).2
  have a := sum_le_sum (s:=univ) (fun i _ => (h i).1)
  have b := sum_le_sum (s:=univ) (fun i _ => (h i).2)
  simp only [sum_add_distrib, ← mul_sum, total G, hit_sum G, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at a b
  omega
end Plane.OrderSeven
