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

def sqMask : ℕ → ℕ
  | 0 => 0
  | z+1 => sqMask z ||| (2 ^ (z^2) ||| 2 ^ (8*z^2))

def extend (A B : ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  (A.1 ||| (B.1 <<< i), A.2 ||| (B.2 <<< i) ||| (A.1 &&& (B.1 <<< i)))

def accumulate (f : ℕ → ℕ) (B : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | i+1 => extend (accumulate f B i) B (f i)

def tMask := accumulate (fun i => (i+1)*(i+2)/2) (sqMask 1001,0) 1414
def xMask := accumulate (fun i => i^4) tMask 32
def singles : ℕ := 2^1 ||| 2^9 ||| 2^13 ||| 2^89 ||| 2^449 ||| 2^524 ||| 2^1049 |||
  2^2164 ||| 2^14969 ||| 2^51334

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem covered :
    ((xMask.2 ||| (xMask.1 &&& singles) ||| 2^0) &&& (2^1000001 - 1)) = 2^1000001 - 1 := by
  decide +kernel

theorem sqMask_sound (k n : ℕ) (h : (sqMask k).testBit n = true) :
    ∃ z : ℕ, z^2 = n ∨ 8*z^2 = n := by
  induction k with
  | zero => simp [sqMask] at h
  | succ k ih =>
    simp only [sqMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq] at h
    exact h.elim ih (fun hz => ⟨k,hz⟩)

def Hit (f : ℕ → ℕ) (A n i : ℕ) := f i ≤ n ∧ A.testBit (n - f i) = true

theorem first_hit (f : ℕ → ℕ) (B : ℕ × ℕ) (k n : ℕ)
    (h : (accumulate f B k).1.testBit n = true) : ∃ i < k, Hit f B.1 n i := by
  induction k with
  | zero => simp [accumulate] at h
  | succ k ih =>
    rw [accumulate, extend, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i,hi,hh⟩ := ih h
      exact ⟨i, by omega, hh⟩
    · exact ⟨k, by omega, by simpa [Hit, Nat.testBit_shiftLeft] using h⟩

theorem second_hit (f : ℕ → ℕ) (B : ℕ × ℕ) (k n : ℕ)
    (h : (accumulate f B k).2.testBit n = true) :
    (∃ i < k, Hit f B.2 n i) ∨
      ∃ i j, i < j ∧ j < k ∧ Hit f B.1 n i ∧ Hit f B.1 n j := by
  induction k with
  | zero => simp [accumulate] at h
  | succ k ih =>
    simp only [accumulate, extend, Nat.testBit_or, Bool.or_eq_true,
      Nat.testBit_and, Bool.and_eq_true] at h
    rcases h with (h | h) | ⟨h₁,h₂⟩
    · rcases ih h with ⟨i,hi,hh⟩ | ⟨i,j,hij,hj,hi',hj'⟩
      · exact .inl ⟨i, by omega, hh⟩
      · exact .inr ⟨i,j,hij,by omega,hi',hj'⟩
    · exact .inl ⟨k, by omega, by simpa [Hit, Nat.testBit_shiftLeft] using h⟩
    · obtain ⟨i,hi,hh⟩ := first_hit _ _ _ _ h₁
      exact .inr ⟨i,k,hi,by omega,hh,by simpa [Hit, Nat.testBit_shiftLeft] using h₂⟩

theorem pair_of_hit {n x i : ℕ} (hx : x^4 ≤ n)
    (h : Hit (fun j => (j+1)*(j+2)/2) (sqMask 1001) (n-x^4) i) : P n x (i+1) := by
  obtain ⟨hi,hz⟩ := h
  obtain ⟨z,hz⟩ := sqMask_sound _ _ hz
  refine ⟨by omega,z,?_⟩
  dsimp at hi hz
  rw [show i+1+1 = i+2 by omega]
  omega

theorem pair_of_first {n x : ℕ} (h : Hit (fun j => j^4) tMask.1 n x) : ∃ y, P n x y := by
  obtain ⟨hx,ht⟩ := h
  obtain ⟨i,_,hi⟩ := first_hit _ _ _ _ ht
  exact ⟨i+1, pair_of_hit hx hi⟩

theorem goal_of_second {n : ℕ} (h : xMask.2.testBit n = true) : GoalAt n := by
  rcases second_hit _ _ _ _ h with ⟨x,_,hx,ht⟩ | ⟨x,u,hxu,_,hx,hu⟩
  · rcases second_hit _ _ _ _ ht with ⟨i,_,_,hi⟩ | ⟨i,j,hij,_,hi,hj⟩
    · simp at hi
    · exact ofTwo (pair_of_hit hx hi) (pair_of_hit hx hj) (.inr (by omega))
  · obtain ⟨y,hy⟩ := pair_of_first hx
    obtain ⟨v,hv⟩ := pair_of_first hu
    exact ofTwo hy hv (.inl hxu.ne)

theorem small {n : ℕ} (hn : 0 < n) (h : n ≤ 1000000) : GoalAt n := by
  have hc := congrArg (fun m : ℕ => m.testBit n) covered
  have hn' : n < 1000001 := by omega
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one,
    hn', decide_true, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with (h2 | ⟨h1,he⟩) | h0
  · exact goal_of_second h2
  · obtain ⟨x,_,hx⟩ := first_hit _ _ _ _ h1
    obtain ⟨y,hy⟩ := pair_of_first hx
    refine ⟨fun _ => (Set.ncard_pos (finitePairs n)).mpr ⟨(x,y),hy⟩, fun _ => ?_⟩
    simp only [singles, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at he
    simpa only [exceptions, Finset.mem_insert, Finset.mem_singleton, eq_comm, or_assoc] using he
  · omega
#print axioms small
