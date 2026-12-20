import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- The circle construction. The extra vertex is none. -/
namespace Circle

variable {n : ℕ} [NeZero n]

def mate (a : ZMod n) : Option (ZMod n) → Option (ZMod n)
  | none => some a
  | some r => if r = a then none else some (2*a-r)

omit [NeZero n] in
theorem twice_cancel (odd : Odd n) {a b : ZMod n} (h : 2*a = 2*b) : a = b := by
  have hc : Nat.Coprime 2 n := Nat.coprime_two_left.mpr odd
  have hu : IsUnit (2 : ZMod n) := by
    simpa using (ZMod.unitOfCoprime 2 hc).isUnit
  exact hu.mul_left_cancel h

omit [NeZero n] in
theorem pairing (a : ZMod n) : Function.Involutive (mate a) := by
  intro x
  cases x with
  | none => simp [mate]
  | some r =>
    by_cases e : r = a
    · simp [e, mate]
    have h : 2*a-r ≠ a := fun k => e (by linear_combination -k)
    simp [mate, e, h]

omit [NeZero n] in
theorem fixed_free (odd : Odd n) (a : ZMod n) (r : Option (ZMod n)) :
    mate a r ≠ r := by
  cases r with
  | none => simp [mate]
  | some x =>
    by_cases e : x = a
    · simp [mate,e]
    simp only [mate, if_neg e, ne_eq, Option.some.injEq]
    intro h
    exact e (twice_cancel odd (by linear_combination -h))

omit [NeZero n] in
theorem different (odd : Odd n) {a b : ZMod n} (ne : a ≠ b)
    (r : Option (ZMod n)) : mate a r ≠ mate b r := by
  cases r with
  | none => simpa [mate]
  | some x =>
    by_cases ha : x = a
    · simp [mate,ha,ne]
    by_cases hb : x = b
    · simp [mate, hb, Ne.symm ne]
    simp only [mate, if_neg ha, if_neg hb, ne_eq, Option.some.injEq]
    intro eq
    exact ne (twice_cancel odd (by linear_combination eq))

theorem long_exists (odd : Odd n) (size : 5 ≤ n) {a b : ZMod n} (ne : a ≠ b) :
    ∃ r, mate a (mate b r) ≠ mate b (mate a r) := by
  have bound : ({a,b,2*a-b,2*b-a} : Finset (ZMod n)).card ≤ 4 := by
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    simp
  have sz : 4 < (Finset.univ : Finset (ZMod n)).card := by
    rw [Finset.card_univ, ZMod.card]
    exact size
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt bound sz)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  obtain ⟨xa,xb,xc,xd⟩ := hx
  have ha : 2*a-x ≠ b := fun h => xc (by linear_combination -h)
  have hb : 2*b-x ≠ a := fun h => xd (by linear_combination -h)
  refine ⟨some x, ?_⟩
  simp only [mate, if_neg xa, if_neg xb, if_neg ha, if_neg hb, ne_eq, Option.some.injEq]
  intro eq
  apply ne
  apply twice_cancel odd
  apply twice_cancel odd
  linear_combination eq

#print axioms long_exists
#print axioms fixed_free
#print axioms different
#print axioms pairing
end Circle
