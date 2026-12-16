import IntSeries
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma low_and (a b : ℕ) :
    a &&& b = 0 ↔ (a % 2 = 0 ∨ b % 2 = 0) ∧ a / 2 &&& b / 2 = 0 := by
  have h : (a &&& b) % 2 = 1 ↔ a % 2 = 1 ∧ b % 2 = 1 := by
    simpa [Nat.testBit_zero] using congrArg (fun x : Bool => x = true) (Nat.testBit_and a b 0)
  rw [← Nat.and_div_two]
  omega

lemma choose_binary (a j : ℕ) :
    ((a+j).choose a : ZMod 2) = if a &&& j = 0 then 1 else 0 := by
  induction a using Nat.strong_induction_on generalizing j with
  | h a ih =>
    by_cases h0 : a = 0
    · simp [h0]
    have h := (ZMod.natCast_eq_natCast_iff _ _ 2).mpr
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := a+j) (k := a) (p := 2))
    rw [h, Nat.cast_mul]
    simp only [low_and a j]
    by_cases ha : a % 2 = 0
    · rw [ha, Nat.choose_zero_right, show (a+j)/2 = a/2+j/2 by omega, ih _ (by omega)]
      simp
    · rw [show a % 2 = 1 by omega]
      by_cases hj : j % 2 = 0
      · rw [show (a+j)%2 = 1 by omega, show (a+j)/2 = a/2+j/2 by omega, ih _ (by omega)]
        simp [hj]
      · rw [show (a+j)%2 = 0 by omega]
        simp [hj]

local instance : Std.Commutative (fun x y : ℕ => x ||| y) := ⟨Nat.or_comm⟩
local instance : Std.Associative (fun x y : ℕ => x ||| y) := ⟨Nat.or_assoc⟩

def bits (s : Multiset ℕ) : ℕ := s.fold (fun x y => x ||| y) 0

lemma bits_cons (a : ℕ) (s : Multiset ℕ) : bits (a ::ₘ s) = a ||| bits s :=
  Multiset.fold_cons_left _ _ _ _

lemma or_zero (a b : ℕ) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h' (i : ℕ) := congrArg (fun n : ℕ => n.testBit i) h
    simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at h'
    exact ⟨Nat.eq_of_testBit_eq (fun i => by simpa using (h' i).1),
      Nat.eq_of_testBit_eq (fun i => by simpa using (h' i).2)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

lemma counts_bits (s : Multiset ℕ) (j : ℕ) :
    (counts s j : ZMod 2) = if bits s &&& j = 0 then 1 else 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [bits, counts, sigPolyVal]
  | cons a s ih =>
    have hc : counts (a ::ₘ s) j = ((a+j).choose a : ℤ) * counts s j := by
      simp [counts, sigPolyVal, ← Nat.add_assoc]
    rw [hc, Int.cast_mul, Int.cast_natCast, ih, choose_binary, bits_cons,
        Nat.and_comm (a ||| _), Nat.and_or_distrib_left]
    simp only [or_zero, Nat.and_comm j a,
        Nat.and_comm j (bits s)]
    split_ifs <;> simp_all


lemma or_bound (a b : ℕ) : a ||| b ≤ a+b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · simp [ha]
    have h := ih (a/2) (by omega) (b/2)
    rw [← Nat.or_div_two] at h
    have h' : (a ||| b) % 2 = 1 ↔ a % 2 = 1 ∨ b % 2 = 1 := by
      simpa [Nat.testBit_zero] using congrArg (fun x : Bool => x = true) (Nat.testBit_or a b 0)
    omega

lemma bits_le (s : Multiset ℕ) : bits s ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [bits]
  | cons a s ih =>
    rw [bits_cons, Multiset.sum_cons]
    exact (or_bound _ _).trans (Nat.add_le_add_left ih _)

end
end Granvik
