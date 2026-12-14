import Mathlib
namespace OMA.S_oeis_a249280
def revAdd (m : ℕ) : ℕ := m + Nat.ofDigits 10 (Nat.digits 10 m).reverse
def IsPandigital (m : ℕ) : Prop := ∀ d < 10, d ∈ Nat.digits 10 m
end OMA.S_oeis_a249280

open OMA.S_oeis_a249280

namespace ReverseAddInvestigation

lemma ofDigits_eq_zero_iff (L : List ℕ) :
    Nat.ofDigits 10 L = 0 ↔ ∀ d ∈ L, d = 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [Nat.ofDigits_cons, Nat.add_eq_zero_iff, Nat.mul_eq_zero,
      OfNat.ofNat_ne_zero, false_or, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right (fun _ => ih)

lemma reverse_positive (n : ℕ) (hn : 0 < n) :
    0 < Nat.ofDigits 10 (Nat.digits 10 n).reverse := by
  by_contra h
  have hzero : Nat.ofDigits 10 (Nat.digits 10 n).reverse = 0 := by omega
  have hdigits := (ofDigits_eq_zero_iff _).mp hzero
  have horig : Nat.ofDigits 10 (Nat.digits 10 n) = 0 :=
    (ofDigits_eq_zero_iff _).mpr (fun d hd => hdigits d (List.mem_reverse.mpr hd))
  rw [Nat.ofDigits_digits] at horig
  omega

lemma revAdd_gt (n : ℕ) (hn : 0 < n) : n < revAdd n := by
  have h := reverse_positive n hn
  unfold revAdd
  omega

lemma iterate_lower_bound (n k : ℕ) (hn : 0 < n) : n + k ≤ revAdd^[k] n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hp : 0 < revAdd^[k] n := by omega
    have h := revAdd_gt _ hp
    omega

lemma orbit_strictMono (n : ℕ) (hn : 0 < n) : StrictMono (fun k => revAdd^[k] n) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [Function.iterate_succ_apply']
  apply revAdd_gt
  have h := iterate_lower_bound n k hn
  omega

lemma target_iff_uniform :
    ((∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, IsPandigital (revAdd^[k] n)) ∧
      (∃ c : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n))) ↔
      ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ k < c, IsPandigital (revAdd^[k] n) := by
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨c, hc⟩ := h
    intro n hn
    obtain ⟨k, _, hk⟩ := hc n hn
    exact ⟨k, hk⟩

end ReverseAddInvestigation
