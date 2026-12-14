import Mathlib
namespace ReverseAddCarryEval

def normalize : List ℕ → ℕ → List ℕ
  | [], c => if c = 0 then [] else [c]
  | s :: ss, c => (s+c)%10 :: normalize ss ((s+c)/10)

lemma normalize_value (L : List ℕ) (c : ℕ) :
    Nat.ofDigits 10 (normalize L c) = Nat.ofDigits 10 L + c := by
  induction L generalizing c with
  | nil => simp only [normalize, Nat.ofDigits_nil]; split_ifs with h <;> simp [h]
  | cons s ss ih =>
    simp only [normalize, Nat.ofDigits_cons, ih]
    have h := Nat.mod_add_div (s+c) 10
    omega

lemma normalize_digits (L : List ℕ) (c : ℕ) (hs : ∀ s ∈ L, s ≤ 18) (hc : c ≤ 1) :
    ∀ a ∈ normalize L c, a < 10 := by
  induction L generalizing c with
  | nil =>
    simp only [normalize]
    split_ifs
    · simp
    · simp only [List.mem_singleton, forall_eq]
      omega
  | cons s ss ih =>
    have hs0 : s ≤ 18 := hs s (by simp)
    have hcarry : (s+c)/10 ≤ 1 := by omega
    simp only [normalize, List.mem_cons]
    intro a ha
    rcases ha with rfl | ha
    · omega
    · exact ih _ (fun t ht => hs t (by simp [ht])) hcarry a ha

lemma normalize_mirrored_value (L : List ℕ) :
    Nat.ofDigits 10 (normalize (L.zipWith (·+·) L.reverse) 0) =
      Nat.ofDigits 10 L + Nat.ofDigits 10 L.reverse := by
  rw [normalize_value, Nat.add_zero]
  exact (Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq (by simp)).symm

end ReverseAddCarryEval
