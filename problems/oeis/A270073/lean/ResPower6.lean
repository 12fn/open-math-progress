import ResCap6
namespace FourSquareRefinement.Residue
open Finset Real Weight
open scoped ArithmeticFunction
variable {N M i d : ℕ} {k : Fin 7}

lemma powers (x : ZMod 24) (k : ℕ) :
    x^k=1 ∨ x^k=x ∨ x^k=x^2 ∨ x^k=x^3 ∨ x^k=x^4 := by
  induction k with
  | zero => exact .inl (pow_zero _)
  | succ k ih =>
    have h : ∀ x : ZMod 24, x^4*x=x^3 := by decide +kernel
    rw [pow_succ]
    rcases ih with e|e|e|e|e <;> rw [e]
    · simp
    · exact .inr (.inr (.inl (sq _).symm))
    · exact .inr (.inr (.inr (.inl (pow_succ _ _).symm)))
    · exact .inr (.inr (.inr (.inr (pow_succ _ _).symm)))
    exact .inr (.inr (.inr (.inl (h _))))
    
lemma residue (q k : ℕ) (hq : q.Prime) (h : q^k%24=7 ∨ q^k%24=15) : q%24=7 := by
  have he : ∀ x y : ZMod 24, (x^2=y ∨ x^3=y ∨ x^4=y ∨ x=y ∨ 1=y) →
    (y.val=7 ∨ y.val=15) → (x.val=7 ∨ x.val=15) := by decide +kernel
  have hu : ((q:ZMod 24)^k).val=7 ∨ ((q:ZMod 24)^k).val=15 := by
    rwa [← Nat.cast_pow,ZMod.val_natCast]
  have hh := he (q:ZMod 24) ((q:ZMod 24)^k) (by have := powers (q:ZMod 24) k; tauto) hu
  rw [ZMod.val_natCast] at hh
  rcases hh with hh|hh
  · exact hh
  have hd : 3 ∣ q := by omega
  have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hd
  omega

end FourSquareRefinement.Residue
