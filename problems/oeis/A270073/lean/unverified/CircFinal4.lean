import CircAssemble4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

lemma listing (n : ℕ) : primes n.primeFactorsList :=
  fun _ => Nat.prime_of_mem_primeFactorsList

def succeeds (n : ℕ) :=
  ∃ x : Family n.primeFactorsList, hit (evalQ n.primeFactorsList (listing n) x)

theorem iff_succeeds (hf : Squarefree n) : Good n ↔ succeeds n := by
  have h := Nat.prod_primeFactorsList hf.ne_zero
  have ht := family_iff (listing n) (by rwa [h])
  rwa [h] at ht

structure Conditions (n m : ℕ) : Prop where
  minimal : MinimalFailure n m
  bound : m^4≤2^192*n^3
  angle : AngleRestriction n
  slices : MissingSlices n
  prime : n.Prime → PrimeRestriction n m

def first_case := ∀ n m : ℕ, Conditions n m → ∀ hp : n.Prime,
  ∃ t : Option (ZMod n), hit (representative hp (line hp t))

def rest_case := ∀ n m : ℕ, Conditions n m → ¬n.Prime → succeeds n

theorem reduction (h₁ : first_case) (h₂ : rest_case) : ∀ n : ℕ, Good n := by
  intro n
  by_contra h
  obtain ⟨k,m,hm⟩ := minimalFailure smallGood ⟨n,h⟩
  have hl := hm.large
  have hh : Conditions k m := ⟨hm,Sieve.quarter hm,
    angleOfFailure hm.residual (by omega) hm.failure,missingOfFailure hm.failure,
    primeRestrictionOfFailure hm⟩
  apply hm.failure
  by_cases hp : k.Prime
  · exact (prime_line hp).mpr (h₁ k m hh hp)
  exact (iff_succeeds hm.residual.sf).mpr (h₂ k m hh hp)


end FourSquareRefinement.Circle
