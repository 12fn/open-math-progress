import groups
namespace PrimeCollision
open Finset OMA.S_oeis_a242292
def termsProd (s : Finset ℕ) := ∏ x ∈ s, (2^x-x)

theorem termsProd_pos (s : Finset ℕ) : 0 < termsProd s :=
  prod_pos (fun _ _ => Nat.sub_pos_of_lt Nat.lt_two_pow_self)

noncomputable def good (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter (fun k => 0 < k ∧ ∃ p, Prim k p)

theorem mem_good {N k : ℕ} : k ∈ good N ↔ k < N ∧ 0 < k ∧ ∃ p, Prim k p := by
  classical
  simp [good]

def supportBefore (N : ℕ) := (termsProd (Ico 1 N)).primeFactors
end PrimeCollision

