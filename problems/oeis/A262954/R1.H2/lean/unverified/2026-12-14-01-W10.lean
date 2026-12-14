import W9b
open OMA.S_oeis_a262954
namespace A262954.Weights
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

def restricted (N n i : ℕ) :=
    ((red n i).card = 2 ∨ (red n i).card = 4) ∧
    (∀ p ∈ red n i, N < p) ∧
    (∀ T ⊆ red n i, ∀ j : ℕ, j + 285 ≤ 199*T.card → N^j < (∏ p ∈ T, p)^50)

theorem room (g : Setup Y Z N) (hw : (2*N^4)^4 ≤ n) (hn : (2*N^4)^9 ≤ n^2)
    (hi : i ∈ selected n N) : (point n i)^9 ≤ n^2 ∧
      (point n i)^4 < n ∧ ∀ z : ℕ, n-(point n i)^4 ≠ 8*z^2 := by
  have h := (clean_spec.mp (mem_filter.mp hi).1).1
  exact ⟨(Nat.pow_le_pow_left (by unfold point phase;split <;> omega : point n i ≤ 2*N^4)
    9).trans hn,phase_spec hw h⟩

theorem short_failure :
    ∃ J, ∀ n ≥ J, ¬GoalAt n → ∃ N, 32*N^18 ≤ n ∧ n < 2^23*N^18 ∧
      ∃ T : Finset ℕ, 200000*N^3 ≤ T.card ∧
        (0.03*(N:ℝ)^4 ≤ ((T.card:ℝ)+1)*B N) ∧
        ∀ i ∈ T, (point n i)^9 ≤ n^2 ∧ (point n i)^4 < n ∧
          (∀ z : ℕ, n-(point n i)^4 ≠ 8*z^2) ∧ restricted N n i ∧
          ¬∃ y, P n (point n i) y := by
  obtain ⟨Y,Z,J,h⟩ := locate_short
  refine ⟨J,fun n hn hf => ?_⟩
  obtain ⟨N,g,hw,hn',h₀,h₁,h₂⟩ := h n hn
  obtain ⟨T,ht,hh,hf⟩ := misses_subset (selected n N) hf
  refine ⟨N,h₀,h₁,T,?_,?_,fun i hi => ?_⟩
  · have hp : 0 < N^3 := pow_pos g.large.pos _
    have he := selected_many g hw
    omega
  · exact (large_set g hw).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (B_pos N).le)
  · obtain ⟨h₃,h₄,h₅⟩ := room g hw hn' (ht hi)
    exact ⟨h₃,h₄,h₅,shape g hw h₂ (ht hi) (hf i hi),hf i hi⟩

#print axioms short_failure

end
end A262954.Weights
