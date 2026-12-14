import PassLimits
import CheckPaths
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

theorem TrioCycle.impossible (f : TrioCycle b n p q r) : False := by
  apply f.not_pass
  rcases f.prime_options with h|h|h|h|h|h|h <;> rw [h]
  · exact Route.pass3
  · exact Route.pass7
  · exact Route.pass11
  · exact Route.pass13
  · exact Route.pass17
  · exact Route.pass19
  exact Route.pass23

theorem Cycle.four_factors (h : Cycle b n) (hc : ¬(X n).Prime) :
    4 ≤ (bases b n).card := by
  by_contra! hs
  obtain ⟨p,q,r,f⟩ := as_trio h hc (by omega)
  exact f.impossible

theorem Cycle.prime_of_three (h : Cycle b n) (hs : (bases b n).card ≤ 3) : (X n).Prime := by
  by_contra hc
  have := h.four_factors hc
  omega
end ZeroSpacing
