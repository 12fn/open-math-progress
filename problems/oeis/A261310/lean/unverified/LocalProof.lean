import LocalShort
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Route
variable {b n i j k s t u v p q r d e x y c : ℕ} {l : List ℕ}

set_option maxHeartbeats 80000000 in
theorem pass3 : pass 3 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
theorem pass7 : pass 7 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
theorem pass11 : pass 11 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
theorem pass13 : pass 13 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
theorem pass17 : pass 17 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
theorem pass19 : pass 19 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
theorem pass23 : pass 23 = true := by decide +kernel
end Route
end ZeroSpacing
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
