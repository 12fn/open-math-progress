import OMAStatements.S_oeis_a246133

-- Problem: A246133: a(n) = (binomial(2n, n) - 2) mod n^3.
-- Upstream: formal-conjectures statements/oeis-a246133.lean:0 (declaration OMA.S_oeis_a246133.main)

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a246133.main := by
  sorry

