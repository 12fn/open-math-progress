import OMAStatements.S_oeis_a211384

-- Problem: A211384: a(1) = 1, a(2) = 3; for n>2, a(n) = smallest number > a(n-1) such that a(n) is divisible by a(d) for all divisors d of n.
-- Upstream: formal-conjectures statements/oeis-a211384.lean:0 (declaration OMA.S_oeis_a211384.main)

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a211384.main := by
  sorry

