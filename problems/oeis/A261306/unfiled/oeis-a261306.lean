import OMAStatements.S_oeis_a261306

-- Problem: A261306: a(n+1) = abs((n) - gcd(a(n), 6*n+5)), a(1) = 1.
-- Upstream: formal-conjectures statements/oeis-a261306.lean:0 (declaration OMA.S_oeis_a261306.main)

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a261306.main := by
  sorry

