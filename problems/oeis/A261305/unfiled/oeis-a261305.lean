import OMAStatements.S_oeis_a261305

-- Problem: A261305: a(n+1) = abs(a(n) - gcd(a(n), 5*n+4)), u(1) = 1.
-- Upstream: formal-conjectures statements/oeis-a261305.lean:0 (declaration OMA.S_oeis_a261305.main)

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a261305.main := by
  sorry

