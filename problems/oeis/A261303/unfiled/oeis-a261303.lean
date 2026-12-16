import OMAStatements.S_oeis_a261303

-- Problem: A261303: a(n+1) = abs(a(n) - gcd(a(n), 3n+2)), a(1) = 1.
-- Upstream: formal-conjectures statements/oeis-a261303.lean:0 (declaration OMA.S_oeis_a261303.main)

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a261303.main := by
  sorry

