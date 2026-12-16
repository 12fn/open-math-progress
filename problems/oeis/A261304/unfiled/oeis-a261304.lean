import OMAStatements.S_oeis_a261304

-- Problem: A261304: a(n+1) = abs(a(n) - gcd(a(n), 4n+3)), a(1) = 1.
-- Upstream: formal-conjectures statements/oeis-a261304.lean:0 (declaration OMA.S_oeis_a261304.main)

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a261304.main := by
  sorry

