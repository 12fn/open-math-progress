import OMAStatements.S_oeis_a261310

-- Problem: A261310: a(n+1) = abs(a(n) - gcd(a(n), 10n+9)), a(1) = 1.
-- Upstream: formal-conjectures statements/oeis-a261310.lean:0 (declaration OMA.S_oeis_a261310.main)

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a261310.main := by
  sorry

