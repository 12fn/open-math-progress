import OMAStatements.S_oeis_a389676

-- Problem: A389676: a(n) = Min_{0<i<n} (prime(n-i) + prime(n+i)).
-- Upstream: formal-conjectures statements/oeis-a389676.lean:0 (declaration OMA.S_oeis_a389676.main)

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a389676.main := by
  sorry

