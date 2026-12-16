import OMAStatements.S_oeis_a273110

-- Problem: A273110: Number of ordered ways to write n as x^2 + y^2 + z^2 + w^2 with (x+4*y+4*z)^2 + (9*x+3*y+3*z)^2 a square, where x,y,z,w are nonneg
-- Upstream: formal-conjectures statements/oeis-a273110.lean:0 (declaration OMA.S_oeis_a273110.main)

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a273110.main := by
  sorry

