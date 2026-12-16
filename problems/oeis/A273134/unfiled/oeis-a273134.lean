import OMAStatements.S_oeis_a273134

-- Problem: A273134: Number of ordered ways to write n as x^2 + y^2 + z^2 + w^2 with (x+8*y+8*z+15*w)^2+(6*(x+y+z+w))^2 a square, where x,y,z,w are non
-- Upstream: formal-conjectures statements/oeis-a273134.lean:0 (declaration OMA.S_oeis_a273134.main)

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a273134.main := by
  sorry

