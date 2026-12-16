import OMAStatements.S_oeis_a305875

-- Problem: A305875: a(n) is the maximum number m such that 2n = prime(i+k) + prime(j-k), k=1,2,...,m, where i and j are a pair of numbers such that 2n
-- Upstream: formal-conjectures statements/oeis-a305875.lean:0 (declaration OMA.S_oeis_a305875.main)

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a305875.main := by
  sorry

