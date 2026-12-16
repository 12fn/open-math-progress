import OMAStatements.S_oeis_a126326

-- Problem: A126326: a(1) = 1; for n>1, a(n) = smallest number which is not a sum or product or power of any subset of the numbers a(1) to a(n-1).
-- Upstream: formal-conjectures statements/oeis-a126326.lean:0 (declaration OMA.S_oeis_a126326.main)

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a126326.main := by
  sorry

