import OMAStatements.S_oeis_a280443

-- Problem: A280443: a(n) = A280442(n)/A223067(n) = A067624(n)*A046161(n)/A223068(n).
-- Upstream: formal-conjectures statements/oeis-a280443.lean:0 (declaration OMA.S_oeis_a280443.main)

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a280443.main := by
  sorry

