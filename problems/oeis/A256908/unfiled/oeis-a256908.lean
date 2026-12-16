import OMAStatements.S_oeis_a256908

-- Problem: A256908: Initialization a(n)=0 for all n; if a(n)=0, a(n+kp)=n where p=prime(n) and k=0,1,2,...
-- Upstream: formal-conjectures statements/oeis-a256908.lean:0 (declaration OMA.S_oeis_a256908.main)

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a256908.main := by
  sorry

