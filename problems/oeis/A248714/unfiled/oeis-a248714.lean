import OMAStatements.S_oeis_a248714

-- Problem: A248714: a(n) = p - prime(n)#^2, where prime(n)# is the product of the first n primes and p is the smallest prime > prime(n)#^2 + 1.
-- Upstream: formal-conjectures statements/oeis-a248714.lean:0 (declaration OMA.S_oeis_a248714.main)

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a248714.main := by
  sorry

