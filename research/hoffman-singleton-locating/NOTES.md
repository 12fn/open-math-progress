# Work log (UTC, 2026-12-19)

- 12:21. Read arXiv:2612.25442v1 directly, especially pp. 2, 4–6, 17.
  Section 3 specifies the coordinate model. Proposition 4's complementary
  pairs argument works for five colours with padding. Goal is a six-colour
  witness or a checked exclusion. Only SHORTLIST.md, hs, sat are present
  in scout/, without the referenced source code or SEARCH.md. The logs
  are leads only. Working in the paper's own coordinates from scratch.
- 12:30. search/anneal.cpp uses single-vertex simulated annealing with
  incremental signature pair and edge costs. Three parameter choices have
  produced many one-collision minima but no verified solution so far.
  check.py reconstructs all pairs by a separate predicate and computes BFS
  distances. Tested on near misses. Lean Graph.lean and Bounds.lean now
  compile with the requested toolchain. The lower bound is by injecting
  vertices with two extra bits into (own colour, k-bit vector), using a
  common neighbour to determine the complement bit. Equivalence uses
  SimpleGraph.dist and sInf on each nonempty class.
- 12:34. No witness by annealing. Sampled near misses show repeated
  class-size patterns, motivating exhaustive search. For a class A put
  M(A)=V minus the closed neighbourhood. Its size is the column sum of
  the missing-colour matrix. Within an n-vertex class, restricting to j
  other columns, each bit pattern has multiplicity at most 2^(5-j).
  Fill cheapest patterns first to get a lower bound on total misses in
  any subset of columns. Enumerate independent sets by (size,|M|) and
  prioritise rare types. For three fixed classes use refined cells by
  colour and partial signature, then a fourth class leaves a bipartite
  completion. search/aut.cpp produces permutations for orbit reduction
  that will require verification. These are plans/estimates only.
- 12:41. search/exact.cpp is running full coverage with the automorphism
  list, pruning profiles, three-column prices and four-column capacities,
  then doing an exhaustive bipartite completion. Output is the proof split
  by first orbit and second representative with five branch tallies each.
  The independent verify.cpp constructs H by a pair predicate, closes four
  checked generators, generates all independent sets by inclusion/exclusion,
  and tests profiles using sorted lists of 32 costs and every column subset.
  Its census agrees, and an isolated verification of case 12 from the run
  passed. Still pending the complete computation and mutations.
  Transcribed Table 1 as seven.txt. Its properness, signatures and metric
  codes pass check.py. Lean Hoffman.lean compiles with kernel checks and
  proves bounds, equality and exact_iff. Checking billions of branches
  directly by kernel reduction is impractical. No final verdict yet.
- 12:47. The generation run finished with no model. It wrote all 43 first
  orbit files. Its provisional totals are 529324 second representatives,
  6429431547 triples, 185445758 triple passes, 79014584489 quadruples,
  15117370 quadruple passes and 216230939 complete orientation tests.
  Started a fresh complete four-thread verify.cpp replay on the resulting
  directory. Negative tests succeeded on two seven-colouring changes,
  a generator swap, removal of a first orbit, removal of a second case and
  an altered leaf tally. Lean now also proves cell injection, projection
  capacity and the general minimum-price inequality. A full clean rebuild
  passed. The prior-work pass found v1 and no indexed citing work via
  OpenAlex. The public trureturing hit is about Question 1.
- 12:54. Rechecked mutations using the complete file set. Extended Lean with
  count_by_columns and profile_bound for equation (1), the four specific
  permutation checks, closure under composition and NL preservation
  under simultaneous vertex/colour relabelling. Rebuild passed, see
  lean/check.log. The standalone replay is still running. Source search
  details and limitations are in PRIOR.md.
- 13:00. Final verdict 7 for both parameters. At 12:59 the complete
  verify.cpp run exited 0 with VERIFIED UNSAT for six colours (11m34s,
  four OpenMP threads, peak RSS 560620 KiB). It found a signature
  collision in every surviving orientation and matched the counts above.
  compare_logs.py matched all 43 cases individually with the search and
  certificate. Confirmed the original question again and repeated the
  OpenAlex citing-works query, still empty. All six mutation tests passed.
  README.md, proof.md and lean/faithfulness.md describe the external
  computation and the boundary of the kernel-checked portion. All local
  documentation links and shell-script syntax checked. Regeneration is
  optional and was not repeated after the original generation.
