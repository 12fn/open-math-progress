# Work log (UTC, 2026-12-21)

16:25. Located the cited original. It is the MATCH paper by Chen, Huang
and Lei, not the arXiv polygon-rings paper. Read the journal PDF including
the graph conventions (624), matrices, transfer proof and conjecture
(637). The cyclic graph convention explicitly allows arbitrary-length
helices. Will use a direct edge-based count and derive an independent
transfer. The only scout files here are the candidate and the audit.
Goal after verifying the counterexample: try a proof of the sharp corrected
bounds using local matrix comparisons. Lean 4.33.1 present.

16:30. Independently derived an 8-state transfer from the three statuses
covered from the left (or rung), uncovered, and must match right. It gives
813 and 826. Explored entrywise comparisons in short contexts. Simply
changing A to B in all contexts fails, as does dropping every orientation
switch in a common context length. Successful strategy for h >= 11:
exclude AA, then ABA/ACA, then isolated A, in that order. For the remaining
B/C word, push the swap permutation to the joins and minimize over the
larger alphabet B, D=BP with no parity constraint. DD and BDB can both be
reduced. For the maximum exclude adjacent angular letters, then isolated
ones. Candidate inequalities from exploratory C++ probes need independent
checking. Lean count via testing all edges at the end used
too much memory for comfort. Switched to early tests upon the last
possible covering edge, with a proof that the schedule is sound. The
Lean graph-level refutation now compiles in about four seconds, with only
the three permitted axioms. No use of the published transfer theorem.

16:34. check/graph.py independently checked two explicit edge lists and all
matching masks. check/bounds.py built the matrices from 32 edge selections
per tile and verified every context and word required for the corrected
theorem. The short data suggested second extrema too. Reducing pairs of
switches leaves just two switches. Direct comparison at arbitrary separation
has negative entries without buffers. With eight B's on each side of a
variable gap, the remaining matrix can be decomposed into matrix units,
and all coefficients are strictly positive. This proves the second-value
classification too. check/mutate.py rejected eight mutations. Next write
the proofs with separate dependencies and check the scope and prior work.

16:43. Read the two arXiv histories, Li et al. Table 2.1, the chain
sources, indexes and AI-math catalogues. No prior cyclic resolution found.
OEIS search endpoint and the OpenAlex reverse filter blocked, so used
public OEIS entry text, web searches and other citation data. Wrote the
second-value argument and uniform stability proof. Added Lean arithmetic
checks with base 2^100 for all comparison margins and all short ranks
used in the proofs. First run caught a missing term in a B row in this
extra verifier, corrected it and every positive test now passes.
A separate ranks experiment and checker verify the first eight values
at each end through length 13 and the two-run ordering through length 40.
The empirical patterns beyond the first two ranks belong in CONJECTURES.
A deliberately increased Lean margin failed via kernel type mismatch
rather than a tactic diagnostic. The negative test now recognizes both.

16:48. Final recheck complete. Regenerated all eight certificates byte
for byte with search/regenerate.sh. FC=~/lean/formal-conjectures
./verify.sh passed the graph enumeration, matrix inequalities, short and
exploratory ranks, ten corrupted-certificate tests, both Lean files and
two negative Lean tests. The initial cleanup command was blocked because
of its deletion syntax, so I removed only named files generated during
this run and checked the final directory contents. The journal PDF is
retained for reference. The exact conjecture, verified exception,
all-length correction and second ranks are recorded in README.md and
proof.md. The infinite argument remains on paper. The higher-rank
conjectures and weighted follow-up are outside the verdict.
