SOUND WITH FIXES

Referee: Claude Opus 5.6, 22 December 2026 UTC. Every proof step was rechecked by hand and every number recomputed with separate programs. No mathematical error was found. The fixes concern wording and scope.

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

## Required fixes

**1. RESULT.md, "Verdict", bold sentence.** It says "for all designs", but only binary equireplicate designs are treated. Replace with:

> **The conjecture is not settled in full. It is proved for a natural subclass. For all binary equireplicate designs there is a tighter ceiling and a narrow description of what a better design would have to be.**

(If `all-block-designs.md` is reviewed and adopted, "binary equireplicate" can go.)

**2. RESULT.md, "The question", last sentence.** The chapter states a conjecture, and it covers non-binary and unequally replicated designs. Replace with:

> Bailey and Cameron later conjectured that Sylvester designs are A-, D- and E-optimal among all block designs with 36 points and 48 blocks of size 6 (Conjecture 3.4.1 of their 2024 book chapter, doi 10.1017/9781009465939.004). Their statement requires neither resolvability, nor equal replication, nor that a block has no repeated variety.

**3. CONJECTURES.md, item 1, title and first line.** The same scope error: the wider form is not limited to binary equireplicate designs. Replace the line "This is the conjecture of ..." with:

> This contains the conjecture of Bailey, Cameron, Soicher and Williams for equireplicate binary designs. Bailey and Cameron's Conjecture 3.4.1 is wider still: it also allows repeated varieties in a block and unequal replication, and it includes D- and E-optimality.

**4. RESULT.md, Verdict item 4.** "Connected", d >= 2 and the range of t are missing. Replace with:

> **A general fact about graphs (proved).** Let G0 be a connected k-regular graph with d+1 distinct eigenvalues, d >= 2, and girth at least 2d-1. For every t > k it minimises tr(tI-A)^-1 among k-regular graphs of the same size and girth at least 2d-1 that have at least as many (2d-1)-cycles.

## Optional

- RESULT.md gives `sanity.py` "1-2 min"; it took 5 s here.
- proof.md section 5: the BCN section number was not checked. Brouwer's page does state the uniqueness, and it was confirmed independently (below).
- Worth adding to item 1: all three r = 8 designs in the source paper (Gamma, Theta, Delta) lie in the class.

## Definitions against the sources

- arXiv v1 p. 2 (and the journal version): scaled information matrix I - (rk)^-1 Lambda, and A = harmonic mean of the canonical efficiency factors. With X = Lambda - 7I - J the factors are (41-lambda)/48, so A = 35/(48(F(41) - 1/36)). Correct.
- p. 5: a Sylvester design is *defined* by its concurrence matrix, 7I + J + Adj(Sigma), up to a permutation of varieties. So determining the excess graph does determine that the design is a Sylvester design. No uniqueness of the block design is claimed or needed; the source has three non-isomorphic ones.
- pp. 13-14: the conjecture and the ceiling 0.854931 are quoted correctly. The paper does not state the competing class. The introduction's use of "A-optimal" is for given v, r, k.
- Chapter p. 247 (author copy, PDF p. 72): "Sylvester designs are A-, D- and E-optimal among all block designs with 36 points and 48 blocks of size 6."
- 7007/8196 is confirmed exactly.

## Points attacked

1. **Concurrence 0 or >= 3.** These are covered. X is any symmetric integer matrix with zero diagonal, entries >= -1 and row sums 5. e = sum x(x-1) is a multiple of 4 and is zero iff all concurrences are 1 or 2. e >= 32 uses only lambda >= -7 (K is positive semidefinite). For 4 <= e <= 28 the third-moment bound (charging to a -1 pair, Cauchy-Schwarz on rows of squared norm <= 5 + e/2) is right, and it allows entries >= 2.
2. **Disconnected designs.** One eigenvalue is 41, so F(41) is infinite and A = 0. For t > 41 every estimate still holds.
3. **Triangles and 4-cycles.** The counts m_4 >= 1620, m_4 = 1620 + 8q, m_5 = 10p, p >= 108 - 4q and m_6 >= 18 m_4 - 8180 are all correct. The bound at q = 2 is thin (margin 1.4e-8 at t = 41) but exact.
4. **Interpolation signs.** (P(t)-P(l))/(t-l) has l^5 coefficient +1, and the discarded term is nonnegative for all l < t, so nothing is needed about where the eigenvalues lie. h has the sign of l+3, which is exactly compensated by 1/(t-l) - 1/(t+3). Multigraph matrices never reach this step because e = 0 by then.
5. **Lemmas 1-3 and pentagon counts.** Rederived. In Lemma 3 the correction eps <= 1 is right: only one opposite pair of the 4-cycle can be far while the other pair lies in N_2. Vertices on the 4-cycle do satisfy i = 10 + f. 5S >= 416 - 7S is valid with S over all 36 vertices. Lemmas 1 and 2 also hold on all 35 stored girth-5 graphs.
6. **Clean blocks.** Resolvability is used once: y outside B has a block missing B, so at most 7 blocks of y meet B, each at most once. Hence y has at most one double partner in B, and counting 30 = 30 gives exactly one. The conclusion f(x) >= 5 is about the single point x, so **clean blocks in different replicates cause no problem**.
7. **"Every t >= 41".** t = 41+s, s >= 0, is exactly the integration range for -log mu and mu^(-p), 0 < p < 1; t = 41 gives p = 1. Sufficient.
8. **Equality.** p = 144 and nonprincipal eigenvalues in {2,-1,-3} force the multiplicities and the array {5,4,2;1,1,4}. Uniqueness was confirmed with a new program: one isomorphism class (720 labelled) among 6-fold covers of K6 of girth >= 5. The distance-3 graph is the 6 x 6 grid by Shrikhande's theorem, so every graph with this array is such a cover.
9. **137-pentagon graph.** Recounted by direct cycle search: 5-regular, 90 edges, girth 5, 137 pentagons, A = 0.85492924240 > 0.85492923377. It also beats Sylvester for D. A graph with 138 pentagons in `programs/girth5_graphs.txt` does so for A as well.
10. **Ceiling.** The six-moment bound at p = 117 gives 0.8549292845258, below the stated 0.85492928453. The excess over Sylvester is 5.076e-8. The rational nodes are essentially optimal.
11. **Theorem C.** The proof is correct, including d = 2 and disconnected G. No violation in random tests against Petersen, K_{3,3}, Paley 13, the 3 x 3 and 4 x 4 grids and Heawood. RESULT.md rightly makes no novelty claim.
12. **CONJECTURES.md.** The identities sum Phi(B) = 10(p-108) and sum E = 180 are correct, and so is the reduction to Phi(B) >= 30 - 6E. The three items are clearly labelled as unproved.

All inequalities for t >= 41 were re-proved with Sturm root counts instead of the coefficient test. The author's `check.py`, `mutate.py`, `sanity.py` (now in `checks/`) and `cover_search.cpp` (a working file) were rerun in a scratch copy and pass as described.

**Lean.** There are no Lean files, and none are claimed.

**Credits.** The Forbes-Rutherford, Williams-Bailey, Nozaki and Jain records exist. The Nozaki description matches its abstract, and the Jain description matches its record.

## Files

In `programs/`: `ref_analytic.py`, `ref_objects.py` (argument: `pdftotext -layout` output of arXiv 1912.08087v1), `ref_numeric.py`, `ref_unique.cpp`, and `ext_all_designs.py` for the extension. The Python files need sympy, numpy and networkx.

## Not checked

- Prior work beyond short arXiv title/abstract queries, which found no competing result. A Zenodo query failed. GitHub and Stack Exchange were off limits.
- The BCN book itself; the published chapter (the St Andrews author copy was read).
- The annealing evidence in CONJECTURES.md and the counts and estimates in a working file.
- Whether the 137-pentagon graph comes from a design.
