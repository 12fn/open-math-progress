SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

The six polynomials are correct, given the published eventual-design theorems. I reproduced the exhaustive step with my own program, which uses a different method. The fixes concern a false side conjecture, one misleading quotation, credit and a page link. None touches the theorem.

## What I checked

**1. Source theorems.** I fetched the manuscript (tracemin.pdf, v.115) and the 2003 paper (Doptimal.pdf).
* Theorem 1.2 (p. 4): "Let r = 4d + 1. Let G be a trace-minimal graph in G(2p, d). Then P(n, r, t) = 4(t + 1)[ch(G, pt + d)]^2 / t^2." There is no extra condition.
* Theorem 1.5 (p. 5): "Let r = 4d ... Suppose p/2 < d < p. Let B be a bipartite-trace-minimal graph on in B(4p, p + d). Then P(n, r, t) = 4(pt + 2d)ch(B, pt + d) / ((t - 1)(p(t + 1) + 2d))."
* Theorems 5 and 8 of the 2003 paper agree, with "for all sufficiently large values of t".
* n = 4p-1, G(v,δ) is all δ-regular graphs, and traces are compared lexicographically from the third on. The folder uses the same conventions.
* n-10 = 4(p-3)+1 and n-11 = 4(p-3). The condition p/2 < p-3 < p holds for p >= 7.
* The quotation on p. 32 is accurate. The source names the classes G(2p,p-3) and B(4p,2p-3) there.
* Cancellation is correct: x^2-(p-3)^2 = pt(pt+2p-6), and x^2-(2p-3)^2 = p(t-1)(p(t+1)+2p-6). Degree n and leading coefficient 4p^(4p) check in all six cases.
* Normalization test: the same second-family formula with the source's SB(28,3) reproduces the published P(27,16,t) exactly.

**2. All regular graphs to bipartite ones.** Correct for p >= 16, where p-3 > 4p/5. A triangle-free competitor exists, so the third trace forces every minimizer to be triangle-free. The closed-5-walk count, independence of the two sets and the covering step are all right. Bipartite trace-minimality is all Theorem 1.5 needs, so no such step is used in the second family. The complement step is equation (9) and Lemma 3.1 of the source.

**3. Exhaustive enumeration.** The labelled count is a real completeness proof, conditional on correct code. Every omitted class adds a positive amount to a count that does not use the list. I checked the tree-group factor 2^14, the free action, the prefix-maximality argument, the binomial factors for fresh labels, the distance tests (6 for one edge, 5 for two edges at one vertex) and the discarded disconnected case. I found no gap.

My program (`enum_vertex_rooted.cpp`) roots at a vertex and its radius-3 ball (22 vertices), not at an edge. It has its own completion rule, isomorphism test and automorphism count. For every class found, the labelled count equals V * 3072 * (free labels)! / |Aut|. For the bipartite runs the free labels are counted within each colour.

| Order | All, girth >= 8 | Bipartite | Smallest 8-cycle counts (classes) | Aut of winner |
|---|---|---|---|---|
| 34 | 1 | 1 | 78 (1) | 24 |
| 36 | 3 | 3 | 72 (1), 76 (1), 78 (1) | 36 |
| 38 | 13 | 10 | 66 (1), 68 (1), 69 (4) | 24 |
| 40 | 155 | 101 | 55 (1), 56 (1), 57 (1) | 20 |

These agree with the folder, OEIS A260813 (1, 3, 10, 101), Meringer's table (1, 3, 13, 155) and freshly downloaded House of Graphs files, which equal the folder's copies. The bipartite 8-cycle histograms also match. The author's `verify.sh` passes in a scratch copy, including its nine mutation tests.

**4. Lower orders and disconnected graphs.** A graph of girth 4 or 6 loses at that trace, because all graphs share the tree value until the girth and exceed it there. The formula tr A^8 = 543v + 16 c_8 is right. A cubic graph of girth at least 8 has at least 30 vertices per component, so no disconnected competitor of girth at least 8 exists below 60. The separate bound c_8 >= 55 at order 40 is also right.

**5. Polynomials.** From my own graphs I computed the characteristic polynomials of the four cubic winners and of their dense complements in exact arithmetic. All displayed Q_v agree, and all six final formulas satisfy equations (3) or (8) as polynomial identities. Three displayed factorizations are correct but not complete (optional fix F).

**6. Wording.** "For every sufficiently large t" is stated in both files, and no onset is claimed.

**7. Lean.** Both files compile on 4.33.1 with standard axioms only and no sorry. Lean proves: a triangle-free graph with all degrees above 2N/5 is bipartite; a ring identity behind the complement step; the two cancellations; and that listed coefficients, factors and trace lists are mutually consistent. It does not prove that the trace lists come from the graphs, that the enumeration is complete, that the design theorems hold, or any of the six optima. RESULT.md and faithfulness.md say this accurately.

## Required fixes

**A. CONJECTURES.md, first conjecture: false at v = 42.** Thirteen classes attain the minimum of 56 eight-cycles (see [further cases](../../further-cases.md)). Replace the paragraph starting "For each of $`v=42,44`$, I conjecture" with:

> Uniqueness at the eighth trace does not persist. A referee enumeration at $`v=42`$ finds 2510 classes, of which 13 attain the minimum $`c_8=56`$. Orders 34 through 40 are therefore not evidence of a pattern. No claim is made for $`v=44`$.

Change the heading to "## Eighth-trace uniqueness — fails at order 42". Delete the next paragraph's sentence "The main reason for the prediction is that the lower end has stayed isolated even as many higher trace values acquire multiplicities." Replace the file's opening paragraph with:

> The six polynomial claims are settled by the proof. The notes below concern graphs outside the certified orders. The first records a pattern that fails, and the second is an unproved extrapolation. Neither is used in the proof.

**B. RESULT.md, second paragraph.** "The exact task settled here is “Determine ...”" puts the folder's own wording in quotation marks directly after a source quotation. Replace that sentence and the next with:

> We determine $`P(n,n-10,t)`$ for $`n=67,71,75,79`$ and $`P(n,n-11,t)`$ for $`n=35,39`$. These are selected instances of that exclusion. The task wording is ours, not the source's.

**C. RESULT.md, Scope and credit.** The source did more than the single pair (31,21). Replace "The paper gives $`(31,21)`$ separately." with:

> The paper itself names the graph classes these offsets require, $`G(2p,p-3)`$ and $`B(4p,2p-3)`$. It also settles the two offsets for $`n=19,23,27`$, and gives $`(31,21)`$ separately.

**D. RESULT.md, "Why four polynomials suffice".** Equation (8) is on manuscript p. 5, not p. 4. Replace the opening link text and target with:

> The design theorems, [equation (3), p. 4](https://www.csun.edu/~ba70714/publications/tracemin.pdf#page=4) and [equation (8), p. 5](https://www.csun.edu/~ba70714/publications/tracemin.pdf#page=5), require dense graphs.

**E. Rebuild `six-optima.tar.gz`** after these edits. It contains CONJECTURES.md and RESULT.md.

## Optional

**F.** Complete factorizations over the rationals:
* Q_34 = u (u-4)^2 (u^2-5u+1)^2 (u^3-8u^2+16u-1)^2 (u^3-8u^2+16u-4)
* Q_38 = u^2 (u-2)(u-3)(u-5)^4 (u^2-4u+1)^2 (u^2-5u+2)^3
* Q_40 = (u-1)(u-5)^2 (u^4-10u^3+28u^2-15u+1)^2 (u^4-10u^3+30u^2-25u+5)^2

**G.** In the RESULT.md table, rename the last column to "Row in House of Graphs file".

## Not checked

* The proofs of the 2003 design theorems. The result depends on them.
* The published journal version. I read the author manuscript only.
* The author's search programs (search, complete, reduce), beyond their output. The proof does not need them.
* Priority. The web search tool was out of budget. arXiv, Crossref, OpenCitations and Zenodo queries showed no competing evaluation. GitHub was not read, as instructed.
* Any onset value for t.
