# Two conjectured bounds for Gauss-Legendre nodes fail, by a little

**In short.** Gauss-Legendre quadrature is a standard way to compute an integral from n values of a function. It uses n points, the nodes, and n weights. O. López Pouso and J. Segura (2025) compare each node x with a second point z that is built from the weights alone. Their Conjecture 3 says

0 < x/z − 1 < π²/(12κ²), where κ = n + 1/2,

and their Conjecture 7 has the same upper bound for another quantity. **Both upper bounds are false as printed.** For two nodes this is a computation by hand: 0.1547 against 0.1316. **For Conjecture 3 the bound fails for every even n, and we prove this.** The disproof with two nodes, and the failure of Conjecture 3 for all large even n, were published before by [Cinna Davis](https://itsdavis.com/solved-conjectures/results/lopez-pouso-segura-quadrature/) (21 November 2026). In our computations both bounds fail for every n that we tested (n = 2 to 200, and 400).

The failure is small. The constant π²/12 is right as a limit for large n. It is not refuted here. But the limit is approached from above, so it cannot serve as an upper bound with κ².

![The value of x/z − 1 at the smallest positive node, times (n + 1/2)², for n = 2 to 14. All points lie above the dashed line at 0.8225, which should be an upper bound. The first value is 0.9669, and the values fall towards the line.](picture.svg)

> **Status (24 December 2026):** the cases n = 2 and n = 3 are done by hand, n = 2 also in [Lean 4](lean/README.md). The failure of Conjecture 3 for every even n is proved by hand ([PROOF.md](PROOF.md)). Odd n > 3, and Conjecture 7 for n > 3, are computed only. No human expert has checked it. **The disproof is not ours:** Cinna Davis published it on 21 November 2026. What this page adds is every even n instead of all large even n, the case n = 3 and the numbers. **We read the arXiv version of the paper, not the journal version**, see [prior work](#prior-work).

## An example with two nodes

We want the integral of a function from −1 to 1, and we may look at the function at two points only. The best two points are −0.57735 and 0.57735 (that is ∓1/√3). Both get the weight 1.

Now forget the points and keep the weights. Cut the interval from −1 to 1 into two pieces whose lengths are the weights: from −1 to 0, and from 0 to 1. The middle of the second piece is z = 0.5. The node x = 0.57735 is not far from it:

x/z − 1 = 0.1547, so the node is 15.5 per cent farther out.

The conjecture allows less than π²/(12 · 2.5²) = 0.1316, that is 13.2 per cent. So the bound is broken.

With more nodes the pieces become smaller, and nodes and middle points come closer. For n = 100 the largest relative distance is 0.0000814383, and the bound is 0.0000814304. The bound is still broken, but only by one part in ten thousand.

## The statements

The smallest positive node is x, its partner is z.

1. **n = 2.** Both quantities are 2/√3 − 1 = 0.15470…, and the bound is π²/75 = 0.13159….
2. **Every even n.** x/z − 1 > π²/(12κ²) + 0.15/κ⁴. So the upper bound in Conjecture 3 is false for every even n. It cannot be saved by the words "for all large n".

The proof of 2 takes a page. It writes x/z exactly with the solution of a differential equation, and then uses two classical tools: comparison with a cosine, and Wallis' product.

| n | 2 | 3 | 4 | 5 | 10 | 20 | 100 | 400 |
|---|---|---|---|---|---|---|---|---|
| κ²(x/z − 1), Conjecture 3 | 0.96688 | 0.88835 | 0.86375 | 0.84962 | 0.82987 | 0.82440 | 0.82255 | 0.82247 |
| the same for Conjecture 7, at the centre | 0.96688 | 0.88835 | 0.86133 | 0.84781 | 0.82927 | 0.82424 | 0.82254 | 0.82247 |

The conjectured upper bound for all these numbers is π²/12 = 0.822467…. For n = 400 both values round to 0.822472.

**The next term (a formal computation, not a proof).** At the centre of the interval,

x/z − 1 = π²/(12κ²) + π⁴/(120κ⁴) + ….

The second term is positive. This explains the failure, for even and for odd n. For Conjecture 7 the second constant is 7π⁴/720 − π²/48 = 0.741…. The numbers agree with both constants to four digits. See [PROOF.md](PROOF.md#4-the-next-term-a-formal-computation).

**A possible repair (computed only).** With n² in place of κ² both bounds hold in all our cases: 0 < x/z − 1 < π²/(12n²). We have no proof.

## What remains true and useful in the paper

Most of the paper is not touched.

- The main message is not touched: the relations hold on the whole interval, with an error of the order 1/κ². The paper supports this by expansions and computations, and says that a complete proof is still missing. The first-order constant π²/12 is not touched either. Lemma 1 of the paper proves it for the smallest positive node.
- Conjectures 2, 5 and 8 are about the sequences of first-order constants for the nodes near the ends, and their limits. They are not touched here.
- The interlacing of Conjecture 4 and both bounds in Conjecture 6 hold in all our computations. So do the lower bounds in Conjectures 3 and 7.
- The argument for Conjecture 4 and Observation 1 (second-order convergence of a scheme) use Conjecture 3 only through a bound of the form constant/κ². A slightly larger constant is enough for them.
- The bounds of Conjectures 3 and 7 do hold near the ends of the interval. For n = 100 they fail at 48 of 50 positive nodes, and at 41 of 50 places.

A likely reason for the gap: Conjecture 3 is read off from Conjecture 2, which is about the first-order constants only. By that conjecture they stay below π²/12. The next term in κ is left out.

The authors write on page 8 that their conjectures "have been numerically validated to high accuracy". For the upper bounds in Conjectures 3 and 7 our numbers say the opposite, for every n that we tried. Page 8 does not say which n were computed or what was compared. The gap is easy to miss: for n = 100 it is one part in ten thousand of the bound.

## Prior work

- **The earlier disproof:** Cinna Davis (with OpenAI Codex), [*López Pouso-Segura's node and partial-moment conjectures*](https://itsdavis.com/solved-conjectures/results/lopez-pouso-segura-quadrature/proof/), dated 21 November 2026. It refutes both upper bounds with the same two-node rule, checks that part in Lean, and proves the expansion x/z = 1 + π²/(12κ²) + π⁴/(120κ⁴) + O(κ⁻⁶) at the smallest positive node for even n. So Conjecture 3 fails for every sufficiently large even n. We found this page only after ours was finished. The two were made independently. Our Section 4 has the same next term as a formal computation; the proof is there.
- **The source:** Ó. López Pouso, J. Segura, *Uniform relations between the Gauss-Legendre nodes and weights*, [arXiv 2305.19128v3](https://arxiv.org/abs/2305.19128v3), 22 January 2025. We quote Conjectures 3 and 7 from this last arXiv version.
- **The journal version:** J. Inequal. Appl. 2025, Paper No. 40, [doi 10.1186/s13660-025-03283-w](https://doi.org/10.1186/s13660-025-03283-w). **We could not read it.** Cinna Davis quotes both conjectures from the published text, with the same formulas.
- **A related result:** Xuhao Yang, *Gauss-Legendre Circle Deficits and Divided Differences for Gauss-Gegenbauer Quadrature*, [doi 10.5281/zenodo.25030079](https://doi.org/10.5281/zenodo.25030079), December 2026. By its abstract, Conjecture 1 of the same paper (the circle theorem) follows from weight estimates of Förster and Petras of 1990. The abstract does not mention Conjectures 3 and 7. We read only the abstract.

**The search (24 December 2026).** The first round found no earlier answer:
- DataCite, titles or descriptions with "Pouso" and "Segura": five records. Two are versions of the text by Xuhao Yang, three have nothing to do with the subject;
- DataCite, titles with Gauss-Legendre and nodes or weights, 2025 and 2026;
- the zbMATH entry of the journal version, one web search, and public lists of results by other AI-assisted projects.

A second round on the same day, in one more public list, found the page of Cinna Davis.

**Not read, and it could matter:** the journal version, the full text of Xuhao Yang, and the papers that cite the source. arXiv, Crossref and GitHub were not searched. The tools in the proof are classical, so an expert may know the expansion of Section 4.

## Checking

One AI session found the case n = 2. A second one refereed it and found the proof for even n and the expansion. A third one proved every step again, replaced a computer estimate in the last step by a short calculation by hand, wrote the Lean file and this page. A fourth one refereed this page with its own programs. It found no error in the proofs, and its corrections to the text are included. There has been no peer review.

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

[check.py](check.py) checks n = 2 and n = 3 exactly, computes nodes and weights with about 40 digits, tests the bounds, the constants of the expansion and each step of the proof ([check.out](check.out)). Planted errors must be caught. These are tests, not a proof. [picture.py](picture.py) draws the picture. The [Lean file](lean/README.md) has its own check.

## Use of AI

The proofs, the Lean file, the programs, the picture, the search and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite López Pouso and Segura for the relations and the conjectures.
