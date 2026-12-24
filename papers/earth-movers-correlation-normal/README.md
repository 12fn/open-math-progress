# How far is a normal pair from independence, if we count the work of moving probability?

## In short

Two quantities depend on each other, for example height and weight. **How strong is the dependence?** One way to measure it: think of the joint distribution as a heap of sand on a plane, with one quantity on each axis. Now move the sand until the two quantities are independent, but each of them alone has the same distribution as before. **The least work needed is a measure of dependence.** The work for a grain is the distance it moves, horizontally plus vertically. Divide by a natural upper bound, and you get a number between 0 (independent) and 1. This is the **earth mover's correlation** of T. F. Móri and G. J. Székely (2020).

**What is this number for the bell curve in two dimensions**, that is, for a normal pair with correlation ρ? Móri and Székely proved that it is at most √(1 − √(1 − ρ²)), and conjectured that it is equal to this.

**Answer.** It depends on the scales. Let g be the smaller standard deviation divided by the larger one.

- If g ≤ |ρ| / (1 + √(1 − ρ²)), the conjectured value is right.
- If g is larger, and ρ is not 0, 1 or −1, the value is smaller. It is ( √(1 + g²) − √(1 + g² − 2|ρ|g) ) / (√2 · g).
- **For equal standard deviations it is 1 − √(1 − |ρ|).** Móri and Székely had proved that it is at least this number.

![Left: the conjectured value and the value for equal variances. Right: the region where the conjectured value is right.](figure/values.svg)

*Left: the conjectured value (dashed) and the value for equal variances (red). For other scales the value is in the grey region or on the dashed curve. Right: for which correlations and scales the conjectured value is right.*

**Example: ρ = 1/2.**

| | earth mover's correlation |
|---|---|
| conjectured value | 0.3660 |
| equal standard deviations | **0.2929** |
| the same pair, but one quantity is measured in a unit four times as large (g = 1/4) | **0.3660** |

**So the number changes if one quantity is measured on another scale**, for example in feet instead of inches. The usual correlation does not change. (That this can happen was known from other examples, see below.)

**Why the conjectured value is not always right.** The conjectured plan moves the sand only in one direction, for example only vertically. This is best if vertical moves are cheap enough. If both directions cost about the same, it is better to move some grains vertically and some horizontally.

## Two more questions

The paper has two short sections on questions from the survey *Rényi 100* (Arató, Katona, Michaletzky, Móri, Pintz, Rudas, Székely, Tusnády, 2021).

1. **One-to-one functions.** Take several jointly normal quantities with known means and variances, but unknown correlations. Can we transform each one, without losing information, so that the results are uncorrelated *whatever the correlations were*? For two quantities a simple function was known. The survey asks about more than two. **Answer: yes, for any number, even for infinitely many. But the functions are wild:** the proof shows that they exist and gives no formula. We also show that simple ones do not exist: three such functions cannot all consist of finitely many polynomial pieces.
2. **Distance correlations of two orders.** The distance correlation is another measure of dependence. It has a version for each exponent ("order") between 0 and 2. The survey conjectures that the values for two orders are not tied to each other: every pair of numbers between 0 and 1 occurs. **This is true, also for more than two orders.** If one of the two orders is 2, it was known (Edelmann, Móri, Székely 2021), because order 2 is the usual correlation without its sign. What is added is the case of two orders below 2, and more than two orders.

## The result for normal pairs

> **Theorem.** Let (X, Y) be bivariate normal with positive variances and correlation ρ. Put s = √(1 − ρ²), b = |ρ|/(1 + s), and let g ≤ 1 be the ratio of the standard deviations. Then the earth mover's correlation is eCor(X, Y) = √(1 − s) if g ≤ b, and eCor(X, Y) = ( √(1 + g²) − √(1 + g² − 2|ρ|g) ) / (√2 g) if g ≥ b.

The conjecture reads:

> **Conjecture 1.** Let (X, Y) be bivariate normal with correlation ρ(X, Y) = ρ. Then eCor(X, Y) = [1 − √(1 − ρ²)]^(1/2).

It holds exactly if ρ = 0, |ρ| = 1, or g ≤ b. In all other cases it is an upper bound.

**How the proof works.**

1. **Lower bound.** Take the line x = gy (in suitable units). The mean distance to this line falls when the correlation grows, and it cannot fall faster than work is done. This is an idea of Móri and Székely.
2. **Small g.** The vertical plan moves every grain towards one line and never across it. So no work is wasted.
3. **Large g.** Let the correlation grow slowly from 0 to ρ. At each moment the density is split into two parts. The first part gives the horizontal moves and the second one the vertical moves. All grains move towards the line x = gy and not across it. The work is again equal to the lower bound. An explicit formula for the two parts is the main step.
4. **Between.** If g < ρ, use step 3 up to a smaller correlation and then step 2.

**What stays open.** Two normal pairs with correlations of opposite signs; vectors with Euclidean distances; useful general conditions under which moving one coordinate is enough (Conjecture 2 of Móri and Székely); functions with infinitely many linear pieces in question 1.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 9 pages. **Start here.** Section 1 has the statement and what was known, Sections 2 to 4 the proof, Section 5 the one-to-one functions, Section 6 the distance correlations, Section 7 searches and status |
| [check/run.sh](check/run.sh) | Runs all tests and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/check.py](check/check.py) | The tests, with planted errors |
| [lean/Splitting.lean](lean/Splitting.lean) | One lemma of the proof in Lean 4 with Mathlib. [lean/README.md](lean/README.md) says what it covers |
| [figure/figure.py](figure/figure.py) | Draws the pictures |

## Check it yourself

```sh
sh check/run.sh        # a few seconds, should end with ALL CHECKS PASS
FC=/path/to/project sh lean/check.sh   # Lean 4.33.1 with a built Mathlib, should end with LEAN CHECK PASSED
cd paper && tectonic -X compile paper.tex
```

The first line needs Python 3.9 or later with numpy. The variable `PYTHON` selects the Python program. The script

- tests two identities of the proof with exact fractions;
- compares the formula with the maximum in the theorem, for 1,560 pairs of ρ and g;
- tests the splitting of the density at 1.2 million random points, and the direction and the work of the flow in four cases;
- tests the formulas for Hermite coefficients that are used for question 1;
- computes distance correlations from the definition with 90 digits, and finds distributions with six prescribed pairs or triples of values;
- plants wrong formulas, which have to be noticed.

If something is wrong, the script stops with the line `CHECKS FAILED` and a non-zero exit code. **These are tests, not a proof.** The existence of the wild functions is not tested.

## Credit and prior work

- **The earth mover's correlation, the conjectures, the upper bound, the lower bound for equal variances, and the plan that is best for small g:** T. F. Móri and G. J. Székely, *The earth mover's correlation*, Ann. Univ. Sci. Budapest. Sect. Comput. 50 (2020), 249–268, [doi:10.71352/ac.50.249](https://doi.org/10.71352/ac.50.249), [arXiv:2009.04313](https://arxiv.org/abs/2009.04313).
- **When the value is 1, and Conjectures 2 and 3:** T. G. Nies, T. Staudt and A. Munk, *Transport dependency: optimal transport based dependency measures*, Ann. Appl. Probab. 35 (2025), 2292–2362, [arXiv:2105.02073](https://arxiv.org/abs/2105.02073). They settled Conjecture 3. They also proved that the equality of Conjecture 2 fails for some one-to-one relations, and wrote: "In fact, we believe (and numerical tests suggest) that the claimed equality only holds in somewhat special situations." What is added here is the exact range for normal pairs.
- **That the number can change with the scale of one quantity** follows already from an example of Móri and Székely and from the theorem of Nies, Staudt and Munk. The normal pair is one more example.
- **The question for normal pairs, again:** M. Catalano and H. Lavenant, *Measures of dependence based on Wasserstein distances*, [arXiv:2510.06034v2](https://arxiv.org/abs/2510.06034v2), 23 September 2026: "even if X = Y = R and (X, Y) is a Gaussian vector, there is no known analytical expression for the index".
- **The two further questions:** M. Arató, G. O. H. Katona, G. Michaletzky, T. F. Móri, J. Pintz, T. Rudas, G. J. Székely and G. Tusnády, *Rényi 100, quantitative and qualitative (in)dependence*, Acta Math. Hungar. (2021), [doi:10.1007/s10474-021-01164-4](https://doi.org/10.1007/s10474-021-01164-4). The link with Hermite expansions is a theorem of Móri and Székely (2017).
- **Order 2 together with any other order:** D. Edelmann, T. F. Móri and G. J. Székely, Statist. Probab. Lett. 169 (2021), 108960, [doi:10.1016/j.spl.2020.108960](https://doi.org/10.1016/j.spl.2020.108960).

**What the searches found.** On 24 December 2026 we searched DataCite, OpenCitations, the web, and public lists of recent proofs made with AI. We found none of the results added here in these places. GitHub, Crossref and Google Scholar were not searched, and zbMATH did not answer. If you know of earlier work, please open an issue.

## Status

- **The theorem on normal pairs** was found by one AI session. Before that, another session had shown for which scales the conjectured value is right, and had the value for equal standard deviations up to one unproved lemma. A second AI session, the referee, first proved the case of equal variances by itself, then read the proof and found no gap. It asked for corrections of credit and wording, which are included, and proposed a shorter proof for small g.
- **The one-to-one functions:** the session that had studied the conjecture first also found a first proof here. Its referee, another AI session, found it correct, and found the shorter proof that is printed. The referee also found the theorem on polynomial pieces.
- **The distance correlations:** the same session found the proof for two orders, and the same referee found it correct and wrote the version for several orders that is printed.
- **When the paper was written,** a further AI session proved every statement again. For the proofs that the referee wrote it is the second reader.
- **The text of the paper was refereed by a separate AI session** (also a Claude model) on 24 December 2026. It proved every statement again from the text and found no gap. It asked for corrections of the wording, which are included. Its own programs compared the formula with transport computed on a grid (eight cases, with upper and lower bounds), tested the splitting of the density at 30,000 points with interval arithmetic, and computed distance correlations from the definition.
- **In Lean:** only the main step for normal pairs, the splitting of the density (Lemma 5 of the paper). See [lean/README.md](lean/README.md). The theorem itself and the other results are not in Lean. The referee of the text compared the Lean statement with Lemma 5; they agree.
- No peer review, no human expert.

## Use of AI

The proofs, the programs, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Móri and Székely for the earth mover's correlation, the conjectures and the bounds.

This work is at [github.com/12fn/open-math-progress](https://github.com/12fn/open-math-progress/tree/main/papers/earth-movers-correlation-normal).

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
