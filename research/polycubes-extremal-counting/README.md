# Result for Kurz, Part II, problem 1

> **Prior work: the main question was already solved.** Pragyaan Gaur's preprint of 15 December 2026 (Theorem 1 and Corollary 8; see [PRIOR.md](PRIOR.md)) gives the counting theorem for extremal polycubes. We found it only after completing our own proof. What follows is an **independent proof** (with Lean-checked parts), published as a confirmation. The additional fixed-dimension formulas below were not found in Gaur's manuscripts, but we make no claim that they are first in the literature.


**Verdict — already solved in prior work.** I obtained a complete proof and a further fixed-dimension counting formula. During the prior-work check I found [Pragyaan Gaur's December 15, 2026 preprint, Theorem 1 and Corollary 8](https://github.com/pragyaangaur/discrete-geometry/blob/0c83dae395c22f03e85eedb2fbdf314782a9fcfd/preprints/perfect-polycubes/paper.pdf), in the [December 17 collection](https://doi.org/10.5281/zenodo.25339314). It already gives the acyclicity criterion and the general orbit count. The original question should be credited as answered there. [PRIOR.md](PRIOR.md) records the searches, related results and limitations.

The exact item in [Sascha Kurz, *Polyominoes with maximum convex hull: A diploma thesis and beyond*, arXiv:2612.18485v1, §II.11, printed p. 123](https://arxiv.org/pdf/2612.18485v1#page=127) is

> 1. A counting theorem for extremal polycubes for $d\ge 3$ and $n>d+1$ (Section II.5).

## What is proved

Let $N_d(n)$ count facet-connected $n$-cell polycubes maximizing convex-hull volume up to all lattice symmetries including reflections. Put $n-1=dq+r$, $`0\le r<d`$. The results cover every $d\ge3$, $q\ge1$, hence also the boundary $n=d+1$.

- **Tree formula.** Take one unlabelled tree on $`n`$ vertices of each shape. Partition its edges into $`d`$ unordered blocks of sizes $`q`$ and $`q+1`$, with exactly $`r`$ larger blocks. Each block must lie on a path. Draw an arrow from a block to every other block met on its minimal path. Keep the acyclic cases and count orbits under tree automorphisms. The sum is $`N_d(n)`$. This is Gaur's result, independently derived here. For $`n=d+2`$ it gives [A304067](https://oeis.org/A304067) at index $`n`$.
- **Fixed-dimension formula.** [Proof §5, equation (4)](proof.md#5-a-finite-formula-in-fixed-dimension) uses only trees with at most $4d-3$ edges, regardless of $`n`$. For fixed $`d,r`$ and parity of $`q`$, $`N_d(dq+r+1)`$ is a polynomial in $`q`$ of degree **exactly $3d-3$** on the entire positive progression. Equivalently the count in $`n`$ is quasipolynomial with period dividing $2d$ from $`n=d+1`$. We also give the signed weighting for rotations only, with the same degree and period bound. The leading coefficient is explicit and doubles for rotations only, so the proportion of free maximizers with an improper symmetry tends to zero at fixed $`d`$.
- **Explicit three-dimensional count.** [Proof §6](proof.md#6-explicit-answer-in-dimension-three) gives all six rows of coefficients. Set $`q=b+2m`$ with $`b=1`$ or $`2`$ and $`m\ge0`$. For row $(r,b)$ the answer is $`\sum_{j=0}^6 h_j\binom mj`$. A standalone exhaustive check confirms the 149 compressed trees and the evaluations determining those polynomials. The proof of the degree bound is what permits extrapolation to all $`m`$.

I did not find these fixed-dimension results in Gaur's manuscripts. I make no claim that they are first in the literature.

## Exact verification

The following table is the content of [counts.json](certificates/counts.json). Numbers in parentheses count up to translations and rotations only. Entries are in increasing $n$.

| $d$ | $n$ | Free counts (rotations only where checked) |
|---:|:---|:---|
| 3 | 5–12 | 9 (15), 31 (50), 48 (76), 260 (455), 532 (1002), 381 (752), 2035 (3999), 3652 (7091) |
| 4 | 6–8 | 27 (40), 165 (275), 561 (946) |
| 5 | 7–8 | 79, 766 |
| 6 | 8 | 233 |
| 7 | 9 | 679 |
| 8 | 10 | 1987 |

This agrees with all overlapping entries of [Kurz §II.13, p. 125](https://arxiv.org/pdf/2612.18485v1#page=129) and the scout's proposed extremal counts. The auxiliary scout statistics on nonmaximizers that pass just the top-dimensional test are outside the certified claims.

**Trust level.** The [general proof](proof.md) is a self-contained mathematical argument. It uses no numerical search, interpolation assumption or unproved conjecture. The explicit coefficient table and sample values are computer-assisted, with independent exhaustive checks using exact integers and rationals. The two JSON files are compact output certificates. Each checker recomputes the certified quantities independently. They are not proof-assistant certificates.

**Lean coverage is partial.** [The mapping](lean/faithfulness.md) specifies what is mechanized. The cycle reduction in terms of cuts, volume subadditivity, strict inequality for the star, and the finite-difference theorem for the weighted sums are machine-checked. The orbit theorem is conditional on explicit geometric laws. Connecting actual lattice objects to those hypotheses, deriving the bounded-size formula from the geometry, proving degree sharpness and checking the numerical data are outside Lean. There is no end-to-end machine proof.

## Reproduction

Run from this directory with Python 3.12 and the standard library. No network or scout code is used. The first command runs both independent checkers and the mutation tests. The second checks the Lean files against the supplied Lean 4.33.1 and Mathlib installation.

```bash
./verify.sh
FC="$HOME/lean/formal-conjectures" ./lean/check.sh
```

The Python checks took about two minutes here. The Lean driver rebuilds the local dependencies in a temporary directory under `lean/` and prints the axioms for seven declarations. Each reported only `propext`, `Classical.choice` and `Quot.sound`.

For separate runs use the following commands.

```bash
python3 -B check_counts.py certificates/counts.json
python3 -B check_schemes.py certificates/d3.json
python3 -B mutate.py
```

- [check_counts.py](check_counts.py) grows perfect lattice sets by adding extreme cells, quotients by normalized point matrices and computes exact projected hull volumes with lifted determinant signs. See [proof §7](proof.md#7-independent-geometric-verification-of-the-sample-counts).
- [check_schemes.py](check_schemes.py) generates all uncoloured tree shapes through ten vertices, enumerates the relevant partitions and automorphisms, and multiplies the trivariate series directly. It tests [d3.json](certificates/d3.json) on seven arguments per row. See [proof §6](proof.md#6-explicit-answer-in-dimension-three).
- [mutate.py](mutate.py) changes the last geometric count, the highest coefficient in the last polynomial row and the scheme total in separate copies. It requires an explicit rejection from the relevant checker each time. All three corruptions were rejected.

The following optional commands regenerate the two certificates **in place**. Run the checkers again after regeneration.

```bash
python3 -B generate.py
python3 -B schemes.py
./verify.sh
```

[generate.py](generate.py) expands vertices to paths in all orders. [schemes.py](schemes.py) expands compressed trees, computes symmetries using coordinates and evaluates univariate factors by compositions. Neither checker imports either generator. The algorithms are finite in general. Their cost can grow rapidly with dimension.

