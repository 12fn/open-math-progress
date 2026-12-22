# Growth rates of square-lattice strips are log-concave at every width

> **Checking status (22 December 2026):** paper proof; Lean checks only the packing inequality. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no mathematical error and asked for corrections to credit, wording and packaging, all applied. Re-checked on our other machine by a separate AI session: sound, with the bound on $`\alpha_0`$ recomputed in exact integers by another route and the growth factors to width 8 recomputed at 27 parameter points. That session did not open the cited papers. **No human expert has reviewed it.**

**Result.** Give every edge of a graph a direction. The result is an acyclic orientation if no directed path returns to its start, and a source is a vertex with no edge pointing into it. Take a rectangular grid with $`w`$ rows and $`m`$ columns, and count the acyclic orientations whose only source is one chosen vertex. (The count does not depend on which vertex is chosen.) For a strip of fixed width $`w`$ that gets longer and longer, the count is multiplied by about a constant $`\lambda_w`$ for each new column. Chang and Shrock computed these growth factors up to width 8 and observed that the ratios $`\lambda_{w+1}/\lambda_w`$ go down. Their Table V prints the comparison $`\lambda_w^2/(\lambda_{w-1}\lambda_{w+1})`$ for widths 2 to 7, and every entry is above 1. From this trend they inferred upper bounds for the growth rate per vertex, $`\alpha_0`$, of the whole square lattice. What we add is a proof for every width. We prove that the ratios go down strictly at every width. In other words, $`\lambda_w^2>\lambda_{w-1}\lambda_{w+1}`$ for all $`w\ge2`$, which is called strict log-concavity, and we give an explicit size for the gap. So every one of these ratios is a proved upper bound, and we obtain $`\alpha_0<2.858099204914`$. The count is one value of the Tutte polynomial, a two-variable polynomial that also counts spanning trees, forests and other structures in a graph. For a whole region of its variables we show when strip growth is log-concave and when the inequality reverses.

**Links:** [proof](proof.md) · [short proof for the one-source count](one-source.md) · [prior work and credit](PRIOR_WORK.md) · [patterns and evidence](CONJECTURES.md) · [Lean file](Packing.lean) · [referee report](audit-opus/AUDIT.md)

**Related pages:** [orientation bounds for Archimedean lattices](../archimedean-lattice-orientation-bounds/README.md), which holds the strip data used for the number above, and [acyclic orientations of the square lattice](../acyclic-orientations-square-lattice/README.md)

## The one-source count

Write $`P_n`$ for the path on $`n`$ vertices and $`P_w\square P_m`$ for the $`w`$ by $`m`$ grid. Let $`T(G;x,y)`$ be the Tutte polynomial and $`N(G)=T(G;1,0)`$, the number of acyclic orientations of a connected graph $`G`$ whose only source is one prescribed vertex (the count does not depend on the vertex). For the growth factor per column $`\lambda_w=\lim_m N(P_w\square P_m)^{1/m}`$,

```math
\log\frac{\lambda_w^2}{\lambda_{w-1}\lambda_{w+1}}
\ \ge\ \frac{2}{9^w}>0\qquad(w\ge2).
```

The same inequality holds for grids of finite length. With $`N(P_w\square P_m)`$ in place of $`\lambda_w`$ the log gap is at least $`(m-2)\cdot2/9^w`$ for $`m\ge2`$, and it is zero for $`m=1,2`$. Every ratio $`\lambda_{w+1}/\lambda_w`$ is a strict upper bound on the growth rate per vertex of the square lattice, $`\alpha_0=\lim N(P_w\square P_m)^{1/(wm)}`$ as $`w,m\to\infty`$, and these ratios decrease to $`\alpha_0`$.

The [short proof for this case](one-source.md) uses only planar duality, a cancellation among forests and a finite induction. The count becomes a signed sum over collections of disjoint cycles in the graph of bounded faces, where two faces are joined if they share an edge. Each unused face contributes $`3`$ and each cycle contributes $`-2`$. This sum is positive for every subset of the faces, and that forces the factor gained by adding a face to go down as more faces are present. In each pair of adjacent face columns there is a cycle that meets both outer rows. These cycles give a gap proportional to the length, so the inequality stays strict in the limit.

## What is known and what is new

Both main ingredients have close published antecedents. The cycle formula is a rooted form of the identity between spanning forests and an O(−2) loop–dimer gas in [Bondesan, Caracciolo and Sportiello](https://arxiv.org/abs/1608.02916), eqs. (16)–(21), at t=−1, w=1 in their notation, following [Caracciolo, Jacobsen, Saleur, Sokal and Sportiello](https://arxiv.org/abs/cond-mat/0403271). [Caracciolo and Sportiello](https://arxiv.org/abs/0903.4432) (2009, p. 13) had already noted that only disjoint loops remain at t=−1. So the loop expansion is not new. Ours is only a short separate derivation of a rooted form. The sign of the logarithmic coefficients is the alternating-sign property of the repulsive lattice gas, due to Groeneveld and developed by [Scott and Sokal](https://arxiv.org/abs/cond-mat/0309352) (Proposition 2.8, Theorem 2.10, Corollary 2.27), with related work of Shearer. The inequality for overlapping sets of faces, and the size of the gap given by the cycles, also follow from Corollary 2.27 and the expansion behind it by keeping only the first-order terms. We have not seen them written out for grids. We give self-contained proofs of both ingredients. For $`q>1`$ the argument rests on the Fortuin–Kasteleyn–Ginibre inequality for the random-cluster model. At $`(1,1)`$ the wired inequality is the Koteljanskii (Hadamard–Fischer) determinant inequality. The reading of $`T(G;1,0)`$ as a one-source count is due to Greene and Zaslavsky. We have not found the packing identity at general $`(x,y)`$, or the inequality for all strip widths, in earlier work.

Parts of the classification below were also known, or follow quickly from published formulas:

* For $`q>1`$, the positive association theorem in [Grimmett's book on the random-cluster model](https://www.statslab.cam.ac.uk/~grg/books/rcm1-1.pdf) (Theorem 3.8) gives the inequality without strictness in the limit.
* At $`q=2`$, the free-edge Ising strip formula of [Rudnick, Zandi, Shackell and Abraham](https://arxiv.org/abs/1001.0994) gives the strict inequality.
* For spanning trees, the product formulas in [Zhang](https://arxiv.org/abs/2606.24016) and in [Rangineeni's December 2026 deposit](https://zenodo.org/records/25084253) give the strict inequality.

So the general theorem is a unified statement with strictness, not a new inequality everywhere.

The question itself comes from [Chang and Shrock](https://arxiv.org/abs/1810.07357), who computed the strip data and saw the trend. For the one-source count the inequality was already visible in their numbers for widths 2 to 7. As far as we found, the proof for every width and the explicit gap are new. Full references and the limits of our search are in [PRIOR_WORK.md](PRIOR_WORK.md).

## General theorem

For real $`x\ge1`$, $`y\ge0`$, set $`q=(x-1)(y-1)`$ and $`L_w=\lim_m T(P_w\square P_m;x,y)^{1/m}`$. The [full proof](proof.md) gives the following classification for all $`w\ge2`$. It puts known cases and new ones into one statement with strict signs (see the previous section).

| Condition | Width inequality | Name | Examples $`(x,y)`$ |
|---|---|---|---|
| $`q<1`$ | $`L_w^2>L_{w-1}L_{w+1}`$ | strictly log-concave | $`(1,0)`$ one source; $`(2,0)`$ all acyclic orientations; $`(1,1)`$ spanning trees; $`(2,1)`$ spanning forests; $`(1,2)`$ connected spanning subgraphs |
| $`q=1`$ | $`L_w^2=L_{w-1}L_{w+1}`$ | geometric | $`(2,2)`$ all edge subsets |
| $`q>1`$ | $`L_w^2<L_{w-1}L_{w+1}`$ | strictly log-convex | $`(3,2)`$ |

[Proof](proof.md) §§2–4 establish a more general logarithmic inequality for wired graphs (parts of a graph with everything outside merged into one vertex) and a nonnegative expansion of the rectangular corrections. Sections 6–7 also prove the reverse inequality for finite products $`P_w\square H`$ with arbitrary connected simple graphs $`H`$ at $`q>1`$ (strict when $`H`$ has at least one edge) and the tree inequality for those products (strict when $`H`$ has at least two vertices). No assertion is made here about one-source counts for arbitrary nonplanar products or parameters outside the displayed range.

## Quantitative consequence

For $`q<1`$, let $`A_{i,j}=T(P_i\square P_j;x,y)`$ and $`r_n=L_{n+1}/L_n`$. The growth rate per vertex $`\alpha=\lim A_{w,m}^{1/(wm)}`$ (written $`\alpha_0`$ at $`(1,0)`$) satisfies

```math
\alpha< r_n^2\frac{A_{n,n+1}^2}{A_{n,n}A_{n+1,n+1}}\le r_n .
```

At $`(1,0)`$, using $`n=9`$, a computer-checked rational bound on $`r_9`$ and exact counts on three grids gives **$`\alpha_0<2.858099204914`$**. This also proves the upper endpoint 2.862213752, which was inferred from the observed trend rather than proved, in [Chang and Shrock (5.10)](https://arxiv.org/abs/1810.07357). Their width-8 to width-7 ratio slightly exceeds its printed decimal. We use a stronger bound so rounding poses no issue. We do not address their lower bound 2.830007782. We found neither our number nor a smaller proved upper bound elsewhere.

*Remark, computed by the referee's code [extra.py](audit-opus/extra.py).* At $`(2,0)`$, all acyclic orientations, the same formula with $`n=7`$ gives $`\alpha<3.4939245807`$. This proves the upper endpoint 3.493927960 in Chang and Shrock (5.7). For comparison, [a deposit by Hernandez](https://zenodo.org/records/25270945) of 16 December 2026 states a proof of 3.495569 by a different method.

## What was checked

| Part | Lean | Exact programs | Paper only |
|---|---|---|---|
| Packing inequality with its quantitative gap, assuming the sum is positive on every subset | yes | | |
| Packing identity | no | 1120 subset and parameter tests | general proof |
| Log-concavity, equality and reverse sign at every width | no | referee tested widths 2–6 | general proof |
| Limits, stronger coefficient statement, products and trees | no | referee tested small cases | general proof |
| The bound on $`\alpha_0`$ | no | yes, all the numbers used | inequality behind it |

[Lean](Packing.lean) checks the quantitative inequality from the explicit signed sum over disjoint packings, assuming positivity on every subset. The graph identity, application to the grids, analytic limits, stronger coefficient statement and reverse sign are paper proofs. The theorem requires no finite computation. The decimal bound uses the certified bound on $`r_9`$ and the new exact counts. Two different counting methods, both written for this work, agree on the selected grids up to $`10\times10`$. The referee repeated the bound with its own code, without our data.

This work was produced by an AI system and refereed by an AI model. No human expert has reviewed it. We make no priority claim.

## Check it yourself

Run these from this folder.

| Command | What it does |
|---|---|
| `bash verify.sh` | runs the next three checks and the ratio check described after this table; compare [verification.log](verification.log) |
| `python3 squares.py` | counts on nine grids by two methods, then the bound on $`\alpha_0`$ |
| `python3 check_identity.py` | 1120 exact tests of the packing identity and the signs |
| `bash lean.sh Packing.lean` | checks the Lean proof and prints its axioms |

The ratio check is `ratios.py` in the neighbouring folder `../archimedean-lattice-orientation-bounds`, run from inside that folder. It rechecks the bound on $`r_9`$ from the data stored there, using exact integers and fractions. Keep the two folders side by side, as in the repository. We did not copy the data here.

`verify.sh` needs `lean` on the PATH and a built checkout of the Formal Conjectures repository, which supplies Lean 4.33.1 and Mathlib. Set `FC` to its location (default `$HOME/lean/formal-conjectures`):

```sh
FC=/path/to/formal-conjectures bash verify.sh
```

It also needs Linux with `systemd-run`, which caps the memory at 4 GB. The two Python commands need only Python 3 (standard library).

The referee's programs run from `audit-opus/`. None of them uses our code or data.

| Command | What it does |
|---|---|
| `python3 cycles_check.py` | the cycle formula and the one-source inequality on small face sets |
| `python3 grids.py` | the finite inequalities on grids, both signs |
| `python3 packing_check.py` | the packing identity on 900 random graph and parameter pairs |
| `python3 rates.py 1 10 90` | growth factors at $`(1,0)`$ and the bound on $`\alpha_0`$; compare `rates10.log` |
| `python3 rates.py 2 8 90` | growth factors at $`(2,0)`$; compare `rates20.log` |
| `python3 extra.py` | products, trees, the published forest identity, and the remark above (needs `networkx`, `scipy` and `sympy`); compare `extra.log` |

## What remains open and what fails

The trend that Chang and Shrock observed for free square strips at $`(1,0)`$ and $`(2,0)`$ is proved for every width. Their further observation that the ratio $`R`$ in (4.46) itself decreases is not. [CONJECTURES.md](CONJECTURES.md) records the evidence and scope. The analogous inequality for adding arbitrary edges to a graph is false. It fails on a four-cycle with two added diagonals. See [proof](proof.md) §9.
