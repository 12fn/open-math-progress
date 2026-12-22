# The balanced tree is not the most centralized two-mode network

> **Checking status (22 December 2026):** paper proof with exact computer arithmetic for the finite ranges; Lean checks only the ten-vertex example. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex) and extended by a separate AI referee from another vendor (Anthropic Claude), which proved the general theorems. The extension was then read by another AI referee (OpenAI GPT-6.3 Astra in a fresh session), whose corrections are applied. The first author and the last referee are the same model family, so they may share blind spots. **Re-checked on our other machine by a separate AI session** (another Anthropic Claude session): it proved the theorems again by hand and repeated the finite computations with its own programs. It found one sentence in the proofs that claimed too much, which is corrected. It had no network, so it did not check the prior work or the quotations. **No human expert has reviewed it.**

**Result.** A two-mode network links two kinds of things, for example people and the events they attended. Eigenvector centrality gives a vertex a high score when its neighbors have high scores. The centralization of a network at one vertex adds up how far every other score lies below that vertex's score. A balanced tree $`H`$ was proposed as the most centralized shape for given numbers $`n_0`$ of people and $`n_1`$ of events. One person attends every event, and the other people attend one event each, spread as evenly as possible. Krnc, Sereni, Škrekovski and Yilma restated this as Conjecture 3.1 in 2016. We prove that, among connected networks, it fails for every $`n_0\ge2`$ and $`n_1\ge n_0+2`$, except at eight small pairs of sizes, where the balanced tree [does win](../two-mode-exact-maximum/README.md), for scores of unit Euclidean length summed over all vertices. An explicit tree $`T`$ beats $`H`$ in all these cases but one, where another tree does. For $`n_0\ge3`$ and $`n_1\ge\max(8,n_0+2)`$ the same $`T`$ wins under all six normalizations we consider. For fixed $`n_0`$, the shortfall of $`H`$ grows without bound as $`n_1`$ grows. A related conjecture of Borgatti and Everett from 1997, about the largest single eigenvector score, is also false whenever $`n_0\ge3`$ and $`n_1\ge\max(9,n_0+2)`$.

**Links:** [proof](proof.md) · [prior work and credit](PRIOR_WORK.md) · [unproved patterns](CONJECTURES.md) · [Lean file](lean/Counterexample.lean) · [what the Lean statement says](lean/faithfulness.md) · [first referee report](audit-opus/AUDIT.md) · [second referee report](audit-codex/AUDIT.md)

## A first picture: 3 people, 7 events

People are 0, 1, 2 and events are 3 to 9. In both trees person 0 is the center, marked with brackets, and is the only one at events 5 to 9.

```text
H:   1 --- 3 --- [0] --- 4 --- 2        T:   [0] --- 3 --- 1 --- 4 --- 2
                / | | | \                   / | | | \
               5  6 7 8  9                 5  6 7 8  9
```

In $`H`$, person 0 goes to all seven events. Persons 1 and 2 go to one event each and meet person 0 there. In $`T`$, person 0 skips event 4, and person 1 goes there instead. So person 2 now sits at the far end of a chain. This lowers the score of person 0 a little (from 0.6900 to 0.6858), but it lowers the sum of the other scores by more. The centralization goes up.

| Scores summed over | Scale | $`T`$ | $`H`$ |
|---|---|---:|---:|
| all vertices | squares add to 1 | 4.17652190 | 4.12527510 |
| all vertices | largest score is 1 | 6.08969526 | 5.97844919 |
| all vertices | scores add to 1 | 1.55734544 | 1.48660292 |
| people only | squares add to 1 | 1.17034579 | 1.16156977 |
| people only | largest score is 1 | 1.70645560 | 1.68337521 |
| people only | scores add to 1 | 0.43639965 | 0.41858857 |

The scale always refers to the whole vector, people and events together. $`T`$ wins in every row. All six comparisons are proved by hand and in Lean. Ten vertices is the smallest case for the first row. An [exact computation](../two-mode-exact-maximum/README.md) shows that $`H`$ wins at every pair of sizes with at most nine vertices in total.

## The setting

$`G`$ is a connected bipartite graph with parts $`P_0`$ and $`P_1`$ of sizes $`n_0`$ and $`n_1`$, and $`N=n_0+n_1`$. The vector $`y`$ is the positive eigenvector of its adjacency matrix with squares adding to 1. For a vertex $`v`$ in $`P_0`$,

```math
C(v,G)=\sum_{i}(y_v-y_i).
```

The conjecture says that the maximum of $`C(v,G)`$ over all such $`G`$ and $`v`$ is attained by the balanced tree $`H`$ with root $`v`$. One better tree therefore refutes it at that pair of sizes.

**The tree $`T`$.** The root $`v`$ is joined to all vertices of $`P_1`$ except one, called $`w`$. A second vertex of $`P_0`$ is joined to $`w`$ and to one neighbor of $`v`$. All other vertices of $`P_0`$ are leaves at $`w`$.

**How we read the conjecture.** Its display names "all bipartite graphs" and states neither a scale nor connectedness. We follow Borgatti and Everett (1997), who use unit Euclidean length and connected graphs. The six conventions are the six rows of the table above. If disconnected graphs are allowed, the statement fails for a simple reason that was already built into network software in 2001 (see Proposition 5 below).

## What is proved

Everything in this section has a [proof](proof.md). Where a finite range is settled by computer, the arithmetic is exact, with whole numbers and fractions.

**Theorem 1.** Let $`n_0\ge2`$ and $`n_1\ge n_0+2`$.

* (a) With squares adding to 1, summed over all vertices, $`T`$ beats $`H`$ except at (2,4), (2,5), (2,6), (2,7), (2,8), (3,5), (3,6), (4,6) and (5,7).
* (b) With largest score 1, or with scores adding to 1, summed over all vertices, $`T`$ beats $`H`$ except at (2,4), (2,5), (2,6), (3,5) and (4,6).
* (c) Summed over $`P_0`$ only, with $`n_0\ge3`$ and any of the three scales, $`T`$ beats $`H`$ except at (3,5), (3,6) and (4,6).

At the listed exceptions $`H`$ beats $`T`$ in the comparison concerned. At (5,7) a different tree beats $`H`$ in (a). So for (a) the conjecture fails at every pair in the range except the other eight, where $`H`$ is [the unique winner](../two-mode-exact-maximum/README.md). The proof is by hand for $`n_1\ge64`$ and by exact arithmetic for the 1830 pairs with $`n_1\le63`$.

**Theorem 2.** Fix $`n_0\ge2`$ and let $`n_1`$ grow. Then

```math
\sqrt2\,\max C=N-\sqrt{n_1/n_0}+O(1),\qquad \sqrt2\,C(v,H)=N-\sqrt{n_1}+O(1).
```

So $`H`$ falls short of the true maximum by $`(1-n_0^{-1/2}+o(1))\sqrt{n_1/2}`$, which is unbounded. The exact maximum for fixed $`n_0`$ and all large $`n_1`$ is on [a later page](../two-mode-exact-maximum/README.md).

**Theorem 3 (the 1997 conjecture).** Let $`n_0\ge3`$ and $`n_1\ge n_0+2`$. The single score $`y_v`$ is larger in $`T`$ than in $`H`$ except at (3,5), (3,6), (3,7), (3,8), (4,6), (4,7), (5,7) and (6,8), where it is smaller. So $`H`$ does not maximize it for any $`n_1\ge\max(9,n_0+2)`$.

On p. 257 of their paper, Borgatti and Everett conjecture that, for connected bipartite graphs with fixed part sizes, the graphs with the largest eigenvector score of a vertex are exactly those with the largest betweenness of a vertex. In the range of Theorem 3 betweenness is largest exactly for $`H`$. The natural reading fixes the side of the vertex, and either side can be chosen in a separate calculation. Theorem 3 treats a vertex on the smaller side. In its range the conclusion stays the same if the vertex may lie on either side. We claim nothing for the reading that fixes the vertex on the larger side. The paper's sentence is about one score. It is not a statement about the sums of gaps in Theorem 1, and the paper says that its eigenvector centralization results are not presented.

**Proposition 4.** For $`n_1=2`$ and every even $`n_0\ge90`$ the conjecture also fails, through a different graph. It fails there even if $`y`$ is multiplied by any power $`\lambda^\alpha`$ of the largest eigenvalue with $`\alpha\ge0`$. This matters because the ten-vertex example depends on the scale. For $`\lambda^{1/2}y`$ and $`\lambda y`$ the tree $`H`$ wins at (3,7).

**Proposition 5 (known maximum).** If disconnected graphs with at least one edge are allowed, the maximum is $`(N-2)/\sqrt2`$, attained by a single edge plus isolated vertices, and $`H`$ is below it for every $`n_0\ge2`$. We claim no credit for this maximum or the graph that attains it. The R package [sna](https://github.com/cran/sna/blob/0.4/R/sna.R#L2162-L2172) has used both since 2001, and [igraph](https://github.com/igraph/igraph/blob/2c61d45d9b5afde2fd78126a4f0d48f819c5ac94/src/centrality.c#L3317-L3378) has documented them since 2014.

**Proposition 6.** In convention (a) the conjecture also fails at (5,7), (6,7), (7,7), (9,7), (10,7), (14,8), (20,8), (26,9) and (60,54), by exact arithmetic. So it can fail when the two sides are equal or when $`P_0`$ is larger.

## Three kinds of evidence

| Kind | What it covers |
|---|---|
| Hand proof | the ten-vertex example, Theorem 1 and Theorem 3 for $`n_1\ge64`$, Theorem 2, Proposition 4 from $`n_0=164`$, Proposition 5 |
| Exact computer arithmetic | Theorem 1 and Theorem 3 for $`n_1\le63`$, Proposition 4 from 90 to 180, Proposition 6 |
| Exact arithmetic on [the later page](../two-mode-exact-maximum/README.md) | that $`H`$ is best at the eight remaining pairs, and that ten vertices is smallest for (a) |
| Floating-point search only | the patterns in [CONJECTURES.md](CONJECTURES.md) that are not marked as settled |

**Lean** checks the ten-vertex example only. It proves that both graphs are connected and bipartite with parts 3 and 7, that the vectors used are the positive eigenvectors for the largest eigenvalue, that $`T`$ beats $`H`$ in all six conventions, and that the conjectured maximum is therefore false at (3,7). It uses the three standard axioms and no unproved steps. Theorems 1 to 3 and Propositions 4 to 6 are not in Lean.

## Credit

Borgatti and Everett raised the eigenvector question in 1997. The conjecture on centralization is attributed to Everett, Sinclair and Dankelmann (2004), in a paper we could not read. Krnc, Sereni, Škrekovski and Yilma proved the corresponding statement for closeness and left the eigenvector case open. Ruhnau (2000) had already shown, on eleven vertices, that moving a leaf can beat the star when part sizes are not fixed. Three software packages, sna, igraph and xucinet, already give the maximum when isolated vertices are allowed. Bencs, van Dijk and Guo (2026) proved a general theorem that already implies one step of our proof, that the root has the largest score. Details are in [PRIOR_WORK.md](PRIOR_WORK.md). We found no earlier answer for connected graphs with fixed part sizes, and we make no priority claim.

## Check it yourself

| Command | What it does |
|---|---|
| `bash verify.sh` | runs every exact program below, then the Lean check |
| `bash verify.sh PYTHON` | also repeats the floating-point searches; `PYTHON` is a Python with `numpy` and `networkx` |
| `python3 check.py` | the ten-vertex example, all six conventions, from [certificate.json](certificate.json) |
| `python3 mutation_test.py` | confirms that damaged certificates are rejected |
| `python3 exact_family.py` | Theorem 1 for $`n_1\le63`$, with its exact lists of exceptions |
| `python3 exact_coord.py` | Theorem 3 for $`n_1\le63`$, with its exact list of exceptions |
| `python3 exact_two.py` | the finite part of Proposition 4 |
| `python3 exact_extra.py` | Proposition 6 |
| `python3 audit-codex/audit_check.py` | the second referee's separate exact check of all of these ranges |
| `bash lean/run.sh` | compiles the Lean file and prints the axioms |

The exact programs need Python 3.9 or later and nothing else. The Lean check needs Bash, Lean 4.33.1 installed through elan, and a built checkout of the Formal Conjectures repository, which supplies Mathlib. Set `FC` to its location (default `$HOME/lean/formal-conjectures`).

## What remains open

The [later page](../two-mode-exact-maximum/README.md) finds the winner for fixed $`n_0`$ and all large $`n_1`$, for $`n_0=2`$, and at small sizes including the eight remaining pairs in Theorem 1(a). It also gives the maximum up to a vanishing error when both sides are large. Open are the sizes in between, the exact winner when both sides are large, and most sizes with $`n_1\le n_0+1`$.
