# Six cases of the formula

> **Checking status (22 December 2026): AI-generated, read by two AI referees, no human review.** Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), who repeated the exhaustive step with a program built on a different method. **Re-checked on our other machine by a separate AI session** (also Claude), which rebuilt the lists of graphs with a third program and found the same optima. This is the second result of the page on [weighing plans that beat the formula](../README.md), where the setting is explained.

For $`n=4p-1`$ objects and $`m=nt+r`$ weighings, the largest determinant is a polynomial $`P(n,r,t)`$ once $`t`$ is large. The [2006 paper](https://www.csun.edu/~ba70714/publications/tracemin.pdf#page=32) of Ábrego, Fernández-Merchant, Neubauer and Watkins does not analyze some remainders in general, among them $`r=n-10`$ and $`r=n-11`$. We determine $`P(n,n-10,t)`$ for $`n=67,71,75,79`$ and $`P(n,n-11,t)`$ for $`n=35,39`$. These are selected instances of that exclusion. The task wording is ours, not the source's.

## Answer

Let $`F=pt+2p-6`$ and $`u=(pt+p-3)^2`$. For all sufficiently large $`t`$:

| Pairs $`(n,r)`$ | $`p`$, in order | $`P(n,r,t)`$ |
|---|---|---|
| $`(67,57),(71,61),(75,65),(79,69)`$ | 17, 18, 19, 20 | $`4p^2(t+1)F^2Q_{2p}(u)^2`$ |
| $`(35,24),(39,28)`$ | 9, 10 | $`4pF\,Q_{4p}(u)`$ |

```math
\begin{aligned}
Q_{34}(u)&=u(u-4)^2(u^2-5u+1)^2(u^3-8u^2+16u-1)^2(u^3-8u^2+16u-4),\\
Q_{36}(u)&=u^2(u-1)(u-4)^2(u^6-18u^5+123u^4-388u^3+531u^2-207u+9)^2,\\
Q_{38}(u)&=u^2(u-2)(u-3)(u-5)^4(u^2-4u+1)^2(u^2-5u+2)^3,\\
Q_{40}(u)&=(u-1)(u-5)^2(u^4-10u^3+28u^2-15u+1)^2(u^4-10u^3+30u^2-25u+5)^2 .
\end{aligned}
```

We do not say how large $`t`$ must be.

## Why four polynomials are enough

The design theorems, [equation (3), p. 4](https://www.csun.edu/~ba70714/publications/tracemin.pdf#page=4) and [equation (8), p. 5](https://www.csun.edu/~ba70714/publications/tracemin.pdf#page=5), require dense graphs. In the first family there is a competitor without triangles, and the degree is more than two fifths of the number of vertices. So the best graph is bipartite. In the second family the theorem asks for a bipartite graph from the start. Passing to the complement between the two sides leaves a small problem: compare cubic bipartite graphs on 34, 36, 38 or 40 vertices by their numbers of closed walks. Graphs with a cycle shorter than eight lose.

| Vertices | Cubic graphs without cycles shorter than 8 | Bipartite ones | Fewest 8-cycles | Next |
|---:|---:|---:|---:|---:|
| 34 | 1 | 1 | 78 | — |
| 36 | 3 | 3 | 72 | 76 |
| 38 | 13 | 10 | 66 | 68 |
| 40 | 155 | 101 | 55 | 56 |

In each order one bipartite graph has the fewest 8-cycles and wins. The full proof is in [proof.md](proof.md).

**Why no graph is missing.** One program counts all ways to complete the surroundings of an edge to such a graph, without looking at our list. Another adds up what the listed graphs contribute, using their exact symmetry counts. The two totals agree in every case. A missing graph would make the first total larger.

## Credit

The paper itself names the graph classes these offsets require, $`G(2p,p-3)`$ and $`B(4p,2p-3)`$. It also settles the two offsets for $`n=19,23,27`$, and gives $`(31,21)`$ separately. The design theorems, the rule for complements and the use of cubic graphs are theirs. The numbers of graphs were known too. More in [PRIOR_WORK.md](../PRIOR_WORK.md#the-six-formulas).

## Running the checks

`bash verify.sh` in this folder needs Python 3.10 or newer and `g++`, and takes about half a minute. It repeats the exhaustive count, checks the graphs, polynomials and formulas in whole numbers, and confirms that nine damaged versions of the data are rejected. If Lean 4.33.1 and a built formal-conjectures checkout are present, it also runs the [Lean files](lean/faithfulness.md). Otherwise it says that they were skipped.

**Optional comparison with the House of Graphs.** The proof does not need it. Download these four files into one folder and run `bash verify.sh /path/to/folder`. The lists then have to match graph by graph.

| File | SHA-256 on 22 December 2026 |
|---|---|
| [Generated_graphs.34.08.g6](https://houseofgraphs.org/data/cubics/Generated_graphs.34.08.g6) | `b3dab67a17deb7a97af6482fd8aec3059c42df0fb6d17402529eb388c2996217` |
| [Generated_graphs.36.08.g6](https://houseofgraphs.org/data/cubics/Generated_graphs.36.08.g6) | `f4496d7ab07d0af641d39cbb4502bd55a00f9b27aaeb3c0f64d241e5f64c1d55` |
| [Generated_graphs.38.08.g6](https://houseofgraphs.org/data/cubics/Generated_graphs.38.08.g6) | `7532b28661a3bac09ad013c58940e579cc6021a916862b9edddaf08a0754c061` |
| [Generated_graphs.40.08.g6](https://houseofgraphs.org/data/cubics/Generated_graphs.40.08.g6) | `3f2dfc2301b9c2d4a40c5eecb6330c7a4848a2f7c2c67d368a7ae9ab842f92f2` |

`bash search/runsearch.sh some-folder` finds the graphs again from scratch, also in half a minute. The programs in [audit-opus](audit-opus) are the referee's.
