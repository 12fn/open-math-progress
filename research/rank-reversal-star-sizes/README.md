# When a new link must raise your rank, and when it can lower it

> **Checking status (22 December 2026):** written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which re-derived every step, found no error in the mathematics and asked for two corrections to credit, both applied. **Re-checked on our other machine by a separate AI session** (also Claude): it found every statement and proof correct and asked for two changes of wording, which are applied. **No human expert has reviewed it.**

**Many importance scores for networks add up points that depend only on distance. For directed networks we determine exactly which of these scores reward a new incoming link with a better rank.** Boldi, Furia and Prezioso gave sufficient conditions and conjectured that they are also necessary. Theorem 1 proves this conjecture. A second result concerns eigenvector centrality, another common score, where a new link can lower a rank. For one family of graphs from a paper by Boldi, Furia and Vigna we determine every case in which this happens to the less important of the two linked nodes.

**Links:** [proof of Theorem 1](convexity.md) · [proof of Theorem 2](star-sizes.md) with a [supplement](window-shape.md) · [prior work and credit](PRIOR_WORK.md) · [scope of the Lean proofs](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

A *centrality* gives every node of a network a score for its importance. Ranking the nodes by score gives each a rank. If somebody new links to you, you would expect to stay ahead of everybody you were ahead of. This can fail even when your own score goes up, because the new link may help a rival more.

**First result.** Take a directed network, such as web pages with links. Each node that can reach you by following links gives you points, and the number of points depends only on how many steps it needs. Nodes that cannot reach you give nothing. When does a new link to you always put you strictly ahead of everybody who was level with you or behind you? Exactly when the points are never negative, never grow with distance, and fall by smaller and smaller steps, where equal steps are allowed except at the start: the fall from one step to two must be larger than the fall from two to three. This shape is called *convex*. One point divided by the distance (harmonic centrality) passes. So does any fixed factor between 0 and 1 applied per step.

**Second result.** *Eigenvector centrality* is for undirected networks. Each score is proportional to the sum of the scores of the neighbours, and all scores are positive. We say that a new edge causes a *rank reversal* if one of its two ends was ahead of some other node and ends up behind it. It is a *top* reversal if the end that suffers was the more important of the two, and a *bottom* reversal if it was the less important one. A bottom reversal is the stranger kind, because a minor node links to a more important one and loses ground. Boldi, Furia and Vigna found bottom reversals by computer in graphs that contain a *star*, a node with many neighbours that have no other links. The size of the star must be chosen with great care. We give all sizes that work, a simple formula, and infinitely many examples.

## Two small examples

**Points that fall too evenly.** Give 3 points for a node one step away, 2 for a node two steps away, and nothing beyond. The falls are 1 and then 2, so this is not convex. Take six nodes with the links y → w, w → y, x → z → y and u → v → w, and add the link x → y.

| Points received from | y before | w before | y after | w after |
|---|---|---|---|---|
| the other of y, w | 3 | 3 | 3 | 3 |
| z | 3 | 2 | 3 | 2 |
| v | 2 | 3 | 2 | 3 |
| x | 2 | 0 | 3 | 2 |
| u | 0 | 2 | 0 | 2 |
| **Total** | **10** | **10** | **11** | **12** |

The new link goes to y, yet w was level with y before and is ahead afterwards.

**A bottom reversal with 19 nodes.** Take the path 0 – 3 – 2 – 1. Make node 0 part of a group of five nodes that are all linked to each other, using four new nodes. Do the same at node 2 with four more. Attach seven nodes to node 1 only. Then join 0 and 1. The scores below are scaled so that node 0 has score 1.

| Node | Before | After |
|---|---|---|
| 0 | 1 | 1 |
| 1 | 0.8590 | 0.7494 |
| each of the four new nodes in the group of 0 | 0.8544 | 0.7707 |

Node 1 is less important than node 0, gets a link to it, and falls behind four nodes that it was ahead of.

## Exact statements

### Theorem 1: which distance scores are rank monotone

The source is Boldi, Furia and Prezioso, [*Properties and expressivity of linear geometric centralities*](https://doi.org/10.1016/j.tcs.2025.115640), *Theoretical Computer Science* 1060 (2026), read here as [arXiv:2506.19670v2](https://arxiv.org/abs/2506.19670v2). For real weights $`a_0,a_1,a_2,\ldots`$ and a finite directed graph, the score of $`v`$ is

```math
C(v)=\sum_z a_{d(z,v)},
```

where $`d(z,v)`$ is the length of a shortest directed path from $`z`$ to $`v`$, and vertices $`z`$ that cannot reach $`v`$ contribute zero. The weights are *rank monotone* if, whenever a missing arc $`x\to y`$ with $`x\ne y`$ is added, every other vertex whose score was at most that of $`y`$ ends up with a score strictly below that of $`y`$. This is Definition 11 of the paper. Its footnote notes that earlier work calls this *strict* rank monotonicity.

**Theorem 1.** The weights are rank monotone on all finite directed graphs if and only if, for every $`i\ge1`$,

```math
a_i\ge0,\qquad a_i\ge a_{i+1},\qquad a_i-2a_{i+1}+a_{i+2}\ge0,
\qquad\text{and}\qquad a_1-2a_2+a_3>0.
```

On strongly connected directed graphs the same holds without the condition $`a_i\ge0`$.

The authors prove in Proposition 4 that these conditions are sufficient, and they prove that the conditions without the second differences are necessary. Directly after the proof of Proposition 4 (p. 18) they write that the conditions are

> sufficient for rank monotonicity, but not necessary (although score monotonicity is). We conjecture that they are also necessary

and in §9, a list of problems they "were unable to solve", they ask

> Is convexity necessary for a linear centrality to be rank monotone (Proposition 4)?

We read "but not necessary" as "not shown to be necessary", since the conjecture follows at once. Theorem 1 proves the conjecture. Their propositions state $`a\ge0`$ without setting $`a_0`$ apart. Since $`a_0`$ adds the same constant to every score, no condition on it is needed.

**Why it works.** The first example above has a mirror symmetry that ties y and w before the link is added. Only the gains matter then. Adding $`N`$ further nodes on each side at a chosen distance makes the final lead of y equal to a fixed number plus $`N(a_i-2a_{i+1}+a_{i+2})`$. If that second difference were negative, a large $`N`$ would put w ahead.

### Theorem 2: which star sizes give a bottom reversal

The source is Boldi, Furia and Vigna, [*Monotonicity in undirected networks*](https://doi.org/10.1017/nws.2022.42), *Network Science* 11 (2023), also [arXiv:2207.06218](https://arxiv.org/abs/2207.06218). In the 19-node example replace "four" by $`k`$ and "seven" by $`s`$. This is the graph of their Figure 6. They tabulate pairs $`(k,s)`$ that give bottom reversals (Table 2) and write in §8 (p. 17 of the arXiv version)

> we conjecture that there is a function of k of order Θ(k²) which gives a correct real value for s, and examples emerge when such value is very close to an integer.

For a real $`s`$, the seven eigenvector equations of the graph still make sense, with $`s`$ as a coefficient.

**Theorem 2.**

1. For $`k\le3`$ no $`s`$ gives a bottom reversal. For each $`k\ge4`$ the real values that give a strict one form an open interval, whose ends are given by explicit equations in [star-sizes.md](star-sizes.md#theorem). At most one integer lies in it.
2. For every $`k\ge4`$ the value $`B(k)=k^2-k^{3/2}-\frac12\sqrt k`$ lies in the interval. In a bottom reversal, node 1 drops by exactly $`k`$ places.
3. For $`k\ge36`$ the interval lies within distance $`1/2`$ of $`B(k)`$. For large $`k`$ it is close to the interval from $`B(k)-\frac12`$ to $`B(k)`$. For $`k\ge5`$ its length decreases strictly to $`1/2`$.
4. If $`k=m^2`$ with an integer $`m\ge6`$, an integer size exists exactly when $`m`$ is even, and it is $`s=m^4-m^3-\frac m2`$. So there are infinitely many actual graphs of this kind. The restriction on $`m`$ matters, since $`k=9`$, $`s=53`$ works.
5. The integers $`k`$ for which an integer size exists have natural density $`1/2`$.

Part 2 proves the first half of the conjecture, with an explicit function. The second half needs an adjustment. For large $`k`$ the value need not be very close to an integer: the test is essentially whether $`B(k)`$ lies less than $`1/2`$ above one.

## Three rows of Table 2

Of the 48 pairs in Table 2, 45 are bottom reversals, as stated. Together they are exactly the pairs we find for $`8\le k\le76`$. The other three are rank reversals too, but of the top kind, because node 1 starts very slightly ahead of node 0.

| k | s | score of node 1 divided by score of node 0, before |
|---|---|---|
| 31 | 786 | 1.00000471 |
| 61 | 3241 | 1.00022607 |
| 69 | 4184 | 1.00017605 |

The journal version has the same 48 pairs, so this applies to it as well. We do not copy the table, although our own computed lists contain the same pairs. It is on [p. 18 of the arXiv version](https://arxiv.org/pdf/2207.06218v1#page=18). The SHA-256 of its pairs, sorted by $`k`$ and written one "k s" per line, is

`8409f1daf08d5069adefc5b403caf804863b3b6ae962ec613748edf363ece886`

The [authors' notebook](https://github.com/vigna/monotonicity/blob/main/eigenvector-bottom.ipynb) contains two more pairs of the top kind, (78, 5391) and (84, 6282), which are not in the paper.

A likely cause, as the referee infers it: the notebook repeats a multiplication until no entry changes by more than $`10^{-9}`$ in one step. Applied to the seven equations, this rule stops too early and gives a ratio just below 1 for all five pairs. For (31, 786) it gives 0.999974 instead of 1.0000047. The referee replayed the rule on the equations. The notebook itself was not run.

These slips do not affect the authors' theory. Bottom reversals do exist, as they say. Their Theorem 5, on top reversals for $`k\ge7`$, does not depend on the table.

## What Lean proves and what it does not

Lean 4 with Mathlib checks these parts:

* **Theorem 1, the conjectured direction.** For all finite directed graphs, with distances defined through walks: rank monotone weights have nonnegative second differences, and the first one is positive.
* **Theorem 2, on the level of the equations.** Lean starts from the single equation for the largest eigenvalue that is left after eliminating the other six unknowns on paper. For $`k\ge6`$ and the reduced equations, Lean proves the interval criterion. It also proves that $`B(k)`$ works for every real $`k\ge36`$, and so do the sizes in part 4 for even $`m\ge6`$.

These steps are proved on paper only: the rest of Theorem 1 (the other conditions, sufficiency, strongly connected graphs), the passage from the graph to the reduced equations, the cases $`k<6`$, the bounds in part 3, ties and other rivals, the statement that no size exists for odd $`m`$, and the density. See [lean/faithfulness.md](lean/faithfulness.md).

## Credit

* **The questions, the definitions and the graph family** are from the two papers above. So is the sufficiency half of Theorem 1.
* **Adding many leaves to make one second difference dominate was known**, for undirected graphs and for gains in score. It is in the proof of Theorem 5.4 of [Boldi, D'Ascenzo, Furia and Vigna](https://doi.org/10.1007/s13278-024-01285-y) (2024), and [Sengoku and Tamura](https://www.jstage.jst.go.jp/article/transfun/E109.A/12/E109.A_2025EAP1231/_article) (December 2026) have the same formula for the difference of the gains. A symmetric directed graph with two tied nodes, which settles the first second difference, is in [Boldi, Luongo and Vigna](https://doi.org/10.1017/nws.2017.21) (2017). See [PRIOR_WORK.md](PRIOR_WORK.md).
* **What we add** is the graphs that keep the two rivals tied at every distance, which turns the known comparison of gains into a statement about ranks and proves necessity, the exact interval of star sizes with its consequences, and the correction of three table rows.

We found no earlier answer to either question. The search was limited, and we do not claim to be first.

## Limits

* Theorem 1 is about directed graphs in which one arc is added. The authors say that they could not prove necessity of convexity for undirected graphs either. We do not settle that case.
* Theorem 2 is about one family of graphs. It says nothing about how common bottom reversals are in other networks.
* The exact computer check of star sizes covers $`k\le300`$. It finds 167 solutions with $`8\le k\le300`$, and below 8 only (4, 7) and (5, 13). Statements for all $`k`$ rest on the proof.

## Running the checks

From this folder, run `bash verify.sh`. The Python programs need only the standard library. The Lean step needs a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. We used Lean 4.33.1.

| Command | What it checks |
|---|---|
| `python3 check_graphs.py` | The graphs behind Theorem 1 for distances 1 to 12, with one-way and with two-way links. Finds all distances by search and compares scores before and after. |
| `python3 check_stars.py` | All star sizes for $`k\le300`$ in exact fractions, the comparison with Table 2 through its SHA-256, and the five top reversals. |
| `python3 mutation_test.py` | That thirteen damaged certificates are rejected. |
| `python3 make_certificates.py DIR` | Writes the two certificate files again, into the folder `DIR`. |
| `bash lean/check.sh` | Compiles both Lean files and prints the axioms used. Only `propext`, `Classical.choice` and `Quot.sound` occur. |
| `bash verify.sh` | All of the above. It also compares the new certificates with the published ones. |

`read_table2.py` is separate. It reads Table 2 from the text of the arXiv PDF and compares its SHA-256. It needs `pdftotext`. The command is at the top of the file.

The referee's five programs in `audit-opus/` are not part of `verify.sh`. They need numpy, scipy and mpmath. The output of each is in the `.log` file of the same name. `my_graphs.py` computes eigenvectors of the actual graphs, with up to about 9,200 nodes, and takes a few minutes. The others take about a minute or less.
