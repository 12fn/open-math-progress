# Reversing an oriented tree can change its dominator chromatic number, and notes on Cary's problems

**In plain English.** Take a network of one-way arrows and colour its points so that joined points have different colours. In a *dominator colouring*, every point that has outgoing arrows must also point at **all** the points of at least one colour. One asks for the fewest colours. Cary (2021) states that for a tree this number does not change when every arrow is turned around. We give a tree with five points where it goes from 3 to 4. No smaller tree does this.

The rest of the page is about open problems in Cary's 2020 paper. We determine when all colours must be different, and how much a subnetwork can cost compared with the whole. Parts of these answers were known or follow from known results, and we say which.

> **Checking status (22 December 2026):** hand proofs, one of which uses a published classification that includes a computer search. **Not in Lean.** The notes on Cary's problems were written and self-checked by one AI agent (OpenAI's GPT-6.3 Astra). An AI referee from a different model family (Anthropic's Claude) then checked them line by line and by brute force with its own programs, and found the five-point counterexample. It asked for two corrections and one missing sentence, none of which changes a result. They are made here. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): the counterexample was not found elsewhere. The other results are partly known,** as listed for each one below. The search of citing papers is incomplete, because OpenAlex refused the queries.

**Sources.**

- [2020] M. Cary, [*Dominator colorings of digraphs*](https://pisrt.org/psrpress/j/odam/2020/2/5/dominator-colorings-of-digraphs.pdf), Open J. Discret. Appl. Math. 3(2) (2020), 50–67 ([arXiv:1902.07241](https://arxiv.org/abs/1902.07241)).
- [2021] M. Cary, [*Dominator Chromatic numbers of orientations of trees*](https://pisrt.org/psrpress/j/odam/2021/1/dominator-chromatic-numbers-of-orientations-of-trees.pdf), Open J. Discret. Appl. Math. 4(1) (2021), 4–11 ([arXiv:1904.06293](https://arxiv.org/abs/1904.06293)).

**Convention.** A colouring is proper, and every vertex with at least one outgoing arc must *see* a colour class: the whole class lies in its out-neighbourhood. Vertices without outgoing arcs (sinks) are exempt. This is the definition of the 2020 paper. Definition 1 of the 2021 paper asks it of every vertex, which is impossible at a sink. Each edge has exactly one direction. We write c(D) for the cost with the directions fixed, and m(G) for the minimum over all orientations of G.

## 1. Reversal: Theorem 8 of the 2021 paper is false

Theorem 8, p. 7:

> Let T be an orientation of a tree and let T⁻ be T with the orientation of every arc reversed. Then χ_d(T) = χ_d(T⁻).

**Counterexample.** Take the arcs 0→1, 1→2, 1→3, 4→3.

- As drawn, the cost is **3**. Vertices 0 and 4 have a single out-neighbour each, so {1} and {3} must be classes. The classes {1}, {3}, {0, 2, 4} work.
- Reversed, the cost is **4**. Now {0} and {1} must be classes, and the adjacent vertices 3 and 4 need two more. The classes {0}, {1}, {2, 3}, {4} work.

Order five is the smallest order at which this happens. At orders 5, 6 and 7, the cost changes for 4 of 48, 38 of 192 and 186 of 704 orientations, counted on one labelled copy of each tree.

**The convention matters.** The class that a vertex sees must lie in its out-neighbourhood, as both papers say. If a vertex could use its own singleton class, both costs in this example would be 3. The theorem then fails as well, first at order six, for a path (see [PROOF.md](PROOF.md), §2). This last remark was added while this page was prepared, and the referee did not see it.

**What is affected.** Lemma 10 of the 2021 paper invokes Theorem 8, but its Lemmas 3 and 4 already give the two cases needed, so that lemma is not affected. Corollary 5, on in-trees and out-trees, stands. We found no later proof that relies on Theorem 8. Problem 6 of the 2020 paper, which asks when the number is invariant under reversal, is therefore still a real question for trees.

*Not found elsewhere.*

## 2. Problem 8, when n is the number of vertices

> Which digraphs have dominator chromatic number n.

**Result.** Mark every vertex that is the only out-neighbour of some vertex. Then c(D) equals the number of vertices exactly when the unmarked vertices are pairwise adjacent. For the minimum over orientations, m(G) equals the number of vertices exactly for complete graphs.

**What this does not settle.** The problem is introduced with the words "Alternatively, we can attempt to generalize Theorem 3 in the following manner", and Theorem 3 is about the value two. So n may be meant as any target number. We answer only the case n = |V(D)|.

*Partly known.* The rule that a marked vertex needs its own colour is Cary's, and so are directed paths, directed cycles and tournaments. Kazemi ([arXiv:1307.7486](https://arxiv.org/abs/1307.7486), Theorems 3.3 and 3.4) has the step of merging two vertices, for an undirected variant. We did not find the equivalence itself stated. It is a short result.

## 3. Problem 11: how much more can a subgraph cost?

> Which families of graphs and subgraphs admit a positive dominator discrepancy δ(D, H)?

The discrepancy is the cost of the subgraph minus the cost of the host. We take connected hosts with n ≥ 4 vertices and connected subgraphs. This is the convention of the 2020 paper (p. 51).

**Inherited directions.** The largest value of c(H) − c(D) is **n − 3**.

- *Not found elsewhere.* Cary's Figures 3 and 4 show a host with seven vertices and a gap of 3. The same drawing contains a directed path through all seven vertices, which gives the value 4 = n − 3 there. Cary's Theorem 3 describes the hosts of cost two.
- Opposite arcs are excluded. If they are allowed, a balanced complete bipartite host with every edge directed both ways gives n − 2.

**Independent minima.** The largest value of m(F) − m(G) is **⌊(n−1)/3⌋**.

- *Mostly known.* Most of the upper bound follows from the known bound of one third for the isolation number (Caro and Hansberg; Żyliński), with the case of equality classified by Boyer and Goddard ([arXiv:2401.03933](https://arxiv.org/abs/2401.03933)). That classification includes a computer search. What is left, and proved here, is the case where the subgraph contains all vertices of the host and 3 divides n, and the examples that attain the bound for every n.
- Connected pairs only. For three disjoint edges inside K₃,₃ the gap is 2, but the formula gives 1.

Both maxima are attained by connected subgraphs containing all vertices. We do not classify all pairs with a positive gap.

## 4. Remark on Problem 9: every limit occurs

The problem asks for families whose cost divided by the maximum degree has a prescribed limit r. Every real r ≥ 0 occurs. This is a direct consequence of Lemma 3 of the 2021 paper, which gives the cost of every in-tree. [PROOF.md](PROOF.md), §6, has the short derivation and a longer version that covers all three meanings of degree and the minimum over orientations. We claim nothing new here.

## 5. A tool: the cost of any tree

[PROOF.md](PROOF.md), §7, has an explicit linear-time recurrence for c and m on trees, and [tree.py](tree.py) implements it. **That such algorithms exist is not new.** It follows from Bagan, Boumediene Merouane, Haddad and Kheddouci ([2017](https://doi.org/10.1016/j.dam.2017.06.013)) by a Courcelle-type argument, and Cary has an algorithm for paths. The 2021 paper asks for explicit formulas for caterpillars. An algorithm is not such a formula. We keep the recurrence because the checks use it.

## Check it yourself

```sh
sh check.sh        # about two minutes on one core
sh check.sh all    # also the referee's programs
```

The first form needs Python 3.10 or later and no packages. The second also needs a C++17 compiler and NetworkX. All programs use exact integers.

| Program | What it does |
|---|---|
| [reversal.py](reversal.py) | The counterexample, the smallest order, and the other convention ([reversal.out](reversal.out)) |
| [raw.py](raw.py) | The cost straight from the definition, by trying all colourings |
| [check.py](check.py) | Problem 8, the bounds and both maxima for all orientations up to order five, and the recurrence on all trees up to order eight ([check.out](check.out)) |
| [examples.py](examples.py), [extra.py](extra.py) | The constructions, the exceptional graphs and the cited small cases ([examples.out](examples.out), [extra.out](extra.out)) |
| [audit/small.cpp](audit/small.cpp), [audit/seven.cpp](audit/seven.cpp) (written by the referee) | Problem 8 for all 14,348,907 orientations at order six, and the maxima up to orders six and seven ([small.out](audit/small.out), [seven.out](audit/seven.out)) |
| [audit/iso9.cpp](audit/iso9.cpp), [audit/iso12.cpp](audit/iso12.cpp) (written by the referee) | The Boyer–Goddard list recomputed up to order 9, and at order 12 using their reduction ([iso9.out](audit/iso9.out), [iso12.out](audit/iso12.out)) |
| [audit/trees.cpp](audit/trees.cpp), [audit/fam.cpp](audit/fam.cpp) (written by the referee) | The recurrence on all trees up to order ten, reversal up to order eight, and the constructions ([trees.out](audit/trees.out), [fam.out](audit/fam.out)) |
| [audit/check.py](audit/check.py), [audit/extra_ref.py](audit/extra_ref.py) (written by the referee) | A separate solver, the counterexample, and the case of disjoint edges ([check.out](audit/check.out), [extra_ref.out](audit/extra_ref.out)) |

In `trees.out`, the columns on reversal and leaf deletion are computed only up to order eight. Zeros after that mean untested.

**Referee fixes applied.** The lead-in to Problem 8 is quoted and the scope stated. A table entry in §5 of the proof is corrected: two disjoint edges remain, not four isolated vertices. A sentence is added that justifies the bound M ≤ t + 5 in §6. The convention on connectedness is cited, with an example of why it is needed. The tree result is called an algorithm.

## Prior-work search, 22 December 2026

Three audits covered DataCite, Zenodo, arXiv, zbMATH Open, MathWorld, Left to Solve, public code repositories and the open web, and the papers that cite Cary's two papers.

**Gaps.** OpenAlex refused the queries for lists of citing papers. The lists were rebuilt from other sources, and one citing paper of 2025 was matched only by inference in one of the audits. Google Scholar limited access. We make no claim of priority beyond "not found".

## What is open or not covered

- For which oriented trees reversal does keep the number (Problem 6 of the 2020 paper).
- Problem 8 for a target number other than the number of vertices.
- A description of all pairs with a positive gap (Problem 11).
- Closed formulas for caterpillars.
- A Lean proof.

## Use of AI

The notes and the programs outside `audit/` were written by an AI system (OpenAI's GPT-6.3 Astra), except `reversal.py`. The counterexample, the programs in `audit/`, `reversal.py` and this page come from another (Anthropic's Claude), which also applied the referee's fixes and rearranged the proof. The work was directed by Finnegan Norris, who takes responsibility for the content. Please cite Cary for the problems and the earlier results, and Boyer and Goddard, Caro and Hansberg, and Żyliński for the isolation bound.
