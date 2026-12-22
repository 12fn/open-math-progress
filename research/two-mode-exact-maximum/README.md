# Which two-mode network is the most centralized?

> **Checking status (22 December 2026): AI-generated, read by two AI referees, no human review.** The proofs were written by an AI agent (OpenAI GPT-6.3 Astra, via Codex) and refereed by a separate AI from another vendor (an Anthropic Claude session). The referee read every line, recomputed the examples with its own programs and found no error in the proofs. **Re-checked on our other machine by a separate AI session** (also Claude): it proved the theorems again by hand, repeated the finite computations with its own programs, and found one wrong numerical example, at $`(24,12)`$, which the first referee had supplied. It is corrected. That session had no network, so it did not check the prior work or the quotations. The part on [three vertices on the root side](extension-three-rows.md) has a different history: the referee wrote it, and one other Claude session checked it. **Nothing here is in Lean.**

**A two-mode network links two kinds of things, for example people and the events they attended. Fix the number of each. Which connected network makes one person stand out most, when importance is measured by eigenvector centrality?** A balanced tree had been proposed as the answer. We showed on [an earlier page](../two-mode-centralization/README.md) that this fails for all but eight pairs of sizes with at least two people and at least two more events than people. Here we find the networks that win. For every fixed number $`m`$ of people and all large enough numbers $`n`$ of events there is exactly one winner. It is a chain of people, each sharing one event with the next, and we give the number of events of each person. We also treat the case where both numbers grow, two people with any number of events, three people with at least seven events, and 57 small sizes.

**Links:** [proofs](proof.md) · [three vertices on the root side](extension-three-rows.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [referee report](audit-opus/AUDIT.md) · [the earlier page](../two-mode-centralization/README.md)

## In plain words

*Eigenvector centrality* gives everybody and every event a positive score. An event's score is proportional to the sum of the scores of the people who attended. A person's score is proportional to the sum of the scores of the events they went to. So you are important if you are linked to important things. We scale the scores so that their squares add to 1.

Pick one person, the *root*. The *centralization* at the root adds up, over all other people and events, how far their score lies below the score of the root. It is large when the root is far ahead of everybody else.

Two things compete. The root scores high by going to nearly all events. But the others should score low, and they do so when they are far from the root, at the end of a long chain. Building a chain means that the root has to miss some events. The best network balances the two.

## An example: 3 people, 12 events

People are 0, 1, 2 and events are 3 to 14. Person 0 is the root, marked with brackets.

```text
Best network:

   [0] ----- 3 ----- 1 ----- 4 ----- 2
    |                                |
    5 6 7 8 9 10 11                  12 13 14


Balanced tree:

    1 ----- 3 ----- [0] ----- 4 ----- 2
                     |
                     5 6 7 8 9 10 11 12 13 14
```

In the best network persons 0 and 1 meet at event 3, and persons 1 and 2 meet at event 4. Events 5 to 11 have only person 0, and events 12 to 14 have only person 2. In the balanced tree person 0 goes to every event.

| | best network | balanced tree |
|---|---:|---:|
| events attended by persons 0, 1, 2 | 8, 2, 4 | 12, 1, 1 |
| score of person 0 | 0.6967 | 0.7015 |
| score of person 1 | 0.1175 | 0.0628 |
| score of person 2 | 0.0282 | 0.0628 |
| all fifteen scores added up | 2.9142 | 3.2752 |
| centralization (15 times the root score, minus the sum of all scores) | 7.5363 | 7.2475 |

The root gives up a little of its score. In return the total of all scores drops by much more. The computer check behind this example compares all 17381 connected networks of this size, up to renaming events. The best one is unique up to renaming people and events.

For 1000 events and three people the winner has the same shape, and the three people attend 358, 292 and 352 events.

## The setting

$`G`$ is a connected simple bipartite graph with parts of sizes $`m`$ and $`n`$, and $`N=m+n`$. The root $`v`$ lies in the part of size $`m`$. The vector $`y`$ is the positive eigenvector of the adjacency matrix with squares adding to 1. The centralization is

```math
C=\sum_u (y_v-y_u)=N\,y_v-\sum_u y_u .
```

The formulas are shorter for $`D=\sqrt2\,C`$. **All maxima below are values of $`D`$. Divide by $`\sqrt2`$ to get the centralization.** "Unique" means unique up to renaming vertices within each part.

## Exact statements

**Theorem 1 (fixed root side, large opposite side).** For every fixed $`m\ge2`$ there is a number $`n_*(m)`$ such that for all $`n\ge n_*(m)`$ the network with the largest centralization is unique. It is the following tree.

* Put the $`m`$ vertices of the root's side in a row $`0,1,\ldots,m-1`$ with the root first. Each consecutive pair has one common neighbour, a different one for each pair. Every other vertex on the opposite side is a leaf.
* The degrees are determined by gaps $`s_i=d_0-d_i`$ through

```math
d_0=\frac{n+m-1+s_1+\cdots+s_{m-1}}{m},\qquad d_i=d_0-s_i\quad(1\le i\le m-1).
```

* To find the gaps, solve a maximization over real numbers and round. At most $`2^{m-1}`$ combinations of roundings are left, and the best of them wins. The exact rule is in [Section 1 of the proof](proof.md), and Section 9 gives a version with a single unknown.

With $`R=\sqrt{n/m}`$, the gaps have very different sizes. The first is of order $`R`$, the second of order $`R^{1/2}`$, the third of order $`R^{1/4}`$, and so on. Precisely, $`s_i/(c_iL_i)\to1`$, where $`L_1=R`$, $`L_{i+1}=\sqrt{L_i}`$, and

```math
c_1^3=2m\,c_1+2m^2,\qquad c_i^2=\frac{2m}{c_1c_2\cdots c_{i-1}}\quad(i\ge2).
```

The maximum is

```math
\max D=N-1-R-\frac{1}{2m}\left(c_1+\frac{2m}{c_1}+\frac{m^2}{c_1^2}\right)+o(1)\qquad(n\to\infty).
```

The winner stays the same for large $`n`$ if the root may be chosen on either side.

**Theorem 2 (both sides large).** Consider sizes with $`\min(m,n)/N^{3/5}\to\infty`$. This includes every fixed positive ratio of $`m`$ to $`n`$. Put $`u=(2N)^{1/5}`$. Then

```math
\max D=N-1-\tfrac54\,u-u^{-1}-u^{-2}+O(u^{-3}).
```

For all large enough sizes of this kind, every winner looks as follows near the root. The root has a certain degree $`d`$. All its neighbours but one are leaves. The remaining one starts a path without branches that has at least $`2\min(m,n)-O(N^{3/5})`$ edges. Here $`d-2`$ is one of the two integers next to a real number $`x_*^2=u^2+\frac25+O(1/u)`$. Namely, $`x_*`$ maximizes

```math
D_\infty=\left(N-1-x-\frac1{x-1}\right)\sqrt{1-x^{-4}}
```

near $`x=u`$, and among the two integers the one with the larger value of this expression at $`x=\sqrt{d-2}`$ is taken. The root may be on either side. The theorem does not say what the network looks like beyond the path.

**Theorem 3 (two vertices on the root side).** For $`m=2`$ and every $`n\ge1`$ the winner is unique. The two vertices have exactly one common neighbour and degrees $`(n+1+s)/2`$ and $`(n+1-s)/2`$. For $`n\le2`$, $`s=n-1`$. For $`n\ge3`$, maximize an explicit function of one real variable and compare the two nearest allowed values of $`s`$. See [Section 10](proof.md).

**Theorem E (three vertices on the root side).** For $`m=3`$ and every $`n\ge7`$, every winner has the shape described in Theorem 1. For $`7\le n\le1200`$ it is also unique, and [three_rows.txt](checks/three_rows.txt) lists its degrees. The proof is by hand for $`n>1200`$. For $`n\le1200`$ it uses a computation with exact signs and interval bounds. One AI wrote this part and one AI checked it. See [extension-three-rows.md](extension-three-rows.md).

**Proposition 4 (small sizes).** For $`m=2,3,4,5,6`$ and $`n`$ up to 32, 12, 6, 4, 3 respectively, the winner is unique. The 57 winners and their values are in [small.txt](checks/small.txt). Together with [the earlier page](../two-mode-centralization/README.md) this settles where the balanced tree wins: for $`m\ge2`$ and $`n\ge m+2`$ it is a winner exactly at

```math
(m,n)=(2,4),\ (2,5),\ (2,6),\ (2,7),\ (2,8),\ (3,5),\ (3,6),\ (4,6).
```

With one further run, at (7,2), it also shows that the balanced tree wins at every pair of sizes with nine or fewer vertices in total. So the ten-vertex counterexample on the earlier page is as small as possible for this score. (If one side has a single vertex, only one connected network exists.)

The computation uses interval arithmetic on whole numbers. It covers all 146805 connected networks of these sizes, up to renaming the vertices opposite the root.

## What is not known

* **The threshold $`n_*(m)`$ in Theorem 1 has not been evaluated.** The proof shows that it can be computed in principle. Only for $`m=2`$ do we know the winner for every $`n`$. For $`m=3`$ we know the shape for every $`n\ge7`$, but for $`n>1200`$ the degrees are known to be unique only once $`n`$ is large enough, and we cannot say how large.
* **The threshold for Theorem 2 has not been evaluated, and the rule can fail at small sizes.** At $`(m,n)=(4,6)`$ the rule gives root degree 7, but the root has only 6 vertices opposite it, and the winner is the balanced tree with root degree 6. At $`(24,12)`$ the rule gives root degree 9 and $`D_\infty\approx31.4210`$, while the best network found in a random search in floating point has root degree 8 and $`D\approx29.7458`$.
* **The far end in Theorem 2.** We do not know whether the winner is a tree.
* **A fixed opposite side.** If $`n`$ stays fixed and the root's own side grows, these theorems say nothing. The same holds for growth rates between Theorems 1 and 2.

More is in [CONJECTURES.md](CONJECTURES.md).

## Limits

* **Below the threshold the rule of Theorem 1 can miss the optimum.** For $`m=3`$ our program for the rule finds the winner at every $`n`$ from 7 to 1200 except 7 to 14, 16, 18, 20, 22, 24 and 54. This is a test, not a proof about larger $`n`$ or other $`m`$.
* **The five large examples** in [examples.txt](checks/examples.txt) are the best of the lists produced by the rule. Only the first two, at $`(2,512)`$ and $`(3,1000)`$, are known to be the best of all connected networks, by Theorems 3 and E.
* **Only this score.** Everything is for scores with squares adding to 1, summed over both kinds of vertices, and for connected networks. Other scalings can have other winners. If isolated vertices are allowed, the answer is a single edge, which was known.
* No new Lean formalization has been done. An AI referee checked the proofs and recomputed the examples. No human referee has reviewed them.

## Credit

* **The setting** is that of Borgatti and Everett, [*Network analysis of 2-mode data*](https://doi.org/10.1016/S0378-8733%2896%2900301-2) (1997): connected networks, fixed numbers of both kinds, and scores of unit Euclidean length. Their own conjecture is about the largest single score.
* **The conjecture that the balanced tree has the largest eigenvector centralization** is Conjecture 3.1 (p. 489) of Krnc, Sereni, Škrekovski and Yilma, [*Closeness centralization measure for two-mode data of prescribed sizes*](https://doi.org/10.1017/nws.2016.14) (2016), which is Conjecture 7 in [the preprint](https://arxiv.org/abs/1608.04093). They trace it to [Everett, Sinclair and Dankelmann](https://doi.org/10.1080/00222500490516671) (2004), a paper we could not read. The statement leaves the scale of the scores open and does not explicitly ask for connected networks. We use the setting of 1997.
* **Two people.** Ruhnau, [*Eigenvector-centrality — a node-centrality?*](https://doi.org/10.1016/S0378-8733%2800%2900031-9) (2000), Counterexample 2, already gives the scores in the balanced tree for $`m=2`$, which is a star with one edge subdivided.
* **Similar shapes for other questions.** [Csikvári and Harangi](https://arxiv.org/abs/2502.13939) find that a small star with a long path attached is extremal among trees for a related quantity without a root. Graphs made of a dense part and a long path are also extremal for the ratio of the largest to the smallest score, see [Tait and Tobin](https://arxiv.org/abs/1511.06378) and [Liu and He](https://arxiv.org/abs/2106.10967). [Bencs, van Dijk and Guo](https://arxiv.org/abs/2610.17078) study which vertex of a tree has the largest score.
* **The bounded-error form** of the maximum for fixed $`m`$, and the trees that beat the balanced tree, are on [our earlier page](../two-mode-centralization/README.md).

We found no earlier determination of these maxima. The search was limited, and we do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md). That page also has a remark on the normalization used by a software package.

## Running the checks

From this folder, run `bash verify.sh`. It needs Python 3.10 or later with only the standard library, and a C++ compiler such as `g++` (with 128-bit integers) for one step. Without a compiler it says that this step was skipped. With `bash verify.sh PYTHON`, where `PYTHON` is a Python that has `numpy` and `mpmath`, it also runs two of the referee's programs. The whole run takes about a minute or less on a desktop computer.

| Command | What it checks |
|---|---|
| `python3 checks/picture.py` | The example above, in floating point. |
| `python3 checks/exhaustive.py` | Proposition 4: prints the 57 winners, to be compared with `small.txt`. |
| `python3 checks/exhaustive.py 7 2` | The same for one further pair of sizes, here (7,2). |
| `python3 checks/candidates.py 3 1000` | The rule of Theorem 1 for one pair of sizes, with the best tree on its list. |
| `python3 checks/examples.py` | Five such runs, to be compared with `examples.txt`. |
| `python3 checks/crosscheck.py` | The formula for chains against a second method, on ten trees. |
| `g++ -O2 -std=c++17 -pthread checks/three_rows.cpp -o /tmp/three_rows && /tmp/three_rows` | The finite part of Theorem E. |
| `python3 checks/three_rows_check.py` | The list of winners for three people against `small.txt`, `examples.txt` and the rule. |

In `small.txt` each vertex opposite the root is written as a number that encodes its neighbours: 1 for the root, 2 for vertex 1, 4 for vertex 2, and so on, added up. So 3 is a common neighbour of the root and vertex 1.

The programs in `audit-opus/` are the referee's. They work in floating point with extra precision where needed and are tests, not proofs. `small_enum.py` and `compare_small.py` repeat Proposition 4, `thm3.py` tests Theorem 3, `large_n.py` Theorem 1, `thm2.py` Theorem 2, and `local_search.py` looks for better networks at random. `ext_m3.py` is the first version of the computation for Theorem E, and `ext_check.py` tests the estimates in its hand proof. They need `numpy` and `mpmath`, and `thm2.py` also needs `scipy`.
