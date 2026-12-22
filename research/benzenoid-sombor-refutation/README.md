# The first failure of the benzenoid Sombor conjecture is at 7,905 hexagons

> **Checking status (22 December 2026):** paper proof. Two explicit counterexamples are checked in Lean; the exact transition sizes are not. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the main results and asked for corrections to the credit and wording, all applied. A second AI referee on our other machine then rebuilt the claims with independent programs and found no mathematical error; wording suggestions applied. **No human expert has reviewed it.**

**Verdict — false.** The last hexagon count at which the conjecture holds is **159,166**. Both transition points have mathematical proofs. The arithmetic after the area bound and the attainment lemma is checked separately by computer. The proposed 10,981-cell example works and in fact attains the global minimum.

## Exact question

Xiaohong Chen, Baoyindureng Wu and Zhonghua Li, [*Sombor Index and Elliptic Sombor Index of Benzenoid Systems*, MATCH 94 (2025), 263–285, Conjecture 1, p. 281](https://match.pmf.kg.ac.rs/electronic_versions/Match94/n1/match94n1_263-285.pdf#page=19), with mathematical typesetting normalized, state

> If $H_1\in HS_h$ with $`n_i(H_1)<2h+1-\lceil\sqrt{12h-3}\rceil`$, then there exists an $H_2\in HS_h$ with $n_i(H_2)>n_i(H_1)$ such that $`SO(H_2)<SO(H_1)`$.

Here $HS_h$ consists of benzenoid systems with $h\ge2$ hexagons. We use the usual finite, 2-connected plane systems of regular honeycomb hexagons with no holes. Internal vertices are those off the outer cycle. The ordinary index sums $\sqrt{d_u^2+d_v^2}$ over edges $uv$.

The conjecture is about Problem 1 of the same paper, credited there to Cruz, Gutman and Rada: which systems with $h$ hexagons minimise SO? The formula below answers it, giving the minimum value and the exact shape parameters at every size. On p. 282 the authors also guess that the best system with the most interior vertices attains the minimum. That guess fails first at 7,905 and holds last at 159,166, like the conjecture.

## Why a counterexample works

Let $2s$ be the perimeter and $b$ the number of perimeter edges joining two degree-three vertices. Then $n_i=2h+1-s$. At fixed $h$, minimizing SO is equivalent to maximizing $b-(11+2\sqrt{26})s$. Losing one internal vertex is worthwhile if it buys at least 22 extra such edges.

| Hexagons | Maximum interior | Challenger interior | Extra perimeter $(3,3)$ edges | Challenger SO minus maximum-interior SO |
|---:|---:|---:|---:|---:|
|7,905|15,503|15,502|22|$`107\sqrt2-42\sqrt{13}<0`$|
|10,981|21,600|21,599|24|$`117\sqrt2-46\sqrt{13}<0`$|

In each row **every** system with more interior vertices than the challenger fills the intersection of its three tight lattice strips. The proof counts the available sites and shows there is no room for an omission. A full intersection has $b=0$, so every possible improvement in interior count loses on SO.

For 7,905, take the radius-51 regular hexagonal patch and remove corner triangles of depths $4,4,4,4,3,3$ in cyclic order. For 10,981, extend one side of the radius-60 patch by one column and remove a depth-four triangle at every corner. The second patch and the counting strategy came from an earlier automated search in this project. The molecular graph counts were rebuilt from scratch. [Cruz, Gutman and Rada](https://doi.org/10.1016/j.amc.2021.126018) already proved uniqueness of the maximum-interior system at $h=3k(k-1)+1$, including $k=61$ here.

## What holds instead

Write $S=\lceil\sqrt{12h-3}\rceil$, $C(s)=\lfloor(s^2+3)/12\rfloor$ and $B(D)=\lfloor\sqrt{12D+9}\rfloor-3$. The deficit from the maximum interior count $2h+1-S$ (Harary and Harborth, 1976) is the same for every minimizer. It is the unique integer $d\ge0$ with $`220d<S`$ maximizing

```math
B(C(S+d)-h)-(11+2\sqrt{26})d.
```

At that deficit the minimizers are exactly the systems with $b=B(C(S+d)-h)$. Such systems exist, and every minimizer has contiguous rows in each lattice direction. The conjecture holds at a given size exactly when $d=0$. From 7,905 to 159,166 hexagons it fails at 91,297 sizes and holds at 59,965. [Cruz, Duque and Rada](https://doi.org/10.1016/j.amc.2021.126798) already give the maximum bay count at zero deficit. The essential step for comparing different deficits is the universal area bound
```math
h+\sum_{i=1}^{b}\lceil i/6\rceil\le C(s)
```
and a construction attaining its inverse at all levels that can win.

For $\lambda=11+2\sqrt{26}$ the deficit is $(\lambda/\sqrt{\lambda^2-1}-1)S+O(S^{1/3})$. The error order is sharp in the worst case in each sufficiently large fixed-$`S`$ block. The proof also gives explicit failures at $h=3R(R+1)+1$ for every $R=3t(t+1)$ with integer $t\ge4$, and an eventual optimization rule for a larger class of degree-based indices.

## Trust and reproduction

**High confidence in the refutation.** It has a short geometric proof, a separate direct molecular-graph check, and two Lean kernel proofs in an axial-coordinate model. The universal bound, exact optimization, endpoints and asymptotics are paper proofs. The endpoint results are cross-checked by exact integer comparisons through 213,333 hexagons. This check takes the formula above as given. A separate AI referee enumerated every system with up to 14 hexagons and found the area bound and the minimum correct there (**audit-opus/AUDIT.md**). No human has reviewed these arguments.

The accompanying **proof.md** gives the full arguments, with direct refutations in §3 and the global results in §§4–9. To reproduce the checks from this folder, use Python 3 with the standard library.

```sh
python3 check.py
python3 mutate.py
```

The first command checks the row certificates, cell connectivity, absence of holes, actual vertices, degrees, boundary and edges, full-capacity spans, small realizations and the arithmetic selecting the winning deficit, given the formula, for every size from 2 to 213,333. Expect the two negative changes above and a final `OK`. The second requires three rejections, for a deleted cell, a substituted patch and an incorrect optimum. To regenerate the certificates, run `python3 generate.py` before both commands. Generation uses a floating-point ranking proposal. Verification uses only integers and imports no generator code.

For Lean, set the environment variable `FC` to the built formal-conjectures checkout with Lean 4.33.1 and Mathlib. In the **lean** directory run `bash run.sh`. Both negations print only `propext`, `Classical.choice` and `Quot.sound`. That run includes two corruption checks. **faithfulness.md** explains how the encoding corresponds to the paper. The plane-graph equivalence is justified in prose. Lean does not formalize the smallest-size or asymptotic proofs.

**Priority uncertain.** We found no earlier settlement. All ten citing papers listed by OpenAlex were screened, but some full texts were inaccessible. **PRIOR_WORK.md** records the credits, searches and gaps.
