# All capacities against the realized prophet

**DONE under [TARGET.md](TARGET.md).** For every integer $k\ge1$ the infimum over finite independent weighted Bernoulli lists in worst fixed order is exactly the requested minimum. The benchmark is the expected sum of the $k$ best realized offers. The [paper proof](proof.md) gives both directions and a certified finite approximation rule for every positive rational tolerance.

## Formula

Start at $(1,0,\ldots,0)$. At each $j<k$ record coordinate $j$ as $t_j$, shift the tail right by the independent count $X_j$ padding with $t_j$, and average. Record the final $t_k$. With $S_j=X_1+\cdots+X_j$,
\[
 \rho_k=\min\frac{\sum_{j=1}^k t_j}
 {1+k t_k+\sum_{j<k}(t_j-t_{j+1})\,\mathbb E\min(k,S_j)} .
\]
Each count needs only a deterministic shift and at most $k$ independent binomial or Poisson components. Cap at $k$. For $k=1$ this gives $1/2$.

* Sections 2–3 prove the lower bound by sorting, varying the prices at fixed probabilities and conditioning the high block on its first success. A single bound on the loss of capped successes controls all price layers, since the drops sum to at most one. Section 2 also handles a hidden fixed permutation with known laws and identities revealed on arrival.
* Sections 4–6 realize the limiting value by finite lists, compress the low masses by perturbing a real-rooted polynomial, and prove attainment on the compact set of capped laws. This attainment concerns the formula. A terminal rare offer is used in the finite approximation.
* Section 7 gives an explicit error bound. For positive integers $N,H$, retain only binomials with $1\le n\le N$ and $p=a/(nH)$ for integer $0\le a\le nH$. If $g$ is this finite minimum and $C=(3k-1)k(k-1)$, then
  \[
       g-C(1/N+1/H)\le\rho_k\le g .
  \]
  A coupling checks collisions among the first $k$ Poisson points across the whole list. There is no bound needed on the original means. Taking $N=H=\max(1,\lceil4C/\varepsilon\rceil)$ and $J=\max(2,\lceil2/\varepsilon\rceil)$ gives a finite rational witness with ratio at most $\varepsilon$ above the displayed lower bound. Use $k$ sure offers at $t_k$, blocks $k-1$ down through 1 at their tie prices, and a last offer $J$ with probability $1/J$. The length is at most $1+k+(k-1)(k+kN)$.

## Additional certified example

Section 8 proves
\[
                    0.72\le \rho_4 < 0.721596 .
\]
The lower certificate covers a relaxation using ordered Poisson parameters matched to cumulative probabilities. It has 323,557 leaves. The upper witness uses 6,149 offers. Independent exact Bellman and offline calculations give $0.721595546676<V/P<0.721595546677$ for that list.

## Verification

From this directory, with Python 3.10+ and the provided Lean 4.33.1 environment, run

```sh
export FC="$HOME/lean/formal-conjectures"
systemd-run --user --scope -q -p MemoryMax=8G ./lean/check.sh
systemd-run --user --scope -q -p MemoryMax=8G python3 -B check_four.py
systemd-run --user --scope -q -p MemoryMax=8G python3 -B verify.py
python3 -B formula.py 1 --eps 1/100
python3 -B formula.py 2 --grid 3 2 100
```

* [Lean statements and scope](lean/README.md) document the verified first-success, shift, deficit and transfer results. The all-capacity theorem as a whole is a paper proof, without external refereeing or end-to-end formalization.
* [formula.py](formula.py) implements the exhaustive rational search and finite witness. The last command illustrates a small grid. The prescribed general grid is polynomial in inverse error for fixed $k$, but the exponent is large and high-accuracy enumeration can be impractical.
* [check_four.py](check_four.py) checks [four.tree](four.tree) independently using directed rational bounds and integer inequalities. The optional command `systemd-run --user --scope -q -p MemoryMax=8G python3 -B boxes.py 4 0.72 regenerated.tree` regenerates the tree to a separate file. Only the verifier and the specification in §8 are needed for the numerical proof.
* [verify.py](verify.py) checks small grids, 216 finite lists, 96 evaluations by count histories, four negative controls and larger witnesses by direct recursions. Floating point is used only to select additional examples, never to certify an inequality. All listed checks passed.

The unrestricted-law question and exactness of a pure Poisson restriction remain outside the result. The prior-work check (unpublished note) located no matching settlement, subject to its access limits. See [conjectures](CONJECTURES.md), [checkpoint](CHECKPOINT.md) and [escalation](ESCALATION.md).
