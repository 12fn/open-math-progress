# Independent confirmation of Question 5.3 for all finite projective planes

[Yu, Romaniello, Liu and Hao, *The Heawood graph and the indicated domination game*, arXiv:2611.38026v1, Question 5.3, p. 11](https://arxiv.org/pdf/2611.38026v1#page=11) ask

> For which projective planes $\Pi$ does $\gamma_i(H_\Pi)=q^2+q+2$? In particular, does $\gamma_i(H_q)=q^2+q+1$ hold for every prime power $q\ge 3$?

**Independent confirmation.** The extra turn occurs exactly at order two. For every finite projective plane $\Pi$ of order $q\ge2$,
$$
\gamma_i(H_\Pi)=
\begin{cases}
8 & q=2,\\
q^2+q+1 & q\ge3.
\end{cases}
$$
In particular the answer for $H_q$ is yes. The theorem applies equally to non-Desarguesian planes.

**Prior work (audited 19 December 2026).**

Our result is an independent confirmation; priority belongs to [mrigankswork, 1 December 2026](https://github.com/mrigankswork/indicated-domination-projective-planes/tree/7d1942c6a7529d05e7d88c7e622b8bb9fbe02085) for the classification for every plane of order q ≥ 3, including non-Desarguesian planes. [Yu, Romaniello, Liu and Hao](https://arxiv.org/pdf/2611.38026v1#page=11) already had the order-two exception and the two possible values. [Lluis Eriksson](https://github.com/lluiseriksson/frontier-knowledge-hub/commit/9d0d33eba9a60216acbd9f24fcd7e5965db6af58) reported 13 for PG(2,3) earlier on 1 December. The [all-plane proof](https://github.com/mrigankswork/indicated-domination-projective-planes/blob/main/PROOF.md) uses an [order-three certificate](https://github.com/mrigankswork/indicated-domination-projective-planes/blob/7d1942c6a7529d05e7d88c7e622b8bb9fbe02085/checks/q3_certificate.json) and counting and duality for q ≥ 4. The project also includes [Lean for q ≥ 4](https://github.com/mrigankswork/indicated-domination-projective-planes/commit/a7453c9d36c5a8794e344a38bdec5192156be57f) and [Romaniello’s hand proof for q = 3](https://github.com/mrigankswork/indicated-domination-projective-planes/blob/b4a5ff1aa74b17edc55df2a1ec3094e1f8d2cdfb/notes/q3-local-proof.pdf) added on 10 December 2026. [FlareZ123/sniper](https://github.com/FlareZ123/sniper/blob/585539ddc1806813bb1dd991ffa3e3affb76d4ca/problems/projective-plane-indicated-domination/im-results/all-planes-rank-defect-agent25.md) gave a second all-plane argument on 4 December 2026, including a stronger statement about dependent undominated sets. No cases remain to claim here.

**Trust level.** Complete [paper proof](proof.md) and [Lean 4 proof](lean/Result.lean) of the classification. The three final Lean theorems report exactly `propext`, `Classical.choice`, and `Quot.sound`. See [faithfulness.md](lean/faithfulness.md) for definitions, scope, and proof correspondence. The formalization quantifies over planes with the usual incidence parameters. The specialization to $\mathrm{PG}(2,q)$ uses its defining plane parameters. Lean does not include a separate construction of $\mathrm{PG}(2,q)$.

## Strategy in brief

With $s,t$ selected points and lines and $x,y$ undominated points and lines, let $C=(q^2+q+2)/2$. While the trivial finishing budget is insufficient, Dominator can force gain at least two on the point side if $x+t>C$, or dually on the line side if $y+s>C$. At equality on both sides, one such gain finishes the argument. If Staller had singleton replies to every indication there, one selection list could be extended to length $C$ with each term witnessing new incidence on the opposite side. The tangent count for a $(q+1)$-arc rules this out for $q\ge4$. At order three a specific choice one step earlier prevents the only possible stalled configuration. At every order $q\ge3$, Staller can force the matching lower bound by selecting only points.

The paper argument handles order three geometrically. Lean verifies the same value by a separately generated strategy tree and proves that every plane of that order has the requisite labeling. Order two is the known exception from Theorem 2.2 of the source. Lean also verifies that case, including its lower bound. No part of the classification depends on accepting scout output or trusting a search program.

## Reproduction

Run from this directory on the supplied Linux environment with Python 3.12 and Lean 4.33.1. The offline replay uses the prebuilt Mathlib in the specified formal-conjectures installation. It writes its local build products under `lean/.build/`.

```bash
FC=~/lean/formal-conjectures ./replay
```

The individual commands are

```bash
python3 check.py
python3 mutate.py
FC=~/lean/formal-conjectures lean/test
```

* [check.py](check.py) is a standalone standard-library verifier. It reconstructs incidence from homogeneous point and line coordinates, verifies all degrees and pair intersections, and checks the entire reachable strategy graph against every adversary move.
* [mutate.py](mutate.py) tests each of the five files twice, with an illegal move and with the last decision removed. It requires rejection for the specific fault. It changes only in-memory copies.
* [lean/test](lean/test) compares the re-encoded trees to [Small.lean](lean/Small.lean), rebuilds the modules in dependency order, checks the axiom reports and requires a failed kernel check on a mutated order-three tree. [Verify.lean](lean/Verify.lean) proves the tree checker sound. Both small trees and the small coordinate identities use `decide +kernel`. Orders four and five already follow from the general Lean theorem. The supplementary Python files for those orders are checked separately.
* To regenerate the supplied certificates in place, run `python3 generate.py 2 3 4 5`. To re-encode the two small upper trees, run `python3 lean/emit.py > lean/Small.lean`. Neither search nor regeneration is needed to check the supplied proof. [generate.py](generate.py) uses an affine construction and memoized budget minimax. Its move ordering has no logical role in verification.

## Finite certificates

These are separate checks for the standard field planes. Node counts exclude leaves and count distinct mask-budget pairs.

| $q$ | Value | Upper DAG | Lower proof |
|---:|---:|---:|---|
| 2 | 8 | [16 nodes](certificates/q2-upper.txt.gz) | [917 nodes](certificates/q2-lower.txt.gz) exclude 7 |
| 3 | 13 | [658 nodes](certificates/q3-upper.txt.gz) | Point-only strategy |
| 4 | 21 | [14,432 nodes](certificates/q4-upper.txt.gz) | Point-only strategy |
| 5 | 31 | [398,140 nodes](certificates/q5-upper.txt.gz) | Point-only strategy |

Each gzip file contains ASCII rows with a hexadecimal undominated mask, decimal remaining budget and decimal moves. Vertices $0,\ldots,v-1$ are points, followed by the lines in the same local indexing scheme. Local index zero is the vertical point at infinity or the line at infinity. The block starting at $1+i(q+1)$ starts with slope $i$ at infinity on the point side or vertical line $x=i$ on the line side. Its next $q$ entries are points $(i,j)$ or lines $y=ix+j$ in increasing $j$ order. At four, the two bits encode $a_0+a_1u$ with $u^2=u+1$ over $\mathbb F_2$.

At an upper node the only stored move is an undominated indication. Every closed-neighborhood response leads to the corresponding mask with the response's closed neighborhood removed, using one turn. A leaf is valid if the remaining vertices fit the remaining turns. At a lower node there is a legal reply for every undominated indication in increasing index order. Play must remain unfinished through budget zero. Budgets strictly decrease. The verifier rejects missing, duplicate, and unreachable rows. These rules prove the claimed bounds by induction.

## Prior work and limitations

The [earlier search log](PRIOR.md) records access limits and missed the all-plane proofs cited above. For optional web rechecks, `python3 prior_check.py` uses the requests package and the public pages listed in the log.

The [work log](NOTES.md) records unsuccessful approaches and the progression to the classification. There is no remaining mathematical case of Question 5.3 under the paper's finite-plane convention.
