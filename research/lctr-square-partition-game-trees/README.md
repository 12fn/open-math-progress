# Proved for both games, with a unique maximizer


**Standalone repository with a draft paper:** [12fn/lctr-square-partition-game-trees](https://github.com/12fn/lctr-square-partition-game-trees).
Gottlieb, Krnc and Muršič, [*Sprague-Grundy values and complexity for LCTR*, arXiv:2207.05599v2, p. 23](https://arxiv.org/pdf/2207.05599v2#page=23), with the printed grid glyph transcribed as $\text{▦}$.

> **Conjecture 27.** The number of nodes in the game tree of any game of Downright and LCTR on a partition of size $n^2$ is maximized in the partition $\text{▦}_{n,n}$, i.e. the square partition.

**Verdict.** For every positive integer $n$, the partition with $n$ rows of length $n$ is the only maximizer for each game.

**Prior work (audited 19 December 2026).** The square-partition node counts were already known; we found no earlier proof, partial extremal result or active claim for maximization or uniqueness (the MathDB problem page lists no solutions). Details in [PRIOR_WORK.md](PRIOR_WORK.md).

| Game | Maximum number of nodes |
|---|---|
| Downright | $\binom{2n}{n}-1$ |
| LCTR | $2\binom{2n}{n}-1$ |

The [paper proof](proof.md) counts move histories, then applies convexity to express an upper bound as an average of rectangle scores. Shifting a finite product shows that every rectangle in the average of height different from $n$ has strictly smaller score. This proves uniqueness. The supplied scout note (unpublished scout note) contained the key reduction and product idea.

**Trust level.** Complete mathematical proof and Lean 4.33.1 kernel-checked formalization with Mathlib. The [main theorems](lean/Conjecture27.lean) include `LCTR.conjecture27` and `LCTR.sharp_bounds`. All five audited declarations report only `propext`, `Classical.choice` and `Quot.sound`. The [definition map](lean/faithfulness.md) explains how the recursive node counts model the paper. There is no computational cutoff or conjectural lemma in the proof.

## Reproduce

Run from this directory. The Lean command uses the installed toolchain and the existing compiled packages under FC. All intermediate files are local and temporary. The numerical tests use only Python 3's standard library.

```sh
set -e
FC="$HOME/lean/formal-conjectures" python3 lean/check.py
python3 checks/make_certificate.py | diff -u checks/maxima.csv -
python3 checks/check.py checks/maxima.csv
python3 checks/mutate.py
```

* The Lean checker rebuilds all modules from source, checks the axiom reports and requires rejection after changing the Downright formula by one node.
* The [numerical certificate](checks/maxima.csv) covers $1\le n\le13$. The generator predicts the table from the theorem. The [independent checker](checks/check.py) optimizes by descending permitted width and counts all ties. Its [correctness argument](checks/README.md) explains the state invariant. The mutation test changes each of the four output columns separately and requires a specific rejection. These tests passed. No scout program is needed.

## Scope and prior work

The counts include the root and distinguish all move histories, including the two LCTR moves from one box. Downright starts on a box. If size zero is included, there is only the empty partition, and Lean extends Downright there by zero nodes. The result concerns total nodes. It makes no claim about maximizing Downright leaves.

I found no prior settlement in the [19 December 2026 search](PRIOR_WORK.md). The [journal version, §7.2](https://www.sciencedirect.com/science/article/pii/S0166218X2300450X) calls this Conjecture 25, as does [arXiv v1](https://arxiv.org/pdf/2207.05599v1#page=21). The [MathDB entry](https://mathdb.com/p/b006c60ab453/the-square-partition-conjecture-for-downright-and-lctr-game) showed no posted solution. I could verify only the record of one citing thesis. Priority is uncertain. I know of no gap in the proof of the stated problem.

See also the [work log](NOTES.md), [conjecture record](CONJECTURES.md) and [outcome and follow-up](ESCALATION.md).
