# Exact growth of decision stumps on real features

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) with its own brute force, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI session with its own code: proof read, certificates checked with its own code, Lean rebuilt. Not checked by any human.

**The conjecture and prior work (21 December 2026).** [Leboeuf, LeBlanc and Marchand (arXiv:2210.10781)](https://arxiv.org/abs/2210.10781), Theorem 7, bound the 2-partitioning function of decision stumps s·𝟙[xᵢ ≤ θ] on ℓ real features, and prove equality for 2ℓ ≤ m, for 2ℓ ≥ C(m, ⌊m/2⌋), and for m ≤ 7. They write: "We conjecture that the bound is an equality for all m, but it is not clear how this can be shown." **This proves that conjecture for every m and ℓ** (checked against the arXiv text). We found no other claim for the remaining cases. An independent [Opus referee](audit-opus/AUDIT.md) confirmed the formula by its own exhaustive brute force for m ≤ 7 with ℓ ≤ 4 and for m = 8 with ℓ ≤ 3, and by unaided search for m = 8–12. It checked the proof line by line and rebuilt the Lean proof of the exact maxima (standard axioms only). The multiclass formula is a paper proof only. Unpublished.

**Verdict — proved for every $`m,\ell\ge1`$.** There is a [paper proof](proof.md)
and a [Lean 4 proof of the exact maxima](lean/Growth.lean). Neither uses the
finite computations. Two independent constructions give checkable examples
for all 88 cases left open by the source's three equality regimes (identified by our scout, not listed in the source).

## Statement settled

Jean-Samuel Leboeuf, Frédéric LeBlanc and Mario Marchand,
[Generalization Properties of Decision Trees on Real-valued and Categorical Features, §5.1, p. 10](https://arxiv.org/pdf/2210.10781#page=10),
give Theorem 7, equation (4),
```math
\pi_T^2(m,\ell)\le\frac12\sum_{k=1}^{m-1}\min\left\{2\ell,\binom mk\right\}.
```
The paragraph after the proof reference states the conjecture.

> We conjecture that the bound is an equality for all m, but it is not clear how this can be shown.

**Equality holds.** The left side maximizes over $m$ distinct examples in
$\mathbb R^\ell$. It counts unordered partitions into two nonempty parts
by one coordinate threshold. One sample attains every size bound at once for
each given $m,\ell$. Thus the exact binary growth, with both constants, is
```math
\tau_T(m,\ell)=2+\sum_{k=1}^{m-1}\min\left\{2\ell,\binom mk\right\}.
```
For $n\ge1$ available leaf labels the count is $n+n(n-1)\pi_T^2(m,\ell)$.

The authors already gave the upper bound, $m\le7$, $2\ell\le m$,
$2\ell\ge\binom m{\lfloor m/2\rfloor}$, and the exact VC threshold.
These appear as early as their [2020 paper, Theorem 7 and Corollary 8](https://arxiv.org/pdf/2010.07374#page=5).
The result here closes the intermediate gap. I used the scout's suggestions
of split vertices, symmetric fractional weights and minimum odd cuts. The
key step in the proof is a coloring by membership of one swapped example.
It also rules out a deficient odd cut when $m$ is even and each middle
set has just one disjoint partner.

## Missing cases

| Examples | Feature counts, inclusive | Cases | Exact unordered splits |
|---|---|---|---|
| 8 | $5\le\ell\le34$ | 30 | $8+\min(2\ell,28)+\min(2\ell,56)+\ell$ |
| 9 | $5\le\ell\le62$ | 58 | $9+\min(2\ell,36)+\min(2\ell,84)+2\ell$ |

These follow by grouping complementary ranks in (4). The checker also tests
these expressions directly. For the complete numerical tables run
`python3 -B check.py --table`. The four columns give $m$, $\ell$, unordered
splits, and binary growth. Repeated blocks are independent witness families.

## Reproduction

Run from this directory. Verification works offline with Python 3 and the
specified local Lean and Mathlib installation. I used Python 3.12.3, Lean
4.33.1 and, for optional regeneration, GCC 13.3.0.

~~~bash
FC=~/lean/formal-conjectures bash verify.sh
~~~

This runs the following individual checks.

~~~bash
python3 -B check.py
python3 -B mutate.py
FC=~/lean/formal-conjectures bash lean/check.sh
~~~

* [check.py](check.py) uses only the Python standard library and imports
  no search code. A word lists example indices in increasing order along
  one coordinate. Symbols start at 0 and continue with a and b for indices
  10 and 11. The checker requires a permutation, inverts it to actual
  coordinate values $0,\ldots,m-1$, and evaluates all thresholds
  $-1,0,\ldots,m-1$ in both directions. These give all possible cuts
  because the coordinates are consecutive integers. It counts distinct
  label vectors by rank, then counts unordered splits independently by
  selecting the side containing point 0.
* [mutate.py](mutate.py) verifies the originals and requires rejection of
  omissions, malformed features and valid but repeated features wherever
  two features are available. Repetition must fail a rank count. It works
  on in-memory copies. All 38 negative controls were rejected.
* [lean/check.sh](lean/check.sh) builds eight local modules from source
  in a fresh directory, then checks the axiom reports for `Stump.theorem7`,
  `Stump.growth` and `Stump.exact_counts`. See the
  [definition and proof correspondence](lean/faithfulness.md).

Search replay is optional. Run `bash reproduce.sh`. It regenerates in a
temporary directory within the workspace, verifies the results, compares
the files, and cleans up. All generators run sequentially under
`systemd-run --user --scope -q -p MemoryMax=6G`. The search replay
requires a user systemd session and a C++17 compiler. Randomized search
can depend on the runtime and standard library. Here all files reproduced
byte for byte.

| Certificate | Format and construction |
|---|---|
| [matching.txt](certs/matching.txt) | Each line gives $m$, $\ell$, then $\ell$ orders. [generate.py](generate.py) solves the routing graph separately for each $\ell=1,\ldots,35$ at 8 and $1,\ldots,63$ at 9 by a Python blossom implementation. |
| [nested.txt](certs/nested.txt) | One order per line, 35 for 8 followed by 63 for 9. [nested.cpp](nested.cpp) uses direct permutation swaps and no graph matching. Every initial segment works. |
| [extra.txt](certs/extra.txt) | Same single-order format for $m=2,3,4,5,6,7,10,11,12$, in order, with block lengths in [CONJECTURES.md](CONJECTURES.md). [extra.py](extra.py) tries downward matchings and reuses the Python blossom routine for odd middle pairing. |

## Trust and limits

The real-feature split and binary-growth statements are kernel-checked
using only `propext`, `Classical.choice` and `Quot.sound`. The proof is
symbolic and needs no large finite decision procedure. The short general
label-count corollary is proved on paper. The explicit witnesses and their
additional prefix property are verified by standalone computation.

The stronger requirement of one list working for all feature counts is
verified here for $2\le m\le12$ through saturation. Its general version
is [conjectural](CONJECTURES.md). I draw no conclusion about the separate
ordinal-feature conjecture following Theorem 9. Prescribed ties constrain
which ranks can be realized together on each feature.

The [prior-work recheck](PRIOR_WORK.md) found no earlier public settlement.
Citation-list rate limits and indexing gaps prevent a definitive priority
claim. See also [NOTES.md](NOTES.md) and [ESCALATION.md](ESCALATION.md).
