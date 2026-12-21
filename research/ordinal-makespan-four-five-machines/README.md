# Exact ordinal makespan ratios on four and five machines

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) with its own exact-rational checks, plus a web prior-work audit. **Re-checked on our other machine** by a separate AI session. It verified the lower bound with its own integer program over job counts and rebuilt the Lean proof clean. Its falsification search for counterexamples to the upper bound found none (worst ratios 1.440663 against 49/34 ≈ 1.441176, and 1.458229 against 73/50). The upper bound itself rests on the Lean proof. The paper-only corollaries (known n, distinct sizes) were not checked there. Not checked by any human.

**Prior work and verification (20 December 2026).** The problem is from [Liu, Sidney and van Vliet (1996)](https://repub.eur.nl/pub/71567/1-s2.0-0167637795000585-main.pdf). The previous intervals are due to them and to [Epstein (arXiv:2210.07639)](https://arxiv.org/abs/2210.07639). For five machines, the general test of [Feige and Huang (arXiv:2211.13951, §§3.2 and 3.6)](https://arxiv.org/abs/2211.13951) already yields the upper bound **19/13**, so the comparison interval there is [155/107, 19/13]. The new upper bound 73/50 improves it by 1/650, and the matching lower bound is new. We found no exact value for four or five machines. An independent [Opus referee](audit-opus/AUDIT.md) checked the upper bound for every number of jobs (a load identity handles the tail exactly). It rebuilt every lower-bound test from the prose with its own exact-rational code: the tests contradict exactly at 49/34 and 73/50, no test is redundant, and the contradiction disappears if the ratio is raised by 10⁻⁶. It also rebuilt the Lean proof (standard axioms only). The variants in which the algorithm knows n, or the sizes are distinct, are paper proofs only. Unpublished.

**Verdict — DONE.** Both gaps close. A deterministic assignment depending only on decreasing rank attains each factor, and every assignment has worst-case ratio at least that factor.

| Identical machines | Previous published interval | Exact optimum |
|---|---|---|
| 4 | [23/16, 101/70] | **49/34** ≈ 1.44117647 |
| 5 | [155/107, 3/2] | **73/50** = 1.46 |

Read the [proof](proof.md) for the schedules, adversarial packings and infinite arguments, and the [formalization map](lean/faithfulness.md) for the precise theorem statements and conventions.

## Exact question and scope

Shortlist item 1 (unpublished note) asks, “Determine the best deterministic competitive ratio when only the decreasing job ranks are visible.” The fixed counts here are four and five. The source problem in [Liu, Sidney and van Vliet, §5, pp. 231–232](https://repub.eur.nl/pub/71567/1-s2.0-0167637795000585-main.pdf#page=9) is broader.

> The authors would propose as an open problem to find a "generic" algorithm which achieves the best possible worst case performance ratio for each m.

We settle the two indicated cases. In [Epstein, arXiv:2210.07639, §1](https://arxiv.org/pdf/2210.07639#page=1), “A one-solution algorithm is an algorithm that maintains a single solution.” We use that standard model and the one-solution comparison of §5. The [later introduction](https://link.springer.com/article/10.1007/s10100-025-00968-x) gives the numerical gaps, including “For m=5, the known lower bound and known upper bound are 1.448598 and 1.5, respectively”. The paper reports bounds rather than stating a conjectured exact value.

For each fixed m, minimize over **one word of machine labels** the supremum, over all nonzero finite nonincreasing nonnegative real lists, of its maximum load divided by optimal offline maximum load. The word sees neither sizes nor tie information. There is no limit on jobs per machine. The lower bounds use only tests of length at most 60,000 and survive padding to a common announced length. No claim is made for two parallel schedules, changing machine counts, recourse, randomization or a stronger chore-share benchmark.

## Proof and credit

* At four, rank 11 forces a third pick for machine 2. Counts at 35 and 69 then force two milestones on machine 1. A single packing tests both and gives exactly 49/34.
* At five, a unit followed by nine jobs of size 6/35 and seventeen of size 5/35 leaves 1/35 free. Two ways of filling that space force the lower bound through rank 106. The matching schedule relies on a packing inequality at ranks 1, 10, 19 and 27.
* Credit Liu, Sidney and van Vliet for the original bounds and construction method, and **Leah Epstein** for the [155/107 lower bound and preceding fraction argument](https://arxiv.org/pdf/2210.07639#page=16). [Feige and Huang, §3.4](https://arxiv.org/pdf/2211.13951#page=26) give the integral covering approach and the rank-11 obstruction. The scout had already suggested 49/34 as an upper endpoint and highlighted 35 and 69. These leads are acknowledged in [PRIOR.md](PRIOR.md).
* The [repeat prior-work search](PRIOR.md) found no earlier settlement. This conclusion is provisional. In particular direct OEIS access failed, indexed searches were available, and some AI-math feeds and reverse-citation services limited access.

## Reproduce

Run from this directory. Python 3.12 was used, with only the standard library. No network or solver is needed.

```bash
python3 check.py
python3 mutate.py
```

The standalone checker reads [cert4.json](cert4.json) and [cert5.json](cert5.json) and imports no generation code. The positive checks should report contradictions at ranks 69 and 60000 respectively and pass both directions. The eight negative tests must all be rejected. For each machine count they introduce excessive picks, an overloaded offline bin, a smaller but still packable test, and a missing final instance. Only in-memory copies are mutated.

Each certificate has a finite prefix word and a dictionary of normalized instances. A row is a common denominator followed by blocks of the form [size numerator, vector of offline job counts]. The vector sum is the block length. Jobs in unlisted trailing positions are zero. The verifier checks each packing, takes differences of successive sizes and derives an integer bound on a nonnegative weighted sum of prefix counts for any putatively better schedule. It propagates bounds using monotonicity and the fact that counts at rank k sum to k. It accepts a lower bound only upon contradiction. Its deduction order may differ from the hand proof. For the upper bound it checks a word covering the exceptional ranks and one full residue range. Section 2 of the proof establishes the infinite extension and the load implications.

To regenerate both JSON files deterministically, run the following optional commands. The generator also provides the infinite Python iterator `construct.ranks(m)` with one-based machine labels.

```bash
python3 construct.py
python3 check.py
python3 mutate.py
```

For the full Lean 4.33.1 and Mathlib verification use the supplied formal-conjectures installation. Only its toolchain and built libraries are used. The script checks agreement between the JSON translation and Result.lean, rebuilds each local dependency and checks the final source. All build outputs are in lean/.

```bash
export FC=~/lean/formal-conjectures
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 bash lean/check.sh
```

To regenerate the explicit theorem applications after rebuilding the certificates, use `python3 lean/translate.py > lean/Result.lean` before the Lean command. The translation is unnecessary to trust the proof. After compiling dependencies, `bash lean/run.sh lean/Result.lean` checks the supplied source on its own.

## Trust and limits

**Kernel-checked exact optima, a paper proof and an independent integer verifier.** The final Lean theorems `OrdinalSched.optimal4` and `OrdinalSched.optimal5` are least-element statements using ordinary job assignments and real processing times. Each axiom report lists only `propext`, `Classical.choice`, `Quot.sound`. Finite coverage is checked in Lean by kernel reduction and a linear tail estimate, independently of the Python residue check. The lower bounds use explicit offline count vectors checked in Lean, then integer arithmetic. No floating-point decision or external optimization result is trusted.

The announced-length and distinct-positive-size extensions are paper corollaries. No minimum obstruction length is asserted. The all-machine-count question remains outside this result. See [notes](NOTES.md), [conjectures](CONJECTURES.md) and [assessment](ESCALATION.md).
