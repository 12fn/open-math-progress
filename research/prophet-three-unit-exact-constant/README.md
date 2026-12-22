# Three choices against the realized prophet

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by **two** independent AI referees from a different vendor (Anthropic Claude). The [first](audit-opus/AUDIT.md) checked the finite ceiling and the upper half; the [second](audit-opus/AUDIT2.md) checked the lower half line by line. Plus a web prior-work audit. **Re-checked on our other machine** by a separate AI session with its own standard-library code. It re-ran the offer-by-offer recursion through all 5,118 offers in exact fractions (V/P = 0.68524884910484), recomputed ρ = 0.68523537308737325534… at 60 digits, and read the lower-bound proof through without finding an error. It found no counterexample in its own searches. **Not checked by any human:** the lower bound is a long paper argument and should get expert review.

**Problem, prior work and scope (20 December 2026).** This addresses [ORdős problem 59](https://ordos-problems.github.io/problems/kunit-prophet-onl-off-adversarial.html) (listed as open): "ONL(F,k) be the value of the best online policy in the worst arrival order, and let OFF(F,k)=E[∑_{j=1}^k V_(j)] be the expected sum of the largest k realized values". It is the realized top-k benchmark, not an ex-ante LP. Related results use other benchmarks: Jiang–Ma–Zhang's LP-relative 0.6741 at k = 3 and their k = 2 ceiling of 0.6269; static-threshold 0.630; Jiang's stock-based 0.6816. We found no earlier tight k = 3 constant against the realized top three. **The shape of the extremal instance is due to Jiang, Ma and Zhang:** sure offers, a random block and a rare jackpot, as in their two-choice construction ([arXiv:2107.02058, Proposition 1 and Appendix B.7](https://arxiv.org/pdf/2107.02058#page=57)). What is new is the three-choice version against the realized benchmark, its optimization, and the matching lower bound.

**What is proved.**
1. A finite 5,118-offer instance with 0.6852488491048 < V/P < 0.6852488491049. This is checked in Lean and by both referees' independent exact dynamic programs.
2. The infimum over all finite ordered lists of independent nonnegative integrable rewards, with the order fixed and known to the online player, is exactly ρ = 1/c* ≈ 0.685235373087373255. The upper half (inf ≤ ρ) is a rigorous limit argument. The lower half (V ≥ ρP) is a paper proof checked line by line by the second referee, with every numerical constant re-verified in interval arithmetic and no counterexample found by search. That referee notes expository gaps only (an unstated triangularity of the tie equations in §3, and two tight margins).

**Scope against ORdős 59.** The problem defines ONL as "the best online policy in the worst arrival order": a fixed worst-case order that the policy knows. That is exactly the model proved here, so "adversarial order" does not mean an unknown order chosen adaptively.

**Not established for general laws in hidden order.** For weighted Bernoullis in hidden order, the argument in the proof (see below) is short. The first referee rated it a sketch and it has not been tested numerically. Unpublished.

**DONE.** For the item 7 target “ONL/OFF < 0.6853 at k = 3” from the audit (unpublished note), the finite example has

```math
0.6852488491048 < V/P < 0.6852488491049 .
```

Here $V$ is the best online expected sum even with the specified order known and $P$ is the expected sum of the three largest realized values. Any guarantee against adversarial order must work on this order.

**Stronger result.** The [proof](proof.md) identifies the exact infimum $`\rho=1/c_*`$ by the unique zero in equation (1) and proves

```math
0.68523537308737325534163 < \rho < 0.68523537308737325534164 .
```

This holds for independent nonnegative integrable rewards with known ordered laws, including the restriction to weighted Bernoullis. For weighted Bernoullis the same sharp value holds when the order is hidden, the multiset of laws is known and identities are revealed on arrival. Section 3 spells out the nonanticipating adversary allowed in that result. The finite ratio above refers to the specified order.

## Exact question addressed

[ORdős 59, attributed to Will Ma](https://ordos-problems.github.io/problems/kunit-prophet-onl-off-adversarial.html), asks

> Determine the tight value of $\inf_F \mathrm{ONL}(F,k)/\mathrm{OFF}(F,k)$ for adversarial-order $k$-unit prophet inequalities when $k>1$, or prove nontrivial upper and lower bounds.

The result covers $k=3$. It does not address every $k>1$, an adversary who sees pending draws, or a matching lower bound for general laws in hidden order. The question is quoted from the problem listing. The [source paper](https://arxiv.org/pdf/2107.02058#page=19) uses the true prophet in Proposition 1 for two choices. Credit for the sure offers, random block and rare jackpot construction goes to Jiashuo Jiang, Will Ma and Jiawei Zhang. Their general sharp ratios use an LP benchmark. The scout (unpublished note) supplied the three-choice two-block lead. [Jiang's 0.6816](https://arxiv.org/pdf/2608.12073#page=4) is a continuous-time lower guarantee. No comparison here depends on transferring it. See the prior-work recheck (unpublished note) for related results and search limitations. I found no matching settlement.

## Witness

In order, present three sure offers of $B$, 2,758 offers of $A$, 2,356 offers of 1 and one offer of $10^6$. The middle two blocks have success probability $1/2048$ per offer, and the last offer has success probability $10^{-6}$. All draws are independent, with zero on failure. For $s=2047/2048$ take

```math
A=1-s^{2356},\qquad B=A-(2356/2048)s^{5113}.
```

The online marginals before the sure block are $1,A,B$. The prophet uses the realized top three. This choice of prices makes the early sure offers valuable to the prophet while leaving the online optimum unchanged.

## Verification

Run from this directory. Python checks use only the standard library. No heavy search is required.

```sh
python3 check_finite.py
python3 check_roots.py
python3 tangent.py
python3 mutate.py
export FC=~/lean/formal-conjectures
systemd-run --user --scope -q -p MemoryMax=6G ./lean/check.sh
systemd-run --user --scope -q -p MemoryMax=6G python3 mutate.py --lean
```

* [finite.json](finite.json) and [check_finite.py](check_finite.py) use integer binomial histograms and sort the realizations. The independent [Lean proof](lean/Prophet.lean) uses one offer at a time, proves optimality and attainability for deterministic decision trees and compares against an offline maximization on every history. It proves the strict ceiling and both finite interval endpoints with kernel arithmetic. [Faithfulness and environment](lean/faithfulness.md) describes the exact correspondence. The reports for the finite theorems use only propext, Classical.choice and Quot.sound or a subset.
* [roots.json](roots.json) and [check_roots.py](check_roots.py) isolate the maximizers at two rational test ratios and check all auxiliary estimates by rational interval arithmetic. [point.json](point.json) and [tangent.py](tangent.py) independently verify the enclosure by a quadratic bound and a positive exponential series. These are finite arithmetic checks supporting the paper argument.
* [mutate.py](mutate.py) requires success on the originals and rejection of a changed block size, each of two corrupted root brackets and a changed tangent point. With `--lean` it additionally runs the real Lean source and requires rejection of a false stronger ceiling submitted on standard input.
* Optional regeneration with `python3 search.py` overwrites finite.json and roots.json. This small Decimal search has no role in verification. The separate point.json is a rounded test point and needs no regeneration.

**Trust level.** The finite comparison has both kernel verification and independent integer verification. The sharp infimum is a mathematical proof with two rational calculations, without a full Lean formalization of the infinite argument or external review. The main additional steps are the sorting and extreme-price reduction, conditioning on the first jackpot success, the concentration estimates and the three-slot rounding argument. No claim of priority is made.

[Research log](NOTES.md) · [Conjectures](CONJECTURES.md) · [Escalation](ESCALATION.md)
