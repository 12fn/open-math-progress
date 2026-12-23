# Exact optimal square alignment marks at orders 14, 15 and 19

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED for Theorem 1.** The distances are 57, 66, 75, 94 and 116, and the upper bounds 58, 66, 75, 95 and 116 follow from the certificates. The quadratic forms were rebuilt in exact integers and positive definiteness was tested in floating point, with the smallest eigenvalues more than 1000 times the rounding allowance. Theorems 2 and 3 were not re-checked. Mathematics only; Lean and prior work were not re-checked there.


**Verdict.** All five printed distances are strictly improved. The new primary distances at orders 14, 15 and 19 are globally optimal, even allowing asymmetric marks.

**Headline, prior work and verification (audited 20 December 2026).** The main new content is **global optimality**: the best peak-sidelobe distances are exactly 66, 75 and 116 at orders 14, 15 and 19, and lie in 57–58 at order 13 and 94–95 at order 17. The comparison with [Michel's Table 1](https://arxiv.org/pdf/1609.04530#page=14) (52, 56, 62, 84, 96) is a low bar, since those values are not attained by the paper's own construction; we found no later improvements. In optics the same trade-off is studied as the design of two-dimensional zero reference codes, whose published tables we have not seen (see [prior work](PRIOR_WORK.md)). An independent [Opus referee](audit-opus/AUDIT.md) recomputed every distance from Michel's eq. (1) and rebuilt the upper-bound certificate check with its own exact-integer code. The optimality certificates are checked by program, not in Lean; only the witness distances are Lean-checked. Theorems 2 and 3 were not refereed in depth by that referee. A second AI reader (Claude) checked the page again on 23 December 2026: it recomputed the five distances, the upper bounds and the two mixture minima of Theorem 2 with its own exact programs, and went through the proof of Theorem 3 by hand. Its corrections are included. Not peer reviewed.

[View all five marks and their spectra](MARKS.md) · [Proof](proof.md) · [Certificates](certificates/) · [Verification log](checks.log) · [Prior work](PRIOR_WORK.md)

## Statement settled

Jerod Michel, [Experimental Constructions of Binary Matrices with Good Peak-Sidelobe Distances, arXiv:1609.04530v1, §6, problem 2, p. 14](https://arxiv.org/pdf/1609.04530#page=14), writes

> Find new ways of constructing square binary matrices with good aperiodic autocorrelation properties.

The criterion is due to [Skirlo, Lu and Soljačić, arXiv:1408.6915](https://arxiv.org/abs/1408.6915), who found the optimal square matrices up to order 7 by exhaustive search and gave two upper bounds in their section V. Michel's problem 1 on the same page asks for a tight general upper bound or an improvement of theirs. Our upper bounds 58, 66, 75, 95 and 116 speak to that problem at five orders only; the two bounds of Skirlo et al., combined and maximised over the number of ones, give 83, 96, 110, 140 and 174 there. The converse in Theorem 3 gives $`n^2/4+O(n^{4/3})`$ for all orders.

I use a quantitative version of the question. For each of the five unstarred orders in Table 1, construct a square 0/1 matrix with strictly greater peak–sidelobe distance than the printed value. Equation (1) counts overlap with a translated copy using zero padding. The distance is the weight minus the largest overlap at any nonzero shift. Each matrix is symmetric across its main diagonal.

| Grid | Printed | Weight | Max overlap | Distance | Gain | Unrestricted optimum |
|---|---:|---:|---:|---:|---:|---:|
|[13](certificates/13.grid)|52|100|43|**57**|5|57 or 58 (58 by the later page below)|
|[14](certificates/14.grid)|56|118|52|**66**|10|**66**|
|[15](certificates/15.grid)|62|132|57|**75**|13|**75**|
|[17](certificates/17.grid)|84|172|78|**94**|10|94 or 95|
|[19](certificates/19.grid)|96|211|95|**116**|20|**116**|

**Important qualification.** The table gives construction benchmarks. In fact the five printed numbers are incompatible with the one-pixel-border circulant-interior construction under (1). Counting runs on the diagonals gives an upper bound of $`4n-6`$ on that class. Also, the [displayed order-7 matrix](certificates/ex52.grid) in Example 5.2 scores 16, where the arXiv text gives 18. The proof of the improvements uses the numerical targets and equation (1) directly.

## Further results and limits

* At 13 and 17 the lower and upper bounds differ by one. Reaching 58 at 13 requires both unit-axis shift distances to equal 58. Reaching 95 at 17 permits total excess over 95 on the two axes of at most one. Explicit distributions on marks prove that no single weighted average of shift distances can exclude either larger endpoint. The value 58 at order 13 has since been attained ([square-alignment-mark-13](../square-alignment-mark-13/README.md)); whether 95 is attained at order 17 remains unresolved here.
* The [all-order construction](proof.md#a-construction-for-all-sufficiently-large-orders) gives a deterministic polynomial-time family of transpose-symmetric marks. The optimal distance exceeds $`n^2/4`$ by $`\Theta(n^{4/3})`$, both with and without transpose symmetry. The construction attains at least $`n^2/4+((3/2)^{1/3}/4)n^{4/3}-O(n\sqrt{\log n})`$. The exact coefficient remains open here. The asymptotic algorithm is separate from the five finite constructions.
* I make no claim of uniqueness or optimality under the secondary lexicographic histogram rule. [The prior-work review](PRIOR_WORK.md) found no superseding result for these orders. This does not establish publication priority. I compared to the requested arXiv text. The journal PDF could not be checked directly.

## Trust and replay

**High confidence, with distinct levels of verification.** The primary witness distances have Lean 4.33.1 kernel proofs and independent exact Python checks. The universal upper bounds and mixture results are computer-assisted proofs with two standalone integer calculations and paper proofs of the checking rules. The all-order and diagonal arguments are paper proofs. Only the finite witness distances and benchmark comparisons are formalised in Lean.

From the project root run the following command. Core 7 can be replaced by another allowed single core.

```sh
FC=~/lean/formal-conjectures systemd-run --user --scope -q -p MemoryMax=6G taskset -c 7 bash check.sh
```

The checks run offline with Python 3.10 or newer, Bash, standard utilities and the installed Lean toolchain. The final negative test deliberately emits a Lean error. The harness checks that it proves the corrupted equality false, then prints “All checks passed”. See [faithfulness.md](lean/faithfulness.md) for the correspondence to the paper. The axiom audit for each result lists only propext, Classical.choice and Quot.sound.

To isolate a check, use the corresponding line below inside the same scope.

```sh
python3 verify_grid.py
python3 -B print_marks.py | cmp - MARKS.md
python3 verify_bound.py
python3 verify_mix.py
python3 independent.py
python3 mutate.py
bash lean/check.sh
bash lean/mutate.sh
```

* The first checker counts ordered differences. The gallery gives every signed worst shift up to negation and all histogram counts.
* The bound checker reconstructs integer matrices and uses conservative Schur complements. The mixture checker averages ordered differences over square symmetries.
* The independent checker uses row bit operations, matches the Lean literals and gallery, and builds another matrix in 0/1 coordinates. It checks the exact residual of a factorization by diagonal dominance.
* The mutation suite flips grid bits, falsifies upper constants, violates parity and substitutes bad mixtures on temporary copies. It tests both implementations. The Lean mutation changes a pixel of Example 5.2.

The search programs have no role in accepting the proof. [Search instructions](search/README.md) give the optional full reconstruction. Floating-point computation is confined to discovery. [NOTES.md](NOTES.md), [CONJECTURES.md](CONJECTURES.md) and [ESCALATION.md](ESCALATION.md) record the development and remaining questions.

The [discovery replay](search/replay.log) reproduced all five grids, all five upper certificates and both mixtures byte for byte.
