# Weighted Bernoulli rewards are extremal at every capacity

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude), plus a web prior-work audit. **Re-checked on our other machine** by a separate AI session with its own code: it ran 1,400 random general lists in exact rationals and 445 gradient searches with nothing below ρ_k, re-derived §§1, 2, 4–8 and 10, reran the finite range k = 4 to 100,000 independently, and confirmed the k = 4, 5 Stein constants in interval arithmetic. **Not checked by any human. Expert review is needed before this is relied on.**

**What this claims, and its scope (21 December 2026). Read this first.** For every capacity k, weighted Bernoulli rewards are extremal. The infimum r_k over **all** finite lists of independent nonnegative integrable rewards in known fixed order, of (optimal online value with at most k picks)/(expected sum of the k largest realized rewards), equals the weighted-Bernoulli constant ρ_k given by our [one-Poisson formula](../prophet-one-poisson-reduction-all-k/README.md). This **settles [ORdős problem 59](https://ordos-problems.github.io/problems/kunit-prophet-onl-off-adversarial.html) in the known-order reading.** The problem defines ONL as "the best online policy in the worst arrival order" without saying whether the policy knows the order:
- **if the policy knows the order,** r_k = ρ_k is the answer;
- **if it does not,** this gives only the upper bound ratio ≤ ρ_k, and that case remains open.

The benchmark is the realized offline top-k sum, as the problem states.

**Prior work.**
- **[Jiang, Ma and Zhang](https://arxiv.org/abs/2205.00588)** give an exact general optimization reformulation (*Tightness without Counterexamples*).
- **The same authors** use weighted-Bernoulli hard instances and a two-unit upper bound ([arXiv:2107.02058](https://arxiv.org/abs/2107.02058)).
- **Jiang ([arXiv:2608.12073](https://arxiv.org/abs/2608.12073))** reports closely matching numerical values in a Poisson model.
- **Disclosure:** a Zenodo record titled *Sharp prophet inequalities for Bernoulli and Poisson arrivals* (DOI 10.5281/zenodo.24330777) has been withdrawn, and its text could not be inspected.

We found no all-k proof of weighted-Bernoulli extremality.

**Verification.**
- **The old warning:** unrestricted capped count laws do go below ρ_k, but they cannot arise from real reward sequences. At every threshold, the count above it is a sum of independent indicators and so ultra-log-concave.
- **The key per-trial inequality (16):** holds numerically for k = 3–12 and fails at k = 2, which the proof does not use.
- **Searches:** general multi-point searches by both checkers never went below ρ_k.
- **Lean:** covers the algebra and the comparison argument only. The analysis is a paper proof, and the finite range k = 4–99,999 rests on a computer check, reproduced independently.

Unpublished.

**DONE under [TARGET.md](TARGET.md).** For every integer $k\ge1$,
\[
                         \boxed{r_k=\rho_k}.
\]
The list may have any finite length and any independent nonnegative integrable laws in known fixed order. The online policy decides irrevocably on each offer as it arrives and may accept at most $k$ in total. The denominator is the expected sum of the $k$ largest **realized** rewards, required positive. The equality concerns infima. The construction approaching the shared value uses independent weighted Bernoullis.

## Evaluating the answer

Put $d(t)=\mathbb E(k-\operatorname{Pois}(t))^+$ and $F(t)=\Pr(\operatorname{Pois}(t)<k)$. For $C>1$ start with $v_0=d$ and use
\[
 v_m(t)=\int_0^\infty e^{-s}[v_{m-1}(t+s)+F(t+s)-C]^+\,ds .
\]
There is a unique $C>1$ with $v_{k-1}(0)=C-1$. The answer is $1/C$. This is the [supplied scalar formula](base/proof.md) on the full model. For example $r_1=1/2$ and
\[
 0.7215743822841827184753380<r_4<0.7215743822841827184753381.
\]
The [supplied certificates](base/thresholds.json) now give width $10^{-60}$ for $r_k$ at $k=2,\ldots,12,16,20,25,32$.

## Main comparison

[The proof](proof.md) §§1–2 reduce arbitrary laws to rows supported on continuation marginals. At a fixed price threshold retain the sum of past exceedance probabilities $t$ and their sum of squares. Section 4 gives an explicit Poisson deficit bound. Its error $b=\lambda\sum p_i^2$ is credited once at a positive-state stop of the Poisson continuation.

The key inequality in §7 shows that updating $(t,b)$ to $(t+p,b+\lambda p^2)$ and decrementing the state with probability $p$ cannot improve that continuation. Section 6 proves the slope bound needed at a deadline. For the actual row, the state decrement occurs on the lower-price fraction of an interval. That fraction pays at least the average cost of decrementing, by §5. This proves the lower bound for every row array, including mutually exclusive prices.

For $k\ge4$ the proof gives the root and limiting construction directly. At two and three places it uses the supplied Bernoulli theorem and the small-capacity splitting comparison. Section 3 gives a separate equivalent conditional selection test.

## Verification and scope

From here with Python 3.10+ and the supplied Lean 4.33.1 environment, all four commands passed.

```sh
./run python3 verify.py
export FC="$HOME/lean/formal-conjectures"
./run ./lean/check.sh
./run python3 crosscheck.py
./run python3 base/certify.py base/thresholds.json
```

* [verify.py](verify.py) is part of the proof. It uses exact arithmetic, including directed integer rounding for Poisson probabilities. The 174 stopping grids certify scalar estimates for all $4\le k<100000$. Section 8 proves the unbounded range analytically with just two test times. The grids apply to constants only. There is no cutoff on list lengths, supports or row probabilities.
* [Lean](lean/Barrier.lean) checks the differential comparison on a continuation interval, a stopping-region interpolation, the squared positive-part estimate, the trial comparison from the analytic data, and the weighted promotion inequality. All five printed theorems use only the standard axioms. See [formal scope](lean/README.md). The full result is a paper proof with certified computation and partial formalization. It has not received independent external review.
* [crosscheck.py](crosscheck.py) separately evaluates the stopping grids by direct floating-point summation. All extended margins were positive. It also tests 108 rational arrays by explicit histories. These diagnostics are supplementary. The last command rechecks the supplied sharp intervals.

See prior-work limitations (unpublished note), [patterns and failed approaches](CONJECTURES.md), [checkpoint](CHECKPOINT.md) and [status](ESCALATION.md).
