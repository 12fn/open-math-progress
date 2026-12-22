# The limiting probability of choosing the largest uniform spacing

> **Checking status (22 December 2026):** paper proof. Lean checks the coupling, the information argument and the reduction to two probability estimates, but not those estimates or the limit. The values for n ≤ 14 are certified in exact rational arithmetic. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no gap in the proof and asked only for wording changes. We worked from the published abstract and have not read the full article. On our other machine, a fresh AI session that saw only the proof also found it sound. Its own exact program gave the same 14 values, and the Lean file was rebuilt there. **No human expert has reviewed it.**

**Verdict — proved for the model described in the abstract, reading it as the standard game in which the player knows $`n`$. The abstract does not say this explicitly.** Yi-Shen Lin, [Optimal rules for the sequential selection of uniform spacings](https://www.tandfonline.com/doi/abs/10.1080/17442508.2020.1755286), *Stochastics* 93 (2021), 479–512, writes in the abstract

> Moreover, we conjecture that the limiting optimal probability is the same as in the full-information best-choice problem.

Break the unit interval at $n-1$ independent uniform points, which gives $n$ spacings. The player knows $n$, observes each successive length exactly and must choose one on arrival without recall. Let $p_n$ be the largest probability of choosing the longest spacing and $v_n$ the corresponding value for $n$ independent uniforms. The first index wins a tie, which has probability zero. A player still active at the last observation must take it.

For $n\ge2$ and $B=2\log n$, the result is
```math
0<p_n-v_n\le\frac4n+\frac{2B}{n}\sum_{m=1}^{n-1}
\left(\frac1{\sqrt m}+\frac Bm\right),\qquad 0\le v_n-v\le1/n.
```
Thus **both limits equal $`v`$**, and
```math
0\le p_n-v\le\frac5n+\frac{4B}{\sqrt n}
+\frac{2B^2(1+\log n)}{n}
=O\left(\frac{\log n}{\sqrt n}\right).
```
The explicit bound is meant for the limit. It is larger than the trivial bound $1-v$ until $n$ is about $10^5$, so it gives no information at the values of $n$ tabulated below.

With $c>0$ determined by $`\int_0^c(e^s-1)\,ds/s=1`$,
```math
v=e^{-c}+(e^c-1-c)\int_c^\infty e^{-s}\,\frac{ds}{s},
\qquad 0.5801642<v<0.5801643.
```
The proof also gives $p_1=p_2=1$, $p_3=20/21$ and strict decrease from $n=2$ onward. It makes no claim about Lin's separate expected-length objective or sharpness of the rate.

## Why the comparison works

Splitting the remaining stick by a function of a fresh exponential draw makes the two observation histories recoverable from one another at every optional decision. The last independent draw affects who wins, even though it cannot affect whether the player reaches that draw. A separate hidden gamma total puts the spacings on the exponential scale. If the maximizing indices disagree, one winner's gap is no larger than its own score error. Conditioning on the losing scores controls the probability of this event. A second argument lets the spacing player simulate independent observations online with a privately sampled total.

**Trust level — high for the mathematical conclusion, partial machine verification.** The self-contained argument is in `proof.md`. Sections 1–4 prove the equality and rate without a finite computation or an external limit theorem. Section 5 derives an independent spacing dynamic program. Section 6 certifies the decimal and §7 proves strict comparisons. The Lean 4.33.1 development proves the equality of optional histories, stopping-rule transfer, value comparison, gap split, deterministic error inequalities and reduction to explicit marginal estimates. The distributional estimates and independent limit remain paper proofs. The formalization's scope is mapped in `faithfulness.md`.

## Checks and reproduction

Run the following commands from this folder. Python 3.9 or later with its standard library suffices for the mathematical checks.

```sh
python3 check.py certificate.json
python3 mutate.py
python3 -B generate.py > trial.json
cmp certificate.json trial.json
python3 check.py trial.json
```

The verifier imports no generator code. The spacing generator uses decimal quadrature and interpolation. The verifier uses exact rational piecewise polynomial integration and propagates a uniform loss bound for the proposed policies. The independent-game generator uses the decision-number sum, while the verifier integrates the binomial count law. The verifier also checks Taylor bounds for the limiting constant. All seven corruptions were rejected, including a value from an abandoned first-exceedance shortcut. That shortcut ignored changes in the remaining length and is excluded from the proof and certificate.

Certified values for $1\le n\le14$ round to the integers in `checked.txt` in units of $10^{-15}$. Selected rows follow.

| $n$ | $p_n$ | $v_n$ |
|---:|---:|---:|
| 2 | 1 | 0.750000000000000 |
| 3 | 0.952380952380952 | 0.684292512755988 |
| 6 | 0.866116895068386 | 0.628784117840805 |
| 10 | 0.806654360680987 | 0.608699366875841 |
| 14 | 0.771494218786962 | 0.600355641539708 |

For Lean set FC to a built checkout of formal-conjectures (Lean 4.33.1 with Mathlib), then run

```sh
bash lean/run.sh
```

The four printed dependency lists contain only `propext`, `Classical.choice` and `Quot.sound`. The Python checks are separate.

## Source access and prior work

I verified the quotation, the sequential observation of lengths and the no-recall rule in the published abstract. That the player knows $n$ is my reading of it. The forced last choice and the tie rule do not affect the optimal probability. **I could not read the full journal article, so I have not compared this model or these values with its body.** We found no arXiv version of the article, and publisher full-text endpoints returned 403. The theorem addresses exactly the probability question specified above.

**What was known.** Lin gives an optimal stopping rule for picking the largest spacing, a lower bound through the classical secretary problem, and the conjecture. We claim nothing new about the finite rule, and since we could not read the article we do not claim the finite table is new either. The value $v$ and the independent game are classical, from Gilbert and Mosteller onwards; see [Gnedin and Miretskiy](https://arxiv.org/abs/math/0510568) and [OEIS A242674](https://oeis.org/A242674). General limit theorems for best choice, such as [Faller and Rüschendorf](https://www.stochastik.uni-freiburg.de/de/emeriti/rueschendorf/contents/2015-artikel-approximative-solutions-of-optimal-stopping-and-selection-problems), assume independent observations, so they do not cover spacings, which share a fixed sum.

**What appears to be new** is the proof that the two limits agree, with the rate $O(\log n/\sqrt n)$. A search on 22 December 2026 found no earlier proof or claim. It covered arXiv, DataCite, Zenodo, Semantic Scholar, MathOverflow, OEIS and the public AI-mathematics boards. Four citation indexes list no papers citing Lin's article, but one citation query was refused. This is not a guarantee of priority.
