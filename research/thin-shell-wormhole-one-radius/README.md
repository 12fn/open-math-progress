# A short note: one radius the stability test cannot decide for thin-shell wormholes

**In plain English.** A thin-shell wormhole is a theoretical object: two regions of space are cut open and glued together along a thin spherical shell of matter. Is the shell stable when it is pushed slightly in or out? In 2018 Forghani, Mazharimousavi and Halilsoy studied shells that join two Schwarzschild regions with different masses. For one natural choice in the model they observed that at any radius some positive value of a response parameter β² makes the shell stable. We confirm this by proof, with one exception, a single radius when one side is flat space. **The result allows β² to be as large as needed, without any limit.** That matters: β is related to a speed of sound, and with a limit such as β² ≤ 1 the statement fails on a whole band of radii, not only at one.

> **Checking status (22 December 2026):** hand proof, with exact and numerical cross-checks. **Nothing is checked in Lean.** Written and self-checked by one AI agent (OpenAI's GPT-6.3 Astra), then checked by a separate AI referee (Anthropic's Claude), which derived the result again from the metric and evolved the shell in time with its own programs. The referee confirmed both claims and asked for four changes in wording, scope and credit, which are made here. **No human expert has reviewed it.**

> **Prior work: only the solver's own searches were done** (22 December 2026). There was no separate prior-work audit. The key mechanism and the formula for the critical radius are in the authors' own 2019 paper. We make no claim of priority.

**This is not a refutation.** For two positive masses the authors' observation holds at every radius. The note sharpens one sentence in the discussion of one figure.

## The source

S. D. Forghani, S. H. Mazharimousavi and M. Halilsoy, *Asymmetric thin-shell wormholes*, Eur. Phys. J. C 78, 469 (2018), [DOI 10.1140/epjc/s10052-018-5776-2](https://doi.org/10.1140/epjc/s10052-018-5776-2), p. 7, after equation (42):

> The most important notion here is that now, for any radial distance, there are always positive values that β² could adopt.

The masses are M > 0 and (1 + ε)M with ε ≥ −1, and ε = −1 means that one side is flat. The shell sits at radius a, outside both horizons. The pressure p depends on the density σ and on the radius. The two parameters are β² = ∂p/∂σ and γ = −∂p/∂a, and the choice (42) is γ = 1/(πa²) at equilibrium. We read "could adopt" as "some positive finite β² gives strict stability", that is, V″(a) > 0 for the potential V of the radial motion.

## Exact statement

**Theorem.** Allow any finite β² > 0, chosen separately at each equilibrium. With γ = 1/(πa²), some β² gives V″(a) > 0 at every radius outside the horizons and for every ε ≥ −1, except for the single pair

ε = −1, a = 9M/4.

There V″(a) = 0 for every β². The usual test then says nothing, neither stable nor unstable.

The proof rests on one formula. With u and v the square roots of 1 − 2m/a for the two masses,

(1/u + 1/v) a² V″(a) = 8 − H + 2β²D, where H = (u⁻³ + v⁻³ + 3u + 3v)/4 and D = (u + v)(1 − 3uv)/(2uv).

If D is not zero, a suitable β² makes the right side positive: a large one if D > 0, and a small one if D < 0, because then H < 8. If D = 0, only 8 − H is left. We show that it is positive except at u = 1/3, v = 1.

## With a limit on β²

- **Flat side (ε = −1).** For every radius with 2M < a < 9M/4, each stabilizing β² is larger than 5. So with β² ≤ 1 no value works on the whole band 2M < a ≤ 9M/4.
- **Equal masses.** With β² ≤ 1 no value works for 2M < a < 2.29M, approximately.

The exception is a single point only because β² is unlimited.

## The next order at the exceptional radius

Put x = (r − a)/a. What happens beyond V″ depends on how the choice (42) is continued to radii near a. The formula at the equilibrium alone does not fix this.

| Law near the shell | Leading term of V | At the critical β² |
|---|---|---|
| γ = 1/(πr²) at every nearby radius r | (2/3)(5 − β²) x³ | β² = 5: −(17/2) x⁴ |
| γ constant | (2/3)(6 − β²) x³ | β² = 6: −(19/3) x⁴ |

Neither law gives a local minimum of V. The critical values 5 and 6 belong to the chosen law, not to the wormhole. Other laws with the same β² and γ at equilibrium can change these terms. The cubic term assumes a pressure law with three continuous derivatives, the quartic term one with four. [PROOF.md](PROOF.md), §4, lists exactly which derivatives matter.

## What is ours and what is not

- **The authors, 2018:** the junction analysis, the choice (42) and the observation. Their conclusion that a larger γ favours stability is right.
- **The authors, 2019:** [*Discontinuity Problem in the Linear Stability Analysis of Thin-Shell Wormholes*](https://doi.org/10.1140/epjp/i2019-12771-2), Eur. Phys. J. Plus 134, 342 ([arXiv:1903.02035](https://arxiv.org/abs/1903.02035)). They find that the expression for β² divides by zero where σ + p = 0, and they give the critical radius for two positive masses. Put ε = −1 into their formula and it gives 9M/4. They also show that choosing γ suitably makes the numerator vanish as well. **At every radius tuned in this way, including their example a = 3m with equal masses, V″ = 0 for all β².** So the flat vertical line in the stability diagram is a feature of their recipe. They credit Victor Varela (2015) for earlier work with a pressure that depends on the radius.
- **Ours:** the choice (42) was not made for that purpose, and it meets the condition at exactly one point of the whole family. This needs the inequality H ≤ 8 for uv ≥ 1/3. The terms of third and fourth order, under the stated assumptions, are also ours. Both are short calculus.

## Check it yourself

```sh
sh check.sh        # a second, needs only Python 3
sh check.sh all    # also the referee's programs, under a minute, needs SymPy and mpmath
```

Set `PYTHON` to choose an interpreter.

| Program | What it does |
|---|---|
| [exact.py](exact.py) | The formula for V″ and the terms at the exceptional radius, in exact fractions ([exact.out](exact.out)) |
| [numerical.py](numerical.py) | Integrates the shell equations numerically and compares ([numerical.out](numerical.out)) |
| [audit/derive.py](audit/derive.py) (written by the referee, like all programs in `audit/`) | Derives the junction conditions, V″ and the general third- and fourth-order terms symbolically ([derive.out](audit/derive.out)) |
| [audit/family.py](audit/family.py) | A second proof of the inequality, 20,000 random cases without a failure, and the bands for β² ≤ 1 ([family.out](audit/family.out)) |
| [audit/dynamics.py](audit/dynamics.py) | Evolves the shell in time without using V ([dynamics.out](audit/dynamics.out)). In the last row of its first table V″ is zero up to rounding, so the predicted period printed there has no meaning |

**Referee fixes applied.** Both laws for γ are shown. The smoothness assumptions are exact. The effect of a limit on β² is stated at the top. The 2019 paper is credited for the vanishing of V″ at tuned radii.

## Not checked

- Prior work by anyone other than the solver. The solver searched arXiv, DataCite, Zenodo, zbMATH Open, INSPIRE and the web on 22 December 2026 and read the records of papers citing the two sources mostly by title and abstract.
- The figures of the papers. Both AI systems worked from the text.
- Real stability. The test covers small radial pushes only. It does not cover other shapes of disturbance or large motions, or whether any matter obeys such a pressure law.
- The random scans and the time evolution are numerical evidence, not proof.

## Use of AI

The proof, `exact.py` and `numerical.py` were written by an AI system (OpenAI's GPT-6.3 Astra). The programs in `audit/` were written by the AI referee (Anthropic's Claude). Another Claude agent applied the referee's fixes and wrote this page, which has not been refereed separately. The work was directed by Finnegan Norris. Please cite the 2018 and 2019 papers of Forghani, Mazharimousavi and Halilsoy.
