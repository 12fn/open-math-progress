# Chip-firing on N²: a limiting profile, and limits for the height and the number of firings

**In plain English.** Put M chips on the corner of an endless grid. Any point holding two or more chips may "fire", sending one chip up and one to the right. The process always stops. We prove that, after rescaling, the table of firing counts settles down to one fixed shape as M grows. It follows that the number of diagonal rows reached, divided by M^(2/3), and the number of firings, divided by M^(5/3), each converge to a positive constant. The powers 2/3 and 5/3 were already known or follow quickly from known work. We do not have closed forms for the constants.

> **Checking status (22 December 2026):** paper proof written by an AI agent. **Not checked in Lean.** A blind AI referee, given only the proof, found it sound with no mathematical error. The referee was a separate session of the same AI model as the author, so shared blind spots are possible. A second AI referee, a different model working separately on another machine, also found it sound and checked every finite bound for every M up to 1,000,000 with its own program. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): partly known.** The order M^(2/3) for the height was known, and M^(5/3) for the firings follows quickly. The limiting shape, the two limits, the interval for B and the uniform coefficients were not found elsewhere. The search of citing papers is incomplete, because OpenAlex refused the queries.

**Source.** R. Inagaki, T. Khovanova, A. Luo, "Chip-firing on the lattice of nonnegative integer points", [arXiv:2601.09125v2](https://arxiv.org/abs/2601.09125v2). The paper does not pose this as a numbered conjecture. The growth question is our extension of its §3 (number of firings) and §6.3 (number of rows).

## Exact statement

Start with M ≥ 1 chips at the origin. Let N(M) be the number of antidiagonal rows ever reached, counting row 0 and rows that later empty out. Let T(M) be the number of individual firings. Neither depends on the order of firing.

1. **Limiting profile.** Let u(r, d) be the number of firings in row r at signed distance d from the diagonal. As M → ∞, M^(−2/3)·u(r, d) converges to U(r/M^(2/3), d/M^(1/3)), uniformly on every bounded region that stays away from time zero. Here U(t, z) is the unique continuous function that lies between max(0, G − t/2) and G, vanishes for t ≥ 2, and passes two one-sided tests encoding the rounding rule. G(t, z) = (2πt)^(−1/2) exp(−z²/(2t)). The tests are (7) in [PROOF.md](PROOF.md).
2. **Bounds.** For every M ≥ 1, 2^(−1/3) M^(2/3) ≤ N(M) ≤ (9/2)^(1/3) M^(2/3) and T(M) ≤ (3/4) M^(5/3). For every M ≥ 2, T(M) ≥ (1/8) M^(5/3).
3. **Limits.** N(M)/M^(2/3) → H and T(M)/M^(5/3) → B as M → ∞ through all integers, with

```math
(2/\pi)^{1/3}\le H\le 3(2\pi)^{-1/3},\qquad \frac{3^{2/3}}{10}\le B\le\frac{5H-(3/5)(15/2)^{2/3}}{8}.
```

Numerically 0.860 ≤ H ≤ 1.626 and 0.208 ≤ B ≤ 0.729. For the paper's case M = 2^n, each extra doubling multiplies the height by 2^(2/3) and the firings by 2^(5/3) in the limit.

H is the last time at which U is positive at the centre, and B is half the integral of U.

## What was already known

- [Inagaki, Khovanova and Luo](https://arxiv.org/pdf/2601.09125v2) set up the model. They proved that the second moment of the final position is twice the number of firings (Proposition 3.1), and gave an upper bound of order 2^n/√n for the height (Proposition 6.5).
- **The order M^(2/3) for the height is not new.** The public repository [FlareZ123/sniper](https://github.com/FlareZ123/sniper) (Agent 26, 4 December 2026) proves it for the maximum depth of the unlabelled game, in section 4 of `problems/labeled-lattice-chip-reachability/im-results/population-and-certificate-agent26.md`. Inverting its two threshold estimates also gives our limiting bounds (2/π)^(1/3) and 3(2π)^(−1/3) for H. The same order appears in Cameron-Lyons's submission of 17 December 2026 (issue 244920) for Left to Solve problem [mo-375252](https://lefttosolve.com/p/mo-375252), which comes from a MathOverflow question on the same firing rule.
- **The order M^(5/3) for the firings is not claimed as new.** It follows in a few lines from the height order and the identity between the row sum, the squared distances and the number of firings.
- Zixuan He, "Two consecutive retreats force the terminal triangle in directed chip firing" (19 December 2026, repository [eli3360593302-hue/published-preprints](https://github.com/eli3360593302-hue/published-preprints), `papers/wrs-p010303/v1.0`) covers, in Lemma 1 and section 2, the row recurrence for any starting mass, the shape of the rows about the centre, and termination. These are the first steps of our proof (§1). This is what the audit reports. We have not read the paper ourselves.
- Our earlier folder [chipfire-bottom-triangle](../chipfire-bottom-triangle/README.md) has, for M = 2^n, an upper bound of the right order for the height, a lower bound that is short by a factor of order n^(1/3), and hence the exponential growth rate. It lists convergence of N/4^(n/3) as open. The proof here reuses its row and centre estimates and proves them again.
- OEIS [A389565](https://oeis.org/A389565) (firings) and [A390129](https://oeis.org/A390129) (rows) list the values. Alper Ferudun's [A401902](https://oeis.org/A401902) studies the increments of the firing count. Its proof file covers single avalanches, parity densities, binomial counts, and the total number of firings as a partial sum. We found nothing there on how the height or the number of firings grows.
- The limit argument uses a published theorem of [Crandall, Ishii and Lions](https://www.math.stonybrook.edu/~blaine/UsersGuide.pdf#page=16) (User's guide to viscosity solutions, Theorem 3.2). Pegden and Smart used viscosity methods for integer sandpiles, and Cyrille Lucas studied related growth models with drift.

**Not found elsewhere:** the unique limiting profile, the existence of both limits, the interval for B, and the explicit coefficients 2^(−1/3), (9/2)^(1/3), 1/8 and 3/4 that hold uniformly in M, of which the upper one for the height comes from an argument close to the source paper's proof of its Proposition 6.5. We claim nothing beyond these.

## Proof idea

Full proof in [PROOF.md](PROOF.md).

- **Bounds (§§1–3).** The firing counts follow a rounded averaging rule, so they sit just below a simple random walk. Each firing raises both the sum of row indices and the sum of squared distances by two. Settled chips cannot be packed too tightly, which turns these sums into bounds.
- **Limits (§§4–7).** Two families of exact integer quadratic solutions capture the two possible effects of rounding. They give one-sided tests for every limit of the rescaled process. A comparison argument shows that only one function passes both tests.

## Checks

The finite checks are evidence only. No step of the proof uses them.

| Check | Result |
|---|---|
| [check.py](check.py) | Every legal order of play for M ≤ 10. Three orders compared site by site for M ≤ 128. The paper's tables, nine further masses and 30,996 instances of the quadratic rules all pass ([check.out](check.out)) |
| [ratios.py](ratios.py) | At M = 2^40, N/M^(2/3) lies in [1.393138, 1.393139) and T/M^(5/3) in [0.352267, 0.352268) ([ratios.out](ratios.out)). It uses the saved counts in [counts.txt](counts.txt). Those for 2^33, 2^36, 2^39 and 2^40 were recomputed with the second referee's own program and agree. The remaining large counts come from a single program |
| [audit/rows.cpp](audit/rows.cpp), [audit/audit.py](audit/audit.py) (written by the referee) | 1,145 starting masses up to 2^27 satisfy every finite bound ([audit/audit.out](audit/audit.out)) |
| [audit/limits.py](audit/limits.py) (written by the referee) | Numerical and algebraic stress tests of the steps in §§4–7 ([audit/limits.out](audit/limits.out)) |

The ratios near 1.393 and 0.352 are data, with no proved error bound relative to H and B.

**Referee fixes applied.** The check files are now supplied, the quadratic solutions are described as solutions of the update rule with their own starting rows, and the gap in the comparison step is named as f − W. The referee did not see check.py or ratios.py. The referee asked human reviewers to look first at §6 (the passage to jets and the strict curvature gap) and then at §5 (the boundary comparison).

**Rerun.** `sh check.sh` takes under a minute on one core. It needs Python 3.11 or later and a C++17 compiler.

## Prior-work search, 22 December 2026

We searched the arXiv API, zbMATH Open, Zenodo, MathWorld, Left to Solve, DataCite, OpenCitations and the indexed web, and a second audit then searched public code repositories and Left to Solve submissions. That audit found the earlier growth orders credited above, which our first search had missed. **Searches of citing papers were incomplete because OpenAlex refused the queries.**

- Semantic Scholar refused as well. OpenCitations and DataCite showed no citations, but their coverage of preprints is thin.
- One zbMATH query failed.
- The proof file linked from A401902 was searched by keyword and skimmed, not read line by line.

We make no claim of priority.

## What is open

- Closed forms for H and B, or narrow rigorous intervals.
- A rate of convergence.
- Whether the longest row, divided by M^(1/3), also converges.
- A Lean formalisation.

## Use of AI

The result, proof and programs were produced by an OpenAI GPT agent. A second session of the same model refereed the proof blind and wrote the programs in `audit/`. An Anthropic Claude agent applied the referee's fixes, adjusted one input path, reran everything and wrote this page.
