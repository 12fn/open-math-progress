# One pair of masses gives both a convex and a concave rectangular pentagon

**In plain English.** Put four bodies at the corners of a rectangle and a fifth on its axis of symmetry. For suitable masses the five bodies can turn together under gravity without changing shape. Can the same masses do this both with the fifth body outside the rectangle (a "house", which is convex) and with it inside (which is concave)? Alvarez-Ramírez, Lino Cornelio and Cors asked this and found one such pair of masses numerically, with both shapes. They also state, from their numerics, that there is only one. This page proves both: the pair exists, and it is the only one, up to scaling all the masses and turning the picture upside down.

> **Checking status (22 December 2026):** computer-assisted proof with exact integer intervals, **not in Lean**. Written and self-checked by one AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a blind AI referee that saw only the proof and its programs, and wrote its own interval checker before it opened them. Verdict: sound, with small fixes that are applied here. The referee was a separate session of the same AI model as the author, so shared blind spots are possible. A second AI referee from a different model family (Anthropic Claude) audited the proof and wrote its own interval verifier, which covers a larger region with unbounded masses and finds the same single solution. Verdict: sound. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): partly known.** The source already gives the intersection numerically, with both masses (2.103305, 5.593767) and both shapes, and states from its numerics that this pair is the only one. Not found elsewhere: a proof of existence, a proof that the mass pair is the only one over all positive masses, and a proof that both shapes are unique. The search of citing papers is incomplete, because OpenAlex refused the queries.

## Exact statement

Planar Newtonian problem. Mass 1 at (0, a), masses u at (±1, 0), masses v at (±1, −b), with b > 0. In the source's labels m₁ = 1, m₂ = m₃ = u and m₄ = m₅ = v.

**Theorem.** Among all 0 < u, v < ∞ there is exactly one ordered pair (u, v) that admits both a convex central configuration (a > 0) and a concave one (−b ≤ a ≤ 0). The two shapes may have different a and b. For this pair each of the two shapes is unique in its range.

| | value | error less than |
|---|---:|---:|
| u = m₂ = m₃ | 2.10330525262437355 | 10⁻¹⁷ |
| v = m₄ = m₅ | 5.59376648042346548 | 10⁻¹⁷ |

| shape | a | b |
|---|---:|---:|
| convex | 0.6902216837 | 1.7602236085 |
| concave | −0.4817930301 | 1.9143530629 |

The shapes are rounded here. [PROOF.md](PROOF.md) gives certified intervals. The orientation is fixed: the convex apex is above the row with masses u. Turned upside down, the swapped pair (5.5937…, 2.1033…) also works.

## What was already known

**M. Alvarez-Ramírez, J. Lino Cornelio and J. M. Cors**, [*Convex symmetric rectangular pentagon central configurations*](https://doi.org/10.1016/j.cnsns.2024.108250), Commun. Nonlinear Sci. Numer. Simul. 138 (2024) 108250, posed the question in §4 ([manuscript, p. 12](https://upcommons.upc.edu/server/api/core/bitstreams/63d448ce-2d38-4646-ac49-d759727c1488/content#page=12)):

> Are there positive masses m₂ and m₄ for which both concave and convex central configurations exist?

They answered it numerically on p. 13 and in Figs. 7–8: two curves cross once, at m₂ = 2.103305 and m₄ = 5.593767, they give both shapes, and they write (pp. 12–13) "Indeed, there is only one specific value of the masses". So existence and uniqueness are both theirs as numerical statements. Our work started from their values.

**New as far as we found:** only the proof, namely that the crossing exists, that the mass pair is the only one over all positive masses, and that each of the two shapes is unique.

**Two signs in the manuscript.** In the linked manuscript, the m₂ terms in rows f₃₄ and f₃₅ of the expanded system (3) have a minus sign where the defining system (2) gives a plus. We use (2). Section 1 of the proof has the details. We did not see the publisher's typeset version, and we do not suggest that this affects the authors' results.

## How the proof works

For each shape, two of the equations determine v − u and its ratio to v + u from the shape alone. So the masses can be eliminated, and the question becomes four equations for two shapes in a bounded box, although the masses themselves are unbounded. A Krawczyk test proves that a small cube contains exactly one solution. Bisection then deals with the whole box: 107,190 pieces, each either impossible or inside that cube.

## Check it yourself

Python 3.10 or later, standard library only. Run in this folder. Each takes a few seconds at most.

```sh
nice python3 -B proof.py | cmp - certificate.txt && echo same    # the proof
nice python3 -B stress.py | cmp - stress.txt && echo same        # numerical test only
```

- [proof.py](proof.py) runs the certificate with [intervals.py](intervals.py) (outward-rounded integer intervals in units of 10⁻³²) and [original.py](original.py) (all 10 acceleration components and all 10 pair equations for each shape, directly from the coordinates).
- [stress.py](stress.py) solves the raw force equations with 60 digits and shares no code with the proof.
- [certificate.txt](certificate.txt) and [stress.txt](stress.txt) are the recorded outputs.

Both commands were rerun from this folder on 22 December 2026 and reproduced the recorded outputs exactly.

**What the referees did.** The first rederived the reduction and repeated the whole search with its own interval code, once with the same splitting rule (the same 107,190 pieces) and once with a finer grid and another rule (59,351 pieces). It asked for the numerical test program to be supplied, for a clearer change of orientation, and for unrounded numbers in one table. All three are done. The second derived the equations again from the definition, wrote a verifier that shares no code or variables with ours, and started a million random searches, which all led to the same solution. Points the first recommends to a human reader: the use of the same labels in the two shapes, the equivalence near the square and near zero mass, and the translation of the Jacobian and the exclusion tests into code.

## Prior-work search, 22 December 2026

Two searches covered arXiv, zbMATH Open, MathWorld, Left to Solve, Zenodo and the open web, among others, for rectangular and house-shaped pentagon central configurations. Neither found an earlier proof. [Fernandes, Garcia, Mello and Ruiz dos Santos (2026)](https://doi.org/10.1007/s00033-026-02777-x) treat convex pentagons with three right angles, which is a different question.

**Gaps:** the search of citing papers is incomplete, because OpenAlex refused the queries. Crossref counts two citations of the source, and we could identify only one of them. We make no priority claim.

## What is open or not covered

- Matching only m₂ while m₄ may differ between the two shapes. We match **both** masses.
- Pentagons without the mirror symmetry.
- Stability of the two configurations.
- A Lean proof.

## Use of AI

The proof and the programs were written by an AI system (OpenAI's GPT-6.3 Astra), and this page was written by another (Anthropic's Claude), under the direction of Finnegan Norris, who takes responsibility for the content. Please cite Alvarez-Ramírez, Lino Cornelio and Cors for the question and the numerical solution.
