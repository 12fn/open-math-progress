# Self-testing for the 39 four-party Werner–Wolf orbits

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) that reproduced every row with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI session: orbits rebuilt from the symmetries, a full 5-torus search on every row (floating point) matching all 39 verdicts and the 24,608 / 24,352 counts, and the proof read. Miller–Shi's text and the modular determinants were not re-checked there. Not checked by any human.

**What is new, and prior work (21 December 2026).** This is a **complete self-testing classification of all 39** four-party Werner–Wolf correlation-inequality orbits, using [Miller and Shi's criteria (arXiv:1207.1819)](https://arxiv.org/abs/1207.1819). We checked against the text that their Proposition 2 is an "if and only if" for self-testing and Proposition 3 an "if and only if" for second-order robust self-testing, with condition (C) the nondegenerate Hessian. Prior work:
- **Orbit 6014 is Mermin's (MABK) inequality**, whose self-testing is long known: [Kaniewski 2017](https://arxiv.org/abs/1702.06845), [Panwar–Pandya–Wieśniak 2023](https://www.nature.com/articles/s41534-023-00735-3), [Murta–Baccari](https://arxiv.org/abs/2305.10587) and robustness work by [Pál–Vértesi–Navascués](https://arxiv.org/abs/1407.5911) and others.
- **Orbit 1** was optimized by [Liang et al.](https://arxiv.org/abs/1411.7385).
- **The non-self-testing of the six factorizable orbits** (marked "f" by Werner and Wolf) follows from known factorizations.

New here are the remaining cases and the full classification: 15 exact qubit self-tests, 14 of them second-order robust, with orbit 383 exact but **not** second-order robust (its Hessian is singular, of rank 4), and 24 non-self-tests.

**Verification.** An independent [Opus referee](audit-opus/AUDIT.md) redid the orbit enumeration and ran a 3,000-start search on every row. It confirmed the maximum sets: exactly two isolated maxima of rank 5 for the robust rows; for row 383 a quartic-flat maximum at ±(π/2)(1,1,1,1); and, for the failing rows, angles at 0 or π, inequivalent maximum pairs, or positive-dimensional maximum sets. It recounted 24,608 exact and 24,352 robust sign words. The modular determinant certificates were replayed rather than re-derived. Unpublished.

**15 exact qubit self-tests, of which 14 are second-order robust.** The only exact but nonrobust orbit is **383**.

| Exact | Second-order robust | Original orbit minima |
|---|---|---|
| Yes | Yes | 1, 7, 22, 23, 278, 279, 280, 283, 286, 287, 318, 319, 360, 6014 |
| Yes | No | 383 |
| No | No | 0, 3, 6, 15, 24, 25, 27, 30, 60, 105, 281, 282, 300, 301, 303, 317, 363, 367, 831, 854, 857, 874, 1632, 1647 |

These are the [Werner–Wolf Appendix 2](https://arxiv.org/pdf/quant-ph/0102024#page=10) indices, with the criteria of [Miller–Shi, Propositions 2–3](https://arxiv.org/pdf/1207.1819#page=3). Across all 65,536 sign words, 24,608 are exact self-tests and 24,352 are second-order robust.

The [proof](proof.md) gives exact certificates for both decisions. In row 383 the full Hessian has rank four. The two maxima are $\pm\frac\pi2(1,1,1,1,1)$. Moving from either by $h(0,1,1,1,-1)$ gives the exact score loss $(1-\cos h)^2(2+\cos h)$. A symmetric-slice argument proves isolation in all directions, and [§7](proof.md#7-the-flat-direction-in-physical-coordinates) proves the sharp fourth-root distance bound in angle space. Row 24 has the same projective maximum structure but puts a coordinate axis in a physical slot. Similarly only row 318 passes among 300, 317 and 318.

## Separate criteria

The [supplement](geometry.md) completes the maximum counts and ranks even for the excluded rows. “Nonreal” means there exists a maximum with all four physical phases nonreal. The count is for the full five angles modulo $2\pi$, before identifying the two opposite maxima. For continuous sets we give their dimension. The rank is for the full five-by-five Hessian at **every** maximum.

| Original orbit minima | Nonreal | Maximum set | Rank |
|---|---|---|---:|
|1, 7, 22, 23, 278, 279, 280, 283, 286, 287, 318, 319, 360, 6014|Yes|2 points|5|
|383|Yes|2 points|4|
|24|No|2 points|4|
|300, 317|No|2 points|5|
|25, 27, 30, 281, 282, 303, 363, 367, 854|Yes|4 points|5|
|874|No|4 points|5|
|3, 6, 301, 831, 1647|Yes|Dimension 1|4|
|15, 60, 105, 857, 1632|Yes|Dimension 2|3|
|0|Yes|Dimension 4|1|

## Verification

Run `sh base/run.sh python -B verify.py` here to replay [the verifier](verify.py), including the [base value certificates](base/proof.md) and [extra rank checks](hilbert.py). Run `sh base/run.sh python -B walsh.py` to check the printed tables and the score, gradient and Hessian at one witness per row directly in Walsh coordinates. The optional `sh base/run.sh python -B stabilizers.py` checks all signed five-slot stabilizers.

This is a paper proof with certified finite computations in standard-library Python. No Lean formalization is claimed. See PRIOR.md (unpublished note) for the prior-work screen and limitations.
