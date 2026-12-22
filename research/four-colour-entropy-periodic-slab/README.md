# Four colours on the periodic three-layer slab

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026): the D7 and W7 certificates by brute-force summation over every symmetry class, and the width-nine moments by a separate sweep, all with independent exact-integer code. Not checked by any human.

**Prior work and verification (21 December 2026).** The main contribution is a **two-sided rigorous enclosure** of width 0.0021. (Beating the published lower bound of Shrock and Xu, 1.7845, is easy: plain transfer-matrix ratios already give 1.7909.) We found no later bounds for this geometry, though two of four citing works could not be confirmed. An independent [Opus referee](audit-opus/AUDIT.md) re-derived both bounding arguments and matched brute-force colouring counts and several eigenvalue brackets. Its own coarser rigorous enclosure, [1.791045, 1.803355], contains the stated interval. Unpublished.

**Verdict — DONE for the requested improvement and enclosure.** I obtain

```math
\boxed{1.7915007 < W(S_{3P},4) < 1.7936482}.
```

Equivalently the entropy per vertex, in natural units, satisfies
$`\log(1.7915007)<S_0/k_B<\log(1.7936482)`$.
Both endpoints are exact decimal rationals. The width of the interval for $`W`$ is $`0.0021475`$. The exact entropy remains undetermined.

## What was settled

The task in SHORTLIST.md, item 6 (unpublished note) is “Bound four-colour entropy on ℤ² × C₃”. The source itself gives a bound, without posing a named conjecture. In Robert Shrock and Yan Xu, [Phys. Rev. E 81, 031134 (2010)](https://doi.org/10.1103/PhysRevE.81.031134), [Table I, p. 7](https://arxiv.org/pdf/1001.1958#page=7), the exact row with spacing normalized is

> 4 2.34 2.34 2.33 2.13 2.07 2.04 2.06 1.9 1.78

The final column is $`W(S_{3P},q)_\ell`$, the lower bound in (2.13)–(2.14) and §VI. At $`q=4`$, its **unrounded** value lies strictly between 1.7844650 and 1.7844651. The new lower endpoint therefore improves the actual formula. The normalization and limits are those of (2.1), including the factor of three for the vertices of each triangle.

[proof.md](proof.md) gives the full paper argument and describes the finite verification. It proves the limit for both free and periodic planar boundaries, with no parity restriction on their diverging lengths. It uses a weighted trial vector to bound $`W^6`$ below by a ratio of width-nine and width-seven strip radii. The upper bound comes from an even trace in diagonal coordinates and a positive vector on seven unconstrained tiles.

## Verification and trust

**Computer-assisted proof with independent exact integer checks and partial Lean verification.** The search programs are outside the trusted calculation. The verifiers use nonnegative integer sums, ordinary integer comparisons and rational arithmetic. See §4 of the proof for indexing, multiplicities, storage bounds and the checked inequalities.

* [check_free.cpp](check_free.cpp) reads the small strip certificates and constructs the width-nine vector by an integer recipe. It tests every normalized component for widths 2, 5 and 7. The three exact width-nine moment pairs in [cert/moments](cert/moments) agreed with the separate endpoint-product implementation in [exact9.cpp](exact9.cpp).
* [check_diag.cpp](check_diag.cpp) expands the diagonal certificate, sums out the initial input tile and checks all 191,102,976 normalized outputs. The floating-point finder uses different conditioning and checks representatives during search.
* [check_numbers.py](check_numbers.py) checks strict endpoint roundings, the old formula comparison and integer size bounds. [mutate.py](mutate.py) halves a positive entry in each of four vector certificates separately and changes one moment numerator by one. All five corruptions were rejected at the intended checks. The mutations use disposable directories.
* [Lean](lean/Slab.lean) checks general transfer inequalities and limiting steps with explicit hypotheses, the alphabet, a direct width-two computation, the last large quotient comparison and numerical implications. It reported only the allowed axioms. [faithfulness.md](lean/faithfulness.md) maps the statements and identifies assumptions. The geometry, counting identities, spectral inputs, and large C++ calculations remain outside Lean. Trust includes the paper proof, the verifier sources, compiler, arithmetic implementation and runtime.

## Reproduction

Run from this directory on the supplied Linux system. The checks are offline. The wrapper uses `systemd-run --user --scope -q -p MemoryMax=6G`, CPUs 6–9 and four OpenMP threads. The finite checks need a C++17 compiler with OpenMP and unsigned 128-bit integers (tested with g++ 13.3), plus Python 3 with the standard library.

```sh
./scope.sh ./verify.sh
FC=~/lean/formal-conjectures ./scope.sh lean/run.sh lean/Slab.lean
```

The first command builds and runs both standalone checkers, the rational checks and the mutation suite. A successful run exits zero, including when all five expected rejection messages appear. To repeat a particular part after building, run one of the following.

```sh
./scope.sh ./check_free cert
./scope.sh ./check_diag cert
python3 check_numbers.py
./scope.sh python3 mutate.py
```

To repeat the discovery computation and the independent second width-nine computation, run

```sh
./scope.sh ./reproduce.sh
```

This builds [search.cpp](search.cpp), [diagonal.cpp](diagonal.cpp) and [exact9.cpp](exact9.cpp), regenerates the files in a new local `regen.*` directory and compares them byte for byte with [cert/](cert/). This passed here. Floating-point search output can depend on the platform. Only the integer tests are needed to verify the stored certificates. The optional exploratory weight grid is `./scope.sh python3 tune.py` after compiling `search`. Its estimates are unused in verification.

## Prior work and scope

The original slab bound is due to Shrock and Xu, drawing on the tube work of Salas and Shrock. The supplied scout already proposed an unweighted strip improvement. [PRIOR_WORK.md](PRIOR_WORK.md) records the fresh search and credits, including Lundow–Markström, the period-four objection in V3R1T4S #483 and Juan Hernandez's cubic-lattice work. I found no matching four-colour, fixed-period-three enclosure. The OpenAlex reverse list and the full Xu dissertation were unavailable, so priority remains unconfirmed. No bound for the full cubic lattice is inferred from this odd slab.

See also [NOTES.md](NOTES.md), [CONJECTURES.md](CONJECTURES.md) and [ESCALATION.md](ESCALATION.md).
