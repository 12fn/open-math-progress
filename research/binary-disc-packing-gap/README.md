# Hexagonal density throughout the binary-disc gap

> **Checking status (22 December 2026):** computer-assisted proof with exact interval arithmetic, not in Lean. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the main results and asked for corrections to the credit and the wording, all applied. On our other machine, a fresh session of the same model family as the author found no error: it proved the local inequality again with its own checker and no certificate, and its own enumeration gave the same 110 corona types. It did not check priority, or the neighbouring intervals taken from Fernique's paper. **No human expert has reviewed it.**

This proof, its search and its checker were produced by an AI system.

**Verdict — proved by a computer-assisted interval argument.** For every real
\[
        0.4532\le r\le 0.4917,
        \qquad \delta(r)=\delta_1=\frac{\pi}{\sqrt{12}}.
\]
Here \(\delta(r)\) is the supremum, over all interior-disjoint plane packings of discs of radii 1 and \(r\), of the limsup covered fraction of centred squares as their side tends to infinity. This closes the gap between the first two intervals of Fernique's Corollary 2. The paper's other gaps are not addressed. Every doubly periodic packing using both radii has strictly smaller density. For general packings a single replacement in a triangular lattice attains equality with both sizes present.

## Statement settled

[Fernique, Figure 13, p. 17](https://arxiv.org/pdf/2107.14079#page=17) states “The lower bound is indeed δ₁ over this whole interval” and “Our conjecture is that the lower bound is tight”. The interval in that caption is [0.4532, 0.4917]. The caption also says that tuning the parameters of the original method leaves no hope of reaching δ₁ on the whole interval. The proof here changes the form of the potentials: increasing and decreasing angles get different slopes, and mixed triangles get a term in the length of their small-small side. Combining the theorem with the two adjoining intervals of [Corollary 2](https://arxiv.org/pdf/2107.14079#page=4) gives equality throughout **[0.4445, 0.5145]**. Only that last combination invokes the earlier interval theorem.

## Proof and trust level

Read **proof.md** for the proof, including the reduction from arbitrary packings, treatment of multiple ties in the cell diagram, potentials, finite inequalities and verification algorithm. The new step assigns all tight deficits to small vertices and lets adjacent mixed triangles pay part of the cost of shrinking an all-small angle through their common side lengths. This avoids imposing one angular penalty across incompatible triangle types.

**High confidence, independently replayable, not formally verified.** The finite proof is a subdivision certificate checked by a standalone C++ program. The checker shares no code with the floating search, but the same AI run wrote both from the same formulas. Replay uses integer interval endpoints, integer-corrected roots and bounded rational series. It requires neither the original software nor the search code. Trust remains in the paper argument, its transcription into the checker, compiler and machine. A complete Lean 4 formalization was infeasible within the run, in particular the planar cell argument and kernel replay of millions of interval tests. There is no Lean proof and no human referee has checked it. A separate AI audit ([audit-opus/AUDIT.md](audit-opus/AUDIT.md)) re-proved the local inequality and the vertex sums with its own code and found no error.

## Reproduction

Use a C++20 compiler with signed 128-bit integers, such as GCC on 64-bit Linux. Python 3 with its standard library suffices for the tests and optional scripts. Run the commands together with the named files.

```sh
g++ -std=c++20 -O3 -Wall -Wextra check.cpp -o check
./check < certificate.txt
./check --outer < outer.txt
python3 mutate.py
```

Only the first two lines are needed for the theorem. The expected last line of the main replay is

```
PASS slabs 11 nodes 4889820 d 31663 v 2397014 x 16255
```

The three leaf labels mean derivative, direct value and exclusion. The outer diagnostic verifies two slope estimates discussed in CONJECTURES.md. The test suite first accepts the genuine data, then requires rejection of eight corrupted main certificates and one corrupted diagnostic. The displayed rejection messages are expected. All passed. I also ran the main check with undefined-behaviour detection.

```sh
g++ -std=c++20 -O2 -fsanitize=undefined -fno-sanitize-recover=all check.cpp -o check_ubsan
./check_ubsan < certificate.txt
```

Optional search reproduction uses GCC with libstdc++. It reproduced the certificate byte for byte here. Floating-point differences could change the tree, so always check any regenerated file.

```sh
python3 params.py > parameters.txt
g++ -std=c++20 -O3 search.cpp -o search
./search < parameters.txt > rebuilt.txt
cmp certificate.txt rebuilt.txt
./check < rebuilt.txt
```

The main certificate has SHA-256 digest `cc9d6a170683b6d508bce6ff6bb67e9f4f2a0ed13c8f0fc813e8e9269e3e37bf`. The digest is for file identification only.

## Scope and prior work

The argument builds on [Bédaride and Fernique](https://arxiv.org/abs/2002.07168) and [Fernique's paper](https://doi.org/10.1080/10586458.2022.2061651) and ancillary work. [Zhang and Cui](https://github.com/DelicateNorman/pc-90049/blob/main/proof.md) also use asymmetric slopes and caps in a separate endpoint argument near 0.646. The refreshed search found no earlier settlement of Figure 13. Citation coverage is incomplete, including rate limits on OpenAlex and GitHub. The [prior-work page](PRIOR_WORK.md) gives credits, links and limitations.

The proof does not determine the exact endpoints of the larger hexagonal component or classify all optimal nonperiodic packings. [CONJECTURES.md](CONJECTURES.md) describes those boundaries.
