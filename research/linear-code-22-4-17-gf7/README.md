# Exact answer for linear codes of dimension four over GF(7)

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026): CONFIRMED, computer-assisted.** On our second machine an independent agent re-ran both verifiers (all six corrupted certificates rejected). It wrote its own lift search from the 66 representatives (0 lifts in 868,734,215 nodes; the known [23,4,17] code is recovered as a control) and recomputed the witness weights (17 at length 23, 16 at length 22). The completeness of the 66-representative list was not independently recomputed there; it rests on our two verifiers and the Opus referee. The Lean part takes the no-lift step as a hypothesis. Mathematics only; prior work not re-audited.


**Verdict — excluded.** There is no linear code of length 22, dimension four and minimum distance **at least 17** over GF(7). The exact values are

**Prior work and verification (audited 20 December 2026).** [Nomura and Maruta, Table I](https://omu.repo.nii.ac.jp/record/12240/files/2021000030.pdf#page=5) list 22 ≤ n₇(4,17) ≤ 23, and [codetables.de](https://www.codetables.de/BKLC/BKLC.php?q=7&n=22&k=4) shows 16 ≤ d₇(22,4) ≤ 17. We found no earlier proof of this exclusion. A November 2026 scan by Foundation-0 covered the entry and reported no improvement. An independent [Opus referee](audit-opus/AUDIT.md) rebuilt all five catalogues (101,259 entries) with its own code, re-verified coverage, and ran a third lift search (0 lifts in 4.1·10⁸ nodes). Computer-assisted: the Lean part takes the no-lift computation as a hypothesis. Linear codes only. Unpublished; no human mathematician has checked it.
```math
\boxed{d_7(22,4)=16,\qquad n_7(4,17)=23.}
```
The first is the maximum minimum distance at fixed length and dimension. The second is the least length at dimension four and minimum distance 17. The proof also excludes shorter lengths at distance at least 17 by zero padding. No assertion about nonlinear codes is made.

**Statement settled.** Scout item 3 (unpublished scout note) asks “Is there a [22,4,17] code over GF(7)?” The primary source is [K. Nomura and T. Maruta, *Optimal Linear Codes Over the Field of Order 7*, Table I, PDF p. 5](https://omu.repo.nii.ac.jp/record/12240/files/2021000030.pdf#page=5). Its exact row under $`d,g,n`$, with spacing normalized, is **“17 22 0-1”**. In Section I the authors explain the convention “a-b” by the inequality $`g_7(4,d)+a\le n_7(4,d)\le g_7(4,d)+b`$. The result selects excess one. [Grassl's length-22 entry](https://www.codetables.de/BKLC/BKLC.php?q=7&n=22&k=4) displays “lower bound: 16” and “upper bound: 17”. The paper cited by this item is an ACCT paper. I found no corresponding arXiv record.

## Proof and trust level

**Complete computer-assisted proof, with two exclusion computations.** See [proof.md](proof.md) for the geometry, exact finite assertions, certificate formats and checker arguments. No scout output is assumed.

1. A pencil count forces every three columns to be independent. A projection from one column gives 21 planar points with at most four per line. [check.cpp](check.cpp) regenerates the 101,259 normalized configurations and checks explicit invertible maps from 66 representatives in [cert/cover](cert/cover). Only coverage is claimed.
2. A second projection has the same group sizes. The checker exhausts the possible matchings for 1,129,914 pairs, verifying a least obstruction threshold for each in [cert/lift](cert/lift). No pair lifts. The certificate requires finite replay. The checker independently enumerates points, applies matrices and counts plane incidences with integers. The [generator](search.cpp) uses whole groups, bit-parallel incidence arithmetic and a search for the worst first failing slope.
3. [single.cpp](single.cpp) reads only the header and representative list. It verifies coverage using a different normalization and excludes all lifts directly by assigning heights. It bypasses the two-projection matching argument.
4. [cert/G](cert/G) gives the two sharp examples, using all 23 coordinates or the first 22. The checker tests all nonzero messages. [Lean](lean/faithfulness.md) independently proves these parameters, triple independence, and the reduction and optimality implications.

**Trust boundary.** The upper bound uses the paper argument and executable finite checks, with ordinary compiler, runtime and hardware trust. Both checkers were written in this run. They share the mathematical setting and the representative list. Neither links to the search or depends on it for coverage. The final Lean theorem takes the explicit finite proposition `Seven.NoLift` as a hypothesis. The C++ checks and proof establish it outside Lean. There is no claim of an end-to-end kernel proof or of independent peer review.

## Reproduction

Run from this directory. The main verification uses Bash, g++ with C++17 and Python 3 standard library. It needs no network, solver, downloaded data or Lean. Files generated by the scripts go under `build/`. The test run used g++ 13.3.0 on Linux AArch64.

```bash
sha256sum -c SHA256SUMS
bash verify.sh check
bash verify.sh generate
bash verify.sh sanitize
FC=~/lean/formal-conjectures bash verify.sh lean
```

* [check](logs/check.txt) builds and runs both standalone verifiers and [mutate.py](mutate.py). Expect `ACCEPT`, both alternate checks marked `OK`, then six intentional rejections. These cover dependent generator rows, a wrong invertible projectivity, an omitted catalogue entry with adjusted header, both directions of threshold error, and a missing representative in the alternate computation.
* [generate](logs/generate.txt) independently recreates all three supplied data files in `build/replay/cert` using [search.cpp](search.cpp) and [witness.py](witness.py) and compares bytes. This is optional for verification.
* [sanitize](logs/sanitize.txt) reruns both verifiers with libstdc++ assertions and GCC undefined-behavior sanitizer.
* [lean](logs/lean.txt) uses Lean 4.33.1 with the prebuilt Mathlib in FC. See [faithfulness.md](lean/faithfulness.md) for the theorem statements, dependencies and scope.

## Prior work and handoff

[Prior-work recheck](PRIOR.md) found no earlier settlement. Citation coverage and public indexing have limits, and one later construction paper could not be retrieved in full. No priority claim is made. See also [NOTES.md](NOTES.md), [CONJECTURES.md](CONJECTURES.md) and [ESCALATION.md](ESCALATION.md).
