# The first six-leaf universal host has 19 leaves

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by an AI agent with its own code. Not checked by any human.

**Prior work and verification (21 December 2026).** The question and the interval 18 ≤ n(6) ≤ 131 come from [Habib, Roy, Hasan, Rahman and Bayzid (BMC Ecol. Evol. 2024)](https://link.springer.com/content/pdf/10.1186/s12862-024-02309-z.pdf) and from The-Anh Vu-Le's [public question package](https://github.com/vltanh/phylogenetics-open-questions). We found no later value. An independent [Opus referee](audit-opus/AUDIT.md) enumerated tree shapes with its own code (2,410 at 18 leaves and 5,098 at 19, matching OEIS A000672). It verified an avoiding opponent for every 18-leaf shape, with a positive control so the check is not vacuous, and checked the 19-leaf upper-bound argument by hand line by line. The supplementary claim that exactly 8 of 5,098 shapes are universal was confirmed by a second, independently written exhaustive computation; it is not formalised in Lean. Unpublished.

**Verdict — $`n(6)=19`$.** Every unrooted binary tree on 18 leaves has an avoiding opponent. At order 19 there is a universal host. A supplementary computation classifies all shapes at the first order. Exactly **8 of 5,098** are universal.

## Statement and attribution

Habib, Roy, Hasan, Rahman and Bayzid, [*Terraces in species tree inference from gene trees*, Conclusions, p. 19](https://link.springer.com/content/pdf/10.1186/s12862-024-02309-z.pdf#page=19), ask

> One might be interested in n(k) for k > 4 and ask how it grows with k.

Here is the precise specialization settled. For a finite label set $L$ write $\mathcal B(L)$ for unrooted binary phylogenetic trees with leaf set $L$, and $T|_X$ for the minimal connecting subtree on $X$ with degree-two vertices suppressed. Then
```math
\min\bigl\{|L|\ \big|\ \exists T\in\mathcal B(L)\ \forall U\in\mathcal B(L)\,
\exists X\subseteq L,\ |X|=6,\ T|_X\cong U|_X\bigr\}=19,
```
with label-preserving isomorphism. The six labels may depend on $U$. This resolves item 7 and the $k=6$ instance of the paper's question. The general growth question and exact values from seven onward are outside the result.

Credit **The-Anh Vu-Le's [Formal Phylogenetics package](https://github.com/vltanh/phylogenetics-open-questions/tree/a657f5fb2612fcbbbffa93258edf7d03aa18b4d6/answers/packages/habib2024.7-universal-five)** for the previous $18\le n(6)\le131$, avoiding witnesses through 17, the five-leaf result and general bounds. I found no prior settlement of the six-leaf threshold in the [renewed search](PRIOR_WORK.md). The cited source for this item is the journal paper. I found versions on bioRxiv and Research Square and no corresponding arXiv posting.

## Proof and evidence

[The full proof](proof.md) gives the hand argument first. At a central vertex attach three branches whose daughter sizes are $(3,3),(3,3),(3,4)$. Any shapes below those forks work. Around a suitable vertex of any opponent, the intersection counts force either three matching pairs or two matching rooted triples.

| File | Purpose |
|---|---|
| [host19.txt](host19.txt) | One concrete universal host |
| [pairs18.txt](pairs18.txt) | One explicit opponent per 18-leaf shape |
| [class19.txt](class19.txt) | All 19-leaf shapes with either an opponent or a star for a positive proof |
| [check.py](check.py) | Independent verification of shape coverage by automorphism counts and of avoidance by quartet distances |
| [upper.py](upper.py) | Independent exhaustive verification of the 19-leaf example by daughter counts |
| [positive.cpp](positive.cpp) | Exhaustive proof check for the eight starred trees by necessary conditions on every possible opponent branch |
| [mutate.py](mutate.py) | Negative tests on corrupted certificates |
| [lean/faithfulness.md](lean/faithfulness.md) | Formal definitions, theorem names and scope |
| [search.cpp](search.cpp) | Witness discovery only |

A host word uses `x` for each leaf, with a top-level triple and binary forks below it. Number the leaves alphabetically from left to right. Opponent words use the actual letters. The top-level vertex is only a place to start reading the unrooted tree. To print all eight universal shapes run `grep -F '*' class19.txt`.

**Trust level.** The threshold has a paper proof with a finite lower certificate, an independent Python replay and Lean 4.33.1 kernel verification of the finite and structural assertions in the stated representations. The conversions between centred representations and ordinary unrooted trees, the restriction implications, and extension to rule out smaller orders are proved in prose. I do not claim an end-to-end formal theorem over a graph library. The stronger order-19 classification uses the paper argument in Section 4 and ordinary Python and C++ computation outside Lean. Its validity is unnecessary for the threshold. A failed heuristic search alone is never counted as a proof.

## Reproduction

Run from this directory with Bash, Python 3.10 or newer, GNU C++17 and Linux user systemd. `./run` invokes `systemd-run --user --scope -q -p MemoryMax=6G` and pins work to CPUs 0 through 3. The checkers are offline. No search or prior data is needed to verify the certificates.

For all non-Lean checks, including compilation and mutations, run

```bash
./verify
```

The individual equivalent steps are

```bash
export TMPDIR=.
g++ -std=c++17 -Wall -Wextra -O3 -march=native positive.cpp -o positive
./run python3 check.py 18 pairs18.txt
./run python3 upper.py host19.txt
./run python3 check.py 19 class19.txt --classify
./run python3 mutate.py --classify
```

The checks accept 2,410 distinct shapes at 18, representing 191898783962510625 labelled trees. The count check for the explicit host covers all allowable matrices. At 19 the checks accept 5,098 distinct shapes representing 6332659870762850625 labelled trees, with 5,090 verified opponents and eight positive proofs. The mutation test requires rejection of an identical opponent, a repeated host, a repeated label, an omitted row, a changed 19-leaf host and a false positive claim.

For the kernel replay use the supplied checkout with Mathlib already built. The script regenerates its small certificate modules locally, rebuilds them from source, and prints the dependencies of the main theorems.

```bash
FC=~/lean/formal-conjectures ./lean/replay
./run python3 mutate.py --lean --classify
```

The additional mutation proves in the kernel that replacing the first opponent by a copy of its host makes the checker return false. The main declarations `Six.order18`, `Six.byEdge`, `Six.byVertex`, `Upper.hostValid` and `Upper.order19` use only `propext`, `Classical.choice` and `Quot.sound` or a subset.

For optional discovery replay, the following commands reproduced both submitted files byte for byte here.

```bash
set -o pipefail
TMPDIR=. g++ -std=c++17 -O3 search.cpp -o search
./run ./search 18 25 | cmp - pairs18.txt
./run ./search 19 1000 | cmp - class19.txt
```

The heuristic generates shapes by a leaf centroid, starts with random opponents and detaches and reinserts leaves. Rooting both trees at a moved leaf makes each common six-set containing it correspond to a rooted common five-set on the other labels. The dynamic program counts these for each insertion edge, using smaller agreements as a secondary cost and random noise to escape local minima. The seed depends on the shape index. Library changes to shuffling or floating-point functions may change discovery. A star only requests the independent proof check. The submitted certificates and the verification logic do not depend on reproducing the search trajectory.

As an additional implementation check I also reran all starred proofs under the undefined-behavior sanitizer, without diagnostics. To reproduce that test run

```bash
TMPDIR=. g++ -std=c++17 -O2 -march=native -fsanitize=undefined -fno-sanitize-recover=all positive.cpp -o sanity
awk '$2=="*"{print $1}' class19.txt | ./run ./sanity
```
