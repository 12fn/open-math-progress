# Certified 0.33 caterpillars of values 12, 13 and 14

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED for the three examples.** An independent solver gives values 12, 13 and 14 on 42, 47 and 52 vertices, with identical position counts (848,269; 3,766,450; 13,246,880). Lean was not rebuilt there. Conjecture 26 itself remains open. Prior work was not re-audited there.

**Prior work and verification (audited 20 December 2026).** Beaudou et al. report values up to 11; we found no earlier example of value 12 or more. This is progress on their Conjecture 26 (every n ≥ 4), not a proof of it. An independent [Opus referee](audit-opus/AUDIT.md) implemented the 0.33 rules with two separate solvers (agreeing on 400 random trees). Both give values exactly 12, 13 and 14, and the position counts match the certificates exactly (848,269; 3,766,450; 13,246,880). The paper's own small values could not be re-checked offline; the solvers were validated on hand-computable families instead.

**DONE for item 5.** The requested example is the path on vertices 0 through 24, with one additional leaf at each of

```text
0 1 2 3 4 5 6 7 8 9 10 12 14 16 20 22 24
```

It has 42 vertices and **Grundy value exactly 12** under normal-play graph 0.33. This is the candidate supplied in the scout's shortlist (unpublished note). I also found and verified a 47-vertex example of value **13** and a 52-vertex example of value **14**. All three have maximum degree three.

## Exact scope

Beaudou et al., [*Octal Games on Graphs: The game 0.33 on subdivided stars and bistars*, arXiv:1612.05772v3, p. 21](https://arxiv.org/pdf/1612.05772#page=21), state

> Conjecture 26. For all $`n\ge 4`$, there exists a caterpillar $`C`$ such that $`\mathcal G_{0.33}(C)=n`$.

**This proves the instances $`n=12,13,14`$.** In particular the supremum on caterpillars is at least 14. The paper reports examples through 11. These computations give no upper bound, no proof of unboundedness and no minimality result for witness orders. The full conjecture remains unresolved here. [Prior-work check](PRIOR_WORK.md) records the searches, including blocked or rate-limited sources. I found no public solution of these cases there. I make no priority claim.

## Evidence and trust

[proof.md](proof.md) gives all three labelled trees, the complete root moves and values, the algorithm, the certificate format and the proof of equivalence between graph moves and the spine encoding.

| Value | Graph certificate | Checked subsets including empty | Lean theorem |
|---:|---|---:|---|
| 12 | [12.bin.gz](12.bin.gz) | 848,269 | `Proof.twelve` |
| 13 | [13.bin.gz](13.bin.gz) | 3,766,450 | `Proof.thirteen` |
| 14 | [14.bin.gz](14.bin.gz) | 13,246,880 | `Proof.fourteen` |

**Trust level.** An independent graph solver and a kernel-checked proof for the spine encoding confirm the exact computation. The standalone [checker](check.cpp) builds the trees from the displayed parent lists. It solves by vertex subsets, testing connectivity after every singleton and edge deletion. It compares every value with a table produced separately by [interval dynamic programming](makecert.cpp). The [search](search.cpp) plays no role in acceptance.

The [Lean proof](lean/Caterpillar.lean) checks independently generated sets of masks in parallel by bit arithmetic. Each finished theorem reports exactly `propext`, `Classical.choice` and `Quot.sound`. The graph-to-word step is a written proof. The Lean theorem uses the specialized word move relation, and the independent C++ computation directly checks graph moves. See [faithfulness.md](lean/faithfulness.md) for the boundary and the generated statements.

## Reproduction from this directory

Use Bash, GNU C++20, gzip, coreutils, Python 3 and the specified Lean toolchain. No packages need downloading in the supplied environment. Run each block sequentially. No uncompressed graph table or large generated Lean file is needed on disk.

**Quick independent check of the requested case**

```sh
set -o pipefail
TMPDIR=. g++ -O3 -std=c++20 check.cpp -o check
sha256sum -c SHA256SUMS
gzip -dc 12.bin.gz | systemd-run --user --scope -q -p MemoryMax=6G ./check 12
```

The checker prints `PASS  G=12  vertices=42  positions including empty=848269` and all first moves. Substitute 13 or 14 in both places to check another tree.

**All graph checks, regeneration comparisons and mutation tests**

```sh
systemd-run --user --scope -q -p MemoryMax=6G ./verify.sh
```

[verify.sh](verify.sh) builds the two programs, validates [SHA256SUMS](SHA256SUMS), independently solves each graph and compares each regenerated table with the decompressed original. [mutation.py](mutation.py) then passes an intact table and a copy with one middle byte changed to the checker for each case. The checker must reject the changed value at the exact byte index. All three passed this test. To regenerate a missing compressed file, for example, use the following after building the producer.

```sh
set -o pipefail
TMPDIR=. g++ -O3 -std=c++20 makecert.cpp -o makecert
systemd-run --user --scope -q -p MemoryMax=6G ./makecert 12 | gzip -n -9 > 12.bin.gz
```

**Lean 4.33.1 kernel checks and separate mutation tests**

```sh
(
  cd lean
  lean --version
  systemd-run --user --scope -q -p MemoryMax=6G python3 replay.py
  systemd-run --user --scope -q -p MemoryMax=6G python3 -B mutation.py
)
```

For only 12, pass `12` to `replay.py`. The toolchain matches the supplied formal-conjectures checkout. The code uses Lean's standard library alone. Each proof stream has a [SHA-256](lean/SHA256SUMS) checked before Lean runs. The mutation test requires a kernel rejection of a false first-interval entry in each proof prefix.

**Optional candidate search**

```sh
TMPDIR=. g++ -O3 -std=c++20 search.cpp -o search
systemd-run --user --scope -q -p MemoryMax=6G ./search 31
```

Use `25` instead of `31` to reach the requested candidate with a smaller run. The search uses two bare endpoints around $`k`$ internal sites, with bit zero decorating the first internal site. The selected $`(k,\mathrm{mask})`$ pairs are $`(25,5330942)`$, $`(28,45086534)`$ and $`(31,358588206)`$. For the first, reclassify the two bare endpoints as added leaves to obtain the scout's path and mask $`5330942+1+2^{24}=22108159`$. For the other two, keep the endpoints and shift the mask left by one to index the full path. No claim of exhaustive optimality relies on this program.

[Work log](NOTES.md) · [Conjectures](CONJECTURES.md) · [Outcome and follow-up](ESCALATION.md)
