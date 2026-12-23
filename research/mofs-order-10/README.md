# Yes. There are 39 balanced binary MOFS at order ten

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED** that the 39 squares are balanced and pairwise orthogonal. The upper bound 65, inclusion-maximality and the 10+4b family were not re-checked there. Mathematics only; Lean and prior work were not re-checked there.


**Verdict — DONE.** The question is whether there are more than 17 balanced binary MOFS of order 10. There is a set of 39 binary $10\times10$ squares with five ones per row and column and 25 occurrences of each ordered bit pair for every two different squares.

**Prior work and verification (audited 20 December 2026).** Britz, Cavenagh, Mammoliti and Wanless (arXiv:1912.08972, §5) found at most 17 under a strong four-circulant-block assumption. That restricted maximum stands. We found no larger unrestricted family in the literature. The 39-square witness was re-checked by a separate script: all rows and columns have weight 5, and all 741 pairs are orthogonal, with 25 of each ordered pair. The exact maximum (between 39 and 65) remains open. No human mathematician has checked it. A second AI reader (Claude) checked the page again on 23 December 2026: it reread the proof and recomputed the witnesses, the larger orders and all three maximality claims with its own programs. Its corrections are included.

**The unrestricted maximum lies between 39 and 65 inclusive.** Its exact value remains undetermined here. The 39-square family is inclusion-maximal. No balanced square can be added to it. A larger family could exist with other squares.

## Relation to the paper

Britz, Cavenagh, Mammoliti and Wanless, "Mutually orthogonal binary frequency squares", Electronic Journal of Combinatorics 27(3) (2020), P3.7, [doi:10.37236/9373](https://doi.org/10.37236/9373) (quoted from [arXiv:1912.08972v1, §5 p. 15](https://arxiv.org/pdf/1912.08972#page=15)), impose four circulant blocks per square and say exactly

> Under this (strong) assumption, we found that the largest set of MOFS(10) that is possible has size 17.

The question without that restriction is our formulation. The paper contains no assertion here of a global maximum of 17. The new example respects the paper's definitions and leaves its restricted maximum intact. It also strengthens the existence conclusion of their Theorem 25 (17 squares at every order $n\equiv 2\pmod 4$, $n\ge 6$) to 39 squares for $n\ge 10$. This isn't the best known at every order: Rahim and Cavenagh ([arXiv:2212.10706](https://arxiv.org/abs/2212.10706), Theorem 40) have $p-1$ squares at order $2p$ for every odd prime $p$, which is more than 39 from $p=41$ on. Merging symbols in mutually orthogonal Latin squares also gives more than 39 at every sufficiently large even order, because the number of such Latin squares tends to infinity with the order (Chowla, Erdős and Straus, 1960, [doi:10.4153/CJM-1960-017-2](https://doi.org/10.4153/CJM-1960-017-2)).

## What is proved and how much to trust

| Statement | Evidence |
|---|---|
| A 39-MOFS(10) exists | [Raw certificate](cert/mofs39), [printed tables and proof](proof.md), direct counting in Python, signed check in C++ and Lean kernel verification of a set with cardinality 39 |
| A 39-MOFS$`(10+4b)`$ exists for every integer $b\ge 0$ | [Complete construction](proof.md), independently checked finite sign vectors and [Lean proof of the exact counts](lean/Counts.lean) for all $b$ |
| Every balanced binary family of order ten has size at most 65 | [A short proof of the published bound](proof.md) in §5 and the [Lean theorem](lean/Upper.lean) `Parity.upperTen` |
| Inclusion-maximal balanced binary families exist at order ten of sizes 33, 36 and 39 | [Certificates](cert/), [two independent exhaustive computations](proof.md) with different projections and joins, plus negative controls. This part is outside Lean. |

**Trust level.** Kernel-checked existence, infinite extension and numerical upper bound. Lean 4.33.1 reports only `propext` for `MOFS.result` and only `propext`, `Classical.choice`, `Quot.sound` for the explicit finite-set theorem, the all-orders result and the upper bound. See [faithfulness](lean/faithfulness.md). Maximality is a reproducible finite computer proof using ordinary Python and C++ with the reduction in §4. It depends on those programs and runtimes. No solver result, assumption of search completeness, external upper bound or conjecture enters the existence proofs.

The recheck found no prior public resolution of the unrestricted threshold. The [October 2026 table](https://zenodo.org/records/23615151/files/binary_frequency_squares_bound.pdf#page=2) gives 17 constructed and reports an upper bound of 65. The upper bound is due to Nyam-Osor. We give a separate parity proof of its uniform inequality. The [prior-work report](PRIOR.md) describes coverage, including the incomplete OpenAlex citation lookup. Priority is provisional. An earlier trial of ours had 26 squares. We rebuilt that construction and then extended it with new searches.

## Reproduce

Run in this directory on Linux with systemd. `FC` must point to a Lean 4.33.1 project with compiled Mathlib under `.lake/packages/mathlib`; we used a checkout of google-deepmind/formal-conjectures. Without Lean, leave out `--full` (the maximality computation in Python can be run separately). The launch script executes `systemd-run --user --scope -q -p MemoryMax=6G` with CPU affinity 0–3. All commands are offline. The full check needs Python 3.12 standard library, g++ with C++17, and the local Lean and Mathlib installation.

```bash
export FC="$HOME/lean/formal-conjectures"
python3 check.py cert/mofs39 10 39
search/launch ./check.sh --full
```

The [recorded run](check.log) passed. The full script checks the printed tables, vector files, all four order-ten witnesses, both maximality computations, generated examples at every order 10 through 50 in steps of four, mutation tests, and all Lean modules. The quick version `search/launch ./check.sh` omits the second maximality computation and Lean. The order-ten format is one 100-bit row-major string per square, with a final LF on every line. The vector files use one binary word per line with 0 denoting $+1$.

Individual checks are also available.

```bash
python3 check_table.py
python3 check_vectors.py
for k in 26 33 36 39; do python3 check.py cert/mofs"$k" 10 "$k"; done
export TMPDIR="$PWD"
g++ -O3 -Wall -Wextra -std=c++17 check_max.cpp -o check_max
for k in 33 36 39; do
    search/launch ./check_max cert/mofs"$k" "$k"
    search/launch python3 maximal.py cert/mofs"$k" "$k"
done
search/launch python3 mutation.py --lean
search/launch lean/check.sh
python3 extend.py 14 mofs39 | python3 check.py /dev/stdin 14 39
```

[Mutation tests](mutation.py) flip a bit, duplicate a valid square, break the file format, change the printed tables and corrupt auxiliary vectors. They also present genuine extendible subfamilies to the maximality checks and change one cell of the Lean witness. The corrupted files are temporary.

The optional [discovery replay](search/README.md) matched the certificate files [byte for byte](search/replay.log). The search is separate from verification. [NOTES.md](NOTES.md), [CONJECTURES.md](CONJECTURES.md) and [ESCALATION.md](ESCALATION.md) give the work history, limits and follow-up.
