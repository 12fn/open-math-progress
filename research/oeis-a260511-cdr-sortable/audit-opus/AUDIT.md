# Adversarial audit: cdr-sortable counts, n = 7..10 (OEIS A260511)

Auditor: Opus (independent re-implementation). Date: 2026-12-20.

## Verdict: **SOUND**

I tried to break all four claimed terms with my own implementation, and all four reproduced exactly:

| n | claimed | audit (`cdr_audit.cpp`) | match |
|---:|---:|---:|:--:|
| 1..6 | 1, 3, 15, 120, 1227, 15188 (OEIS) | 1, 3, 15, 120, 1227, 15188 | yes |
| 7 | 216,716 | 216,716 | yes |
| 8 | 3,509,912 | 3,509,912 | yes |
| 9 | 63,560,355 | 63,560,355 | yes |
| 10 | 1,274,757,190 | 1,274,757,190 | yes |

## What I did

`cdr_audit.cpp` is written from scratch. It does not reuse any of their code, ranking, or contraction lemma.

* **Moves come straight from the pointer model.** Letter `m` carries pointer `m-1` (if `m>=2`) and pointer `m` (if `m<=n-1`). When `m` is positive, `m-1` sits on its left cut and `m` on its right cut. When it is negative, the sides swap and the occurrence is negative. There are no boundary pointers. A cdr on pointer `p` is legal iff its two occurrences have opposite signs. It reverses and negates the letters strictly between the two cut positions. I derived this independently and did not copy their move table. It agrees with their §1 table: both-right `{k,-(k+1)}` and both-left `{-k,k+1}`.
* **Decision by memoised forward DFS** over all `2^n n!` signed words of fixed length. The memo uses 2 bits per state, including an "in progress" marker, so a directed cycle would be detected rather than silently mis-scored. There is no contraction to length `n-1` and no backward BFS. It is a different algorithm from both `search.cpp` (forward plus contraction recurrence) and `check.cpp` (backward from the identity).
* **No cycles were ever hit** (`cycleHits=0` at every n). This is consistent with their strict-adjacency-progress lemma.
* n=10 used about 930 MB of memo and ran single-core under `systemd-run --user --scope -p MemoryMax=6G`. Logs: `n9.log`, `n10.log`.

The small-n match pins the conventions. The endpoint convention their RESULT flags as ambiguous (`-1` has its pointer on the left, `-n` on the right) is the natural one in this model. n=2 gives exactly {[1,2],[-1,2],[1,-2]} = 3, matching OEIS. All six OEIS terms agree, so the interpretation matches the OEIS sequence's.

## Review of their method

* `search.cpp` tries every legal first move, contracts the newly created adjacency and reads the length `n-1` bit. The contraction lemma (proof.md §4) is correct: the pointer inside an adjacency has equal signs, so it is never usable, and no legal cut splits an adjacency block. My non-contracting computation agrees, so any error in the lemma would have shown up as a mismatch.
* `check.cpp` does a backward closure from the identity using the inverse rule (proof.md §2). The inverse-rule proof is fine, and the saturation argument does not need acyclicity.
* `local.py` checks the one-step equation per word. Together with strict progress, that is a valid certificate.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md "Evidence", `check.cpp`/`search.cpp`/`local.py` | Low | All three of their verifiers share one move table (one interpretation). That is now mitigated: an independently derived move rule in an independent algorithm reproduces every bit total. |
| 2 | RESULT.md / proof.md §1 endpoint remark | Low (presentation) | Calling the paper's endpoint sentence "ambiguous" is fair. The convention is forced by matching OEIS a(2)=3, and the write-up says so. No action needed beyond keeping that sentence. |
| 3 | Lean (`lean/`) | Info | Lean covers the abstract lemmas only, not the numerical table. The authors state this. The counts rest on finite computation, now reproduced independently. |
| 4 | Side observation (not part of the claim) | Info | As a convention probe I added a cds (`swap=1`) mode: the interleaved `p..q..p..q` block swap, with each pointer's two occurrences of equal sign. It gives 3, 16, 127, 1281, 15612, 220612 for n=2..7. That is **not** the 228,248 their scout attributes to A260506 at n=7. A260506's exact definition probably differs from my cds guess (boundary pointers, different swap condition). This does not affect the cdr-only claim. Anyone citing 228,248 as "cdr+cds" in a submission should reconcile it first. |

No duplicate counting, missed states or convention errors were found.

## Replay

```sh
g++ -O3 -march=native -o cdr_audit cdr_audit.cpp
for n in 1 2 3 4 5 6 7 8; do ./cdr_audit $n; done
systemd-run --user --scope -q -p MemoryMax=6G ./cdr_audit 9    # ~85 s
systemd-run --user --scope -q -p MemoryMax=6G ./cdr_audit 10   # ~31 min, ~0.93 GB
```
