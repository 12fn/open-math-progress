# Adversarial audit: chemical nut graphs of girth >= 8, orders 23 and 24

Auditor: Opus 5.5 (independent referee). Date: 2026-12-20.

## Verdict: SOUND

I regenerated the whole candidate census at orders 21 to 24 from scratch with nauty `geng` and my own hereditary girth prune. I then reclassified every candidate with exact integer arithmetic in Python. Nothing in this pipeline is code from the sweep. It reproduces the claim exactly.

| n | candidates g>=8 | candidates g>=9 | nuts g=8 | nuts g>=9 (all g=9) | nuts g>=8 |
|---:|---:|---:|---:|---:|---:|
| 21 | 9,909 | 861 | 5 | 1 | 6 |
| 22 | 34,688 | 2,475 | 0 | 0 | 0 |
| 23 | 125,811 | 7,381 | 46 | 13 | **59** |
| 24 | 477,021 | 23,456 | 2 | 2 | **4** |

All of the following match the sweep's `cert/counts.tsv` byte for byte at every order: each (n, exact girth, #cubic vertices) bin, each candidate count and each nut count. My nut sets equal `nuts23.g6` and `nuts24.g6` as sets of isomorphism classes, compared by pynauty canonical certificates. The controls at 21 and 22 reproduce the published values (paper: g=8 / g>=9 = 5/1 and 0/0; House of Graphs cumulative: 6/1 and 0/0).

## 1. Definitions

- **Nut graph** (Sciriha; Coolsaet-Fowler-Goedgebeur §1): a graph whose adjacency matrix has nullity 1, with a kernel generator that has no zero entry. Over R and over Q the nullity is the same, because A is rational.
- **Chemical** (CFG): connected with maximum degree <= 3. Degree 1 is allowed by the definition, but it never occurs in a nut, because (Ax)_leaf = x_neighbour forces a zero entry. Restricting candidates to minimum degree 2 is therefore lossless, as README.md and proof.md argue correctly.
- **Girth columns**: the paper's Table 2 has exact columns "g = 8" and "g >= 9". The House of Graphs table is cumulative (>= 8, >= 9). README.md states both conventions and reports both: (46, 13) and (2, 2) in paper convention, (59, 13) and (4, 2) cumulative. I found no mismatch. Caveat: the network rules stopped me from re-fetching the paper or the House page, so the column headers rest on the sweep's and scout's quotations plus my own knowledge of the paper.

## 2. Positives (own code: `positives_check.py`)

For all 59 + 4 graphs, decoded with networkx:
- connected, degrees in {2,3}, and girth (BFS, cross-checked with `nx.girth`) equal to the stated field: 8 or 9, never >= 10;
- sympy exact nullspace of dimension exactly 1, with a generator that has no zero entry and satisfies A v = 0;
- the supplied integer vector is in the kernel and is proportional to the sympy one;
- pairwise non-isomorphic by pynauty certificates. The counts of girth >= 9 are 13 and 2.

## 3. Completeness (independent regeneration)

- Generator: nauty 2.8.9 `geng -c -d2 -D3 -tf n`, compiled with `-DPRUNE=girthprune` (`prune.c`). The prune rejects a graph when its newest vertex lies on a cycle of length < 8. It does this by BFS from each neighbour of the newest vertex, in G minus that vertex, to depth 5. The prune is valid because geng's intermediate graphs are induced subgraphs of the final one, and girth >= 8 is hereditary. Earlier levels already have girth >= 8, so any new short cycle passes through the new vertex. `-c` and `-d2` are applied only at the output level, which is how geng handles them, so they are not unsound prunes. Every output graph was re-checked in Python: connected, min degree 2, max degree 3, girth >= 8. Every output graph was also certified pairwise distinct by pynauty, including across the four res/mod shards at n=24 (477,021 distinct).
- Runtime: about 15 min wall on 4 cores (n=24 slowest shard 981 s). Full regeneration at 23 and 24 was completed, not extrapolated.
- Nut test (`census.py`): bipartite graphs were rejected exactly. In a bipartite graph, x -> (x_U, -x_W) maps the kernel to itself, so with nullity 1 one side would have to vanish. The remaining graphs went through the exact criterion det A = 0 and det A_{-i,-i} != 0 for all i, with Python-integer Bareiss determinants (exact division asserted). That criterion is the standard lemma, re-proved correctly in proof.md.
- Fingerprint of the regenerated g6 streams (sha256 of per-shard sha256 list): `e38ccc60...865c`. I deleted the streams afterwards; they come back in about 15 min with `rungen.sh`.

## 4. Their checkers (run on a copy in `audit-opus/run/`, under `./scope`, so nothing was written outside audit-opus)

- `./verify`: `VERIFIED 647429 classes` (43 s).
- `mutations.py`: all 4 mutations rejected (kernel sign, determinant sign, duplicate, omitted class).
- `./replay`: "Search reproduced the supplied records and table." (35 s).
- `witnesses.py`: passed, and rejected both negative tests.
- `sanitize` and the Lean checks were **not** run (time and cores). This doesn't matter much, because the independent census above supersedes them for the counts.

## Issues

| # | Location | Severity | Reason |
|---|---|---|---|
| 1 | README.md "Trust level" | Low (now resolved) | Both of the sweep's exhaustive programs are self-written and came from the same session. Before this audit, nothing external-library-based checked the upper bounds. This audit's geng-based census supplies that independent replication. Cite it if the result is published. |
| 2 | lean/faithfulness.md | Info | Lean proves lower bounds only. That is stated honestly. Exhaustiveness rests on computation, now done twice with independent methods. |
| 3 | README.md / PRIOR.md | Info, not audited | Novelty and prior work were not re-checked here (no network). A re-audit is required before publication under the novelty-gate policy. |
| 4 | proof.md modular bound | Info | I checked the bounds: \|det\| <= 3^12 for 24x24 and minors <= 3^11.5 ≈ 306,825 < p/2 with p = 1000003. They hold up to n = 24. ESCALATION.md correctly warns that they must be redone for larger n. |
| 5 | Auditor process | Info | One 10 s Python run (n=21 census) was pinned to cores 4-7 while geng occupied cores 0-3, so 5 cores were busy for about 10 s. Every other run was pinned to cores 0-3. |

No correctness defect found. I found no curated or weakened test, fake pass or slideshow element: the mutation tests run real rejections, and the replay is byte-exact.

## Files

`prune.c`, `rungen.sh` (generation), `census.py` (exact classification), `positives_check.py`, `cmpnuts.py`, `dedupe.py`, `bins2{1,2,3,4}.tsv`, `nuts_23.txt`, `nuts_24.txt`, plus logs. venv, nauty build, geng binaries, the copied run directory and the regenerated g6 streams were removed.
