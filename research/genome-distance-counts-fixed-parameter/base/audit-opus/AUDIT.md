# Referee audit: signed genome distances at every fixed break size

Auditor: Opus 5.5 (hostile referee), 2026-12-21. Scope: `README.md`, `proof.md`, `distances.py`, `certificates/rows.tsv`, the Lean files, and the k = 3, 4 tables in `base/`.

## Verdict: **SOUND**, but of low novelty

The claimed theorem holds: for fixed k the full table H_k^h(n,d), over all h, comes out in n^{O(k)} bit operations. Every table I could check independently matches exactly. The distance-duality proof in §4 is correct, and so is the packing reduction. The complexity accounting is fine for fixed k.

The result is, however, a routine extension. The k-break distance depends only on the residues of the cycle half-lengths mod (k−1). The joint (chromosome count, cycle type) inventory is already in Alexeev–Pologova–Alekseyev Thm 3.1. So H_k^h was already computable from prior work by summing over partitions. The only new content is avoiding partition enumeration, which costs e^{O(√n)}. That machinery belongs to the refereed base (Kanunnikov–Vassilieva contraction plus the three-variable kernel). This grind adds one u-term and generalizes the residue marks from mod 2/3 to mod q.

## What I ran

My code is all in this folder and imports none of the grind's code.

1. **`bfs.c`, a literal brute force.** It enumerates every perfect matching on 2n extremities, so it covers every signed circular multichromosomal genome: (2n−1)!! of them. A move is "choose k current adjacencies and rematch their 2k endpoints arbitrarily", with no restriction on chromosome counts. BFS runs from the reference circle. Each genome's output is h = #cycles(I ∪ G), its cycle type in B ∪ G, and its distance d. The binary has been deleted.
   - Coverage: n = 1..6 for every k = 2..n+1; n = 7 for k = 2, 3, 4, 5; n = 8 for k = 2, 3. That is 27 (n,k) tables, with 2,027,025 genomes at n = 8.
2. **`indep.py`, an independent oracle.**
   - The joint (h, cycle type) distribution comes from the gene-insertion recurrence on full partitions (APA-style, m·A_{m+1} = L_u A_m). I validated it against the BFS dumps.
   - Distance is ⌈(n − s)/(k−1)⌉. Here s is the maximum number of disjoint groups of cycles whose half-length sum is ≡ 1 mod (k−1). s is found by **exhaustive search over sub-multisets of the actual lengths**: no residue shortcut, no bound on group size, no DP from the grind.
3. **Their own tools.** I re-ran `distances.py` and `audit.py` (PASS on all 31,744 cells). I re-ran Lean through `lean/run.sh`, which needed `~/.elan/bin` on PATH: exit 0, with only the standard axioms (propext, Classical.choice, Quot.sound).

## Verified (by me)

| Check | Result |
|---|---|
| BFS tables vs `distances.py`, compared directly cell by cell (27 tables, all h and d) | 0 mismatches |
| BFS joint (h, cycle type) vs the insertion recurrence (n ≤ 8) | exact |
| BFS distance is a function of cycle type alone (every type, all 27 tables) | yes |
| BFS vs the ⌈(n−s)/(k−1)⌉ formula with brute-force packing | exact on all 27 |
| Mutation: drop grouping, so only residue-1 singletons count (n=6,7 k=4; n=6 k=5) | disagrees with BFS, so the oracle discriminates |
| `rows.tsv` vs independent oracle at n = 8, 12, 16, 20 (all k = 2..n+1) and n = 32 (k = 2..6) | 61/61 tables exact |
| h = 1 rows vs base `A264615` (3-break) / `A264617` (4-break) at n = 7, 20, 40, 64 | exact |
| §4 lower bound (pooling case) and construction, read line by line | correct (see note below) |
| §4 packing reduction: drop residue 0, singletons for residue 1, minimal groups of length ≤ q−1 by distinct partial sums | correct |
| Lean: `count_by_chromosomes`, `joint_count` compile with no sorry | yes, but conditional (see below) |
| Practical scaling: n=16→32 at k=6 takes 0.22 s → 5.1 s; n=24, k=9 takes 1.6 s | consistent with low-degree polynomial behavior |

**Note on §4.** In the lower bound, the case where q+1 sets meet the affected region forces exactly k new cycles in that region, one per set. The new region cycles and the old affected cycles span the same vertices, because every path left after cutting ends at a cut endpoint. Pooling therefore keeps the half-length sum ≡ k ≡ 1, and s drops by at most q per move. The construction (resolve whole cycles, then r consecutive gray edges of the next cycle, giving ≥ q unit cycles) gives cost ⌈(M−1)/q⌉ per group, and the sum telescopes to ⌈(n−s)/q⌉. I see no gap in either direction.

## Unverified / not independently re-derived

- **Contraction (2) with the u-weight (§1)**, the core new lemma, is proved on paper only. Lean takes it as a hypothesis (`contraction`), and `joint_count` also takes the double count as a hypothesis. So Lean certifies only the algebra. I read the splice argument but did not re-derive every case. It is backed by exact agreement with literal BFS through n = 8 and with an unrelated recurrence through n = 32. Any error would have to vanish on all of those cases.
- **The periodic recurrence (14) and the norm and bit bounds in §5** I checked only for plausibility. They exist to prove polynomial bit complexity, and my tests confirm the outputs, not the bound. `audit.py` exercises the algorithm without (14), and my oracle does not use (14) either. Both agree with it.
- **The exact published form of Alekseyev–Pevzner's Theorem 3.** I worked offline, so I verified the formula by BFS and by reading their own §4 proof, not against the paper. The attribution wording ("published duality, proved here for the specified moves") should be checked against the source before any write-up.
- **The prior-work screen** was limited: OpenAlex returned 429. I did not search for a pre-existing polynomial algorithm, for example via character or zonal formulas for generalized Hultman numbers.

## Issues

| # | Severity | Issue |
|---|---|---|
| 1 | Major (significance) | The headline result follows directly from prior work once the base kernel exists. The distance depends only on the residue vector mod k−1 (AP duality), and APA Thm 3.1 already gives the u-marked cycle inventory. The "n^{O(k)}" content is base's polynomial kernel plus (a) one extra u-term, which mirrors APA's own u-term in the insertion recurrence, (b) general-q periodic marks instead of q = 2, 3, and (c) an elementary bounded packing DP. README.md should say plainly that this is an extension of base, not a new method. |
| 2 | Minor | Lean coverage is conditional: the combinatorial contraction and double count are hypotheses. README.md says this correctly, but "Lean checked the chromosome-weighted algebra" could be misread as checking the lemma. |
| 3 | Minor | The exponent grows with k (roughly N^{q+5} log² N), so for k growing with n the bound is not polynomial. This is stated in README.md and is fine for "fixed k". |
| 4 | Minor | The run instructions assume `lean` is on PATH. Without `~/.elan/bin` the script exits 127 with no hint. |
| 5 | Cosmetic | The prior-work screen is admittedly partial. I would not claim "first polynomial algorithm" without a targeted search of the Alexeev/Alekseyev follow-ups. |

No correctness issues found.

## Is the k-general result a routine extension? Honest answer: yes

The red flag of a sub-hour turnaround is explained. The k-break distance is a simple function of the breakpoint-graph cycle type. Specifically, d_k = ⌈(n − s)/(k−1)⌉, where s is a packing number that depends only on the residues of the half-lengths mod k−1. For k = 2, 3, 4, s is #cycles, #odd cycles, and b₁ + ⌊b₂/2⌋ respectively. So H_k^h(n,·) is a linear projection of the joint (h, cycle-type) inventory that APA already enumerate. As a finite computation it was always available from prior work.

The only non-routine question is polynomial bit complexity. The insertion recurrence does not close on residues mod q, because splitting a cycle of length a depends on a itself and not just on a mod q. A real idea is therefore needed to avoid partitions, and the base supplied that idea. This grind's contributions are correct and tidy (the u-term, the q-periodic shift recurrence, the packing DP), but each is a one-step generalization.

**Significance:** a correct, well-verified, incremental complexity result. It is worth a remark or a short note attached to the base result, not a standalone claim.

## Reproduce this audit

```sh
cd audit-opus
gcc -O2 -o bfs bfs.c && systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 ./runjobs.sh   # n=7 k>=6 dropped (too slow); k>=n is trivial
python3 -B indep.py 32      # BFS dumps + rows.tsv vs independent oracle; prints FAILS 0
rm -f bfs
```

Logs: `out/indep20.log`, `out/indep32.log` (86 True, FAILS 0), `out/lean.log`, `out/bfs_*.txt`.
