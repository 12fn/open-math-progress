# Diameter of the cyclic Tower of Hanoi digraph

**Status: rediscovery (probable).** A short complete paper proof is given for every number of pegs p ≥ 3, but the diameter statement is very probably already a theorem of Berend and Sapir (2006). We could not read that paper; until someone does, treat the diameter result as theirs.

## Source

- Cyclic Tower of Hanoi: p pegs on a one-way ring, moves only from peg c to peg c+1 mod p. For p = 4 the perfect-to-perfect distance to the peg three steps ahead is [OEIS A338089](https://oeis.org/A338089) (its closed formula was proved separately, alongside Left to Solve [`oeis-a338024`](../../problems/oeis/A338024/README.md)).
- **Probable prior source:** D. Berend, A. Sapir, *The diameter of Hanoi graphs*, Inform. Process. Lett. 98 (2006) 79–85, doi:10.1016/j.ipl.2005.12.004. Secondary summaries (Semantic Scholar TLDR, abstract snippets, and Berend–Sapir, J. Graph Algorithms Appl. 20 (2016) 461–479) say it identifies exactly these perfect pairs as the diameter cases of Cyclic_h for all h. Not verified first-hand (see `lit.md`). Also check Hinz–Klavžar–Petr, *The Tower of Hanoi – Myths and Maths*, cyclic chapter.

## Claim

For p ≥ 3 and n disks the diameter of the state digraph equals h_p(n) = d(0^n, (p−1)^n). Stronger, possibly not in the prior source: for all states s, t, with c the peg of the largest disk of t,

    d(s,t) ≤ h_p(n) − Σ_i ((s(i) − c − 1) mod p) − Σ_i ((c − t(i)) mod p),

so the only diametral pairs are (c+1)^n → c^n.

Proof idea: from the perfect state (c+1)^n, a disk of s that is σ steps ahead simply skips its first σ moves of any walk; the pruned walk stays legal. Reflection gives the other half.

## Verification

Paper proof only (`proof.md`), no computer step, not formalised, no second reader. Sanity checks, all passing:

- `check_bound.c`: exhaustive all-pairs check of the inequality, of diameter = h_p(n), and of uniqueness for p = 4, n ≤ 8; p = 3, n ≤ 8; p = 5, n ≤ 6; p = 6, n ≤ 5 (`out_check_bound_4_8.txt`).
- `check_pickup.py`: replays the skipped-move walks and asserts every move legal (exhaustive small cases, sampled to p = 7, n = 8).
- `ecc.py`: the farthest source from every target is (c+1)^n (p = 4).
- `run_checks.sh`: runs everything (about 2 minutes on 32 threads).

## Files

`proof.md` (statements and proof), `lit.md` (literature check and what could not be verified), `check_bound.c`, `check_pickup.py`, `ecc.py`, `run_checks.sh`, `allpairs.c` (exploration), `out_check_bound_4_8.txt`.
