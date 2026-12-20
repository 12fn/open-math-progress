# Diameter of the cyclic Tower of Hanoi digraph

**Status: rediscovery.** Berend and Sapir’s 2006 proof covers both the diameter and the two sums in the distance bound. We give a short proof and computational checks.

**Prior work (audited 19 December 2026).** [Berend–Sapir, Theorem 3 (2006)](https://doi.org/10.1016/j.ipl.2005.12.004) gives the diameter for every p ≥ 3 and n ≥ 1 as the perfect transfer to the peg immediately preceding the source. Their [proof on p. 84](https://par.cse.nsysu.edu.tw/resource/paper/2006/060525/The%20diameter%20of%20Hanoi%20graphs.pdf#page=6) also gives the quantitative bound below. Rotate the labels to 1 through p with the largest target disk on p. Step (1) saves s′ₙ−1 moves of the largest disk. Step (2) saves p−t′ᵢ terminal moves per smaller disk. Reversal and reflection in step (3) save s′ᵢ−1 per smaller source disk. Since t′ₙ = p, undoing the rotation gives exactly the two modular sums.

## Source

- Cyclic Tower of Hanoi: p pegs on a one-way ring, moves only from peg c to peg c+1 mod p. For p = 4 the perfect-to-perfect distance to the peg three steps ahead is [OEIS A338089](https://oeis.org/A338089) (its closed formula was proved separately, alongside Left to Solve [`oeis-a338024`](../../problems/oeis/A338024/README.md)).
## Claim

For p ≥ 3 and n disks the diameter of the state digraph equals h_p(n) = d(0^n, (p−1)^n). Their proof gives the following stronger bound for all states s, t, where c is the peg of the largest disk of t.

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
