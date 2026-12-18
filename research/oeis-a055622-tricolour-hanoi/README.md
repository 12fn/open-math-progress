# OEIS A055622: tri-colour Tower of Hanoi, the order-10 recurrence

**Status: rediscovery** (in substance). The recurrence is proved here by a self-contained proof, but the same linear system, matrix and characteristic polynomial are in Lunnon's notes with a sketched optimality proof, and the puzzle was treated by Minsker (1989). Do not present this as new.

## Source

- [OEIS A055622](https://oeis.org/A055622) (W. H. Paulsen, 2000; g.f. by M. Voznyy, 2009). Three pegs, disk d has colour d mod 3, a disk may go only on an empty peg or on a larger disk of a different colour; a(n) = least number of moves to transfer the tower. The entry states the recurrence without proof and cites no literature. The rule was confirmed against Paulsen's page.
- **Prior work:** R. Neale, "The Temple of Hanoi", Games Magazine (1982) (the "rainbow" problem); S. Minsker, *The Towers of Hanoi rainbow problem: Coloring the rings*, J. Algorithms 10 (1989) 1–19 (not read: paywalled); W. F. Lunnon, *The Tower of Hanoi and Variations* (HanoiVar documentation, "Rainbow Hanoi"): same 11-problem linear system, same 12 × 12 matrix, same characteristic polynomial, a sketched optimality proof, and a pointer to unpublished detailed proofs. Whether a complete published proof for three colours exists depends on Minsker's paper.

## Theorem

For all n ≥ 11,
a(n) = a(n−1) + 2a(n−2) + 7a(n−3) − 5a(n−4) − 8a(n−5) − 14a(n−6) + 2a(n−7) + 4a(n−8) + 4a(n−9) + 8a(n−10),
with a(1..10) = 1, 3, 7, 19, 43, 99, 235, 535, 1239, 2879; the g.f. in the OEIS entry is correct.

Proof idea (`proof.md`): add coloured floors to the pegs (64 types); cutting at the moves of the largest disk, an optimal solution moves it directly or via the third peg (Lemma 2); for the 11 types reachable from the original puzzle the direct route is never worse (Proposition 3); so the costs obey x_{k+1} = M x_k and the recurrence follows from one exact matrix identity.

## Verification

- Paper proof, no known gap; not refereed, not formalised.
- Computer step in the proof: `verify_recurrence.py` (exact integers, under a second) checks the matrix identity e·p(M) = −8(e_NNN − 2e_1NN + e_11N), the initial terms, the g.f., and re-checks the hand algebra of Proposition 3 (`logs_recurrence.txt`).
- Not part of the proof: `verify_bfs.py [KMAX]`, an independent brute force over all 64 types confirming Lemma 1, Lemma 2, Proposition 3 and a(k) = A055622(k) for k ≤ 16 (`logs_bfs.txt`).

Reproduce: `python3 verify_recurrence.py && python3 verify_bfs.py 12` (pure Python 3).

## Files

`proof.md`, `lit.md` (literature record; the web pages it quotes are cited, not redistributed), `linear_system.py` (the eleven rules), `verify_recurrence.py`, `verify_bfs.py`, `logs_recurrence.txt`, `logs_bfs.txt`.
