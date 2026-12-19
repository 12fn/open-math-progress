# OEIS A013927. Independent confirmation of both minima

**Verdict.** The exact minima are **a(24) = 376** and **a(26) = 442**.

Martin Strehler, [*Reversing piles of two cards by adjacent transpositions*, arXiv:2612.11309v1, §5, p. 7](https://arxiv.org/pdf/2612.11309v1#page=7), writes

> For \(n = 24\) and \(n = 26\) the bound is 376 and 442; we have not found solutions of that length.

**Prior work (audited 19 December 2026).**

Our result is an independent confirmation; priority belongs to [vv12x in FlareZ123/sniper, 9 December 2026](https://github.com/FlareZ123/sniper/blob/895330e2c57053dc1af7dbb62b16bfabeb64efbf/problems/winkler-card-pile-reversal/sims/Winkler11.lean) for attaining both of [Strehler’s bounds](https://arxiv.org/pdf/2612.11309v1#page=7). The [24-pile](https://github.com/FlareZ123/sniper/commit/4c8fd81f1d91f426087eeb71e1eaf1a0b3c0aa49) and [26-pile](https://github.com/FlareZ123/sniper/commit/e6f9eee6d51199616b81bd3d2c40b89afa8bb46c) constructions gave both move certificates and Lean proofs. [Helium55](https://github.com/Helium55/oeis-a013927-n24/tree/5598c4139c7d5aa15cbc9156f8163db5deb64d76) and [vinnor](https://github.com/vinnor/proof-ledger/tree/e91ce803788804cd81621672ffb945d3b081c328/conjectures/strehler-piles-24) also published 376-exchange certificates for 24 piles on 15 December 2026. We claim no new minimum.

The problem starts with pile \(i\) containing two copies of \(i\). One step exchanges one card from each of two adjacent piles. The desired final pile \(i\) contains two copies of \(n+1-i\).

| Piles | Lower bound | Verified length | Certificate | Lean theorem |
|---:|---:|---:|---|---|
| 24 | 376 | 376 | [24.txt](certs/24.txt) | `Piles.optimal24` |
| 26 | 442 | 442 | [26.txt](certs/26.txt) | `Piles.optimal26` |

[proof.md](proof.md) gives a self-contained potential proof for the lower bound, the two complete wave lists, and replay pseudocode. Each text certificate consists of the size followed by one-based boundary indices. In **original labels**, boundary \(i\) exchanges the minimum of pile \(i\) with the maximum of pile \(i+1\). In **destination labels** these choices are reversed.

## Verification and trust

**Complete proof with kernel-checked finite computations.** The lower bound covers arbitrary legal exchanges. Only the existence proofs use a specified exchange rule. The Lean development proves optimality from the definitions and uses `decide +kernel` for the two move counts, full replays and potential differences. The optimality theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. See [lean/faithfulness.md](lean/faithfulness.md) for the correspondence to the source problem. The trusted mathematical inputs are the stated rules and their interpretation in Lean. The proof requires no assumption of search completeness or correctness.

Run these commands in the project directory. Python needs only its standard library.

~~~sh
python3 -B check.py 24 certs/24.txt
python3 -B check.py 26 certs/26.txt
python3 -B mutation.py
python3 -B check_waves.py
FC=~/lean/formal-conjectures bash lean/check.sh
~~~

* [check.py](check.py) is a standalone, original-label replay independent of the search. Expected outputs include `376 adjacent exchanges, reversed` and `442 adjacent exchanges, reversed`.
* [mutation.py](mutation.py) checks each intact file, then substitutes boundary 1 for the last entry, gives an out-of-range boundary, truncates the list, and changes the header. The first mutation retains the length and all boundary indices are legal. It is rejected for the wrong final board.
* [check_waves.py](check_waves.py) independently replays the printed lists in destination labels, compares the expanded words to the certificates and rejects a reversal of each last wave.
* [lean/check.sh](lean/check.sh) checks that the literal Lean inputs match the certificates, builds [Piles.lean](lean/Piles.lean) and [Cases.lean](lean/Cases.lean), and verifies [Mutations.lean](lean/Mutations.lean). It prints the axiom dependencies. Lean 4.33.1 with `Std` suffices. The literal Lean files are self-contained apart from the standard library and each other.

## Optional search reproduction

[search/find.cpp](search/find.cpp) is a cleaned version of the successful search. It enumerates prefixes by repeatedly choosing the leftmost or rightmost unfinished pile and sweeping a copy of its destination label toward it. Interleaving left and right sweeps gave the successful prefixes. The search then tries the shortest remaining problems first, using bounded depth-first search over waves, longest first. It tracks spare moves above the distance bound, since each exchange can reduce the sum of distances to destination piles by at most two. It also uses restrictions on openings and closings, a heuristic on the transposed position, and a fingerprint cache. Budgets, pruning and collisions could miss solutions. Only the replayed witnesses enter the proof.

To regenerate the witnesses quickly, give the successful left/right choices for the prefix and let the program search for the rest.

~~~sh
TMPDIR="$PWD" g++ -std=c++17 -O3 search/find.cpp -o search/find-piles
search/find-piles 24 LRLLRRLLLLRRLRLLLRRR > search/out24.txt
search/find-piles 26 LLRRRLLRRLLRLRLLRR > search/out26.txt
cmp search/out24.txt certs/24.txt
cmp search/out26.txt certs/26.txt
~~~

To repeat the discovery search without providing a prefix, use the same executable.

~~~sh
search/find-piles 24 > search/full24.txt
search/find-piles 26 > search/full26.txt
python3 -B check.py 24 search/full24.txt
python3 -B check.py 26 search/full26.txt
~~~

Both modes reproduced the supplied files byte for byte here. Standard library sorting of tied prefixes may vary across installations.

## Scope and prior work

The two minima are confirmed here. The conjecture for all sizes remains outside this result. The [earlier search](PRIOR.md) missed the certificates above. [NOTES.md](NOTES.md) records the experiments.
