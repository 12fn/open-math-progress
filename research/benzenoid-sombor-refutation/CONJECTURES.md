# Unproved patterns

None from this computation. The patterns that motivated further testing now have proofs.

* Repeated equal corner depths work at all depths at least four. See §6 of the proof for the family and §3 for the exact graph at depth four.
* A block of sizes with fixed $S=\lceil\sqrt{12h-3}\rceil$ that contains any failure fails at its largest size. The failures in a block need not form a top segment. The criterion for a block to have any failure is the increase of at least 52 in capacity. This includes an intervening block with no failures at $S=309$. It follows from §6.
* The disappearance of successes after 159166 and the increasing scale of the optimal deficit are proved in §§6–7. The table is finite evidence, with a separate argument for the infinite tail. It does not justify extrapolating a monotone sequence of winning levels. Even the first failure is followed immediately by a success.

Reproduce the underlying observations with `python3 check.py` for every $2\le h\le213333$ and inspect the inclusive runs in `certificates/levels.txt`. The gap-filling approach was inconclusive because adding cells changes the perimeter and need not preserve bay count. The area estimate and then chord sorting bypassed that operation.
