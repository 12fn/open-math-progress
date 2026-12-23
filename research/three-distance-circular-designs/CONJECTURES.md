# Conjectures, all unproved

The question of whether all large orders work has since been answered: [yes, at every number of distances](../circular-designs-every-distance/README.md). The question below asks for circles of a special form and is still open.

## A developed row at every order from 17 on

For each integer n ≥ 17 there exists a vector c of n−1 residues with c₀ = 0 whose development as in the proof gives three-distance balance. This would imply existence at every such order, without saying anything about the minimum possible order.

**Evidence.** Every consecutive order from 17 through 33 passes, including both parities and many composite moduli. *(23 December 2026: rows for 34 to 39, 41 and 43 are on a [later page](../three-distances-from-408/README.md).)* Run `python3 check.py rows.txt 17 33`. The multiplication theorem is additional evidence for existence of circles in general, but says nothing about a developed row outside the tested interval.

## Prescribed beginnings

A stronger conjecture is that at each n ≥ 23 one can choose the row starting (0,2,5) for odd n and (0,3,5) for even n. For n ≥ 25 I conjecture one can also prescribe the fourth entry 6. These are nested refinements of the same observation. The search tries small differences first, so this pattern reflects the availability of completions of a specific prefix. It gives no information about how often other solutions have that prefix.

**Evidence.** All 11 orders 23–33 and all nine orders 25–33, respectively. At the next level the fifth entry is 11 throughout 29–33 and the sixth is 15 throughout 31–33. These shorter runs are consistent with an eventual fixed prefix of increasing length, but too short for me to propose thresholds for further entries. To reproduce, first verify the complete rows as above, then run

```sh
awk '$1>=23 {print $1,$2,$3,$4,$5,$6,$7}' rows.txt
```

The relatively long range with stable first entries, while imposing more constraints on the remaining search, is why I suspect there is considerable freedom to choose a row for large orders.

## Where the attempts stopped

* Backtracking with three masks and forced endpoints found the witnesses. The full prefix tree grew too expensive to explore on the same scale. I stopped during 34. Randomized restarts gave no further witness in a brief run. *(Rows for 34 to 39, 41 and 43 were found later.)* Neither attempt gives a negative answer.
* For a geometric list of successive differences over a prime field with generator g, the endpoint sum and the next-to-end sum would need to agree. After cancelling the initial scale this gives 1 + 1/g = g + 1/g², hence (g−1)²(g+1) = 0. The generator cannot have the required large order.
* I tried concatenated translates of short blocks of differences. The same permutation of intervals must prevent collisions of adjacent sums and of triple sums, including the displaced sums between blocks. The templates I tried did not simultaneously satisfy these checks. I also tried replacing a segment of an arithmetic cycle in a quotient and then lifting each residue by an affine function of its visit index. Even when the small residue counts matched, the equalities needed for the lifted sums forced a forbidden degeneracy in the attempts tested, such as a zero slope or zero joining shift. No exhaustion is claimed.
* The successful multiplication proof changes the organization of the circle. It requires a strong companion, an aligned window and particular factors. It neither preserves the developed-row form nor supplies orders with unrestricted prime factors on its own. A short search using the same sort of perturbed recurrence at 25 supplied no new matched pair. I have no evidence for a universal matched-pair conjecture.
