# One remaining conjecture

For the nine-qubit cycle, over the complex numbers with one factor per qubit, I conjecture \(r(C_9)=24\).

The exact evidence is \(r(C_5)=6\), \(r(C_7)=12\) and \(22\le r(C_9)\le24\). These are the consecutive odd sizes 5, 7, 9 only. For larger sizes I have the family proof, with no exact computation here. The same closing-edge construction is optimal in both solved cases, and the remaining slack at nine is at most two. That is evidence for this specific guess, with considerable uncertainty. I have no numerical nonexistence evidence.

Run from the task root with the standard library only.

```sh
set -o pipefail
systemd-run --user --scope -q -p MemoryMax=6G python verify.py | awk '$1=="8" || $1=="40" || $1=="288"'
```

The columns are representative, lower bound, upper certificate. See [proof.md](proof.md) for the analytical parts, including the independent cycle upper construction.

## Where the attempts stopped

* A flattening alone reaches at most 16. Counting the two signed ray multiplicities for each of three axes and using the X and Z conflicts gives \(7r\ge148\). Thus it rules out 21. At r = 22, q = 2 and the minimum six counts from this argument are 3, 3, 2, 2, 3, 3. There is no forced singleton Y ray. The seven-site propagation proof needs one.
* The longer chains of paired and conflicting words, plus the cyclic Y count in (5), have right side 17 at r = 22 and 11 at r = 23. They leave both possibilities. The method controls wrong projection dimensions for a group separately on each cut. It does not characterize which low-dimensional spaces are possible simultaneously on overlapping cuts.
* The block argument for the leaf states needs two displayed coordinates with off-diagonal cancellation. The nine-cycle has no such leaf pair. In fact every pair flattening has rank four. In a cycle of length nine no nonidentity generator product can be supported on a pair. A single exponent has support three, and with two exponents the two vertices would have to have identical neighbors outside the pair, which they do not.
* The edge deletion and local complementation search produces a 24-term sum. This construction uses a power of two for each of its two pieces and explicitly looks for sizes 16 and 8. It is not a search over all shorter decompositions.
