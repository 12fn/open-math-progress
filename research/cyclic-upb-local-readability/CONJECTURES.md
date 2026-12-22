# Remaining question with evidence

There is no remaining parameter case in the requested cyclic problem.

**Conjecture beyond the target.** For every $`n\ge7`$ with $`n\equiv3\bmod 4`$, every one-factorization of $`K_{n+1}`$, and every assignment of pairwise distinct rays within each qubit column with matching endpoints perpendicular, no orthonormal basis of the row span is perfectly distinguishable by finite-round LOCC with the qubits separate. Equivalently, in view of [proof.md §§1–4](proof.md), it suffices to ask this when there is at least one ordered pair of columns whose union consists only of four-cycles and whose two first-column edges in **each** such cycle have equal products $`R`$ as defined in §3. I am not making a separate prediction about the optimal error in that exceptional set.

**Evidence and limits.** The proof covers every odd cyclic order $`n\ge5`$ for all parameters, all factorizations at $`n\equiv1\bmod4,\ n\ge5`$, and a relatively open dense set of parameters of every factorization at every odd $`n\ge5`$. The earlier [three-qubit result](https://arxiv.org/pdf/0708.3559#page=6) also treats a case with only a four-cycle. The exceptional equalities permit the first two parties to act without spoiling orthogonality for some bases. A full protocol has many more constraints, including the need for every later compression to be diagonal in the very same basis. This is why I suspect the obstruction to reading persists. Density alone does not prove it.

The finite checks are all 20 and 42 ordered pairs of the cyclic $`K_6,K_8`$ instances, and a single different $`K_8`$ instance verifying that the two-party commutator can vanish. The latter is evidence of a limitation of the method. I have no exhaustive protocol data on the exceptional set. The exact reruns are

~~~sh
python3 check.py
python3 check_boundary.py
python3 mutate.py
systemd-run --user --scope -q -p MemoryMax=6G bash lean/run.sh
~~~

**Where the approaches stopped**

* The single-link argument in §2 needs a cross block with just one nonzero entry. A four-cycle instead permits an invertible diagonal two-by-two block. Its intertwining equations allow the two first-column blocks to be similar. The overlap inequality in §3 then becomes equality.
* Strengthening the same two-party test, for example by looking at all strengths of the first operation, cannot fix this. Section 7 gives a family for $`n=2^p-1,\ p\ge3`$ with the commutator identically zero for one pair of directions at every strength. The noncyclic certificate checks both coefficients at $`p=3`$.
* I considered tracking a third party via the common eigenspaces on a quartet. At that step a new edge carries overlaps filtered at **both** earlier sites. The trace deficit used in §2 controls only one filter. A zero on each edge can now come from different factors, and a cross block can have more than one entry. I also considered the ratios of two surviving label amplitudes when only one party is left. Earlier filters can change those ratios, so the unfiltered orthogonality relations do not give the required contradiction. Neither attempt yielded a restriction excluding every continuation.
* The variance argument in §4 needs the injectivity in (1). In the commuting example simultaneous diagonalization can supply a kernel for the second direction on the one-party locus. The proof of the lower bound there no longer applies.

I make no conjecture here for arbitrary sizes or local dimensions.
