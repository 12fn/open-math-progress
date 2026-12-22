# Patterns and status

No conjecture is used for the theorem. Here $`q=k-1`$ and $`b_r`$ counts breakpoint cycles by half-length residue.

## Proved

* **Singletons, pairs and floors.** At $`q=1`$ every cycle scores. For $`q>1`$ zeros drop out and ones score singly. At $`q=2`$ this finishes the packing. At $`q=3`$ the remaining contribution is $`\lfloor b_2/2\rfloor`$. At $`q=4`$ it is $`\min(b_2,b_3)+\lfloor\max(0,b_3-b_2)/3\rfloor`$. [Proof §7](proof.md#7-implementation-and-checks). [Checks](certificates/check.log) include total residual count through 64 and 128 for $`q=3,4`$, respectively.
* **Disjoint linear families for the score.** Every inventory has a unique preferred decomposition, and free inventory columns in each family are independent. [Proof §2](proof.md#2-compiling-optimal-packings) and [bounded version](parameter.md). This covers any finite list of nonzero nonnegative integer columns of score zero or one, with all unit discards present.
* **Recurrence for a rational graph.** For an effectively rational score graph regular at the inventory origin, with a unique score in $`[0,|b|]`$ per vector, the multinomial transform satisfies a computable nonzero polynomial recurrence. [Proof §6](proof.md#6-a-shorter-scalar-recurrence-via-rational-functions) and [conditional Lean check](lean/Projection.lean). With the same chromosome inventory, grouping lengths into a parameter-bounded number of classes computable within the time bound gives the analogous fixed-parameter algorithm for such scores.
* **Uniform rank above a bounded initial interval.** With all shift multiples through the degree in [parameter.md](parameter.md), the limiting current system has full column rank above the explicit cutoff. This gives the stronger parameter dependence in [README.md](README.md).

## Finite observations only

* With the ordering and splitting in [boxes.py](boxes.py), the residual box counts at $`q=3,4,5,6`$ were $`2,4,19,55`$. This is implementation dependent. No growth law is inferred.
* The smaller system compiler selected the origin for $`q=3,4`$. At $`q=5`$ the origin fails its top-rank test and $`(A_2,A_3,A_4,z)=(0,1,0,0)`$ works. [Log](certificates/check.log). The proof permits arbitrary integer centers passing the test.
* [Rank checks](certificates/rank.log) also succeeded at the small specialization $`\epsilon=2`$ in the examples tested. There is no claim it works uniformly.

## Invalid shortcuts

Counting all optimal witnesses overcounts ties, already at $`q=4`$ with one 2 and three 3s. A direct substitution into the leading coefficient can make the recurrence unusable. Enumerating full partitions, or storing the complete residue box, does not yield this uniform exponent. No claim of D-finiteness after a general logarithmic substitution is needed.
