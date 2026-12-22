# One conjecture beyond the checked range

**Conjecture.** For every integer $m\ge42$ there are no binary words $a,b$ of lengths $2m-1,2m+1$ with $C_a(k)+C_b(k)=0$ for all $`1\le k<2m`$. Equivalently, in light of the results here, the complete list of seed lengths $M\ge6$ even, including Golay numbers, is $6,8,12,16,20,24,28,48,56$.

**Evidence.** Both programs cover every $M=4m$ with $2\le m\le41$. In increasing order of $m$ the nonzero normalized counts are $2,4,4,2,2,4,8,4$ at $m=2,3,4,5,6,7,12,14$. Every $m=15,\ldots,41$ gives zero. The exact per-level data and every leaf are in [cert/spectrum.txt](cert/spectrum.txt). Use the following commands in the workspace root.

~~~bash
./run.sh main
./run.sh extended
./run.sh produce-extended
~~~

The first command includes the Lean proof of the existence spectrum through 100. The last two are independent replays for the counts. The odd half-length case is proved in [proof.md §3](proof.md).

**Why this seems plausible.** The long interval of consecutive absences includes cases that pass the elementary sum-of-squares test. The parity constraints leave relatively few independent choices in the finite instances, yet the remaining equalities are considerably stronger than parity. A highly structured family could still escape this evidence. I have no density or independence argument that would exclude one.

**Where each approach stopped**

* Products of consecutive lag sums determine all mirror products. At even half-length those products leave many signs free and render the odd equations automatic.
* The polynomial argument at odd half-length isolates a monomial. At even half-length reversal replaces the variable by its negative. The product difference in §3 does not split into the two short factors used there.
* Evaluation at one requires a representation of $4m+2(-1)^m$ by two odd squares. It cannot exclude the next case $m=42$, since $170=13^2+1^2$.
* The parity equations and bit-parallel kernel test prove individual exclusions. The table doubles with each additional coordinate and this calculation supplies no uniform contradiction. It was run through $M=100$.
* Direct enumeration and packed-prefix replay were run through $M=164$ for multiples of four. Every longer instance requires a new search in this method. I did not run $M=168$ or beyond.
