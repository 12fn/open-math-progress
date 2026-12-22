# What the Lean theorems mean

The namespace is `OrdinalSched`. See [Epstein §1](https://arxiv.org/pdf/2210.07639#page=1) for the model and [§5](https://arxiv.org/pdf/2210.07639#page=15) for the one-solution setting. We follow the words “non-increasing size” and the zero-extension convention. The displayed comparison of adjacent sizes in the first paragraph of v1 points in the opposite direction.

## Public statements

In Jobs.lean, an assignment is a function $`a:\mathbb N\to\mathrm{Fin}\ m`$. Its value at $`j`$ specifies the machine for paper rank $`j+1`$. Both job and machine labels here start at 0. The word is chosen before the input, so the algorithm knows only ranks and the fixed machine count. It has one schedule.

* `work a n p i` sums $`p(j)`$ over $`0\le j<n`$ with $`a(j)=i`$. This is the load $`L_{i+1}`$.
* `competitive a R` quantifies over every finite length, nonnegative real sizes on that prefix, and every pair $`j\le k<n`$ with the hypothesis $`p(k)\le p(j)`$. Values beyond the prefix are ignored. It requires that for every comparison word $`b`$ and every $`M>0`$ with every offline load at most $`M`$, every load of $`a`$ is at most $`RM`$.
* This is the ratio definition without a division by zero. For a nonzero list take $`b`$ optimal and $`M=\mathrm{OPT}>0`$. A minimum exists among the finitely many assignments of its prefix and any such assignment extends to a word. Conversely any admissible $`M`$ is at least the optimum. Every feasible factor here is nonnegative, as witnessed by one unit job. All-zero lists then satisfy the inequality automatically.
* The final theorems `optimal4` and `optimal5` in Result.lean assert that the set of real numbers $`R`$ for which **there exists** a competitive assignment has least element $`49/34`$ and $`73/50`$, respectively. The least-element statements include attainment. The quantifier over all finite lists is inside the choice of assignment.

## Internal representation and equivalence

Basic.lean uses monotone natural counts whose sum is $`k`$ at every prefix of length $`k`$. Jobs.lean defines `profile` from an ordinary word and proves `word` in the opposite direction. In each step the sum increases by one, forcing a single label's count to increase by one.

An `Input` is a finite list of pairs $`(k,d)`$. `Good` requires $`d\ge0`$. Each pair adds $`d`$ to every job of ranks 1 through $`k`$. `ev` maps a function $`f`$ of the prefix length to $`\sum d f(k)`$. Applying it to counts, rank, and the indicator of $`k\ge j`$ gives respectively load, volume, and job size at paper rank $`j`$ (called `price`). Order and multiplicity of equal breakpoints do not change this interpretation.

In Jobs.lean, `finiteEnds` supplies a finite horizon and `byJob` proves the load identity. `represent` decomposes every admissible finite sequence into nonnegative jumps. `equivalence` and `feasible` prove both directions of the translation between the ordinary model and the normalized one, including rescaling by $`M`$.

## Proof map and trust

* Basic.lean proves existence of a schedule under nondecreasing covering caps. Caps.lean proves coverage by exact kernel decisions on initial segments and linear arithmetic thereafter.
* Prices.lean proves the offline volume and rank inequalities. Packing.lean uses bounds on the counts in each offline bin, summed over bins. For example, in the five-machine contradiction, failure of $`3y+4z\le1`$ would give $`C(19)+4C(27)+25C(1)\le30`$ per offline bin, impossible on summing. Upper.lean combines these facts using the linear functional.
* Tests.lean proves relabeling and realizes the offline breakpoints of each test using covering caps. At most four cumulative count vectors suffice. The verifier checks their nesting, sums, and weighted loads. Dividing the integer jumps by the capacity gives an input in the normalized model. A strictly smaller guarantee imposes the strict integer inequality of `test`.
* Result.lean supplies those vectors, proves the intermediate prefix bounds by integer arithmetic and derives contradictions. The translator reads JSON solely to write theorem applications. One can compile the supplied Lean files directly without running the translator. No assertion of a Python process or solver is imported as a theorem.
* The fixed announced horizon and strictly decreasing perturbation corollaries in proof.md are paper deductions. The final Lean statements quantify over all lengths with a common word. No formal claim is made about discovery dates, earlier papers, minimal obstruction lengths or optimality for other machine counts.

Run the commands in README.md. The final pair of axiom reports should each list only `propext`, `Classical.choice`, and `Quot.sound`.
