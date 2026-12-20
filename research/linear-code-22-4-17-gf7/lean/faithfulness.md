# Scope of the Lean check

Run `FC=~/lean/formal-conjectures bash verify.sh lean` at the project root. The script uses the installed Lean 4.33.1 and reads the existing Mathlib build and dependencies at FC. It writes the intermediate module to `build/`. No package update or network access is needed. [Recorded output](../logs/lean.txt).

## Definitions and unconditional results

In [Nomura–Maruta, Section I](https://omu.repo.nii.ac.jp/record/12240/files/2021000030.pdf#page=2), a code with parameters $[n,k,d]_q$ is a subspace of dimension $k$ over the field of order $q$ with minimum weight $d$. The paper minimizes length for fixed $k,d$.

* In [Witness.lean](Witness.lean), `Seven.F` is `ZMod 7` with primality proved. `Words n` is the coordinate space indexed by `Fin n`. `weight` counts the support. `HasCode n d` requires a submodule with finrank **four**, every nonzero weight at least $d$, and an actual nonzero word of weight $d$. For a linear subspace this is also its exact minimum Hamming distance, since pairwise differences run over all nonzero words.
* `enc n` sends four field coefficients to the linear combination of the four rows of [cert/G](../cert/G) on the first $n$ coordinates, used for $n=23,22$. `eval` and `eval_wt` link this linear map and its support cardinality to natural-number arithmetic modulo seven and list counting. The fallback entry for indexes past the list is zero. Neither checked length uses it.
* `row0` through `row6` use `decide +kernel` on all triples of remaining coefficients. `both` excludes only the all-zero message. `realize` proves injectivity, the range dimension and attainment at $(0,1,0,1)$. `length23` and `length22` are unconditional existence theorems.
* In [Projection.lean](Projection.lean), `Good C` requires weight at least 17 for nonzero elements of a submodule of length 22. `common` counts zeros in the eight words $y$ and $x+t y$ for independent $x,y$. The sum is 22 plus seven times the common zeros, and at most 40. `three` uses this to prove that restriction to any three distinct coordinates is onto with kernel dimension one when the dimension is four. This is the triple independence in [proof.md](../proof.md), Section 1.
* `toLift` uses the first three coordinates to choose a nonzero kernel word and three preimages of coordinate vectors. In row order $u,v,y,x$ the first two columns are $P=(0,0,0,1)^T$, $Q=(0,0,1,0)^T$. `tail` drops those columns. The four tails are the arguments of `Lift`. Its universal quantifier is over all nonzero coefficient quadruples $(a,b,c,d)$. The two leading zero indicators are for $d$ and $c$, and the rest count zeros in $a u+b v+c y+d x$. Thus the predicate asks for at most five columns on every vector hyperplane.

## Boundary of formal verification

`NoLift` is the explicit proposition that no four such tails exist. **Lean does not prove this premise.** Sections 1–5 of the paper proof and the finite checkers establish it externally. The projective normalizations, catalogue and exhaustive lift checks have no kernel verification. The catalogue alone has over 100,000 entries and the primary proof checks over a million pairs of configurations with nested finite searches. I did not find a feasible full kernel replay within the run budget.

`exclusion` proves the conditional upper bound even for shorter lengths, with a linear zero-padding map. `answer` proves, conditional on `NoLift`, that 23 is least among lengths with exact distance 17, and 16 greatest among distances at length 22. The premise is a theorem argument. No external computation is imported as a Lean rule. The printed dependencies for the reported theorems are confined to `propext`, `Classical.choice` and `Quot.sound`.
