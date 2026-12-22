# What the Lean theorem says

The scope is the entire requested **nine-uniform** family, using [Nöller, Gühne and Gachechiladze, arXiv:2302.01695v2](https://arxiv.org/pdf/2302.01695), Eqs. (1), (3), (6), (28), (29) and Lemma 5. The arbitrary-$`r`$ extension in [proof.md](../proof.md) has a paper proof only.

Run from the project root with the supplied Mathlib build, without changing the checkout.

```sh
FC=~/lean/formal-conjectures systemd-run --user --scope -q -p MemoryMax=6G lean/check.sh
```

The script sets the toolchain from that checkout and adds the built dependency directories to the Lean path. It checks all modules in dependency order with two threads. See the end of [Nine.lean](Nine.lean) for the four axiom reports. All four list only `propext`, `Classical.choice`, `Quot.sound`. The certificate files and Python programs are separate tests. No imported numerical claims or finite search bounds are involved.

## Coordinates

* In [Signs.lean](Signs.lean), `sign t` in namespace `Nine` is $`(-1)^{\binom t9}`$. The translation of the circuit (1) is by counting the nine-element subsets of the set of ones in a basis string. Each contributes one factor of $`-1`$. A global X flip sends weight $`a`$ to $`b=N-a`$. Thus (3) is exactly the premise on the left of `admissible` in [Nine.lean](Nine.lean). This theorem proves the equivalence for all $`N\ge9`$. The product-overlap theorems use `sites L = 16*L+8` with natural $`L`$, even allowing the harmless extension to $`L=0`$.
* A list of pairs of complex numbers is an ordered list of single-site **bra** coordinates $`(z,t)`$ in the X basis. In [Pair.lean](Pair.lean), `unitP` says $`\lVert z\rVert^2+\lVert t\rVert^2=1`$. In computational coordinates the bra is $`((z+t)/\sqrt 2,(z-t)/\sqrt 2)`$. This matrix is unitary and self-inverse. Complex conjugation also bijects unit vectors with unit bras, so these inputs give all normalized product bras with arbitrary phases and unequal factors.
* In [Transform.lean](Transform.lean), `amp l t` recursively sums over all binary strings on the remaining sites, starting with $`t`$ ones already selected. For the next site the two branches have coefficients $`(p_1+p_2)/2`$ and $`(p_1-p_2)/2`$. These include both the bra's $`1/\sqrt 2`$ and the state's $`1/\sqrt 2`$ per site from (1). At an empty list the real sign at the accumulated weight is embedded in the complex numbers. Hence `amp l 0` is the physical overlap, with the normalization included exactly once. This coordinate description and the counting of edges are the mathematical identification of the formal definitions with the physics. There is no separate library of circuits or tensor-product kets in the development.
* `scores N` collects the squared norms of those overlaps over all unit lists of length $`N`$. `EG N` is one minus the real supremum, equal to the maximum convention (6) since `optimum` proves `IsGreatest` and `attained` evaluates an explicit list. `witness L` uses all $`(1,0)`$ for even $`L`$ and all $`(0,1)`$ for odd $`L`$.

## Proof dictionary

| Lean | Meaning |
|---|---|
| `sign_eq`, `signs` | Lucas parity and the sine expansion of the sign. The latter uses differences two steps apart and a telescoping cosine sum. |
| `C t a b`, `Z`, `transform`, `spectrum` | Real coefficient with the shift $`t`$, its embedding, direct evaluation on a product, and formula (1) of the proof at shift zero. Counts $`a,b`$ here are numbers of pluses and minuses, with no multiplicity. |
| [Moment.lean](Moment.lean), `P`, `moment` | $`P(2u)=(2u-1)!!`$, $`P(0)=1`$, $`P(2u+1)=0`$. The paper's $`P_u`$ equals Lean's $`P(2u)`$. `moment` is inequality (2), in the positive case needed. |
| `ev`, `comparison` | Evaluate a table on a list by shifting the two counts. The matching proof uses the recurrence for $`P`$. The two terms in `leibniz` separate pairing the distinguished site now from pairing it later. `derivative_bound` bounds the sum over possible partners. |
| [Angles.lean](Angles.lean), `interior_bound`, `delta_bounds` | The two-difference proof of (3) specialized to nine. `delta N` is $`b_1-b_3+b_5-b_7`$, and `lam N` is $`b_1+b_3-b_5-b_7`$. |
| [Grouping.lean](Grouping.lean), `lambda29`, `grouping` | Eq. (29) for $`r=4`$ with $`j=2i+1`$, $`0\le i<8`$, including the sign and absolute value. Its equality to `lam` is proved for every even length. |
| `exact_value`, `conjecture` | $`E_G=1-(1/2+\Delta)^2`$ and the strict version of (28) with `lambda29`. |
