# What the kernel checks

The reference is Gillibert, Lachmann and Müllner, [arXiv:2004.13861v1, §2.1, Definition 2.1 and following paragraphs](https://arxiv.org/pdf/2004.13861#page=3). The local definitions are in namespace `Periodic`.

| Paper object | Lean representation |
|---|---|
| $\mathbb T$ | `Circle` is the real subtype $[0,1)$. Each class under the identification $0\sim1$ has exactly one such representative. |
| $\mathbb T^4$ | `Point` is `Fin 4 → Circle`. |
| $[a,b]$ on the circle | `arc a b x` uses the ordinary closed interval when $`a<b`$, and the union of the two end segments when $`b<a`$. In the second case the part through 1 includes its representative 0. |
| $\mathcal B_{\rm per}^4$ | `box a b` requires membership on all four axes. `boxes` requires a distinct pair of endpoints per axis. Representatives are below 1. This subfamily suffices even if the paper also permits endpoint 1, including an interval from 0 to 1. Every Lean box is a paper box. No equality of lengths is imposed. |
| Shattered | `shatters H C` demands, for each subset $S$ of $C$, a member $B$ of $H$ with $B\cap C=S$. This is Definition 2.1 in terms of subsets. |
| VC-dimension | `VC H` takes the supremum in the extended naturals of the sizes of finite shattered sets. For a largest such size this gives the paper's integer. The elementary finiteness argument is in [proof.md](../proof.md). Only the lower bound is formalized. |

## Construction and verification

* [Verify.lean](Verify.lean) specifies the base permutation and its inverse. `matching` checks the position formula for all labels and axes. `coord` is the numerator $4r+2$. In [Boxes.lean](Boxes.lean), `grid` divides a natural number below 64 by 64 in the reals. `grid_lt` and `grid_le` transport comparisons. `injective_pt` proves the point map is injective via coordinate 0.
* [Data.lean](Data.lean) contains eight lists of natural number literals. In each list the six entries are bit columns from low to high. Bit $m$ of entry $k$ is bit $k$ of the endpoint numerator for row $m$. [transpose.py](transpose.py) converts [boxes.hex](../cert/boxes.hex) into these lists. A byte-for-byte text comparison is part of the replay. The proof treats the literals as candidate witnesses and requires no property of the translator.
* In [Planes.lean](Planes.lean), `read m` decodes one row of a list. `read_bound` bounds its value and `read_const` verifies constant columns. The comparator `cmp` starts from the low bits. At each more significant bit, an unequal pair determines the result and an equal pair retains the previous result. `cmp_bit` proves this rule by induction with an arbitrary tie bit. `less_bit` specializes to strict comparison. `inv` flips the first $2^{16}$ bits.
* `cuts` in [Verify.lean](Verify.lean) checks that all eight lists have length six and that one strict inequality or the other holds in each pair on every row. `legal` deduces distinct real endpoints. `hit` evaluates the two cases of `arc`, with weak comparisons expressed by negated strict comparisons. `membership` proves each bit has the geometric meaning claimed.
* `traceCol i` takes the bitwise intersection of four membership columns. `traces` checks all 16 such columns against `col 16 i.val`. `col` recursively repeats old columns and appends a column that changes from zero to one halfway through the rows. `table` proves by induction that every assignment occurs, choosing the lower or upper half to get its last bit. `box_bit` relates the column test to membership in the corresponding real box.
* `Periodic.sixteen` exhibits a finite set of cardinality 16 shattered by `boxes`. It applies `table` to the indicator of an arbitrary subset on the labeled points. `Periodic.lower_bound` gives `16 ≤ VC boxes`. The same inequality holds for the paper's family by inclusion.

The finite checks `matching`, `cuts` and `traces` use `decide +kernel`. Both final axiom reports are checked in [check.sh](check.sh). Only `propext`, `Classical.choice` and `Quot.sound` appear. The formal proof does not certify discovery, priority, intermediate trace counts, or optimality. See [README.md](../README.md) for replay and the negative test.
