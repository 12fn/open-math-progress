# What Lean proves

The two theorems in [Results.lean](Results.lean) have statements

```lean
UBP.order15 : (UBP.census 15).card = 296674841799
UBP.order16 : (UBP.census 16).card = 160648537149776
```

The key interpretation theorem is `UBP.census_spec` in [Specification.lean](Specification.lean). For **every** natural number $k$ and finite set $S$ of lists of natural numbers, membership in `census k` is equivalent to the conjunction of the following conditions.

* Every list in $S$ satisfies `IsType k`. It is nonempty, is weakly decreasing, has entries at least two and has sum at most $k$.
* For every ordered pair of distinct lists $a,b$ in $S$, `LeType a b` is false. This relation holds when the last entry of $b$ is at most that of $a$ and the entries of $b$ can be grouped into the capacities given by $a$. The formal `Grouping b a` requires one list per capacity, each of sum at most its capacity, with their concatenation a permutation of $b$.

## Correspondence with the paper

| [Orellana et al.](https://arxiv.org/pdf/2405.09710) | Lean object | Identification |
|---|---|---|
| $`P_k\setminus\{1^k\}`$ in §6.3 | `IsType k` | Delete all ones. In reverse, append $k-\sum a$ ones. Nonemptiness excludes precisely the permutation type. |
| $\varsigma_a$ in Theorem 3.4 | `a.getLastD 0` | The smallest nonsingleton is last. The default is unused for valid lists. |
| $a$ coarser than $b$ | `Grouping b a` | A part of size at least two cannot enter a singleton bin. Conversely, fill all spare capacity in $a$ with ones and make the remaining ones singleton bins. This needs $(\sum a-\sum b)+(k-\sum a)=k-\sum b$ ones, exactly the supply. |
| $a\preceq b$ in Theorem 3.4 | `LeType a b` | The same weak comparison, including equal minima. |
| Antichains in §6.3 | `census k` | Subsets as finite sets of lists. Both orders of each distinct pair are tested. The empty set is allowed. |

The equivalence with the monoid enumeration uses the mathematical argument of [proof.md, §§1–2](../proof.md), which also proves the reductions of Theorem 3.4 and Corollary 5.4 needed here. This formalization stops at the antichain count. It does not define the diagram monoid or formalize the correspondence between submonoids and downsets.

## Verification chain

1. [Shapes.lean](Shapes.lean) builds `types` by choosing a next part between two and the remaining bound. `places` subtracts an item from one large enough capacity and `pack` recurses. In [Specification.lean](Specification.lean), `types_spec` proves the exact type predicate. `fill` and `unfill` insert and remove one occurrence in a grouping. `pack_spec` proves the packing test equivalent to `Grouping`, and `below_spec` justifies the sum shortcut.
2. `Names15.lean` and `Names16.lean` certify that the proposed lists of labels are duplicate-free permutations of `types` and that their computed matrices equal the tabulated `Graph` inputs. For each ordered list, only pairs $`i<j`$ are stored. Bit $j-i-1$ of row $i$ is one when the two types are incomparable.
3. [Census.lean](Census.lean) proves that bit interpretation and the cardinality-preserving bijection `census_eq` by taking the image of an index set under its labeling. [Count.lean](Count.lean) establishes `enumerate`, giving the cardinality for an arbitrary list of bit rows. The two disjoint cases of the split either shift all vertices by one or additionally insert the head. The explicit recursors in `count` allow the kernel to share subcomputations. The lemma `step` proves the shift and intersection formula.
4. The generated `Batch` modules prove numerical equalities by `decide +kernel`. For 16 the first five vertices are handled by theorems `yes` and `no` in [Lemmas.lean](Lemmas.lean), applied explicitly in [Order16.lean](Order16.lean). Each application accounts for both cases when available and just the omission when unavailable. The smaller computation at 15 fits in a single leaf. `conclude` checks that the starting mask is full.
5. [Results.lean](Results.lean) composes the equalities. The reported dependencies of both counts and the specification are exactly `propext`, `Classical.choice` and `Quot.sound`.

## Replay

Use the [root instructions](../README.md#replay). The supplied Lean sources are sufficient. The files `perm15` and `perm16` merely supply variable orders to the optional source generator `produce.py`. They were chosen by trying adjacent swaps and measuring the number of distinct masks reached by level. Neither that choice nor the generator has to be trusted. No generated row, mask, branch value or label list is accepted on the authority of Python or C++. [negative.py](negative.py) increments one claimed leaf count per order and requires Lean to report that the proposition is false.
