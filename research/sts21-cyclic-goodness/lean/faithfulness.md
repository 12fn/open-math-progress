# How the Lean theorem matches the sequencing problem

[Main.lean](Main.lean) uses namespace `Cyclic21`. The reference is
[Erskine and Griggs, §§1 and 4](https://arxiv.org/pdf/2204.02732).
For the wraparound convention see also
[Blackburn and Etzion, §5](https://arxiv.org/pdf/2001.09103#page=20)
and [Horsley and Ó Catháin, §1](https://doi.org/10.1007/s10623-022-01085-5).

| Mathematical object | Lean representation |
|---|---|
| Point set $V$ and blocks | `STS V` has `blocks : Set (Set V)`. The field `triple` requires a presentation of every block by three distinct points. The field `pair` is existence and uniqueness of the block containing any two distinct points. |
| Order 21 and a sequencing | `P` abbreviates `Fin 21`. A bijection `e : V ≃ P` sends each point to its position, so the list read around the circle is `e.symm 0` through `e.symm 20`. This enforces exactly 21 points even without assuming finiteness separately. |
| A position in a cyclic window | `steps s i` is $(i+21-s)\bmod 21$ on the natural-number representatives. Adding 21 first prevents truncated subtraction. For $0\le k\le21$, the test `steps s i < k` is exactly membership in the $k$ positions starting at $s$. |
| Cyclic goodness | `Good D e k` requires for each start and each block that its points do not all pass that membership test. There is no contiguity requirement on the block itself. |
| Exclusion | `no_seven` gives `¬ Good D e 7` for arbitrary `D` and `e`. Theorems `upper` and `all_systems` imply $k\le6$ from goodness. |
| Attainment | `lower` is `Good design (Equiv.refl P) 6`. |
| Sharpness | `exact_length k` says there exist a system and sequencing on `P` with `Good` at $k$ iff $k\le6$. The paper uses lengths starting at three. The formal predicate also allows shorter lengths and becomes impossible for $k>21$, when all points pass the test. |

## Verification of the argument

* The integer table in `weight` is indexed by the minimum of the two
  directed step counts. The diagonal has weight zero. The kernel checks
  `total` for ordered pairs and `localBound` for all position triples,
  including repeated points. The latter states that a negative score
  forces containment in some seven-window. This independently replaces
  the gap argument in [the hand proof](../proof.md).
* The block axioms give a unique third point for a distinct pair.
  `Completes` adds the constant triple on the diagonal solely to make
  a total operation. `turn` sends $(i,j)$ to $(j,t)$, where $t$ is the
  third position. Its inverse sends $(i,j)$ to $(t,i)$. The proofs of
  these identities use unique completion. Thus summing the three
  weights over ordered pairs would give three copies of $-42$ if all
  blocks avoided the windows, while each summand would be nonnegative.
  This is the same double count as in the hand proof, with multiplicity six.
* For the witness, each ordered listing $(a,b,c)$ of a starter prescribes
  $\mathrm{offset}[(b-a)\bmod21]=(c-a)\bmod21$. Translating so that
  $a$ goes to $i$ gives `fill i j` at $j=i+b-a$. Conversely every nonzero
  difference appears, so each triple in `family` is such a translate.
  [mutate.py](mutate.py) verifies this table correspondence and the
  weight vector from the text files. Lean needs neither file. Its
  `table` checks distinctness and all six ordered completions, and
  `determined` proves any member containing a given pair is the indicated
  triple. The term `design` supplies the two STS fields. Then `six`
  checks the window condition for each start and defining pair.
* All finite decisions use `decide +kernel`. The final declarations
  print their axiom dependencies. The trusted mathematical inputs are
  the definitions here, Lean's kernel and the usual principles
  `propext`, `Classical.choice`, `Quot.sound`. The computations use
  prebuilt dependencies from the supplied Mathlib installation.

Run the commands in [RESULT.md](../RESULT.md) to reproduce the checks.
