# From the paper to Pentagon.rank_R5

The reference is Schatzki, Ma, Solomonik and Chitambar, [arXiv:2209.06320v2](https://arxiv.org/pdf/2209.06320). All names below are in namespace `Pentagon`. The final statement is `rank_R5 : Exact R5 6`.

## Objects and quantifiers

* `Bit` is Bool with false and true denoting 0 and 1. `Arr` gives one complex amplitude for each ordered five-bit input. The tensor product of copies of $`\mathbb C^2`$ is identified with this array by taking computational-basis coordinates. Tensoring five vectors gives the product of their five entries, by multilinearity on the two computational basis vectors at each site.
* In `Base.lean`, `sign` is the diagonal entry of the controlled $`Z`$ in Eqs. (7)–(8). `ring5` multiplies these signs on $`ab,bc,cd,de,ea`$, the cycle of Fig. 2. `R5` in `Pentagon.lean` multiplies this by $`(1/\sqrt 2)^5`$, the five initial plus-state entries.
* A `Ket` is any nonzero pair of complex coordinates. A `Term` has one complex weight (possibly zero) and five such pairs. `Term.eval` is the coordinate formula for a summand in Eq. (1). Any nonzero factors can be normalized by absorbing norms into the weight. Any term with a zero factor contributes identically zero and can use five nonzero factors with weight zero. Thus requiring nonzero pairs preserves the possible lengths. No restriction to the axes used in the upper bound occurs in the lower bound.
* `Represents` asserts equality at every coordinate, with a sum indexed by `Fin n`. `AtMost T n` is existence of such a family. `mono` proves padding. `Exact T n` conjoins existence at $`n`$ and $`n\le m`$ for every natural $`m`$ giving a representation, including $`m=0`$. This is precisely the minimum in Eq. (1).

## Proof correspondence

| File | Main step in [proof.md](../proof.md) |
|---|---|
| Base.lean | Cyclic rotation of a representation, padding, the explicit six terms, and exact evaluation of all bit cases by algebraic normalization. |
| Rows.lean | `probe` gives a coordinate of $`L`$, `decode` is $`M`$. `read_even` and `read_odd` establish the four unit outputs and four zeros. `odd_line` follows by rank-nullity. `antipodes` multiplies opposite entries. |
| Masks.lean | `mark` records actual nonzero complex coordinates. `masks` checks the local support implications with `decide +kernel`. `H_ne` and `budget` justify transforming each middle factor and bound its joint contribution with the endpoint occurrences. |
| Count.lean | `zeros` is $`I`$. `cover_bound` uses an injection, `missed` compares uncovered rows after applying the decoder, `few` bounds the nonzero scalars. `demand` proves the per-triple inequality. |
| Pentagon.lean | `single` bounds the five rotations of one term. `impossible` combines the rotated inequalities. `exact_ring` gives the unnormalized statement, `exact_scaled` handles any nonzero complex multiple, and `rank_R5` specializes. |

The formal statement is in coordinates. It does not require a library definition of graph states, a general construction of the tensor product, a numerical rank computation, or the JSON certificate. See [README.md](../README.md) for the clean verification command.
