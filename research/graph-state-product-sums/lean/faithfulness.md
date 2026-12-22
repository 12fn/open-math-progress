# What Lean proves

[Cabello et al., Secs. I–II](https://arxiv.org/pdf/1011.5464) give the graph-state preparation and describe the catalogue. [Danielsen's format](https://www.codetables.de/larsed/entanglement/) specifies zero-based labels and the first graph column. [Schatzki et al., Eq. (1)](https://arxiv.org/pdf/2209.06320#page=1) gives the complex product-sum convention. The following correspondences specify the formalized assertions.

| Mathematical object | In `CoreProof.lean` and `Rows.lean` |
|---|---|
| $n$ sites and a computational basis label | `Fin n` and `Bits n := Fin n → Bool`. False means 0. |
| Representative | `graph19`, `graph586`, `graph3718` list each edge once, in catalogue coloring order. Coloring itself does not enter the formula. |
| Controlled-$`Z`$ amplitude | `phase x es` starts at 1 and changes sign once per edge with both bits true. Thus it is the unnormalized integer amplitude, exactly embedded into ℂ. |
| At most $r$ products | `HasSum es r`. For every complex scalar $a$ there exist coefficients and $r$ families of two-component local vectors with the coefficient identity at every basis label. Take $a=2^{-n/2}$ for the normalized state. Scalars may be absorbed into the first factor since these graphs are nonempty. |
| Plain-text certificate | `wt` carries the signed weight, `pin` imposes a bit, `neg` multiplies by $(-1)^{x_i}$, an omitted site has column $(1,1)$. `product_term` proves separability using a product indexed by all sites. `sum_formula` translates list addition to a sum over `Fin ts.length`. |
| Exhaustion | `decode` takes bit $i$ of a natural number to site $i$. `covers` proves surjectivity below $2^n$ by induction. `sound` uses this to pass from `check` to `HasSum`, including arbitrary normalization. |
| Finite instances | `class19`, `class586`, `class3718` have lengths 12, 32, 64. `class586Single` and `class3718Single` have lengths 48 and 96. All use `decide +kernel` for explicit lists. |

The independent Python checker uses the leftmost site as the most significant bit in an enumeration, while Lean numbers the bits least significant first. Both evaluate every assignment, with identical site labels. `render.py` only generates source. The checked-in declarations can be read or rechecked directly. Theorems concern the given edge lists. Matching those lists to the published names, the invariance argument for the whole class, lower bounds and the extra census are outside the Lean formalization. See [proof.md](../proof.md) for those arguments.

From the project root run

```bash
FC=~/lean/formal-conjectures systemd-run --user --scope -q -p MemoryMax=6G lean/run.sh
```

The wrapper uses Lean 4.33.1 with the existing Mathlib build under `FC` and writes its own `CoreProof.olean` here. All five printed dependency lists contain only `propext`, `Classical.choice` and `Quot.sound`. To regenerate the declarations run `(cd lean && python3 render.py)` before building. After building, `python3 mutate.py --lean` also performs a Lean rejection test via standard input.
