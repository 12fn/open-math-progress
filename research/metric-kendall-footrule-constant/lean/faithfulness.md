# What the Lean files prove

Lean 4.33.1, Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. The files import only Mathlib and each other.

## Definitions

`X` is a finite linearly ordered type. Its order is the first list. `s : X ≃ X` is a permutation, and `s i` is the place of item `i` in the second list. `d : X → X → ℝ` is the table of distances.

```lean
Kendall s d  := ∑ i, ∑ j with i < j ∧ s j < s i, d i j
Footrule s d := ∑ i, |(∑ j with s j ≤ s i, d i j) - (∑ j with j ≤ i, d i j)|
```

(shortened from `Bound.lean`). `Kendall` is $`K`$ and `Footrule` is $`R`$ from the [README](../README.md). `Footrule` is the one-direction sum. It is **not** the average $`F^*`$ over a permutation and its inverse.

## Main theorems

**`InversionBound.metricThirteenFifths`** (`Weighted2.lean`), the bound with constant 13/5 for all metrics:

```lean
theorem metricThirteenFifths (s : X ≃ X) (d : X → X → ℝ)
    (nn : ∀ i j, 0 ≤ d i j) (sym : ∀ i j, d i j = d j i)
    (tri : ∀ i j k, d i j ≤ d i k + d k j) :
    Kendall s d ≤ 13/5 * Footrule s d
```

Distance zero between different items is allowed. The value `d i i` need not be zero. It cancels in `Footrule` and does not occur in `Kendall`. The theorem has **no item masses**. Masses follow by the written argument in [proof.md](../proof.md). The files contain a more general version, `Model.thirteenFifths`, for strict partial orders where only the two triangle inequalities used in the proof are assumed.

**`InversionBound.Table.weightedUltraBound`** (`Ultra.lean`): `2 * Kendall ≤ 3 * Footrule` for the costs `a i * a j * d i j`, where every `a i ≥ 0` and `d i k ≤ max (d i j) (d j k)`. Here `d` is nonnegative and symmetric with zero diagonal. `ultraBound` is the case without masses.

**`InversionBound.Table.matrixBound`** (`MatrixBound.lean`): `2 * Kendall ≤ 3 * Footrule` for every nonnegative symmetric table with zero diagonal that has a two-sided inverse with nonnegative entries off the diagonal.

`metricFootrule` ($`2K\le7R`$), `metricRefined` and `metricImproved` ($`K\le(2+\frac{\sqrt2}2)R`$) are older and weaker bounds. The proof of 13/5 uses parts of these files.

## The computation inside the proof of 13/5

The proof ends in the inequality in six variables of [proof.md, section 6](../proof.md#6-the-inequality-in-six-variables), with $`p=\frac7{16}`$, $`\lambda=\frac9{16}`$ and the target $`\frac{26}5`$. `Scalar2.lean` defines a checker for lists of box cuts and **proves that the checker is right**: if it accepts, then all real points of the box satisfy the inequality. `Cert2/P0.lean` to `Cert2/P15.lean` contain the cuts, 1,907,685 boxes in 3,668 pieces. Each piece is one theorem, checked by `decide +kernel`. So the kernel of Lean does the computation. `Cert2.lean` joins the pieces.

`native_decide` is not used, and there is no `sorry`, no added axiom and no foreign code.

The certificate files were written by `generate/gentree2.cpp` and `generate/split_tree.py`. Nobody has to trust these programs. They are here so that the files can be made again. In a temporary folder:

```
g++ -O2 -o gentree2 gentree2.cpp
./gentree2 5200 5000000 tree.txt
mkdir -p out/Cert2
python3 split_tree.py tree.txt 1000 out 2
```

This gave the same bytes as the files here.

## Axioms

`run.sh` prints exactly these lines:

```
'InversionBound.metricFootrule' depends on axioms: [propext, Classical.choice, Quot.sound]
'InversionBound.metricImproved' depends on axioms: [propext, Classical.choice, Quot.sound]
'InversionBound.metricRefined' depends on axioms: [propext, Classical.choice, Quot.sound]
'InversionBound.metricThirteenFifths' depends on axioms: [propext, Classical.choice, Quot.sound]
'InversionBound.Table.matrixBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'InversionBound.Table.ultraBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'InversionBound.Table.weightedUltraBound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Not in Lean

* The constant $`\frac{253}{100}`$ and the remark on $`2.52`$.
* Item masses in the bound for all metrics.
* The lower bound $`\frac32`$.
* The results on lines, resistances, zero/one costs beyond the ultrametric bound, distances within a factor of two, special permutations and stars.
* Any statement about the averaged footrule $`F^*`$.

## To repeat it

`FC=/path/to/formal-conjectures bash run.sh`. The build took 8 min 17 s with three processes in parallel, 23 minutes of processor time in all. The largest process used 3.1 GB, most of it Mathlib files mapped from disk. The whole build ran under a limit of 4 GB. `JOBS=1` uses less memory and more time.
