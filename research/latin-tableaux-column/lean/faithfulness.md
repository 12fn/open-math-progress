# Correspondence with the source

The source is Daugherty, Fahnestock, Huxtable, Larson, Al Munayes and Peacock, [*Counting and constructing Latin tableaux*, v1](https://arxiv.org/pdf/2610.29291v1), especially pp. 3–4, 11–12. The Lean file is [Latin.lean](Latin.lean). The exported theorem in namespace `Latin` has type

```lean
theorem conjecture_6_2 {h k : ℕ} (μ : Fin h → ℕ) (positive : ∀ i, 0 < μ i)
    (hk : h ≤ k) (hk' : k ≤ h + 1) : LT μ ≤ LT (addColumn μ k)
```

## Statement

| Paper | Lean |
|---|---|
| A positive part $\mu_{i+1}$ | `μ i` for `i : Fin h`. The first row has index 0. |
| $\mu'_1$ | `h` because all `μ i` are positive. |
| Componentwise sum $(1)^k+\mu$ | `addColumn μ k`, indexed by `Fin k`. For `i.val < h` the part is `μ ⟨i.val,hi⟩ + 1`. Otherwise it is 1. The two inequalities on `k` cover exactly the two allowed heights. |
| A permutation of $1,\ldots,\mu_i$ in each row | `PermRows μ` is the dependent product of `Equiv.Perm (Fin (μ i))`. Add 1 to the column and symbol indices to read them in paper notation. |
| No repeated column symbol | The predicate filtered in `LT` checks every pair of rows and every column in both. Equality is tested on the underlying natural numbers even when the row lengths differ. |
| $LT$ | `LT` takes the cardinality of the filtered finite set, retaining labels and the order of all rows and columns. |

The paper uses conjugate type. The row-permutation characterization follows directly by filling the required multiplicities of symbols in increasing order, as proved in [the paper proof](../proof.md). It also appears immediately after Definition 2.5 of the source. The formal theorem admits arbitrary positive row lengths, which includes the weakly decreasing sequence of every partition. No extra regularity or existence assumption is needed.

## Proof

- `Row m` is the internal model. It stores an injective function on the naturals fixing all inputs at least `m`. `Row.bound` keeps the first `m` values in range. `Row.perm` turns this restriction into a permutation by finiteness. `pad` extends permutations by the identity. `count_eq` proves by bijection that the internal `paddedCount` agrees with `LT`, so the padding adds no degrees of freedom.
- `shortRows` uses any input tableau as a witness for the bound on the number of short rows. The empty domain is handled separately in `padded_mono`.
- `wideRows` adds 1 to each existing length. `startRow` first prefixes 0 and shifts all old symbols up by one in the zero-based encoding, then swaps 0 and 1. Thus column 0 stores 1 and each old occurrence of the paper's symbol 1 is now 0. The old columns retain their paper numbers. The working symbols match the symbols in [proof.md](../proof.md) exactly.
- `Stage T j` requires distinctness of every old column, exactly `j` stored 1s, and other stored symbols distinct and greater than `j`. The latter need not be prescribed individually. This weaker invariant is sufficient. `old` in `Safe` refers to column validity, and `long` means every reached row can accommodate the switch.
- `link T j 1` is the arrow relation. `seen` is reflexive transitive closure from a specified root. `uniqueSource`, `goodSource` and `Stage.safe` give existence of an eligible root. `flip_old` checks column validity, `flip_stage` the new stage, `flip_detect` the recovery of the root, and `recoverSeen` the recovery of the set.
- `flip_inj` holds even for two different choices of eligible root. `step` counts via a relation that is total on the source and has at most one source for each target. This includes the deterministic topmost choice in the paper proof. No enumeration of the possible boards is used.
- `initial`, `step` and `final_bound` are combined by induction in `padded_mono`. The formal endpoint covers `j ≤ 1`, so the empty sequence is also permitted. At the endpoint the working symbols are already zero-based target symbols. `finish` keeps them and supplies the one-cell row with zero if required.

Run `./lean/check.sh` from the parent directory. The runner reads the toolchain and installed Mathlib packages from `FC`, defaulting to `~/lean/formal-conjectures`. It performs no package installation or project build. The proof uses only the assumptions listed by `#print axioms Latin.conjecture_6_2`. No computed certificate enters the Lean proof.
