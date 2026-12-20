# What the Lean theorem means

Run `FC="$HOME/lean/formal-conjectures" ./scope lean/check` from the project root. This uses Lean 4.33.1 and the built Mathlib from that checkout. It builds the local modules in order, with no calls to the search program. The final theorem in [Result.lean](Result.lean) is

```lean
theorem maximum :
    (∀ p : Fin 17 → Fin 17, Function.Bijective p → swaps sorter p ≤ 53) ∧
    (∃ p : Fin 17 → Fin 17, Function.Bijective p ∧ swaps sorter p = 53)
```

## Relation to the sources

Bendkule [§4.1 and Table 4, p. 6](https://doi.org/10.6084/m9.figshare.35306311.v1) fixes a sequence of comparator pairs, draws a permutation, and sums the probabilities of strict reversals immediately before each comparison. Here the same indicators are summed on one input, then maximized over the permutation space. [The catalogue](https://bertdobbelaere.github.io/sorting_networks_avgswaps.html#N17L71D12) gives the ordered layers. The formal problem is the follow-up in item 7 (unpublished note).

| Source concept | Lean object and interpretation |
|---|---|
| 17 labelled wires, distinct ordered keys | `Wire := Fin 17` for both indices and values. `p j` is the initial rank on wire `j`. `Function.Bijective p` means each rank occurs exactly once. Relabelling 1 through 17 by subtracting one preserves all comparisons. |
| Table 4 witness `Sort_LS_17_71_12.json` | The first definition in [Data17.lean](Data17.lean), `sorter : List Gate`, lists the file's `nw` pairs in order. Each pair consists of two `Fin 17` values. The source already uses zero-based endpoints. Disjoint gates in each row can be executed in sequence. |
| Comparator and its indicator | [Network.lean](Network.lean) uses `compareKeys` with `writePair` to exchange just the two endpoints when the second value is less than the first. `swaps` adds exactly that indicator before recursing on the resulting state. It evaluates every gate. |
| Missing worst case | `maximum` proves the two defining conditions of a maximum. Its second conjunct uses the explicit input `witness`. The file lookup in that function uses an in-range index for every wire. The bijectivity and score are checked separately by the kernel. |

## Why the packed check implies the universal bound

* Logical lane `s` is bit `s` of a natural number. The column on a wire has a 1 in that lane for a **small** key, complementing the binary convention of the Python simulation. Thus the first output is OR and the second AND. `Rep p r x s` states exactly that the bits are the predicates “rank below r” on the current state. `stepRep` proves preservation. `flagSpec` identifies an active gate, and `tallyStep` proves the directed trace difference identity in [proof.md](../proof.md).
* [Checker.lean](Checker.lean) uses `initial` for the 17 input columns, `full` for the active lanes and `stride i` for the offset that inserts wire `i`. The proof needs no assumption about a closed form for these columns. The finite test checks that lane zero is active and empty. For every active source missing `i`, `goodStep` checks that shifting by `stride i` reaches an active lane with exactly that wire added. `advance` derives this pointwise. All wires are covered via `List.mem_finRange`.
* [Planes.lean](Planes.lean) interprets eight natural numbers as eight bit planes, least significant first. `readAt` decodes one lane. `readSum` proves correctness of the repeated increments by newly appearing flags. The source label is at most 53 by `capAt`, so adding at most 71 fits below 256. `gtCorrect` proves correctness of the bitwise comparison. `edgeAt` translates `goodEdge` into the potential inequality.
* `sound` builds a chain by induction on rank. Surjectivity supplies the position to insert and injectivity makes it unique. The tally starts at zero, is bounded by the label after each insertion, and at rank 17 equals the total score. The check bounds every active label by 53, so no separate identification of the final lane is needed.
* `certificate`, `witnessValid` and `witnessScore` are all proved by `decide +kernel`. [Mutate.lean](Mutate.lean) separately proves rejection of the damaged labels and failure of the altered witness. The reported dependencies of `Sort17.maximum` are `propext`, `Classical.choice` and `Quot.sound`.

## Boundary of verification

The theorem refers to the explicit Lean list. Connecting the list to the published files is an external transcription check. [audit.py](audit.py) independently parses the Lean gate list, witness and label expressions, comparing them to the JSON and certificates. [check.py](../check.py) compares the JSON with the HTML rows and verifies the layer structure. The human-readable gate list also appears in [proof.md](../proof.md). The generator only writes data. Incorrect labels cannot justify the theorem without passing the proved checker. The Lean theorem makes no claim about the mean, architectural optimality or sorting validity.
