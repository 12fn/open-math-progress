# The Lean proof

[EdgeDomaticRegularDigraphs.lean](EdgeDomaticRegularDigraphs.lean) proves in Lean 4 with Mathlib that Zelinka's problem has the answer yes for every k. It also proves which numbers of vertices are possible.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

Whoever wants to know what is proved has to read the structure `IsMM` near the beginning of the file and the statements at its end. Everything else in the statements is from Mathlib.

`E x y` means that there is an edge from `x` to `y`. So there are never two equal edges. `col x y` is its colour, one of the 2k + 1 numbers 0, …, 2k. If there is no edge from `x` to `y`, the value `col x y` has no meaning and is not used.

| Field of `IsMM k E col` | Meaning |
|---|---|
| `loopless`, `no_opposite` | No loops and no two opposite edges |
| `out_degree`, `in_degree` | k edges leave each vertex, and k edges enter it |
| `matching` | Two edges of the same colour with a common end, whatever their directions, are the same edge |
| `domatic` | For each edge from `x` to `y` and each other colour `c` there is an edge of colour `c` that ends in `x` or begins in `y` |

## The theorems

| Theorem | Statement |
|---|---|
| `exists_choose` | For every k there is an example with `(2k+1).choose k` vertices |
| `choose_dvd_card` | The number of vertices of any finite example is a multiple of `(2k+1).choose k` |
| `exists_iff_dvd` | For k ≥ 1 and n ≥ 1 there is an example with n vertices if and only if n is a multiple of `(2k+1).choose k`. The same holds for strongly connected examples |

The lemma `count_const` says a little more than `choose_dvd_card`: all sets of k colours occur equally often as the set of outgoing colours.

Strongly connected means that there is a directed path from each vertex to each other one (`Relation.ReflTransGen E x y`).

## How the proof goes

It follows the page, with two differences. The perfect matching between the sets of k and of k + 1 colours comes from Hall's theorem and not from the bracket rule (`exists_matching`). The construction of Section 4 is shown to be strongly connected directly, without the counting theorem (`closed_back`, `D_connected`).

## Not in the file

The bracket rule, the description of all examples in Section 6 of the page, and the remarks in Section 7.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
