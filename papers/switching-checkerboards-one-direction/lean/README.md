# Switching checkerboards in one direction, in Lean 4

[Checkerboards.lean](Checkerboards.lean) proves the main results of [the paper](../paper/paper.pdf) in Lean 4 with Mathlib. They concern Conjecture 1 of D. Ellison, B. Jouve and L. Stone, arXiv:2212.07706v1. The definitions are at the top of the file, and Section 1 there reads like the paper.

**In short.** The main result is `theorem1`: the "if" half of the conjecture is true, for every size. We found no earlier proof of it. The file also has a 4 × 5 example for which the "only if" half fails.

**Known before.** That the "only if" half is false is due to Tony Newton, with fixed row and column sums ([24 November 2026](https://doi.org/10.5281/zenodo.24486283)) and over all row and column sums, by a 4 × 5 example ([3 December](https://doi.org/10.5281/zenodo.24802353) and [4 December 2026](https://doi.org/10.5281/zenodo.24805177)). The two exceptional pairs of the 4 × 4 ring are also Newton's. Our versions were found without knowledge of these deposits, and we have read only the abstracts. The last one says: "General hole-free sufficiency remains open." `theorem1` answers this. Our 4 × 5 matrix is another one than Newton's.

No `sorry`, no `native_decide`. The theorems below use only the axioms `propext`, `Classical.choice` and `Quot.sound`. The expected output is in [axioms.txt](axioms.txt).

## Theorems

`A → A'` means: a sequence of positive switches, possibly empty, leads from `A` to `A'`. `M = A' - A`. (i) = no height is negative. (ii) = the connected components of the sets "height at least L" are simply connected. The numbers of theorems, lemmas and corollaries are those of the paper.

| Name in the file | Plain statement |
|---|---|
| `theorem1` | Theorem 1, every size: equal row sums, equal column sums, (i) and (ii) imply `A → A'` |
| `theorem1_authors` | The same, with the class M(R, C) and with (i) in the form `M = sum of t C`, `t` natural numbers |
| `theorem1_noPits` | The same, with "no pits" in place of (ii) |
| `conjecture1If` | The "if" half of Conjecture 1 is true |
| `theorem2a` | The 4 × 5 matrix `M45` has zero row and column sums, satisfies (i), violates (ii), has a pit, and `A → A'` for all pairs with `A' - A = M45`. That a 4 × 5 example exists was known (Newton) |
| `card_pairs_M45` | There are exactly 256 such pairs |
| `not_conjecture1OnlyIf` | The "only if" half of Conjecture 1 is false (known: Newton) |
| `not_conjecture1` | So Conjecture 1 as a whole is false as stated (known: Newton) |
| `not_conjecture1OnlyIfFixedClass` | "Only if" is also false when the class M(R, C) is fixed first (known: Newton, and the Lean version by Google DeepMind) |
| `corollary3` | At most 3 rows or at most 3 columns: `A → A'` if and only if the row and column sums agree and (i) holds. For three rows see also Newton, whose abstract has "a constructive three-row theorem"; the case of two columns is Lemma 6.8 of Botta, Foster and Rimányi |
| `corollary4_negative` | For the two exceptional 4 × 4 pairs, (i) holds and `A → A'` fails (known: Newton) |
| `only_switch_A₀`, `only_switch_A₁`, `centre_A₀`, `centre_A₁` | In both starts only the switch with rows 1, 4 and columns 1, 4 is possible, and it makes the height in the centre -1 |
| `condI_of_reach` | (i) is necessary for `A → A'`, every size |
| `zeroMargins_of_reach` | `A → A'` implies equal row sums and equal column sums |
| `condII_iff_noPits` | Lemma 5: (ii) means that there are no pits (entries -1, 0, 1 and zero row and column sums) |
| `condIAuthors_iff` | (i) in the authors' form means: zero row and column sums and no negative height |

## What to check by eye

- **"Simply connected"** is a statement about cells here: a connected set of cells is simply connected if the cells of the plane outside it are connected, where two cells are neighbours if they share an edge. The paper uses the same criterion. That it agrees with the topological notion for unions of closed squares is *not* proved in the file.
- `Conjecture1` is stated for all sizes and all `M` with entries -1, 0, 1 and zero row and column sums, and "for all pairs" means all pairs of (0,1)-matrices with difference `M`. This is the first reading in the paper.
- Rows, columns and cells are numbered from 0 in the file and from 1 in the paper.

## How the proof of Theorem 1 differs from the paper

The idea is the same: find a region that can be lowered by one, then cut it into rectangles. The arguments with closed curves in the plane are replaced.

1. **One lemma instead of curves** (`potential`): numbers on the edges between cells that add up to zero around every vertex are the differences of a function on the cells.
2. **Finding a region** (`find_region`): instead of a shortest closed walk, take a smallest nonempty set of arcs in which every arc has a successor (`chordless`). By the exchange argument of the paper, at most one of its arcs arrives at each vertex. The lemma gives a function `f` with these arcs as steps. No pits implies `f ≥ 0`, and the region is `f ≥ 1`.
3. **Cutting** (`cut`, `reach_region`): the chord separates the region, because its ends can be linked along the border of cells outside the region. The lemma then gives a function that tells the two sides apart. A region without inner corners contains a separate rectangle, which is switched directly.

The regions need not be connected here. They only must have no holes.

## Not in the file

- Theorem 2(a) for larger sizes and for the transposed size 5 × 4.
- Theorem 2(b): there is no such example for 4 × 4. (For at most 3 rows or columns it follows from `noPits_of_small`.)
- The positive part of Corollary 4: all other 4 × 4 classes are good.
- The table of small sizes, and the comparison with the literature on the Bruhat orders.

## Check it

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes about 15 seconds and ends with `LEAN CHECK PASSED`.

## Status

The proof is checked by Lean. The Lean code was written by a Claude model (Anthropic). A second AI session compiled it and compared the definitions and the final statements with the conjecture in arXiv version 1. It did not read the proof between them, which Lean checks. No human expert has checked it.
