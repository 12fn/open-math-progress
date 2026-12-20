# What the Lean theorem means

The source is [Friedman's November 2011 problem](https://erich-friedman.github.io/mathmagic/1111.html), 7 × 7 Chessboards, Bishops, row 0 and column 4. The general question is specialized to bishops and the five integers in the closed interval. This item is a web table.

In [Main.lean](Main.lean), `Bishop.optimum` has type

```lean
(∃ b : Board, Balanced b ∧ pieces b grid = 19) ∧
(∀ b : Board, Balanced b → 19 ≤ pieces b grid)
```

## Correspondence with the source

| Object | Definition in [Bishop.lean](Bishop.lean) |
|---|---|
| 7 × 7 board | `grid` lists 0 through 48 once each. Square x has row x / 7 and column x % 7. The inverse is 7r + c. |
| Placement | `Board` assigns a Boolean to each natural number. True on the grid means one bishop, false a vacancy. Values off the grid are never consulted for the problem. Every subset is represented. |
| Four bishop directions | `ray x d y` tests two row orders and the two diagonal equations. For x = (r,c), y = (s,f), equal differences are written r + f = s + c to avoid natural subtraction. Equal sums are r + c = s + f. Strict row comparisons exclude x. The four combinations appear once in `dirs`. |
| Blocking and attacks | `hits` counts directions for which some square on the ray is occupied. Each such ray has exactly one nearest bishop. It attacks the vacancy and blocks all bishops further along that ray. Different rays have no common square. |
| Equal use of 0 through 4 | `freq` filters for vacancies with the specified hit count. `Balanced` quantifies over a positive common frequency and every `Fin 5`. `size` proves those five counts together with the bishops account for the board. |
| Minimization | `pieces` counts occupied squares. `witness` checks the explicit example at frequency 6. `lower` quantifies over arbitrary boards. |

The source gives no move history. No legality, bishop independence or symmetry restrictions are imposed. If zero common frequency were allowed, `size` forces 49 bishops in that case, so the minimum would be unchanged. The adjacent [0,3] example supplies a blocking control in [control.py](../control.py).

## How the lower bound is checked

1. `side p` uses x modulo 2, the parity of the coordinate sum because 7 is odd. [Events.lean](Events.lean) proves `sameSide` for all rays and `see` for their bitwise evaluation. `partition` in Main proves additivity over the two sides.
2. For each parity p the board data can be encoded as 25 bits at indices x / 2. Slot i encodes square 2i+p. For odd squares slot 24 is immaterial. [Packing.lean](Packing.lean) proves `encode` for arbitrary Boolean data. Write the encoding as a high part less than 4 and a low part j less than 2^23.
3. For fixed high part, a natural number stores a predicate on all low parts. Bit j of `full 23` is true for every such j. `wave_bit` proves the repeating bit patterns for the low input bits. `variable_bit` recovers each input bit, including high bits, at the desired position. Bitwise operations therefore evaluate a Boolean expression on these boards simultaneously.
4. `event_bit` verifies the events piece, vacancy hit at most once, vacancy hit at least three times, vacancy hit four times, and vacancy hit zero times. `truth` is a five-Boolean truth table. `totals` translates the event counts into the frequencies of the ordinary board. Counting the concatenation of the high and four lists gives weight h3 + 2h4.
5. The counters hold six bit planes. `increment` accounts for any carry and `counter_value` proves exactness for fewer than 64 inputs. The longest event list has at most 50 entries. `ge_bit` proves the threshold comparison.
6. [Compute.lean](Compute.lean) uses `decide +kernel` to check eight equalities to the full mask. Every bit of every batch satisfies `checks`. [Bounds.lean](Bounds.lean) proves `extract` and `bound`, turning the bitwise inequalities into the ordinary finite lemma in [proof.md](../proof.md) for all boards. [Main.lean](Main.lean) proves the arithmetic contradiction, splitting the weight bounds by the even bishop count when the common frequency is seven.

## Replay and scope

From the problem directory run `FC=~/lean/formal-conjectures bash replay.sh lean`. The wrapper uses the installed 4.33.1 toolchain named by FC, makes the existing library paths available and rebuilds each local dependency. Only Lean's standard library is needed. All theorem checks use the kernel. The C++ code and census are absent from the Lean dependency chain. The final axiom audit lists `propext`, `Classical.choice` and `Quot.sound`.

[negative.py](negative.py) asks the same Lean checker to verify two deliberately false statements. It checks for a specific negative decision, so an unrelated compilation failure does not count as a rejection. The theorem establishes the minimum. The number of labelled placements is checked separately in C++.
