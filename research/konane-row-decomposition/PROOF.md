# Proofs: rows in one-dimensional Konane that do not decompose

## 1. Rules, notation, known values

The board is one long row. White stones stand on even squares and black stones on odd squares, as on a chequered board. A stone jumps over a neighbouring stone of the other colour onto the empty square behind it, and removes the stone that it has jumped over. It may go on jumping in the same direction in the same move, but need not. A stone moves by 2 squares each time, so the colours always fit the squares. Who cannot move loses. Black is "Left", so positive values are good for Black.

As in the source, S(n) is a block of n stones that begins with a white stone, S(k, m) is two blocks with one empty square between them, and S(k, m·, n) is three blocks with **one** empty square after the first and **two** after the second. The colours follow the squares.

We use the usual language of combinatorial game theory: G ≥ 0 means that Black wins if White moves first, and G ≥ H means G − H ≥ 0. Values: \* = {0 | 0}, \*2 = {0, \* | 0, \*}, ↑ = {0 | \*}, ⇑ = ↑ + ↑. Put

```math
u=\uparrow+*=\{0,*\mid0\},\qquad n\cdot u=\{0\mid(n-1)\cdot u\}\quad(n\ge2).
```

These are standard facts (*Winning Ways*, *On Numbers and Games*). Also ↑ > 0, and u is neither ≥ 0 nor ≤ 0.

**Known values** (quoted in the source, p. 332):

- Ernst (1995): S(2k) = k · \*.
- Scott (1999): S(1, 2j) = j · ↑ + j · \* = j · u.

So the decomposition S(1, 2j) + S(2k) has the value j · u + k · \*.

## 2. The smallest example

**Claim.** S(1, 2·, 2) = ⇑. The stones stand on 0, 2, 3, 6, 7:

```
square   0  1  2  3  4  5  6  7
         W  .  W  B  .  .  W  B
```

Two small positions occur below. *A pair alone,* WB, has the value {0 | 0} = \*. *S(1, 2),* that is W . W B, has the value u = ↑ + \*, by Scott; directly: Black can jump over one stone (leaving a pair) or over two (leaving nothing to do), White can only jump and leaves nothing to do, so it is {\*, 0 | 0}.

**Black's moves.**

| move | what is left | value |
|---|---|---|
| 3 → 1 | W on 0, B on 1, and W on 6, B on 7: two pairs that never meet | \* + \* = 0 |
| 3 → −1 (two jumps) | the pair on 6, 7 | \* |
| 7 → 5 | W on 0 and 2, B on 3 and 5 | \*2 |

*The value \*2.* From W0 W2 B3 B5 Black can jump 3 → 1, which leaves the pair on 0, 1 and a dead stone, value \*, or 3 → −1, value 0. White can jump 2 → 4, which leaves the pair on 4, 5 and a dead stone, value \*, or 2 → 6, value 0. So it is {0, \* | 0, \*} = \*2.

**White's moves.**

| move | what is left | value |
|---|---|---|
| 2 → 4 | W on 0 and 4, W on 6, B on 7 | {0, \* \| 0} = u |
| 6 → 8 | S(1, 2) and a dead stone | u |

For the first line: Black's stone on 7 can jump to 5, which leaves the pair on 4, 5, value \*, or on to 3, value 0. White's only move is 6 → 8, value 0.

So

```math
S(1,2\cdot,2)=\{0,*,*2\mid u\}.
```

*Simplify.* The position is ≥ 0: if White begins, the result is u, and Black moves from there to 0 and wins. The options \* and \*2 each have the White option 0, which is at most the whole position. So both are reversible, and each may be replaced by the Black options of 0, of which there are none. What is left is

```math
S(1,2\cdot,2)=\{0\mid\uparrow+*\}=\Uparrow .
```

The decomposition would give S(1, 2) + S(2) = (↑ + \*) + \* = ↑. As ⇑ − ↑ = ↑ > 0, the two are different.

## 3. The infinite family

**Theorem.** For all j, k ≥ 1

```math
S(1,2j\cdot,2k)\ \ge\ (j+k)\cdot u .
```

Hence S(1, 2j·, 2k) is greater than S(1, 2j) + S(2k), by at least k · ↑. So the decomposition fails for **every** S(1, 2j·, 2k).

The second sentence follows from the first one: (j + k) · u − (j · u + k · \*) = k · u − k · \* = k · ↑ > 0.

### 3.1 Cells

Cut the row into cells {2i, 2i + 1}. A cell can hold a white stone on its left square and a black stone on its right square. We write

- **P** for a cell with both stones (a pair WB), **W** or **B** for a cell with one stone, **.** for an empty cell.

So S(1, 2j·, 2k) is W P…P . P…P with j and k letters P. All other cells are empty.

In terms of cells, a white stone can jump **to the right** exactly if its cell is P and the next cell has no white stone. Then its cell becomes empty and the next cell receives the white stone. If the next cell was B, it is now P, and the white stone may go on. Black jumps **to the left** in the mirrored way: the cell is P, and the cell before it has no black stone.

**Lemma 1 (direction).** In every position that can be reached from W P…P . W…W P…P (any numbers, also zero, of each letter), White jumps only to the right and Black only to the left.

*Proof.* Call a position *good* if the following holds: whenever a cell has a black stone and the next cell has a white stone, both cells are P. The starting positions are good.

In a good position no white stone can jump to the left. It would have to jump over a black stone in the cell before it, onto the left square of that cell. This square must be empty, but in a good position that cell is P. In the same way no black stone can jump to the right.

A jump to the right keeps a position good. Let the white stone go from cell i, which is P, to cell i + 1, which has no white stone. Then cell i is empty and causes no trouble. If cell i + 1 has a black stone and cell i + 2 has a white stone after the jump, this was so before the jump, when cell i + 1 was B and not P. That contradicts goodness. The mirrored argument holds for jumps to the left. ∎

**Dead stones.** From now on all positions are of the kind in Lemma 1. A W cell stays a W cell until a black stone jumps into it. So a white stone in a W cell can move or be removed only after a black stone has come from the right.

### 3.2 Three lemmas

For a, m, k ≥ 0 let

- **R(a, m, k)** = Pᵃ . Wᵐ Pᵏ (for a = 0 the empty cell is left out: Wᵐ Pᵏ),
- **T(a, m, k)** = W R(a, m, k) for a ≥ 1, and T(0, m, k) = W . Wᵐ Pᵏ with m ≥ 1.

So T(j, 0, k) = S(1, 2j·, 2k). In both cases put n = a + k, the number of pairs.

**White's moves in R and T.** Only the last P in a row of P's can move for White.

- The last P of Pᵃ: its white stone goes to the empty cell. This gives R(a − 1, m + 1, k), or T(a − 1, m + 1, k).
- The last P of Pᵏ: its white stone goes to the cell on its right. This gives R(a, m, k − 1), or T(a, m, k − 1), followed by an empty cell and a dead W. No black stone is to the right of it, and as the cell before it is empty, it does not block anything at once. Later white stones of Pᵏ land in the empty cells further left. So the dead stone has no influence.

In each case **n goes down by exactly 1.**

**Black's reply "take the first pair"** in R(a, m, k) with n ≥ 1, if the cell before R is empty:

- a ≥ 1: the black stone of the first P jumps over its own white neighbour, into the cell before R. This leaves R(a − 1, m, k).
- a = 0: the black stone of the first P of Pᵏ jumps over its white neighbour and then over all m single white stones, into the cell before R. This leaves R(0, 0, k − 1).

In both cases n goes down by 1. The black stone lands to the left of everything that still can move, with at least one empty cell after it. It is dead, and the cell directly before the new R is empty.

**Lemma 2.** R(a, m, k) + n · \* ≥ 0.

*Proof.* Induction on n. For n = 0 nobody can move. Let n ≥ 1 and let White begin. We show that Black can answer so that a position R' + n' · \* with n' < n and White to move is left (R' of the same form, n' its number of pairs, up to dead stones).

- *n even* (there is no \*). White moves in R, and n − 1 ≥ 1 pairs are left. Black takes the first pair. Now n − 2 pairs are left, an even number, and White is to move.
- *n odd, White removes the \*.* Black takes the first pair. Now n − 1 pairs are left, an even number.
- *n odd, White moves in R.* Now n − 1 pairs are left, an even number. Black removes the \*.

By induction Black wins each time. ∎

**Lemma 3.** If n = a + k is odd, then the position P . … . R(a, m, k), with at least one empty cell between P and R, is ≥ 0.

*Proof.* Let White begin.

- *White moves in R.* An even number n − 1 of pairs is left there. Black's stone in the front P jumps over its white neighbour to the left and is dead. What is left is ≥ 0 by Lemma 2.
- *White moves the front P.* Its white stone, call it w, goes one cell to the right, into an empty cell. Black takes the first pair of R. If w stands directly before R, the black stone jumps over w too, into the empty cell before it. Otherwise it lands in the empty cell directly before R, and w stands further left. In this case w and the black stone stay in different cells, no black stone ever enters the cell of w unless Black wants to, and later black stones that jump left end in the empty cell before what is left of R, because that cell then has no white stone. So w is dead. The even number n − 1 of pairs is left, and Lemma 2 applies. ∎

**Lemma 4.** T(a, m, k) ≥ n · u for n = a + k ≥ 1.

*Proof.* Induction on n.

*n = 1.* T(1, m, 0) = W P . Wᵐ. White's only move leaves no black stone at all, value 0. Black's stone can jump once, which leaves the cell P and dead stones, value \*, or twice, value 0. So the value is {0, \* | 0} = u.

T(0, m, 1) = W . Wᵐ P with m ≥ 1. White's only move leaves nothing to do, value 0. Black's stone jumps to the left, first over its own white neighbour and then, if Black likes, over the m single white stones one after the other. If it goes over all of them, it lands in the empty cell after the lone W, value 0. If it stops one jump earlier, it stands in the first cell of Wᵐ. This cell is now P, it has an empty cell on both sides, and all other stones are dead, value \*. So Black has the options 0 and \* and perhaps more. More options for Black do not make a position worse for Black. So the value is ≥ {0, \* | 0} = u.

*n ≥ 2.* We have n · u = {0 | (n − 1) · u}. By the definition of ≥ two things must be shown:

1. *No White option G of T(a, m, k) satisfies G ≤ n · u.* Each such G is, up to dead stones, a T with n − 1 pairs, so G ≥ (n − 1) · u by induction. If G ≤ n · u, then (n − 1) · u ≤ n · u and u ≥ 0, which is false.
2. *The Black option 0 of n · u does not satisfy 0 ≥ T(a, m, k).* For this it is enough that Black has a move from T(a, m, k) to a position that is ≥ 0.

For the second point let first **a ≥ 1.** The black stone of the first P of Pᵃ jumps over its white neighbour into the cell of the lone W at the far left. This leaves n − 1 = a − 1 + k pairs in R(a − 1, m, k).

- If n − 1 is even, it goes on and jumps over the lone W too. What is left is R(a − 1, m, k) and a dead black stone, ≥ 0 by Lemma 2.
- If n − 1 is odd, it stops. The far left cell is now a P, and after an empty cell R(a − 1, m, k) follows. This is ≥ 0 by Lemma 3.

Now let **a = 0,** so m ≥ 1 and k = n ≥ 2. The black stone of the first P of Pᵏ jumps to the left.

- If k is odd, it jumps over all m single stones and lands in the empty cell after the lone W. The lone W is dead, and R(0, 0, k − 1) is left, with an even number of pairs, ≥ 0 by Lemma 2.
- If k is even, it stops in the first cell of Wᵐ. This cell is now P. The other single stones are gone, there is at least one empty cell after it, and then R(0, 0, k − 1) follows, with an odd number of pairs. This is ≥ 0 by Lemma 3. (The cell before this P is empty, so its black stone can jump to the left as in the proof of Lemma 3. The lone W at the far left is dead.) ∎

The theorem is Lemma 4 for T(j, 0, k). ∎

**Remark.** The program finds equality, S(1, 2j·, 2k) = (j + k) · u, in all 36 cases with at most 20 stones. We have not proved this. The theorem does not need it.
