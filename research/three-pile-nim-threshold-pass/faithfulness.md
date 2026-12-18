# Faithfulness: `PassNim.lean` against Integers 23 (2023) #G3, Definition 4.1 and Conjecture 1

Paper text (p. 15, quoted from the journal PDF, https://math.colgate.edu/~integers/xg3.pdf):

> Definition 4.1. Suppose that there are three piles of stones and two players take turns removing stones
> from the piles. In each turn, the player chooses a pile and removes at least one stone and at most all the
> stones. The player who removes the last stone is the winner. The position of the game is represented by
> four coordinates (s, t, u, p), where s, t, and u represent the numbers of stones in the first, second, and
> third piles, respectively. Here, we define p = 1 if the pass-move is still available, and p = 0 otherwise.
> Let m be a fixed natural number, and a pass-move is allowed when the total number of stones s + t + u ≥ m.
> Once a pass-move has been used by either player, it is no longer available.
>
> Conjecture 1. Suppose that m = 4k for a natural number k. Then in the game of Definition 4.1,
> {(x, y, z, p) : (x, y, z, p) is a P-position} = {(x, y, z, 0) : x ⊕ y ⊕ z = 0}
> ∪ {(x, y, z, 1) : x + y + z < m and x ⊕ y ⊕ z = 0} ∪ {(x, y, z, 1) : x + y + z ≥ m and x ⊕ y ⊕ z = 1}.

| Paper | Lean (`namespace PassNim`) | Notes |
|---|---|---|
| position (s, t, u, p) | `structure Pos` with `x y z : ℕ`, `pass : Bool` | `pass = true` is p = 1, `pass = false` is p = 0 |
| "chooses a pile and removes at least one stone and at most all the stones" | `Move.take1/2/3`: one pile replaced by any `x' < x`, other piles and `pass` unchanged | x' = 0 is "all the stones" |
| "a pass-move is allowed when … s + t + u ≥ m"; "p = 1 if the pass-move is still available"; "once used … no longer available" | `Move.pass x y z : m ≤ x + y + z → Move m ⟨x,y,z,true⟩ ⟨x,y,z,false⟩` | a pass needs the flag and the threshold, leaves the piles, clears the flag. One pass in the whole game, by either player, because the flag is part of the position |
| "The player who removes the last stone is the winner" (normal play) | `IsP` / `IsN` (mutual inductive): `IsP p` iff every move from p leads to an `IsN` position; `IsN p` iff some move leads to an `IsP` position | a position with no moves is `IsP`: the player to move loses. See the note on the pass below |
| P-position, N-position (Definition 1.2: previous / next player wins with correct play) | `IsP (Move m)`, `IsN (Move m)` | least fixed points. `move_wf` proves every play is finite; `not_isP_and_isN` and `outcome_of_kernel` then show the two classes are disjoint and (for this game, by `conjecture1`) cover all positions, so they are the usual outcome classes |
| nim-sum ⊕ (Definition 1.1, bitwise sum mod 2) | `^^^` on `ℕ` (`Nat.xor`) | `Pos.nimsum p = p.x ^^^ p.y ^^^ p.z` |
| the conjectured set | `ConjP m p`, a three-way disjunction in the paper's order | `conjecture1'` restates it with explicit coordinates and no auxiliary definitions |
| m = 4k, k a natural number | `Move (4 * k)`, `k : ℕ` | Lean's `ℕ` includes k = 0 (m = 0), a case the paper does not consider; the theorem is true there too. For k ≥ 1 the statements coincide |

Main theorem:

    theorem conjecture1 (k : ℕ) (p : Pos) :
        (IsP (Move (4 * k)) p ↔ ConjP (4 * k) p) ∧ (IsN (Move (4 * k)) p ↔ ¬ ConjP (4 * k) p)

Points a reader should check, and how they were settled:

1. **Is the pass a move for the purpose of "last stone wins"?** The paper's winner is the player who removes
   the last stone. With m ≥ 1 a pass is never possible when no stones remain (total 0 < m), so "cannot move"
   and "no stones left" coincide, and after the last stone is removed the opponent has no move of any kind.
   Normal play on `Move m` is therefore the paper's rule. (For m = 0, outside the paper, a pass would be
   possible on the empty board; the Lean statement for k = 0 is about normal play on `Move 0`.)
2. **Is the threshold tested on the current total?** Yes: "a pass-move is allowed when the total number of
   stones s + t + u ≥ m", and `Move.pass` requires `m ≤ x + y + z` at the position where the pass is made.
   The paper's remark "If m = 1, then the game … is the traditional three-pile Nim with a pass-move" (no pass
   from the terminal position) confirms this reading.
3. **Does a pass change the piles or count against the threshold?** No; the piles are unchanged and only the
   flag changes.
4. **Ordered piles.** Positions are ordered triples, as in the paper; nothing depends on the order.
5. **Sanity examples in the file:** the empty position is `IsP` for m ≥ 1; `IsN (Move 3) ⟨1,1,1,true⟩`
   shows the formula fails for m = 3, as the paper's "m not a multiple of 4" remark suggests.

What is not formalised: Grundy values (the conjecture is only about P-positions), and the remarks on other
numbers of piles and other m in `proof.md` Section 4.
