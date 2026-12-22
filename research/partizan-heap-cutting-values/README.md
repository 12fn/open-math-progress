# A heap-cutting game: only the smallest even cut counts

**In plain English.** Two players, Left and Right, move in turn. There are heaps of tokens. **Left** may split a heap into 2 heaps. **Right** may also split a heap into 2 heaps, and Right has one more kind of move: split a heap into 5 heaps. No heap may be empty, and nothing is ever taken away. Whoever cannot move loses.

Right can do more than Left. How much is this worth? The answer is surprisingly regular, and Šimon Lomič conjectured it in 2019 from a pattern in the values of small heaps. **We prove it.**

**An example you can play.** As long as only splits into 2 are possible, every move adds one heap. So a heap of n tokens lasts exactly n − 1 moves.

- **Heaps of 1 to 4** cannot be split into 5. So 1 and 3 are won by the second player, 2 and 4 by the first.
- **A heap of 5: Right always wins.** If Right starts, Right splits it into five single tokens, and Left cannot move. If Left starts, the result is 1 + 4 or 2 + 3. Now no split into 5 is possible, and exactly 3 moves are left. Right makes the first and the last of them.
- **A heap of 6: whoever starts wins.** If Left starts, Left splits it into 3 + 3. Exactly 4 moves are left, and Left makes the last. If Right starts, Right splits it into 1 + 5. That is the heap of 5 with Left to move, and Right wins it.
- **A heap of 5 next to a heap of 6: Right always wins.** This is harder to see by hand. The values below give it at once.

**What a value is.** The value of a position tells all that matters when it is put next to other positions. Three values are needed here:

| Value | Moves | Meaning |
|---|---|---|
| 0 | none that helps anybody | whoever has to start loses |
| ∗ ("star") | either player can move to 0 | whoever starts wins. Two stars cancel: ∗ + ∗ = 0 |
| ↓ ("down") | Left can move to ∗, Right can move to 0 | a tiny advantage for Right |

"Tiny" means: ↓ alone is a win for Right, and so is ↓ + ↓ + ∗. But in ↓ + ∗ the player who starts wins. And a single free move for Left would outweigh any number of copies of ↓. In the game above the heaps have these values:

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| value | 0 | ∗ | 0 | ∗ | ↓ | ↓∗ | ↓ | ↓∗ | 2↓ | 2↓∗ | 2↓ | 2↓∗ |

The first four values repeat, and every time one ↓ is added. So 5 next to 6 has the value ↓ + ↓ + ∗, a win for Right.

**This is a small result.**

1. **The game, the pattern and the first case are Lomič's.** The thesis proves the case where Right may split into 3 heaps (Theorem 4.55), and the case where Right has no even cut (Theorem 4.51).
2. **What is added:** the proof for all other cases, and the remark that of Right's further moves **only the smallest even cut matters**. The proof is of the same kind as the one in the thesis.
3. **Status:** see the next two notes.

> **Checking status (22 December 2026):** hand proof, with programs as a check. **Nothing is checked in Lean.** One AI referee (Anthropic's Claude) checked the notes on which this page is based with its own program. It found no error in the proof of the conjecture. It asked for small additions, and supplied the stronger theorem that is stated below. The proof was then written out again for the stronger theorem, with the cases arranged in another way. A second AI referee, also Claude, read this version and the text of this page, and tested the theorem and the table "who wins" with other programs. It found no error. The programs in `audit/` are by the first referee. **There has been no peer review, and no human expert has checked this page.**

> **Prior-work audit (22 December 2026):** a separate AI audit looked for earlier answers. It found the two theorems of the thesis named above. For the other cases **we found no earlier proof**. The same day GitHub was searched in files for the topic, with no hit. GitHub search does not cover everything.

## The source

Šimon Lomič, [*Taking and Breaking Games*](https://www.itspy.cz/wp-content/uploads/2019/10/49_prace.pdf#page=139), master's thesis, Czech Technical University in Prague, 2019, supervisor Tomáš Valla. On p. 121 (PDF page 139) the thesis says, symbols retypeset:

> **Conjecture 12.** We conjecture that the game PB(1 | 1, 2k, a₁, a₂, …) with k ≥ 1, aᵢ ≥ 2k has arithmetic periodic canonical form sequence: C-sequence(PB) = 0 ∗ 0 ∗ … 0 ∗ (+↓).

The part 0 ∗ 0 ∗ … 0 ∗ has 2k terms. It is repeated, and each time ↓ is added. The list of open problems at the end of the thesis has the question again (p. 149, item 5).

**The notation.** A *c-cut* splits one heap into c + 1 nonempty heaps. PB(1 | 1, 2k, a₁, …) means: Left has the 1-cut only. Right has the 1-cut, the 2k-cut and the aᵢ-cuts. The game above is PB(1 | 1, 4). The *canonical form* is the simplest game with a given value. So equal values are enough.

**What stands.** Everything in the thesis that we used. The conjecture is true.

## The result

**Theorem.** Let Left have the 1-cut only, and let Right have the 1-cut and any further cuts, finitely or infinitely many. Let d be the least **even** number among Right's cuts. Then the heap of n tokens has the value

```math
\Bigl\lfloor\frac{n-1}{d}\Bigr\rfloor\cdot{\downarrow}\;+\;(\ast\text{ if }n\text{ is even}).
```

If Right has no even cut, the value is 0 for odd n and ∗ for even n.

So the odd cuts of Right change nothing, also if they are smaller than d. For Conjecture 12 we have d = 2k.

| Least even cut d of Right | Who proved it |
|---|---|
| none | Lomič, Theorem 4.51 (there Left may have further odd cuts too) |
| d = 2 (k = 1) | Lomič, Theorem 4.55 |
| d ≥ 4, other cuts all ≥ d: the open part of Conjecture 12 | here |
| d ≥ 4, also odd cuts smaller than d | here |

**Who wins with several heaps?** Add up the numbers ⌊(n − 1)/d⌋ over all heaps and call the sum m. Let e be the number of heaps with an even number of tokens.

| m | e even | e odd |
|---|---|---|
| 0 | second player | first player |
| 1 | Right | first player |
| 2 or more | Right | Right |

**Why it works.** Count the even heaps after a cut. If Right makes an odd cut, their number has the same parity as after a cut into two heaps. So odd cuts give nothing new. An even cut changes this parity, but it costs at least d tokens in the sum of the numbers n − 1, and that is worth one ↓. The full proof with all cases is in [PROOF.md](PROOF.md).

## What is ours and what is not

**Not ours:**

- **Lomič (2019):** the class of partizan cutting games, the pattern, the cases d = 2 and "no even cut", and the method, an induction over the values of all cuts.
- **Antoine Dailly, Éric Duchêne, Urban Larsson and Gabrielle Paris,** *Partition games* ([arXiv:1803.02621](https://arxiv.org/abs/1803.02621)): these games when both players have the same cuts.
- The theory of values, with 0, ∗ and ↓, is standard.

**Ours, as far as the audit found:** the cases with d ≥ 4.

**Related, but different:**

- Paul Ellis and Thotsaporn Aek Thanatipanonda, [arXiv:2203.02457](https://arxiv.org/abs/2203.02457): the game in which **both** players have the cuts 1 and 2c, with c ≥ 2, and also 1, 2c₁, 2c₂, …. There the values are numbers of the game of Nim. They repeat with period 12c, and each time 8 is added (Theorem 3). The cut numbers are the same as here, but the game is another one. Neither result gives the other.
- Kai Liang has several recent papers nearby. [arXiv:2608.17654](https://arxiv.org/abs/2608.17654) is on subtraction games, and its revised version credits Lomič's thesis. [arXiv:2608.13273](https://arxiv.org/abs/2608.13273) and [arXiv:2612.33204](https://arxiv.org/abs/2612.33204) study partizan octal games, where tokens are taken away. The audit found no cutting game of the present kind in them.

## What stays open

- **Other cuts for Left.** The theorem needs that Left has only the 1-cut. If Left also has the 2-cut and Right has the cuts 1 and 4, the formula fails already at n = 3.
- **Right without the 1-cut.** The thesis has theorems and open questions on such games, for example on PB(1 | 2, 4) (p. 149, item 6). They are not touched here.

## Check it yourself

```sh
sh check.sh        # about three seconds, needs only Python 3.9
sh check.sh all    # also the referee's programs, about one second more
```

| Program | What it does |
|---|---|
| [verify.py](verify.py) | Computes the values from the rules alone and compares them with the formula: 1440 heaps for Conjecture 12 with k up to 6, and 30,720 heaps for all 1024 lists of further cuts from 2 to 11. **It also tests five wrong formulas and two games outside the theorem. All seven are refused** ([verify.out](verify.out)) |
| [example.py](example.py) | The examples above and the table "who wins", by plain search through all moves without any values: 1840 collections of heaps ([example.out](example.out)) |
| [games.py](games.py) | The first check of the conjecture: 210 heaps, sizes up to 14, d up to 10. It compares the games directly and does not simplify them ([games.out](games.out)) |
| [audit/ref_heaps.py](audit/ref_heaps.py) (by the referee) | 1910 heaps for Conjecture 12, sizes up to 100, and five control games ([audit/ref_heaps.out](audit/ref_heaps.out)) |
| [audit/ref_heaps_ext.py](audit/ref_heaps_ext.py) (by the referee) | The stronger theorem: 10,240 heaps, all 256 lists of further cuts from 2 to 9 ([audit/ref_heaps_ext.out](audit/ref_heaps_ext.out)) |

The programs test finitely many cases. The statement for all n rests on the proof.

**Referee fixes applied.** The notes claimed that a wrong formula had been tested and refused, but no program did this. The test was added in `verify.py`. The facts about ↑ and ∗ are now a lemma with a proof, the case of small heaps is written out, and the stronger theorem is stated and proved. After the audit the credit for "no even cut" was added.

## Not checked

- We read the pages of the thesis with the theorems and the conjecture named above, not the whole thesis. We did not check the other papers.
- The audit covers what was public and findable on 22 December 2026. Recent or unindexed work may be missing.

## Use of AI

An AI system (OpenAI's GPT-6.3 Astra) found the conjecture in the thesis, wrote `games.py` and ran it. All 210 comparisons passed. It reported that it had a complete proof, but its run was interrupted by a usage limit before it wrote the proof down. The proofs here, the other programs, the refereeing, the audit and this text are by Claude models (Anthropic), in separate sessions. The work was directed by Finnegan Norris. Please cite Lomič for the game, the pattern and the first cases.
