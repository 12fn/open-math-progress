# A game with an empty core can have a strictly stable set, from four players on

**In short.** Several players can earn money together. Each group of players (a *coalition*) knows how much it could earn on its own. How should they share?

- The **core** consists of all ways to share against which no group can object: no group could give all its members more by working alone. Often the core is empty.
- A **strictly stable set** is a more modest idea. It is a whole set of ways to share, with two properties. Against each proposal *outside* the set, some group can object by pointing to a proposal *in* the set that is better for all its members and that it can pay by itself. And *between* two proposals in the set there is never such an objection, not even one where some members of the group only stay equal.

In a master's thesis of 2010 at Leiden University, A. Stolwijk introduced strictly stable sets and conjectured that a game with an empty core never has one.

1. **With four or more players this is not so.** There is a simple example with four players.
2. **With three players the conjecture is true** (for superadditive games; the exact condition is below).

**The example, by hand.** Players 1 and 3 sell, players 2 and 4 buy.

| group | can earn |
|---|---|
| a seller and a buyer: 12, 34, 14, 23 | ½ |
| two sellers 13, or two buyers 24 | 0 |
| any three players, or all four | 1 |
| one player | 0 |

*The core is empty.* Each group of three would have to get at least 1. There are four such groups, and each player belongs to three of them. So three times the total would be at least 4. But the total is only 1.

*The set.* Take all ways to share of the form

```math
(t,\ \tfrac12-t,\ t,\ \tfrac12-t),\qquad 0\le t\le\tfrac12 .
```

So both sellers get the same and both buyers get the same.

- *No objection inside.* If t goes up, the two sellers gain and the two buyers lose. So only the sellers could object, alone or together. But without a buyer they earn 0, and they would have to pay out more than 0. The same holds for the buyers if t goes down.
- *Every other proposal can be attacked.* If players 1 and 2 together get less than ½, they can point to a proposal in the set in which both get more. They get exactly ½ there, and this they can earn alone. The same goes for 3 and 4. If both pairs get exactly ½, the two sellers get different amounts, because the proposal is not in the set. Say seller 1 gets less than seller 3. Then buyer 4 gets less than buyer 2. So 1 and 4 are both badly off, and they can agree on a value of t in between that is better for both.

That is the whole proof. The step behind it: in the ordinary market with two sellers and two buyers this set *is* the core. If the groups of three become stronger, the core disappears, and the set stays strictly stable.

> **Checking status (23 December 2026):** short hand proofs, with exact computer tests for the examples. The notes behind this page were refereed once, by a separate AI session with its own programs. The verdict was "sound with fixes": one false sentence and one missing hypothesis, and no result had to be given up. The fixes are made here. The family of examples and the remarks on superadditivity come from that session. Their proofs were worked through again when this page was written. A second separate AI session then read all of this page, with the proof, and tested it with its own programs. The verdict was "ready with fixes", and the fixes are made here. **The program of this page does not test the theorem on three players.** It rests on four readings by AI sessions. The last one also tested the main step of the proof on random cases. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found the notion, under this name, only in the thesis, and no earlier answer to the conjecture. GitHub was searched for the name Stolwijk with these terms, code and issues, on the same day, with nothing relevant. Two papers that are close by title were not opened. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

A. Stolwijk, [*Solution Concepts in Cooperative Game Theory*](https://math.leidenuniv.nl/scripties/MasterStolwijk.pdf), master's thesis, Leiden University, 12 October 2010. On p. 59:

> Conjecture 7.16 If (N, v) has an empty Core, then (N, v) has not a Strictly Stable Set

Strictly stable sets are defined on p. 56 (Definition 7.12, in simpler form Theorem 7.13). On p. 59 the thesis adds: "in many games the Strictly Stable Set does not exist." This remains true, and nothing here contradicts the theorems of the thesis.

**In the usual terms:** a set is strictly stable exactly if it is a stable set of von Neumann and Morgenstern both for the usual (strong) domination and for weak domination ([PROOF.md, Section 1](PROOF.md#1-definitions)).

## What is proved

1. **For every n ≥ 4** there is a superadditive game with n players, an empty core and a strictly stable set. *(Superadditive: two separate groups never lose by joining.)*
2. **The example is not isolated.** Leave the pairs as they are and give the four triples any worths between ½ and 1. The set above is always strictly stable, and the core is empty exactly if max(v₁₂₃, v₁₃₄) + max(v₁₂₄, v₂₃₄) > 3/2.
3. **For three players:** a superadditive game with an empty core has no strictly stable set.

**The exact hypothesis in 3.** The thesis works with superadditive games "for now" (p. 9), but its general definition of a game does not ask for this. It matters how the core is defined:

- *Core = imputations that no other imputation dominates* (Definition 4.1 of the thesis). Then superadditivity can be dropped, as long as there is an imputation at all.
- *Core = imputations that give every group at least its worth.* Then it cannot be dropped. With v({1,2}) = 2, v({1,2,3}) = 1 and all other worths 0, this core is empty, but {(t, 1 − t, 0)} is strictly stable.

For superadditive games the two definitions agree (Theorem 4.2 of the thesis).

## What is not proved

- Which games with four or more players and an empty core have a strictly stable set.
- Conjecture 7.21 of the thesis (p. 61), "Every game has a Weakly Stable Set". We found no answer to it.

## What was known, and by whom

- **J. von Neumann and O. Morgenstern (1944):** stable sets and strong domination. They also describe the stable sets of all three-player games. Our theorem on three players can probably be read off from their list. We did not look it up.
- **Markets with sellers and buyers** (assignment games) go back to L. S. Shapley and M. Shubik. That every such market has a stable set was proved by M. Núñez and C. Rafels, J. Econ. Theory 148 (2013). The segment in our example is a familiar set in this theory.
- **W. F. Lucas and M. Rabie,** *Games with no solutions and empty cores*, Math. Oper. Res. 7 (1982), 491–500: there are games with an empty core and without any stable set.
- **A. Stolwijk (2010):** strictly stable sets and the conjecture.

What we add is the example with the family around it, and the proof for three players. For a specialist the example is a small step from the market of two sellers and two buyers.

## Check it yourself

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

Set `PYTHON` to choose an interpreter.

[check.py](check.py) works with exact fractions and straight from the definitions, over all coalitions. For 4, 5 and 6 players it checks that the game is superadditive, that the core is empty, that every imputation on a grid outside the set is dominated by the set, and that there is no strong, weak or dual domination among 13 points of the set. It checks the rule for the family in 256 games, and the example without superadditivity ([check.out](check.out)).

## Not checked

- The classical list of stable sets for three players.
- The papers named above, apart from the thesis, were not read for this page. They are cited from databases and from general knowledge.
- The quotation was compared with the text extracted from the PDF of the thesis, not with the page image.

## Use of AI

The notes, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Stolwijk for the notion and the conjecture.
