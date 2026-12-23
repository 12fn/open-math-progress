# Bargaining with three players, the proposer in the hot seat

**In short.** Some players want to divide a pie. They take turns in proposing a division. A proposal passes only if all others accept it. In the version studied by Bram Driesen in 2021 the *proposer* takes the risk: after a rejected proposal the proposer is thrown out with a fixed probability 1 − δ and gets nothing. Then the next player proposes. So it is better to answer than to propose.

A strategy for every player is an *equilibrium* (here: a subgame perfect equilibrium, SPE) if at no point of the game anybody can gain by doing something else. Driesen showed that with *linear* utility, where half a pie is worth exactly half as much as a whole one, all equilibria give the same payoffs. The paper ends with remarks on *concave* utility, where the first bites are worth more than the last ones. There it has a conjecture on three players: there are equilibria in which the two who answer get only what they would get if nobody ever agreed, and the proposer takes the whole rest.

**This page has two results.**

1. **The conjecture is true,** for every strictly concave utility and every δ, if all three players have the same utility function. Disagreement is understood as in the paper (Lemma 2 there).
2. **For two players we found the exact condition under which the payoffs are unique for every δ.** The remarks in the paper mention in passing that there is a unique equilibrium with immediate agreement for two players. This is true for many usual utility functions, but not for all. A small example with exact numbers is below.

**The example, to be checked by hand.** Two players, δ = 1/3, the same utility u for both:

| share of the pie | 0 | 3/10 | 1/2 | 7/10 | 1 |
|---|---|---|---|---|---|
| utility u | 0 | 11/20 | 17/20 | 19/20 | 1 |

The gains per unit of pie are 11/6, 3/2, 1/2, 1/6. They fall, so a strictly concave function passes through these points. Ann always proposes 1/2 for each. Bob always proposes 3/10 for Bob and 7/10 for Ann. Each accepts exactly what the other offers, or more.

- *Bob is asked.* Accepting gives 17/20. Rejecting gives a 1/3 chance that Ann stays and Bob proposes, worth 11/20, and a 2/3 chance of the whole pie: 11/60 + 2/3 = 17/20. The same.
- *Ann is asked.* Accepting gives 19/20. Rejecting gives 1/3 · 17/20 + 2/3 = 19/20. The same.
- *Offering less* leads to a rejection. Ann would get 1/3 · 19/20 < 17/20, and Bob 1/3 · 17/20 < 11/20.

So this is an equilibrium. With the names exchanged it is another one, and there is a third one in which both propose the same division. In the first two the proposer gets 0.85 or 0.55. In the third one the proposer gets something in between, which depends on the rest of the function (0.723… for the function given in PROOF.md).

> **Checking status (23 December 2026):** hand proofs, with exact and numerical tests. The notes behind this page were refereed once, by a separate AI session with its own programs. That session found that the notes had taken the uniqueness for two players from the paper without proof and that it is not true in general. It gave the example, the exact condition and new proofs. They were worked through again step by step when this page was written, without finding an error, and three points were added then: the proof for power functions, the explicit function for the example, and the statement for δ → 1. The text of this page, with all proofs and these three points, was then refereed once, by another AI session. Its corrections are included. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found nothing on this conjecture or on the condition, after a short search. The literature on bargaining is large, and we did not look through it. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

Bram Driesen, [*A Bargaining Game with Proposers in the Hot Seat*](https://doi.org/10.3390/g12040087), Games 12 (2021), 87. From the concluding remarks (Section 5, p. 8):

> These results depend crucially on the assumption that players have linear utility functions. When we assume that utility functions are concave, then the expected payoffs of perpetual disagreement are no longer efficient. Then, we are in more familiar waters—for two players, there is a unique SPE that entails immediate agreement; its corresponding payoffs converge to the Nash bargaining solution as δ tends to one. For three players, there may be other SPEs besides the stationary one. Specifically, we conjecture that there are SPEs that give the two responders their disagreement utility (i.e., the expected utility from perpetual disagreement) and the proposer the remainder of the pie.

**What stands.** All numbered results of the paper. They are about linear utility and nothing here touches them. The sentences above are remarks at the end, without proofs, and the paper says that uniqueness was shown for linear utility.

**What "disagreement" means.** In Lemma 2 (p. 7) the payoff from perpetual disagreement is computed as follows: nobody agrees as long as all n players are in the game, and once a player is out, the others play an equilibrium of the smaller game. We use it in the same way for concave utility.

## What is proved

The utility u is the same for all players, continuous, strictly increasing and strictly concave, with u(0) = 0 and u(1) = 1. As in the paper, the answers are given at the same time, and only strategies without randomising are considered.

**Theorem 1 (two players).** The equilibrium payoffs are unique for every δ in (0, 1) if and only if the product

```math
P(t)=(1-u(t))\,(1-u(1-t))
```

is strictly increasing for t from 0 to 1/2.

- The condition holds for all power functions $`u(s)=s^p`$ with 0 < p < 1, for $`u(s)=2s-s^2`$ and for constant absolute risk aversion, $`u(s)=(1-e^{-as})/(1-e^{-a})`$ with a > 0.
- It fails for the function in the example: there P(3/10) = P(1/2) = 9/400. It also fails for the polynomial $`u(s)=1-\frac1{10}(1-s)-\frac9{10}(1-s)^{10}`$. For the polynomial the differences do not even vanish for δ → 1. So the statement about the Nash bargaining solution needs a condition too.

**Theorem 2 (three players).** For every such u and every δ there is an equilibrium with immediate agreement in which the two responders get exactly their disagreement utilities, in the sense of the paper, and the proposer gets the remainder of the pie. So the conjecture is true. If the condition of Theorem 1 holds, no equilibrium gives a responder less.

The proofs are in [PROOF.md](PROOF.md).

**A weak point of the equilibrium in Theorem 2.** It uses the fact that the two responders answer at the same time. After a deviation both reject everything, even good offers, because one of them alone cannot make an offer pass. Such behaviour is weakly dominated (accepting a good offer never hurts and could help). With answers one after the other the question is a different one.

**A remark on words.** One could also read "perpetual disagreement" as: nobody ever agrees, not even the last two. Then the payoffs would be smaller, and no equilibrium would push a responder down so far (Proposition 4 in PROOF.md). This is not the meaning in the paper.

## What is not proved

- Nothing is said about different utility functions for the players, about mixed strategies, or about four and more players.
- For a given δ, the condition of Theorem 1 is enough for uniqueness, but not always needed. It is exact only for "every δ".

## What was known, and by whom

- **Driesen (2021):** the game, all results for linear utility, and the conjecture.
- **Conditions of this kind are familiar.** Rubinstein's classical theorem on two players also needs an assumption on preferences ("increasing loss to delay") for uniqueness, and without it there can be several equilibria.
- The method with a largest and a smallest equilibrium payoff is the standard one of Shaked and Sutton. The paper uses it too.

## Check it yourself

```sh
sh check.sh        # about one second, needs Python 3.9
```

Set `PYTHON` to choose an interpreter.

[check.py](check.py) checks the example with exact fractions and tests the rest with ordinary floating point numbers: the condition for nine utility functions, the bounds in the proof of Theorem 1 for four values of δ, equilibria with different payoffs for the polynomial, and the inequalities of Theorem 2 for four utility functions and three values of δ ([check.out](check.out)). The theorems rest on the proofs.

## Use of AI

The notes, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Driesen for the game and the conjecture.
