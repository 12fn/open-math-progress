# When is the slot machine most likely to be good also the best one to play?

> **Checking status (24 December 2026): AI-generated, read by two AI referees, no human review.** An AI agent (Claude) wrote the [proofs](proof.md). Two fresh AI referees (Claude), working separately, read every proof and wrote programs of their own. They found no false theorem. The first found two gaps that were easy to close. The second, on our other machine, found one statement that said slightly more than its proof (Theorem A, part 3, on ties) and some wording to correct. All of this is done. The short version of the checks also passed on that machine; the full version was not run there. A separate AI audit looked for prior work. There is no Lean proof.

A row of slot machines stands in front of you. Each one is good or bad. You know how often a good and a bad machine wins, and you have some knowledge of which machines are good. For example: "one of these two is good, but hardly both". After every play you learn a little more.

**Is it always best to play the machine that is most likely to be good? No. With three machines we know exactly for which starting knowledge the answer is yes. The test is one line: of three products, the smallest must occur at least twice.**

**Links:** [proofs](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [referee report](audit/AUDIT.md) · [the earlier page](../feldman-bandit-many-arms/)

## The test

Write the starting knowledge as weights. $`W(K)`$ is the weight of the case "the good machines are exactly those in the set $`K`$". The weights need not sum to 1. For three machines form

```math
\alpha_1=W(\{1\})\,W(\{2,3\}),\qquad\alpha_2=W(\{2\})\,W(\{1,3\}),\qquad\alpha_3=W(\{3\})\,W(\{1,2\}).
```

```math
\text{The smallest of }\alpha_1,\alpha_2,\alpha_3\text{ occurs at least twice.}\qquad\text{(M)}
```

If all weights are positive and (M) holds, *the rule* "always play a machine that is most likely to be good" is best. It is best for every number of plays, and for every goal of the form "at least $`k`$ wins". If (M) fails, the rule fails for some number of plays and some goal.

The weights of "none is good" and "all are good" do not matter. In words: take away what is known about each machine alone. Then two machines must relate to the third in the same way, and they must be at least as positively related to each other as to the third.

## A counterexample to follow by hand

Good machines always win here, and bad ones never. You have two plays and want at least one win. Think of 14 tickets. One is drawn, and it names the good machines.

| Good machines | none | 1 | 2 | 3 | 1 and 2 | 1 and 3 | 2 and 3 | all |
|---|---|---|---|---|---|---|---|---|
| Tickets | 1 | 1 | 2 | 2 | 3 | 3 | 1 | 1 |

The test: $`\alpha_1=1\cdot1=1`$, $`\alpha_2=2\cdot3=6`$, $`\alpha_3=2\cdot3=6`$. The smallest product occurs once. So the test fails.

![The two decision trees](figures/example.svg)

* **The rule.** Machine 1 is good on 8 tickets, machines 2 and 3 on 7 each. So the rule plays machine 1. After a loss 6 tickets are left. Machine 2 is good on 3 of them, and so is machine 3. The rule wins with chance $`(8+3)/14=11/14`$.
* **Better.** Play machine 2 first. It wins on 7 tickets. After a loss 7 tickets are left, and machine 3 is good on 5 of them. This wins with chance $`(7+5)/14=12/14`$, and no plan does better.

Machine 1 is the likeliest one, but its loss leaves two machines that are rarely good together and hard to tell apart. A loss of machine 2 speaks for machine 3.

## The results

An *arm* is a machine. A good arm pays amounts with law $`F`$, a bad arm with law $`G`$. You start with a fund $`u`$, play $`n`$ times, and want the largest expected value of $`\phi(\text{final fund})`$. "At least $`k`$ wins" is one choice of $`\phi`$. We assume that a play of a good arm is at least as good as a play of a bad arm, from every fund:

```math
E\,\phi(u+X^F)\ge E\,\phi(u+X^G)\qquad\text{for every }u.\qquad\text{(C)}
```

This condition is due to Chen, Lin and Zhang. A *tilt* of $`W`$ multiplies $`W(K)`$ by a positive factor for each arm in $`K`$. The results of plays change $`W`$ by tilts.

1. **Three arms, all weights positive: an exact answer.** The rule is best for all laws, all $`n`$ and all $`\phi`$ with (C) **if and only if** (M) holds. For "only if", the goals "at least $`k`$ wins" with win chances $`1/2`$ and $`1/3`$ are enough. The number of plays needed can be large, and the loss can be tiny. For 153 of 954 priors in a test of the first referee, no failure appeared up to 17 plays; there only the proof says that one comes. "All weights positive" excludes the prior "exactly one good arm". For three arms, the "if" part also holds with zero weights (item 3), and it then contains the theorem of the [earlier page](../feldman-bandit-many-arms/). That theorem holds for any number of arms, and this one does not. The condition (M) itself is known in another field, see [below](#who-proved-what). What we add is that it decides the bandit question. ([Theorem A](proof.md#1-set-up-and-results-for-one-play-at-a-time))
2. **The earlier condition is not necessary.** The earlier page assumes that the arms are independent, or independent and then reweighted by the number of good arms (condition (P)). For three arms and positive weights this means $`\alpha_1=\alpha_2=\alpha_3`$. Take weight 1 for all eight sets, except $`W(\{1,2\})=2`$. Then the products are 1, 1, 2. So (M) holds, (P) does not, and the rule is best.
3. **Three arms, some weights 0.** (M) is still enough. If (M) fails, the rule fails for some tilt of $`W`$, already for two plays and the goal "one win". If the three weights of "exactly one good arm" are positive, the rule also fails from $`W`$ itself, for suitable $`n`$ and $`k`$. Without that we do not claim a failure from $`W`$ itself.
4. **Four or more arms: a necessary condition only.** Let all weights be positive. If the rule is best at every tilt of $`W`$, then every three arms pass the test, whatever is known about the others. This is condition (HTP) in [Theorem B](proof.md#1-set-up-and-results-for-one-play-at-a-time). We do not know whether it is enough. Our searches found no failure. But the literature on such exchange conditions was not searched for this question.
5. **Several plays per round.** Now $`r`$ different arms are played at once, and the results are seen after the round. The rule plays the $`r`$ likeliest arms. The prior has type (P), and the goal depends only on the *total* number of wins or the total pay-off.
   * *Four rounds can fail.* Three arms, exactly one of them bad: arm 1, 2, 3 with chance $`1/8`$, $`3/8`$, $`1/2`$. A good arm wins with chance $`5/6`$, a bad one with chance $`1/3`$. There are four rounds of two plays, and at least 3 wins of 8 are wanted. The likeliest pair, arms 1 and 2, reaches $`185671/186624=1114026/1119744`$ at best. Arms 1 and 3 reach $`1114033/1119744`$. ([Theorem C](proof.md#71-four-rounds-of-two-arms-the-rule-can-fail))
   * *Two rounds* of any sizes are fine, for any number of arms. ([Theorem D](proof.md#72-two-rounds-the-rule-is-optimal))
   * *Three rounds* of two plays with three arms are fine. This proof is computer-assisted. ([Theorem E](proof.md#73-three-rounds-of-two-of-three-arms-the-rule-is-optimal-computer-assisted))
   * That such rules can fail with several arms per round was known. Wang and Chen gave an example with two rounds for channel sensing. It does not contradict our result on two rounds. There a *round* pays if at least one of its channels is good, and this is not a function of the total. Also, their channels change between rounds, and our arms do not.
6. **Win/lose arms in random order.** Each arm has its own win chance. There may be any number of possible chances, and the arms are exchangeable: their order carries no information. The rule plays an arm with the largest chance to win now. ([Theorem F](proof.md#8-more-than-two-kinds-of-arms))
   * The goals "at least one win" and "all plays win" are fine for every $`n`$. This is a short corollary of Muirhead's inequality of 1902, and we print it as such.
   * Up to three plays are fine for every $`k`$.
   * Four plays can fail. Take the chances 1, $`2/3`$, 0 in random order. For two wins the best play reaches the goal surely, and the rule with chance $`241/243`$. For three wins it is $`188/243`$ against $`187/243`$.
7. **You may stop early.** Let the arms be independent, and let the utility be $`u`$, $`\exp(lu)`$ or $`-\exp(-lu)`$ with $`l\gt0`$. Let (C) hold for this utility. Then this is best: stop, or play the likeliest arm, whichever is better. If a play of a good arm is better than stopping and a play of a bad arm is worse, there is a finite threshold for the odds. It depends on the laws and on the number of plays left, not on the number of arms. You stop when no arm is above it. Otherwise either stopping never helps or stopping at once is best. ([Theorem G](proof.md#9-optional-stopping))
   * **We make no claim that this is new.** We found no earlier proof of the results marked as ours. We could not read Rodman (1978), Keener (1986) or Yoshida (1993), which may contain the case of expected total pay-off with optional stopping, so we make no claim of novelty for that case.
   * *Other utilities can fail*, with two independent arms, pay-offs $`+1`$ and $`-1`$ and five plays. For $`\max(u+2,0)`$, win chances $`2/3`$ and $`1/3`$, and chances $`2/9`$, $`1/3`$ to be good, the rule reaches $`4466/2187`$ and the best play $`1489/729=4467/2187`$. For $`\min(u,1)`$, win chances $`4/5`$ and $`2/5`$, and chances $`1/3`$, $`1/2`$ to be good, it is $`2804/9375`$ against $`2837/9375`$.
   * *Exactly one good arm can fail*, with $`-\exp(-u)`$, three arms with chances $`1/2`$, $`1/4`$, $`1/4`$, and three plays. The good arm always gains $`\log20`$. A bad arm gains $`\log20`$ or loses $`\log6`$, with chance $`1/2`$ each. The smallest expected cost $`E\exp(-\text{fund})`$ is $`1307/6400`$. The rule reaches $`33/160=1320/6400`$.

## Why it is true

**A card game.** Compare every play with a play of a bad arm. Then the results become a shuffled deck of numbers. In each move you choose an arm, gain its current weight, and the next card multiplies the weights of all cases in which this arm is good. If the rule is best in this game for every deck, it is best for all laws and goals with (C).

**Interchange of two plays.** Playing arm $`k`$ and then $`i`$ is worth the same as $`i`$ and then $`k`$. So the difference between two first moves is a difference of two *regrets* with one card less. The regret of an arm is what you lose by playing it now. Statements about $`N+1`$ cards follow from statements about $`N`$ cards.

**Twins.** If (M) holds, two arms relate to the third in the same way. Call them twins. Then only two constants and three changing numbers are left. Twelve statements about the regrets are proved together, by induction on the number of cards.

**Why (M) is needed.** Suppose that (M) fails, and that all three arms are equally likely to be good. Then for one of the three pairs, both arms are good together less often than for the others. For the goal "one win in two plays" this pair is the best choice, and the third arm has a real regret. Now make the third arm a little more likely. The rule plays it, and that is wrong.

## Who proved what

* **Feldman** (1962, two arms) and **Rodman** (1978, many arms): for the expected number of wins the rule was already known to be best in their settings. We read only the abstract of Rodman, and know Feldman only as described by others. So for this goal we make no claim that item 1 is new.
* **Nouiehed and Ross** ([J. Appl. Probab. 55 (2018), 318–324](https://doi.org/10.1017/jpr.2018.19)) conjectured that the rule is best if one arm differs from the rest. The conjecture is true, and a proof is on the [earlier page](../feldman-bandit-many-arms/). We read only the abstract.
* **Chen, Lin and Zhang** ([J. Appl. Probab. 61 (2024), 121–136](https://doi.org/10.1017/jpr.2023.24)): the condition (C), and two arms.
* **Reijnierse, van Gellekom and Potters** (2002), described in [Murota's survey](https://arxiv.org/abs/2212.03598): the condition (M) as an object. In economics it is a part of the test for "gross substitutes".
* **Kelley** (1974): an exact condition for two arms with two-point priors. **Wang and Chen** (2011): failure with several arms per round. **Ahmad and Liu** (2009), **Banks and Sundaram** (1992), **Denardo, Park and Rothblum** (2007): positive results for independent arms with other goals.
* **We found no earlier proof or example for** items 1 to 5, for three plays in item 6, or for the failures in items 5 to 7.
* **Known or a corollary:** the first point of item 6. **No claim:** the positive statement of item 7.

We do not claim priority. What was read of each source, and what was not searched, is in [PRIOR_WORK.md](PRIOR_WORK.md).

## The limits

* **The weakest step** of item 1 is the induction with twelve statements in [section 3 of proof.md](proof.md#3-three-arms-the-induction), above all the three called C1, C2 and Sp. In item 7 it is case 1 of the cross-comparison and the factor lemma, which are not in the earlier proof. Two AI referees have read them, and no human.
* **Three rounds of two plays** rest on a computer check with exact fractions. Two programs by the same AI agent do it, and the referee wrote a third.
* **The examples** in items 5 to 7 are finite computations, each done by two programs. The first counterexample can be checked by hand.
* **It is a model.** The two laws are known, and only the types of the arms are unknown. This page says nothing about real slot machines. It is not advice on clinical trials, gambling or experiments.

## What is open

* Four or more arms: is condition (HTP) enough? (See the remark on the literature in item 4.)
* Four or more arms: what is necessary if one starts from $`W`$ itself and does not ask for all tilts?
* Several plays per round: can three equal rounds fail with four or more arms? Can equal rounds fail with exactly one good arm, or with independent arms?
* Stopping allowed: does the rule hold for all priors (P) with the utilities $`u`$ and $`\exp(lu)`$?

[CONJECTURES.md](CONJECTURES.md) says what we expect, what is refuted, and how little evidence there is.

## Running the checks

You need Python 3.10 or newer with numpy and scipy, and g++ with C++17 on a 64-bit system. No network is used.

```
bash verify.sh          # about 1.5 minutes, below 3 GB, one job at a time
bash verify.sh full     # everything, about 6 minutes
```

The programs

* compute every number on this page with exact fractions, and draw the picture;
* compare the rule with the best play for 1,500 random priors with (M), up to eight plays, and for all 456 priors with (M) whose six weights that matter are 0, 1 or 2, up to five plays;
* test the twelve statements of the induction, the result on two rounds, the corollary of Muirhead's inequality and the result on stopping in random cases;
* verify the 5,050 parts of the certificate for three rounds;
* change statements or certificates on purpose, and require that they are rejected.

Apart from the certificate and the examples, these runs support the proofs and do not replace them. What each program does is written at its top; see [checks/](checks).
