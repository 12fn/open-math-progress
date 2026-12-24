# Open questions and guesses

Nothing here is proved, unless it says so. The numbers Q1 to Q6 are guesses. They are not the numbers of the results in the [README](README.md#the-results).

Our evidence comes from random searches in floating point, by us and by the referee. **Those search programs are not part of this page, and no program here reproduces them.** So please read "no failure found" as our word only. What a program here does reproduce is said in each case.

**Q1. Condition (HTP) is enough, for every number of arms.** That is: if every three arms pass the test (M) at every tilt of the other arms, the rule is best for all laws and goals with (C).
* For three arms this is Theorem A in [proof.md](proof.md#1-set-up-and-results-for-one-play-at-a-time). That (HTP) is needed at all tilts is Theorem B.
* No failure found for four and five arms. Priors without (HTP) did fail in the same searches.
* The condition belongs to a known theory (gross substitutes, discrete convex analysis). We did not search that literature for this question, so it may be answered or easy there.

**Q2. Type (P) plus extra weight on one set with a single arm.** The rule is best, for any number of arms.
* For three arms and positive weights this is a case of Theorem A, up to a tilt. For four and five arms no failure was found.

**Q3. (Refuted.)** One step of our proof for three arms is the claim Sp. We had guessed that it stays true if the two twins are replaced by a larger group of exchangeable arms. **This is false** for one arm next to three exchangeable arms. The rule itself did not fail there. So a proof of Q1 needs a different step. No program here shows this.

**Q4. Equal rounds of several plays, for exactly one good arm or for independent arms.** The rule is best for any number of rounds.
* No failure found for three and four arms, two plays per round, and four or more rounds.
* **Refuted** for exactly one *bad* arm: Theorem C, `checks/batch_examples.py`.
* **Refuted** for rounds of sizes 2, 2, 1, 2 and independent arms, in the card game of [section 2](proof.md#2-reduction-to-a-card-game): `checks/unequal_examples.py`.

**Q5. Three equal rounds, any number of arms, any prior (P).** The rule is best.
* For three arms this is Theorem E. For four and five arms no failure was found.
* **Refuted** for rounds of sizes 1, 3, 1 with four arms, in the card game: `checks/unequal_examples.py`.

**Q6. Stopping allowed, any prior (P), utility $`u`$ or $`\exp(lu)`$.** The rule with stopping is best.
* For independent arms this is Theorem G. For other priors (P) no failure was found, for three to five arms and few plays.
* **Refuted** for the utility $`-\exp(-lu)`$: exactly one good arm of three, `checks/stop_examples.py`.
* The proof of Theorem G does not carry over. Two of its claims, Mono and Cross, fail for exactly one good arm. `checks/stop_claims.cpp` shows this in floating point.

## Questions without a guess

* Four or more arms: for which priors is the rule best if one starts from $`W`$ itself, and not from all its tilts?
* Arms with more than two pay-off laws that are not exchangeable.
