SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

The mathematics holds. I found no error in either theorem, the proposition, the corollary, the certified examples or the Lean statement. The fixes are to wording and presentation. The package also undersells itself: a 20-voter, five-type game already breaks the conjecture and can be checked by hand (section 3).

## 1. Is it the conjecture as meant?

Yes. Checked against arXiv v2, Definitions 2.7, 2.10, 2.12 and Conjecture 3.8.

- Convention: winners weigh at least q, losers at most q-1, weights are nonnegative integers, q is free. The minimized sum is over all voters and excludes the quota. This matches the package.
- "Preserving types" means equal weights inside each class, by definition. "Types" are the desirability classes. No extra restriction (proper, strong, fixed quota) is imposed.
- The quoted sentence is verbatim.
- The paper's own examples do not violate the bound. I recounted six of the games in Propositions 3.6-3.7 (five to nine types) with a free-weight integer program. They have exactly 3, 3, 4, 5, 6 and 7 optima, which is t-2 each time.
- The literal bound does fail at two types (bound 0, one representation exists), and at one type (bound -1). That is a degenerate slip, not the content. The conjecture is plainly about larger t, where the authors' construction gives exactly t-2, so the counterexample is worth calling one.
- arXiv v1 is weaker in tone: "Being a bit careless one might conjecture that for a given t every weighted games can have at most t-2 different minimum sum representations preserving types and that this bound is tight." It is a tentative conjecture. Worth citing.
- At t=3 the bound says "unique", which is close to the authors' separate open question on three types. The package correctly leaves t=3 and t=4 alone.
- Kurz's correction: Table 3 (type-preserving) has only two-representation cases, five to nine types. Table 2 (unrestricted) has 8 games with four types and three representations. PRIOR.md reports both correctly. Neither violates the conjecture.

## 2. Recomputed from scratch (audit-opus/*.py, logs beside them)

45-voter game (`audit_example.py`):
- Types computed at voter level by subset-sum bitsets over all 45 voters: exactly eight classes, sizes 1,1,1,1,1,4,17,19.
- Dual certificate, checked symbolically: total - 5168 = 1293(4X-q) + 609(17Y-q) + 3265(19Z-q) + (sum u - q) + 5168(q-1-X-2Y-12Z). Every bracket is nonnegative in any representation.
- Integer program with all 626 minimal-winner and 531 maximal-loser constraints, free quota and free weights: minimum 5168. Full enumeration at 5168 gives exactly 32 vectors, identical to certificate.json. Each one gives the same outcome on all 57,600 profiles.

Theorem 2 (`audit_family.py`). I re-derived every step on paper: the identity D-A-B=1, the residue gap argument, the rounding with column sums, the bound on subset shifts, the type witnesses, the padded lower bound, the factor-4 step and n < m+24c. All hold. Numerically, implementing the construction from the text:
- t=5: blocks (34,55,21) for every n from 112 to 289, and (89,144,55) at n = 290, 291, 297, 340. All choices give the same game (4 and 10 choices). Exactly five types at every size where I tested types.
- t=6: blocks (89,144,55) at n = 291, 294, 391. All 9 choices give the same game, with exactly six types.
- The proof's size conditions hold in all those cases. Smaller members, and the t=7 and t=8 members tried, are below the asymptotic threshold but still consistent.

Certified examples: 5 at (5,44) and 27 at (7,114) are correct as lower bounds. The exact numbers are **9** and **1399**. Nine was confirmed by a free-weight integer program. 1399 was confirmed by two enumerations that use the forced quota, block weights and sum (forced by the package's equality argument, which I checked). The value 9 also meets the corollary's upper bound c+1 = 9.

Two-block proposition and matching upper bound: re-derived, correct.

Checkers: `make verify` and `make search` pass on a scratch copy. The mutations are real. I added 150 random sum-preserving corruptions of certificate.json and all were rejected. `extras.py` accepts K=5 for (13,21,8), which is truly valid, and rejects K=6.

## 3. The headline is not the smallest example

In a small search over three coprime blocks plus two individuals, the first game over the bound has 20 voters and five types, and exactly 5 optima against a proposed maximum of 3. Confirmed by a free-weight integer program (`audit_small.py`). Padding the first block with 1, 2, 3 and 10 voters also gives exactly 5. I do not claim 20 is minimal over all games.

## 4. Lean

Compiles with Lean 4.33.1 on a scratch copy. Axioms: propext, Classical.choice, Quot.sound. No sorry or native_decide.

It proves, for this one game written as eight counts: it is a monotone game with the right boundary values; the eight groups are pairwise not interchangeable; a pair (quota, weights) with one natural-number weight per group is a minimum-total representation if and only if the quota is 1292 and the weights are one of 32 listed distinct vectors; each has total 5168; the ten increments are among them.

It does not prove: Theorem 2, the two-block proposition, the matching upper bound, the supplementary examples, or the conjecture statement for general games. The passage from sets of voters to counts is argued in prose. That passage is routine and correct.

## 5. Required fixes

*[The replacement texts are shortened here, because they now stand in the files themselves. `PRIOR.md` is now `PRIOR_WORK.md`.]*

**F1. RESULT.md, Attribution, first two sentences.** They use terms that mean nothing to a reader. *[Replacement text, now the first paragraph of "Credit and fairness to the source" in README.md.]*

**F2. RESULT.md, Trust section, last two sentences** ("The general results have mathematical proofs. The supplementary examples have independent finite checks and only lower bounds on multiplicity."). The examples are never stated in RESULT.md, and it is not said that Lean leaves out the general theorem. *[Replacement text, now under "What was checked" in README.md, with the exact numbers 9 and 1399.]*

**F3. RESULT.md, Attribution, power-gap sentence** ("The December power-gap result concerns an averaged index."). Undefined and unrelated. Delete it. The PRIOR.md entry is enough.

**F4. RESULT.md, Attribution, last two sentences.** "Substantive settlement" is jargon. *[Replacement text, now the last paragraph of "Credit and fairness to the source" in README.md.]*

**F5. proof.md, conventions,** the sentence on the origin of the 45-voter example. *[Replacement text, now in the last paragraph of "Problem and conventions" in proof.md.]*

**F6. PRIOR.md.** *[Eight changes of wording, about internal terms, the origin of the 45-voter example, the bound at two types, and a surname that reads as a pronoun. All are in PRIOR_WORK.md.]*

**F7.** *[Four working files or folders not to be published. They are not here.]*

**F8. RESULT.md, add the small example** directly after the Verdict paragraph, so nobody thinks 45 voters or eight types are needed. *[Replacement text, now "The 20-voter example, checkable by hand" in README.md.]*

(Weight 125 is itself attainable. At u=85 it exactly meets the threshold 210-u, and for u=86 to 89 it exceeds it, so outcomes agree.)

## 6. Prior work

No earlier disproof found. Looked at: arXiv v1 and v2, arXiv 1103.1445, 1310.6113, 1506.05963 and 1712.03114 (searched the text for the conjecture), Kurz's correction, the RePEc citing list, arXiv keyword queries, three web searches, and isitsolved.com by ID (0 claims). The Kvasov-Slinko abstract (2612.30266) is on a different question.

## 7. Not checked

- The Semantic Scholar and OpenAlex citation lists refused access (rate limits), so not every citing paper was opened.
- The journal's typeset version of Conjecture 3.8. I read only the arXiv versions.
- Left to Solve, Zenodo, DataCite, OEIS, GitHub, MathOverflow and most other links in PRIOR.md were not re-queried.
- The larger games in the paper's Proposition 3.7 list (8, 9 and 10 individual voters) were not recounted.
- Theorem 2 numerically beyond the sizes above. For large n it rests on the written proof, which I checked by hand.
- Whether 20 voters is minimal, and anything about three or four types.
