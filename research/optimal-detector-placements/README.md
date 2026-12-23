# Can the best detector placements always be put in order? Only up to eight detectors

> **Checking status (23 December 2026): AI-generated, no human review.** The page has two parts, checked to different degrees.
>
> **The conjecture of 2011 and perfect detection (the older part): read by two AI referees.** One AI agent (Anthropic Claude) wrote the proofs and programs. One fresh AI referee (also Claude) read them, proved the case of up to eight detectors again with a separate program, found no mathematical error, and asked for six corrections to credit and wording, all applied. A separate AI audit looked for prior work. The part on [as many sites as detectors](equal-sites.md) was written by the AI referee and checked by one more AI session. **Lean covers only the failure for nine detectors**, on any number of places from nine on. **Re-checked on our other machine by a separate AI session** (also Claude): it went through the proofs by hand, ran all checks, and used its own programs for the case of up to eight detectors and for the examples. It found no gap, and one wrong sentence on this page, which has been corrected. It did not check the quotations or the statements about other papers.
>
> **The [three further results](#three-further-results) (the newer part): read by two AI referees.** An AI agent (Claude) wrote the proofs. One fresh AI referee (also Claude) read them, tested them with its own programs, found no mathematical error, and asked for six corrections, all applied. The result on detectors that stand alone came from that referee. Two other AI sessions here went through it without a written report, so the check on our other machine is the first written one. A separate AI audit looked for prior work. **Re-checked on our other machine by a separate AI session** (also Claude), which went through all proofs of this part by hand and used its own programs. It found no gap. It did not check the quotations. This part is not in Lean.

**The conjecture that the optimal placements of $`M`$ detectors can always be put in order, from spread out to concentrated, is true for every $`M\le8`$ and false for every $`M\ge9`$.** Both hold for every number of places $`N\ge M`$. W. A. Malik, N. C. Martins and A. Swami made the conjecture in 2011.

**Links:** [proof](proof.md) · [as many sites as detectors](equal-sites.md) · [discounts and very many detectors](discounts-and-large-numbers.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [what Lean covers](lean/faithfulness.md) · [first referee report](audit-opus/AUDIT.md) · [second referee report](audit-opus-discounts/AUDIT.md)

## In plain words

There are $`N`$ places and $`M`$ identical detectors. An intruder picks one of the places at random. You share the detectors among the places, several at one place if you like. Then you read them and name the place where you think the intruder is.

The detectors make both kinds of error. A detector at the intruder's place reports with probability $`P_D`$, the detection rate, so it can miss. A detector at any other place reports with probability $`P_F`$, the false alarm rate. All errors are independent. A placement is *optimal* if it gives the best chance of naming the right place.

Only the numbers at the places matter, not which place has which number. So for five detectors, (3,1,1) means three at one place and one at each of two others.

**What "more spread out" means.** Write each placement with the largest number first, and add up from the left. For (3,1,1) the sums are 3, 4, 5. For (2,2,1) they are 2, 4, 5. If the sums of one placement are never smaller than those of the other, the first is *more concentrated* and the second *more spread out*. Mathematicians say that the first *majorizes* the second. Some pairs cannot be compared: (4,1,1) has the sums 4, 5, 6 and (3,3) has 3, 6, 6. Each wins once.

**A small example.** Take two detectors and three places. They can stand apart, (1,1), or together, (2). Let the detection rate be 0.9.

| False alarm rate | chance of naming the right place, apart | together | better |
|---|---|---|---|
| 0.1 | 84.0% | 60.0% | apart |
| 0.6 | 47.3% | 48.3% | together |

With few false alarms you should cover more places. With many, two reports from one place are worth more than one report from each of two.

**The question.** Different error rates call for different placements. Is there always one ladder, from fully concentrated to fully spread out, that contains an optimal placement for every pair of error rates? Up to five detectors this is immediate, because all placements can be compared. From six on, some pairs cannot.

**The answer.** The ladder exists up to eight detectors. With nine it breaks, and it stays broken for every larger number.

## The counterexample with nine detectors

Take $`M=9`$ and any $`N\ge9`$.

| $`P_F`$ | $`P_D`$ | only optimal placement | its running sums | lead over the runner-up |
|---|---|---|---|---|
| 5/24 | 1/3 | (3,2,1,1,1,1) | 3, 5, 6, 7, 8, 9 | 144476443/36691771392 |
| 1/3 | 23/24 | (2,2,2,2,1) | 2, 4, 6, 8, 9, 9 | 5915/373248 |

The first placement is ahead in the first two sums and behind in the fourth and fifth. So the two cannot be compared, and both are needed. No ladder can contain both.

The lead is measured in $`N(1-P_e)`$, where $`P_e`$ is the probability of naming the wrong place. The leads are small: about 0.0039 and 0.0158. With ten places the first placement names the right place 15.7% of the time in the first row, and the second 41.2% of the time in the second row.

## Exact statements

The range is all real $`0\le P_F<P_D\le1`$. If a detector reports less often at the intruder's place than elsewhere, swap the meaning of its two readings. The source assumes $`M\le N`$, and so do we.

**The conjecture.** Conjecture 5.1 of the source reads:

> For any (M, N), there exists a set of optimal placements O_M ⊆ Λ_M which can be placed on a majorization based placement scale.

Here $`\Lambda_M`$ is the set of all placements, and $`O_M`$ must contain an optimal one for every pair $`(P_F,P_D)`$.

**Theorem.** For every $`N\ge M`$, the conjecture is true if $`M\le8`$ and false if $`M\ge9`$.

**Six, seven and eight detectors: the ladder is forced.** For $`N>M`$ the smallest possible ladder is unique. Every step on it is the only optimal placement for some error rates (Proposition 3.2).

| $`M`$ | steps | the ladder |
|---|---|---|
| 6 | 7 | 6, 51, 42, 321, 2211, 21111, 111111 |
| 7 | 12 | 7, 61, 52, 43, 421, 331, 322, 3211, 2221, 22111, 211111, 1111111 |
| 8 | 13 | 8, 71, 62, 53, 431, 422, 332, 3221, 32111, 22211, 221111, 2111111, 11111111 |

(Here 321 stands for (3,2,1).) For $`N=M`$ the last step, one detector everywhere, is not needed, and all others are.

**Fixing one error rate is not enough either.** One might hope that the order survives if only one error rate changes. In general it does not (Proposition 8.1):

| $`M`$ | fixed | other rate | only optimal placement |
|---|---|---|---|
| 13 | $`P_D=19/36`$ | $`P_F=77/240`$ | (4,3,2,2,1,1) |
| 13 | $`P_D=19/36`$ | $`P_F=17/36`$ | (3,3,3,2,2) |
| 16 | $`P_F=13/20`$ | $`P_D=31/40`$ | (6,4,3,2,1) |
| 16 | $`P_F=13/20`$ | $`P_D=1`$ | (5,5,4,2) |

The two placements for 13 detectors cannot be compared, and neither can the two for 16. For 50 million detectors and more, see [below](#three-further-results).

**Perfect detection.** If a detector never misses, $`P_D=1`$, the order does hold, for every $`M`$ and every $`N\ge M`$: every optimal placement at a larger $`P_F`$ majorizes every optimal placement at a smaller $`P_F`$ ([Theorem 7.1](proof.md) for $`N>M`$, [equal-sites.md](equal-sites.md) for $`N=M`$). It also holds with fewer places than detectors ([below](#three-further-results)). This case is a known problem, Weber's ammunition problem of 1985, in other words. **We do not claim Theorem 7.1 is new.**

## Three further results

These were added later on the same day. The proofs are in [discounts-and-large-numbers.md](discounts-and-large-numbers.md). They have been checked less than the results above, see the checking status. They concern questions of our own ([CONJECTURES.md](CONJECTURES.md)), not questions of Malik, Martins and Swami. The first settles part of Conjecture B, the third settles Conjecture D, and the second is only related to Conjecture C.

**1. One fixed detection rate, very many detectors.** Fix the detection rate at 18/25 = 72%. For every $`M`$ from 50 million on, and every $`N\ge M`$, there are two false alarm rates whose best placements cannot be compared. So for these $`M`$ no ladder works even at this single detection rate. The two false alarm rates are $`1/(4\sqrt M)`$ and $`1/\sqrt M`$.

*Example.* $`M=50{,}000{,}000`$ detectors, shared out in groups:

| $`P_F`$ | in groups of 1 | of 2 | of 3 | of 4 | places used |
|---|---|---|---|---|---|
| 0.000035 | 0.04% | 0.14% | 99.82% | none | 16,690,572 |
| 0.000141 | under 0.01% | 30.97% | 48.47% | 20.57% | 18,390,369 |

The second placement has larger groups *and* uses more places. So neither is more concentrated than the other. The table comes from a local search that gave the same answer from five starting points. The search does not prove that these are the best placements. The theorem does not need it: it shows that every best placement has the features that make the two incomparable.

For $`M`$ from 15 up to 50 million the question is open. A floating-point search finds such pairs at the values of $`M`$ we tried from 3,000 on, and none at 300, 1,000 and 2,000.

**2. How many detectors stand alone.** Fix any detection rate below 100%, and let the false alarm rate be $`\mu/M`$, so that about $`\mu`$ false alarms are expected in all. As $`M`$ grows, the share of detectors that stand alone in a best placement tends to $`\min(1,(\log2)/\mu)`$, with the natural logarithm. The limit does not depend on the detection rate (Proposition 7).

*Example.* $`M=1000`$ and $`P_F=2/1000`$. The limit is $`(\log2)/2`$, or 34.7%.

| detection rate | stand alone | the others |
|---|---|---|
| 30% | 346 of 1000 | groups of 2 to 5 |
| 72% | 348 of 1000 | 326 groups of 2 |
| 95% | 348 of 1000 | 326 groups of 2 |

These placements also come from local search.

**3. Perfect detection with a discount.** This part is mostly known. A. M. Krieger and E. Samuel-Cahn studied it in 2013 as the problem of a "frail fighter" with a fixed stock of missiles ([doi:10.1239/jap/1371648949](https://doi.org/10.1239/jap/1371648949)). Suppose that no detector ever misses, and that each further place is worth a fixed fraction $`\beta`$ of the one before.

* *A larger $`\beta`$ gives a more spread out best placement.* For $`\beta\le1`$ this is their Corollary 1. We add only the case of factors above 1, and the statement for every best placement when several tie. [The translation](discounts-and-large-numbers.md#the-same-problem-in-the-literature) is written out line by line.
* *A larger false alarm rate gives a more concentrated best placement*, for every $`\beta>0`$. So for each $`\beta`$ there is a ladder. We found no earlier statement of this, but part of the older literature was not available to us. We do not claim that it is new.
* The same proof gives the ladder for perfect detection *without* a discount and with any number of places, also with fewer places than detectors. The 2011 conjecture does not cover that case.

*Example.* Five detectors that never miss. The table shows the best placement as the false alarm rate grows in steps of 0.01, and the first step at which it is best.

| places | $`\beta`$ | best placement and where it starts |
|---|---|---|
| 6 or more | 1 | (1,1,1,1,1), then (2,1,1,1) from 0.16, (2,2,1) from 0.30, (3,2) from 0.55, (4,1) from 0.71, (5) from 0.85 |
| 6 or more | 1/2 | (1,1,1,1,1), then (2,1,1,1) from 0.04, (2,2,1) from 0.14, (3,2) from 0.37, (4,1) from 0.58, (5) from 0.76 |
| 3 | 1 | (3,2), then (4,1) from 0.71, (5) from 0.85 |

With three places at least one stays empty: if no occupied place has all its detectors ringing, the intruder is at an empty one.

All examples are printed by [readme_examples.py](checks-discounts/readme_examples.py).

## Why it works

*Up to eight.* For fixed $`M`$ the triangle of all $`(P_F,P_D)`$ splits into finitely many regions. In each, the chance of success of a placement is one polynomial with integer coefficients. For every placement off the ladder, exact integer certificates show that some placement on the ladder is at least as good. The certificates cover the whole triangle, not a grid of points.

*From nine on.* For $`M=9`$ to $`14`$ there are explicit exact examples. For every $`M\ge13`$ there is a proof, in which two situations pull in different directions. If the detectors are almost useless ($`P_D`$ just above $`P_F=1/M`$), the best placement has at least one place with three or more detectors *and* many places with a single one. If they never miss ($`P_D=1`$) and $`P_F`$ is suitably small, the best placement has at most two detectors anywhere, on fewer places. The first is ahead at the start and behind at the end, so the two cannot be compared. For $`M=9`$ to $`12`$ this argument does not work: just above $`P_F=1/M`$ the best placement has no place with three detectors. There the examples are needed.

*Very many detectors at one detection rate.* When $`M`$ is large, only the share of detectors in groups of each size matters, and the chance of success is close to an explicit concave function of these shares. Exact bounds on the error and a small certificate separate the two best placements.

## What was already known, and credit

* The conjecture is due to W. A. Malik, N. C. Martins and A. Swami ([arXiv:1109.5466](https://arxiv.org/abs/1109.5466), Conjecture 5.1; Allerton 2011, [doi:10.1109/allerton.2011.6120350](https://doi.org/10.1109/allerton.2011.6120350)). It is repeated as Conjecture 5.3 in W. A. Malik's dissertation, "Model Based Optimization and Design of Secure Systems" ([University of Maryland, 2013](http://hdl.handle.net/1903/15133)).
* The source lists the scale 6, 51, 42, 321, 2211, 21111 for $`(M,N)=(6,6)`$ without a written proof. The Allerton abstract and the dissertation (Proposition 5.3) state that for $`M\le6`$ the optimum moves up the majorization order when one of $`P_F`$, $`P_D`$ is fixed and the other grows. The dissertation writes out only the case $`(4,4)`$. The source and the dissertation also give the $`(7,8)`$ example showing that this fails for $`M=7`$.
* That statement for $`M\le6`$ does not by itself settle the conjecture for $`M=6`$. It compares two pairs of error rates only when one pair is at least the other in both rates.
* With $`P_D=1`$ the problem is the one posed by R. R. Weber in "A problem of ammunition rationing" (1985), with $`P_F`$ as the miss probability. Weber showed that the first allocation need not grow with the stock. L. A. Shepp, G. Simons and Y.-C. Yao (1991, [doi:10.2307/1427626](https://doi.org/10.2307/1427626)) showed the same for continuous ammunition.
* With discounts $`\beta_j\le1`$ it is the offline "frail fighter" problem of A. M. Krieger and E. Samuel-Cahn, *J. Appl. Probab.* 50 (2013), 403–418, [doi:10.1239/jap/1371648949](https://doi.org/10.1239/jap/1371648949). For such discounts, part (iii) of Theorem 1 in [discounts-and-large-numbers.md](discounts-and-large-numbers.md) is their Corollary 1, and the fact that more is held back when the stock grows is their Theorem 2. Their result includes $`\beta_j=1`$, the setting of Theorem 7.1: they prove that the optimal allocation moves in majorization order as the number of enemies changes, with the miss probability fixed. We add the case $`\beta_j>1`$ and the statement for every optimal sequence.
* We found no earlier statement that the optimum moves in majorization order with the miss probability, but part of the older literature was not available to us. We do not claim that Theorem 7.1, or its version with discounts, is new.
* R. R. Weber, *Ann. Oper. Res.* 208 (2013), 187–208, [doi:10.1007/s10479-011-1015-z](https://doi.org/10.1007/s10479-011-1015-z), uses a similar majorization argument for the weight of the last stage.
* The constant $`\log2`$ also appears in group testing (survey: M. Aldridge, O. Johnson and J. Scarlett, [arXiv:1902.06002](https://arxiv.org/abs/1902.06002)). The resemblance to Proposition 7 is only an analogy.
* Conjectures A to D in [CONJECTURES.md](CONJECTURES.md) are our own questions, not those of Malik, Martins and Swami.

For the conjecture itself we found no earlier proof or counterexample, but the search had gaps: GitHub was searched only by topic, arXiv number and authors' names, and MathOverflow and the general web were not searched. We do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md).

## What Lean proves

For every $`N\ge9`$, the conjecture is false for $`(9,N)`$. The Lean statement starts from the model itself: detector positions, readings, decision rules, error probability. Two small theorems guard against an empty statement: optimal placements always exist, and the conjecture holds for $`M=1`$.

Lean does not cover $`M\le8`$, any $`M\ge10`$, the forced ladders, the examples with one fixed rate, perfect detection, or the three further results. The axioms are `propext`, `Classical.choice` and `Quot.sound`. See [lean/faithfulness.md](lean/faithfulness.md).

## How far to trust it

| Claim | Basis | Trust |
|---|---|---|
| False for $`M=9`$, every $`N\ge9`$ | Lean proof from the model's definition, and exact fractions | Very high |
| False for $`10\le M\le14`$, forced ladders, fixed-rate examples | Exact fractions over all placements, two programs | High |
| True for $`M\le8`$, all real error rates | Two separate exact computer proofs, each with a short written argument that it covers everything | High |
| False for every $`M\ge15`$ | Written proof, with exact computation for the smaller $`M`$ | Good; checked by one independent AI referee, no human check |
| Order for $`P_D=1`$, $`N>M`$ | Written proof, tested exactly for $`M\le22`$ | Good; checked by one independent AI referee, no human check |
| Order for $`P_D=1`$, $`N=M`$ | Written proof, tested exactly for $`M\le16`$ | Good; written by the referee, checked by one more AI session |
| $`P_D=18/25`$ fixed, every $`M\ge50{,}000{,}000`$ | Written proof with a small exact certificate, three programs | Fairly good; one AI referee, re-checked by another AI session on our other machine. The margin is small, 1.5e-5, so every constant matters |
| Share of single detectors | Written proof, compared with the exact chance of success | Fairly good; written by the referee, read once more by another AI session, re-checked by a third on our other machine |
| Order with a discount, and for every $`N`$ | Written proof, tested exactly for $`M\le26`$ | Good; one AI referee, re-checked by another AI session on our other machine |

## Limits

* This is a statement about an abstract model: places that are equally likely, identical detectors, independent errors, one decision at the end. It is not advice on placing real detectors.
* Fewer places than detectors, $`N<M`$, is treated only for perfect detection.
* The leads in the examples are small. The conjecture fails as an exact statement. How much is lost by keeping to a ladder was not studied.
* The certificates for $`M\le8`$ are not meant to be read by hand.
* Whether one fixed error rate is enough for $`M=9`$ to $`12`$ and for $`M=14`$ is open. For $`M\ge15`$, failure at one fixed detection rate is proved only from 50 million on, and failure at one fixed false alarm rate only for $`M=16`$. See [CONJECTURES.md](CONJECTURES.md).

## Running the checks

From this folder, run `bash verify.sh`. It needs Python 3 and no network, and takes about five minutes, or two minutes without Lean. The tests that need `mpmath`, `numpy` and `scipy`, or `python-flint`, and the Lean part, are skipped with a message if the software is missing. Set `PYTHON` to use another interpreter.

| Command | What it checks |
|---|---|
| `python3 checks/check_model.py` | The formulas against the definition of the model, and the source's example with seven detectors |
| `python3 checks/check_small_M.py checks/certificates/M?.json` | True for $`M\le8`$: all certificates, exact integers |
| `python3 checks/check_all_M.py checks/certificates/failures.json` | The examples for $`M=9`$ to $`14`$ and the finite parts of the proof for $`M\ge13`$ (half a minute) |
| `python3 checks/check_forced.py checks/certificates/forced.json` | The forced ladders |
| `python3 checks/check_fixed_lines.py checks/certificates/fixed_lines.json` | The examples with one fixed rate |
| `python3 checks/check_equal_sites.py` | [equal-sites.md](equal-sites.md). With `--plant`: 4 altered statements are caught |
| `cd checks && python3 mutation_test.py` | 187 damaged certificates are rejected |
| `python3 checks/check_edge.py 18` | Tests, not a proof, of Theorem 7.1. Needs `mpmath` |
| `python3 checks-discounts/check_fixed_PD_large.py checks-discounts/certificates/fixed_PD_large.json --plant` | The certificate for the detection rate 18/25, exact bounds. 14 damaged certificates are rejected |
| `python3 checks-discounts/check_fixed_PD_arb.py checks-discounts/certificates/fixed_PD_large.json` | The same with ball arithmetic. Needs `python-flint` |
| `python3 checks-discounts/test_bounds.py` | Tests of the error bounds behind it (Lemmas 5 and 6) |
| `python3 checks-discounts/check_singles.py` | Tests of Proposition 7. With `--plant`: 0.70 in place of log 2 is caught |
| `python3 checks-discounts/check_weighted.py` | Tests of the discount theorem and its key inequality, and of every number of places. Needs `mpmath`. With `--plant`: 3 false variants are caught |
| `python3 checks-discounts/check_frail_fighter.py` | The translation to the "frail fighter" problem. With `--plant`: a shifted discount is caught |
| `python3 checks-discounts/readme_examples.py` | The examples in "Three further results". Two of them need `mpmath` |
| `cd audit-opus-discounts && python3 ref_theorem1.py` | The second referee's tests of the discount theorem. The other `ref_*.py` files there test the other results |
| `python3 audit-opus/ref_triangle.py` | The referee's own proof for $`M\le8`$, without our certificates |
| `python3 audit-opus/ref_mutate.py` | The referee's proof fails when a step of the ladder is removed, 29 cases |
| `bash lean/run.sh` | Lean: compiles the 14 files, prints the axioms, replays them with `leanchecker`, and rejects two altered versions |
| `bash verify.sh` | All of the above and the other programs of the two referees |

**Lean.** You need Lean 4.33.1 and a built copy of Mathlib at the matching version. Set `FC` to a project that has it. The proof is split into 14 files, because as one file it ran out of memory at 4 GB. On our computer `lean/run.sh` took about two and a half minutes and passed with a memory limit of 4 GB. Each file needs about 1 GB of its own memory. Tools that also count Mathlib's shared files show about 6 GB.

Not part of `verify.sh`: `audit-opus/ref_large.py` (the referee's test of the proof for large $`M`$ and of Theorem 7.1, four minutes), `checks/fixed_line_scan.py`, `checks/near_diagonal_scan.py`, `checks-discounts/large_M_evidence.py` and `checks-discounts/scan_line_heuristic.py` (evidence for the open questions; the first two need NumPy), `audit-opus-discounts/big.py` for other values of $`M`$, and `checks/search_small_M.py` (found the certificates, needs NumPy; nothing relies on it).
