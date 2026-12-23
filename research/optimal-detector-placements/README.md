# Can the best detector placements always be put in order? Only up to eight detectors

> **Checking status (23 December 2026): AI-generated, read by two AI referees, no human review.** One AI agent (Anthropic Claude) wrote the proofs and programs. One fresh AI referee (also Claude) read them, proved the case of up to eight detectors again with a separate program, found no mathematical error, and asked for six corrections to credit and wording, all applied. A separate AI audit looked for prior work. The part on [as many sites as detectors](equal-sites.md) was written by the AI referee and checked by one more AI session. **Lean covers only the failure for nine detectors**, on any number of places from nine on. **Re-checked on our other machine by a separate AI session** (also Claude): it went through the proofs by hand, ran all checks, and used its own programs for the case of up to eight detectors and for the examples. It found no gap, and one wrong sentence on this page, which has been corrected. It did not check the quotations or the statements about other papers.

**The conjecture that the optimal placements of $`M`$ detectors can always be put in order, from spread out to concentrated, is true for every $`M\le8`$ and false for every $`M\ge9`$.** Both hold for every number of places $`N\ge M`$. W. A. Malik, N. C. Martins and A. Swami made the conjecture in 2011.

**Links:** [proof](proof.md) · [as many sites as detectors](equal-sites.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [what Lean covers](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md)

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

The two placements for 13 detectors cannot be compared, and neither can the two for 16.

**Perfect detection.** If a detector never misses, $`P_D=1`$, the order does hold, for every $`M`$ and every $`N\ge M`$: every optimal placement at a larger $`P_F`$ majorizes every optimal placement at a smaller $`P_F`$ ([Theorem 7.1](proof.md) for $`N>M`$, [equal-sites.md](equal-sites.md) for $`N=M`$). This case is a known problem, Weber's ammunition problem of 1985, in other words. **We do not claim Theorem 7.1 is new.**

## Why it works

*Up to eight.* For fixed $`M`$ the triangle of all $`(P_F,P_D)`$ splits into finitely many regions. In each, the chance of success of a placement is one polynomial with integer coefficients. For every placement off the ladder, exact integer certificates show that some placement on the ladder is at least as good. The certificates cover the whole triangle, not a grid of points.

*From nine on.* For $`M=9`$ to $`14`$ there are explicit exact examples. For every $`M\ge13`$ there is a proof, in which two situations pull in different directions. If the detectors are almost useless ($`P_D`$ just above $`P_F=1/M`$), the best placement has at least one place with three or more detectors *and* many places with a single one. If they never miss ($`P_D=1`$) and $`P_F`$ is suitably small, the best placement has at most two detectors anywhere, on fewer places. The first is ahead at the start and behind at the end, so the two cannot be compared. For $`M=9`$ to $`12`$ this argument does not work: just above $`P_F=1/M`$ the best placement has no place with three detectors. There the examples are needed.

## What was already known, and credit

* The conjecture is due to W. A. Malik, N. C. Martins and A. Swami ([arXiv:1109.5466](https://arxiv.org/abs/1109.5466), Conjecture 5.1; Allerton 2011, [doi:10.1109/allerton.2011.6120350](https://doi.org/10.1109/allerton.2011.6120350)). It is repeated as Conjecture 5.3 in W. A. Malik's dissertation, "Model Based Optimization and Design of Secure Systems" ([University of Maryland, 2013](http://hdl.handle.net/1903/15133)).
* The source lists the scale 6, 51, 42, 321, 2211, 21111 for $`(M,N)=(6,6)`$ without a written proof. The Allerton abstract and the dissertation (Proposition 5.3) state that for $`M\le6`$ the optimum moves up the majorization order when one of $`P_F`$, $`P_D`$ is fixed and the other grows. The dissertation writes out only the case $`(4,4)`$. The source and the dissertation also give the $`(7,8)`$ example showing that this fails for $`M=7`$.
* That statement for $`M\le6`$ does not by itself settle the conjecture for $`M=6`$. It compares two pairs of error rates only when one pair is at least the other in both rates.
* With $`P_D=1`$ the problem is the one posed by R. R. Weber in "A problem of ammunition rationing" (1985), with $`P_F`$ as the miss probability. Weber showed that the first allocation need not grow with the stock. L. A. Shepp, G. Simons and Y.-C. Yao (1991, [doi:10.2307/1427626](https://doi.org/10.2307/1427626)) showed the same for continuous ammunition.
* A. M. Krieger and E. Samuel-Cahn (2013, [doi:10.1239/jap/1371648949](https://doi.org/10.1239/jap/1371648949)) proved that the optimal allocation moves in majorization order as the number of enemies changes, with the miss probability fixed. We found no statement about changing the miss probability, but we have not read every paper on the problem and do not claim Theorem 7.1 is new.

For the conjecture itself we found no earlier proof or counterexample, but the search had gaps: GitHub was searched only by topic, arXiv number and authors' names, and MathOverflow and the general web were not searched. We do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md).

## What Lean proves

For every $`N\ge9`$, the conjecture is false for $`(9,N)`$. The Lean statement starts from the model itself: detector positions, readings, decision rules, error probability. Two small theorems guard against an empty statement: optimal placements always exist, and the conjecture holds for $`M=1`$.

Lean does not cover $`M\le8`$, any $`M\ge10`$, the forced ladders, the examples with one fixed rate, or perfect detection. The axioms are `propext`, `Classical.choice` and `Quot.sound`. See [lean/faithfulness.md](lean/faithfulness.md).

## How far to trust it

| Claim | Basis | Trust |
|---|---|---|
| False for $`M=9`$, every $`N\ge9`$ | Lean proof from the model's definition, and exact fractions | Very high |
| False for $`10\le M\le14`$, forced ladders, fixed-rate examples | Exact fractions over all placements, two programs | High |
| True for $`M\le8`$, all real error rates | Two separate exact computer proofs, each with a short written argument that it covers everything | High |
| False for every $`M\ge15`$ | Written proof, with exact computation for the smaller $`M`$ | Good; checked by one independent AI referee, no human check |
| Order for $`P_D=1`$, $`N>M`$ | Written proof, tested exactly for $`M\le22`$ | Good; checked by one independent AI referee, no human check |
| Order for $`P_D=1`$, $`N=M`$ | Written proof, tested exactly for $`M\le16`$ | Good; written by the referee, checked by one more AI session |

## Limits

* This is a statement about an abstract model: places that are equally likely, identical detectors, independent errors, one decision at the end. It is not advice on placing real detectors.
* Fewer places than detectors, $`N<M`$, is not treated.
* The leads in the examples are small. The conjecture fails as an exact statement. How much is lost by keeping to a ladder was not studied.
* The certificates for $`M\le8`$ are not meant to be read by hand.
* Whether one fixed error rate is enough for $`M=9`$ to $`12`$ and for $`M=14`$ is open. See [CONJECTURES.md](CONJECTURES.md).

## Running the checks

From this folder, run `bash verify.sh`. It needs Python 3 and no network, and takes about four minutes, or one minute without Lean. The test that needs `mpmath`, and the Lean part, are skipped with a message if the software is missing. Set `PYTHON` to use another interpreter.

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
| `python3 audit-opus/ref_triangle.py` | The referee's own proof for $`M\le8`$, without our certificates |
| `python3 audit-opus/ref_mutate.py` | The referee's proof fails when a step of the ladder is removed, 29 cases |
| `bash lean/run.sh` | Lean: compiles the 14 files, prints the axioms, replays them with `leanchecker`, and rejects two altered versions |
| `bash verify.sh` | All of the above and two more programs of the referee |

**Lean.** You need Lean 4.33.1 and a built copy of Mathlib at the matching version. Set `FC` to a project that has it. The proof is split into 14 files, because as one file it ran out of memory at 4 GB. On our computer `lean/run.sh` took about two and a half minutes and passed with a memory limit of 4 GB. Each file needs about 1 GB of its own memory. Tools that also count Mathlib's shared files show about 6 GB.

Not part of `verify.sh`: `audit-opus/ref_large.py` (the referee's test of the proof for large $`M`$ and of Theorem 7.1, four minutes), `checks/fixed_line_scan.py` and `checks/near_diagonal_scan.py` (evidence for the open questions, need NumPy), and `checks/search_small_M.py` (found the certificates, needs NumPy; nothing relies on it).
