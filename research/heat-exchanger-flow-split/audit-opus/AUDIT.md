SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Referee: Claude Opus 5.6, 22 December 2026. Source: journal PDF from the NTNU link (15 pages, journal pp. 35-49), read as text and as page images. The mathematics holds. The fixes concern what the page must tell the reader: a case the paper calls *proved* also fails, and the practical effect on the paper's own data is tiny.

## Findings on the seven points

**1. Quotation, formula, and the three-exchanger case.**

- After each of Theorems 2 and 3 (p. 39) the paper says "For M_j >= 4 we conjecture that the Theorem is true." The quotation is correct.
- Formula (18) is a_i = (θ_i − θ_{i−1})(θ_i + θ_{i−1} − a_{i−1})/(θ_hi − θ_{i−1}), a_0 = 0. (17) is the plain sum and (20) the price-weighted sum. The nested expressions (A.13) and (A.15) and the worked line "= ... − a_{2,1}" in (A.12) all subtract only the *previous* a. The folder has not misread an index.
- **The result does contradict something the paper presents as proved.** Page 39 says "we prove the case M_j = 3 for heat exchangers with constant hot stream temperatures", and p. 45 repeats that Theorem 3 has "an algebraic proof using maple" in this case. Section 7 says "For the case with 1-3 heat exchangers per line, we have proven ...". With constant hot temperatures and branches of 3 and 1 exchangers I get printed sums 21 and 21, but heat derivatives 19/2 and 21/2. So Theorems 2 and 3 are false as stated for M_j = 3, including the constant-hot-temperature case.
- The incorrect printed statements are: the second and third lines of (A.12); hence (A.13), (A.15) and (18) from the third stage on; hence (17) and (20) for M_j >= 3. The extension of (A.13) to finite hot capacity, conjectured in A.3 on p. 47, also fails.
- The **first line of (A.12) is right**. I checked symbolically that it equals (θ3−θ2)(θ3+θ2−a1−a2)/(θh3−θ2). Line 2 minus line 1 is (θ3−θ2)θ1²/((θh3−θ2)θh1). The authors' computer elimination was therefore correct, and the slip is in simplifying its output.
- M_j = 1 and 2 are unaffected: a1 and a2 are right up to one common factor.

**2. Feasibility of the witness.** Solving the raw balances gives, on branch A, outlets 8, 12, 14, 15 and terminal differences (8,8), (4,4), (2,2), (1,1). Branch B gives outlet 62 and differences (62,62). All are positive and stay positive for |u| < 2/3. Assumptions 1-3 (pp. 37-38) are met. The two ends of every exchanger have the *same* difference, so the ratio is 1, inside the paper's 1/√2 to √2 range, and the arithmetic and logarithmic means coincide there. The witness does not exploit a poor approximation.

**3. Derivative.** My own code solves the linear system of raw balances symbolically in w and differentiates. dQ_A/dw = 12 and dQ_B/dw = 31/2. Printed sums are 31 and 31, corrected sums 24 and 31. All match the folder.

**4. Objective and sign.** Cost (14) is J = −Σ p Q, minimized. With unit prices dJ/du = −12 + 31/2 = 7/2, as claimed. The true marginal is −1/2 times the paper's expression, even for one exchanger. (A.5) should read θ = 2θ_h/(1 + w(1/w_h + 2/UA)), and (A.6) drops the minus sign of (14). So (16) and (19), read literally as identities, are off by −1/2 at every length. That is harmless for equating branches, and the folder rightly does not rest its refutation on it. RESULT.md should say so, because a reader comparing 31 with 12 will otherwise be confused.

**5. Tables B.6 and B.7.** The data are transcribed correctly. My roots are 0.7141194665 (stationary) and 0.7167062190 (printed equality), inside the folder's brackets. The authors' 0.7152 is not reproduced. I also solved the eight combinations of the three visible index misprints in (B.1). None gives 0.7152: the nearest are 0.71586 and 0.71604. At u = 0.7152 the model gives T_end = 158.7741, as in B.7, so the table is consistent with itself. The folder's refusal to guess the cause is right.

**6. Practical size.** This is missing from RESULT.md and is needed.

| Paper's B.6 data | Split | Cost J | Loss against optimum |
|---|---:|---:|---:|
| Arithmetic mean, optimum | 0.71412 | −3938.8167 | 0 |
| Arithmetic mean, printed rule | 0.71671 | −3938.7983 | 0.018 (4.7 parts per million) |
| Arithmetic mean, the authors' 0.7152 | 0.71520 | −3938.8135 | 0.003 (0.8 parts per million) |
| Logarithmic mean, optimum | 0.70140 | −3917.1332 | 0 |
| Logarithmic mean, printed rule | 0.71594 | −3916.5331 | 0.600 (0.015%) |
| Logarithmic mean, corrected rule | 0.71332 | −3916.7322 | 0.401 (0.010%) |

J is in the table's price units (USD/kW times kW); B.7 lists it in thousands. Every arithmetic-mean cost rounds to the published −3.9388. With all B.6 prices set to 1 the arithmetic-mean loss is 0.011 kW out of 2877.5 kW. Case Studies 1-3 have at most two exchangers on a branch, so the error does not touch them. In the folder's own witness the loss is 0.206 out of 77.206 (0.27%); the best split is u = −0.1214. In a casual random sample of 4-against-1 networks (245 usable cases, unit prices) the median loss was 0.09% and the largest 1.0%. That is a sample, not a bound.

**7. Tone.** Polite overall. It needs credit for the correct elimination in (A.12) and for the paper's own statement that the optimum is flat.

## Proof and Lean

I checked by hand: the recursion (section 2), the sign induction and the equal-length families (4), the feasible interval and concavity (5), the polynomial recurrences and domain bound (6), and the homogeneous-mean formula and uniqueness argument (7). No gap found. The folder's `verify.sh` passes in a scratch copy, with six standard axiom reports and no `sorry`.

Lean proves the finite-hot-capacity model equivalence, the branch derivative, the 4-against-1 witness with feasibility near the split, and the third-stage bias. It has no theorem for the constant-hot 3-against-1 example, which contradicts the case the paper calls proved. That example rests on the prose, the Python checker and my recomputation. A tested Lean addition is in EXTENSION.md.

## Required fixes

**Fix 1. RESULT.md, insert directly after the paragraph ending "Even using only equality of those sums as a stationarity test fails."**

> The problem starts one stage earlier than the conjecture. The paper reports a computer-algebra proof of both theorems for $`M_j=3`$ with constant hot-stream temperatures (pp. 39, 45 and 47). The formula printed there is also incorrect: with three exchangers against one and constant hot temperatures, the printed sums can be 21 and 21 while the heat derivatives are 19/2 and 21/2. So Theorems 2 and 3 need the correction below for $`M_j=3`$ as well. The authors' elimination itself was right. The first line of (A.12) agrees exactly with the corrected formula, and one term is lost when that line is simplified. The cases $`M_j=1`$ and $`M_j=2`$ are unaffected.

**Fix 2. RESULT.md, insert directly after the witness table.**

> The printed terms are twice the heat derivative when a branch has one or two exchangers, so 31 should be compared with $`2\cdot12=24`$ on A and $`2\cdot31/2=31`$ on B. Read literally, (16) and (19) also differ from the derivative of cost (14) by this factor $`-1/2`$. A common factor does not affect the equal-temperature rule and is not the error discussed here.

**Fix 3. RESULT.md, new section before "Trust and reproduction".**

> ## Practical size
>
> The effect on the paper's own example is very small. For the data of Table B.6, the printed rule gives a cost of −3938.798 against an optimum of −3938.817, a loss of about 0.02, or 5 parts per million. Both round to the published −3.9388 (thousands). With the logarithmic mean the loss is about 0.60 out of 3917 (0.015%), and the corrected rule still loses about 0.40, because most of that loss comes from the arithmetic-mean approximation. The paper's three main case studies have at most two exchangers per branch and are not affected. In the exact witness above the loss is 0.27% of the heat. The authors' point that the optimum is flat holds in these examples. The correction matters for the theorem, and we make no claim of a significant operating loss.

**Fix 4. RESULT.md, Trust section.** Replace "The historical transcription, root isolation, concavity and additional results about other means are outside that formalization." with

> The historical transcription, the three-exchanger example with constant hot temperatures, root isolation, concavity and additional results about other means are outside that formalization.

(Not needed if the Lean addition in EXTENSION.md is adopted.)

**Fix 5. proof.md, section 4, end of the paragraph beginning "For an explicit check of the fixed-hot case of A.3", append**

> This is the case $`M_j=3`$ with constant hot temperatures that the paper states as proved, so Theorems 2 and 3 need the correction there too.

**Fix 6. proof.md, heading of section 4.** Replace "The first erroneous stage and the sign of the error" with "Where the printed formula first differs, and in which direction".

## Not checked

Priority and prior work, including the theses acknowledged in the paper, the patent and later papers. GitHub was not read. No other website was needed and none refused access. I did not run or see the authors' Maple or Matlab code. The logarithmic-mean figures and random sample are floating-point, not certified.
