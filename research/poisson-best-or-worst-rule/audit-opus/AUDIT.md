# Hostile referee report: Poisson best-or-worst cutoff

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Date: 22 December 2026.

## Verdict: SOUND WITH FIXES

The theorem survives. The integer rule, the seven exceptions, the full real answer, the asymptotics, the shape theorem and the stopping-rule appendix are all correct, and I found no gap in `proof.md`. Lean rebuilds clean.

One thing is false. **The conjecture in `CONJECTURES.md` fails at k = 16, the first row after its table stops.** The sweep's own certified cells refute it. It is unused in the theorem, but it must not be published as written.

The source section also needs work. The paper contains a slip at the first candidate that bears directly on m = 4, and its own Figure 1 supports the claimed result. RESULT.md mentions neither.

## Issues

| # | Location | Severity | Problem |
|---|---|---|---|
| 1 | CONJECTURES.md; ESCALATION.md para 3; RESULT.md "Written proof" para | **High** (blocks publishing that file; theorem unaffected) | Conjecture is false at k = 16 |
| 2 | RESULT.md after the exception table; proof.md section 1 | Medium | The paper's first-step slip makes its own Theorem 3 recipe give 1, not 0, at m = 3 and 4. An author could use this to dispute m = 4 |
| 3 | RESULT.md verdict and "What was settled" | Medium | The authors' hedge is paraphrased instead of quoted, and called "computational"; the range m > 1 is missing from the headline |
| 4 | RESULT.md, surrogate rounding sentence; proof.md section 6 | Low to medium | Says rounding M* fails infinitely often on the reals, but omits that it is exact at every integer m >= 16 |
| 5 | proof.md appendix, first sentence | Low | Cites Theorem 3 for threshold optimality without noting that its printed proof uses a wrong first-step value |
| 6 | RESULT.md / lean/faithfulness.md, Lean run instructions | Low | `bash check` fails with "lean: not found" unless `~/.elan/bin` is on PATH |
| 7 | lean/ | Optional | Three-case formula, floor of a rational and the exception list are not stated literally in Lean |

### Issue 1. The conjecture is false

With t_l the left endpoint of cell l minus (2l+1)10^32, the sixteenth signed difference is

| l | 10^32 C_16(l), from switches.txt |
|---|---:|
| 29 | -1317289497158215192 |
| 30 | 55854116128744983 |
| 31 | 466904844997296658 |
| 32 | 451793200011744317 |
| 33 | 287672355073530133 |
| 34 | 105349518429204286 |
| 35 | -42766798822490327 |

The rigorous error is below 2^16 = 65536 in these units, so every sign is certain. The negative set at k = 16 has a hole at 30..34. My own ball arithmetic (about 270 digits, separate code) gives the same runs: [11,29] and [35,82]. The number of negative blocks on the tested range is 1 for k <= 15, 2 for 16..24, 3 for 25..43 and 4 for 44..60.

**Replace the whole of CONJECTURES.md with:**

> # Signed differences of the switch delay
>
> For $l\ge3$ let $d_l=\tau_l-(2l+1)$ and $C_k(l)=(-1)^k\Delta^k d_l=\sum_{j=0}^k(-1)^j\binom kj d_{l+j}$.
>
> **Proved.** For every $k$, $C_k(l)>0$ for all sufficiently large $l$, and $C_k$ has at least one negative entry. For $k=0,1,2,3$ the negative entries are exactly those with $3\le l\le B_k$, where $B_0=7$, $B_1=14$, $B_2=20$ and $B_3=25$.
>
> **A tempting pattern that fails.** For $k\le15$, on the tested range $3\le l\le203-k$, the negative entries form a single interval. This does not continue. At $k=16$ the certified cells in `switches.txt` give $`C_{16}(29)<0`$, $C_{16}(l)>0$ for $30\le l\le34$, and $`C_{16}(35)<0`$. The smallest of these magnitudes is above $4\cdot10^{-16}$ and the error is below $2^{16}\cdot10^{-32}$.
>
> **Observed, not proved.** On $3\le l\le700-k$ the number of blocks of consecutive negative entries is 1 for $k\le15$, 2 for $16\le k\le24$, 3 for $25\le k\le43$ and 4 for $44\le k\le60$. No conjecture is made.

**RESULT.md, replace** "The unproved higher-order pattern in `CONJECTURES.md` is separate and unused." **with**

> `CONJECTURES.md` records that a single-interval sign pattern seen in differences of order at most 15 fails at order 16. It is separate and unused.

**ESCALATION.md, replace the paragraph beginning "A harder follow-up within the same model" with**

> The single-interval sign pattern for higher differences, seen up to order 15, is false at order 16 (see `CONJECTURES.md`).

The 11:29 entry in NOTES.md also ends by treating the pattern as open. Append the same correction there. Extend check.py to assert the seven signs above, so the k = 16 failure is machine-checked.

### Issue 2. The first candidate, and why m = 4 is a genuine exception

What the source does:

* Proposition 2 (p. 89) gives cutoff 0 the value 2/n for n > 1. Section 5 (p. 102) displays F^P(0, lambda) with the singleton term lambda/e^lambda, and defines M(lambda) as the maximizer of F^P(., lambda). arXiv v1 and v2 have the same two displays. So the convention has **not** been changed, and M(4) = 0 by the paper's own definition: F_0 = 0.573916, F_1 = 0.500653, F_2 = 0.458874.
* Proposition 1 (p. 89) says accepting a nice candidate at step r wins with probability r/n. At r = 1 this is wrong for n >= 2: the first candidate is both best and worst so far, so the value is 2/n. The remark after Proposition 5 (p. 95) uses the wrong value and gets lambda_0 = 2.2197719. I reproduce that number exactly with P_A(1) = sum p_k/k. The recipe in the proof of Theorem 2, r_0 = max{r : P_A(r) < P_R(r)}, then gives cutoff 1 at lambda = 3 and 4, against the paper's own M.
* That slip cannot rescue the printed rule:

| Convention | Means m > 1 where floor(m/2-1) fails |
|---|---|
| Paper's definition of M, cutoffs 0,1,2,... | 4, 5, 7, 9, 11, 13, 15 |
| Cutoff 0 forbidden | 2, 3, 5, 7, 9, 11, 13, 15 |
| Recipe with the slip, P_A(1) = sum p_k/k | 3, 5, 7, 9, 11, 13, 15 |

  The rule fails at 5, 7, 9, 11, 13 and 15 under every reading, and at 3 or 4 as well. At 3 the authors' statement is only true with the F^P convention, and that convention makes 4 fail.
* **The paper's own Figure 1 (p. 103) agrees with this result.** It has dashed lines at the first two corners of P(lambda). Measured at 600 dpi they sit at 4.82 and 6.58 (reading error about 0.02), against tau_2 = 4.8324 and tau_3 = 6.5959. So the plotted optimum switches before 5 and again before 7, which contradicts the floor rule at 5 and 7. The first arc is F_0 (its peak 2.01771, 0.72647 matches F_0 to all printed digits) and runs past 4.

**Add to RESULT.md after the sentence "The proof of uniqueness establishes that all seven discrepancies are genuine.":**

> No convention has been changed. The paper defines $M$ as the maximizer of $F^P(\cdot,\lambda)$ and displays $F^P(0,\lambda)$ with the singleton term. Its Figure 1 marks the first two corners of the optimal success probability near 4.8 and 6.6, in agreement with $\tau_2$ and $\tau_3$ below. One remark in the paper (after Proposition 5) uses success probability $1/k$ for accepting the first of $k\ge2$ candidates. The correct value is $2/k$, as in the paper's Proposition 2, because the first candidate is both best and worst so far. Under that remark's value the recipe would give cutoff 1 at means 3 and 4, moving the exception from 4 to 3. If cutoff 0 were forbidden, 2 and 3 would replace 4. The exceptions 5, 7, 9, 11, 13 and 15 do not depend on any of this.

**Add to proof.md section 1 after "This conclusion uses only the paper's own formulas.":**

> The remark after Proposition 5 in the paper takes $1/k$ for the success probability of accepting the first of $k\ge2$ candidates, which conflicts with the value $2/k$ in its Proposition 2 and §5. We use $2/k$.

### Issue 3. Quote the hedge, and state the range

"Seven exceptions" is fair: the sentence is a universal statement over integers lambda > 1 and it fails at exactly seven. But the authors wrote "as far as we were able to check", did not call it a theorem and did not say how they checked. Quote it. Also, at m = 1 the printed floor is -1, so "for a positive integer mean" with "exactly seven" is off by one unless the range is stated.

**Replace** "**Verdict — the printed floor rule has exactly seven exceptions.** For a positive integer Poisson mean $m$, the unique optimal number of arrivals to skip is" **with**

> **Verdict: among the integer means $`m>1`$ for which it was stated, the printed floor rule has exactly seven exceptions.** For every integer Poisson mean $`m\ge1`$, the unique optimal number of arrivals to skip is

**Replace** "qualify the following assertion by the extent of their computational check." and the first block quote **with**

> report the following observation, which they do not claim to prove.
>
> > In addition, as far as we were able to check, $\lfloor\lambda/2-1\rfloor$ coincides with the exact value of $M(\lambda)$ for every integer value of $\lambda>1$. Hence, we propose the following conjecture.

**Replace** "This alone refutes the assertion at 4." **with** "This alone shows that the observation fails at 4."

### Issue 4. Rounded M* is exact at large integers

In Section 4 (p. 102) the authors use the same symbol with nearest-integer brackets and list the n where the rounded estimate "fails". So the nearest-integer reading is the closest to their practice. RESULT.md reports only the unfavourable half. From the proved bounds 2l+1 < s_l < 2l+2 (l >= 3), the nearest integer to M*(m) equals the optimum for **every** integer m >= 16. I checked m = 1..400: it fails only at 1, 2, 3, 4, 7, 9, 11, 13, 15.

**Replace** "Even nearest-integer rounding of $M^\star$ misses infinitely many real intervals." **with**

> At integer means, the nearest integer to $M^\star(m)$ is the exact optimum for $m=5,6,8,10,12,14$ and every $m\ge16$, and fails only at $1,2,3,4,7,9,11,13,15$. On real means it fails on infinitely many intervals.

**Add at the end of proof.md section 6:**

> At an integer $m\ge7$, the bounds $`2l+1<s_l<2l+2`$ for $l\ge3$ show that the nearest integer to $M^\star(m)$ is unique and equals $\lfloor m/2\rfloor-1$. By (2) this is the optimum at $8,10,12,14$ and every $m\ge16$, and not at $7,9,11,13,15$. For $m\le6$, $`4<s_2<5`$ gives the value 1 for $m\le4$ and 2 for $m=5,6$.

(4 < s_2 < 5 needs one line in check.py: the sum of (j-3)b_j over j >= 2 is negative at 4 and positive at 5. Numerically s_2 = 4.40231067663.)

### Issue 5. Appendix wording

**Replace** "Threshold optimality is already Theorem 3 of Bayón et al. Here is a direct verification" **with**

> Threshold optimality is Theorem 3 of Bayón et al. Their proof uses $1/k$ for accepting the first of $k\ge2$ candidates, where the value is $2/k$, so we do not rely on it at the first step. Here is a direct verification

### Issue 6. Lean instructions

**Replace** "For Lean, open the `lean` directory and run `bash check`." **with** "For Lean, put the elan `lean` launcher on `PATH` (usually `~/.elan/bin`), open the `lean` directory and run `bash check`. The build writes `.olean` files there."

### Issue 7 (optional)

`copy/lean/Bridge.lean` here compiles with standard axioms only. It proves the literal three-case formula, `cutoff m != floor((m:Q)/2-1)` iff m is in {4,5,7,9,11,13,15} for m > 1, and that `F x 0` equals the printed p. 102 formula. Adding it would close the last reading gap.

## 1. Source check

* Quotations: both correct, floor brackets confirmed on the page image (the PDF text layer drops them). Journal p. 109 = PDF page 24, p. 102 = PDF page 17, arXiv v2 pp. 15 and 20: all links point to the right pages. v1, v2 and the journal have the same sentence, conjecture and payoff.
* Model: X is Poisson with known lambda, M depends on lambda, and only relative ranks are seen. Zero candidates: failure. One candidate: only cutoff 0 wins. Cutoff r means reject the first r, then take the first nice candidate. All match the proof.
* Payoffs for cutoffs 0, 1 and above agree with those used. The stray upper index n in the paper's middle sum is correctly noted.
* Theorem 7(iii) proves M* - lambda/2 -> -1, as stated. M* is the unrounded real maximizer.

## 2. proof.md, line by line

| Part | Finding |
|---|---|
| Sec 1 payoffs, F_0 = F_1 + p_1 | Correct |
| (1), including the l = 2 adjustment | Correct |
| Single crossing by dividing by x^(2l-1); maximizer and tie sets | Correct |
| Counting strips gives (2), including m = 16, 17 | Correct |
| Identity (3), shifted Poisson | Correct for l >= 3 |
| Positive sign at 2l+2 for l >= 5 | Correct |
| Negative sign at 2l+1, where the leading term cancels | Correct for l >= 28. b_2l/b_l = H_l(l-1)/(2(2l-1)) at x = 2l, larger for larger x, and 4l^2/5 > (l+2)(l-1)/2 |
| Growth of H_l, both parts of (4) | Correct |
| tau_l in (2l,2l+1) for 2..7, (2l+1,2l+2) after | Correct. Finite part l <= 27 by certificate, rest analytic; overlap to 203 |
| Sec 4 scaling, integrality and tail bound | Correct |
| Sec 5 monotone displacement | Correct. Mass ratio, covariance step, Jensen and sign of the shifted (3) all check; valid from l = 50, finite part to 203 |
| Sec 5 rounding and sharp errors | Correct |
| Sec 6 surrogate ordering tau_l < s_l < 2l+2 < tau_(l+1) | Correct |
| Sec 7 series, c_n, variance, R' -> 1 | Correct |
| z + 4/z + 20/z^2 + 120/z^3, with O(z^-4) | Correct; next coefficient is 872 |
| Gap ~ (4/sqrt(2 pi e)) sqrt(l) (2/e)^l | Correct, dominated convergence included |
| Sec 8 limit sets [-1/2,1/2] and {-1/2,0} | Correct for both differences |
| (5), explicit remainder | Correct; every constant re-derived |
| Shape theorem for K_l | Correct, analytic and finite ranges overlap |
| Sec 10 one-term bound from 23 | Correct |
| Appendix, all stopping rules | Correct, including the separate first step |

False: none. Gaps: none.

## 3. My own computations (python-flint ball arithmetic, own code)

* Endpoint signs proved for every l = 2..1000.
* tau_l at 25 values of l up to 1000, bracketed to 10^-330. All sampled l <= 203 lie in the sweep's cells.
* Error of the four-term expansion times z^4: 911 (l=100), 891 (203), 882 (400), 876 (1000), tending to 872. So the order and the next coefficient are right.
* |d_l - P(z)| z^6: about 77300 at l = 204, 75600 at 1000, inside the claimed 200000.
* Surrogate gap over the claimed asymptotic: 1.0165 (50), 1.0081 (100), 1.0039 (203), 1.0020 (400), 1.0008 (1000). The error is about 0.79/l.
* Bellman recursion over all rules agrees with the best cutoff at 319 non-integer means in (0,40).

## 4. check.py and mutate.py

Both rerun and pass (14 s each). `discover.py` regenerates `switches.txt` byte for byte. check.py uses integers only and covers every finite input the written proof uses: 404 cell signs with a valid tail bound, strips, offset order, both growth bases, surrogate inequalities, series coefficients, Newton certificates and curvature. The analytic steps are not machine-checked by it, and RESULT.md does not say they are.

mutate.py is thin (six corruptions), so I added more. All 404 one-unit changes to the cells are rejected. All ten one-unit changes to the coefficients of P are rejected. False remainder bounds 70000 and 77000 are rejected. So the checker has teeth.

## 5. Lean

Rebuilt in a copy: 7 modules, all pass (under 2 minutes, 4 GB cap). No `sorry`, no declared axioms, no `native_decide`. Axioms are propext, Classical.choice and Quot.sound only. Finite checks use `decide +kernel`.

* **Defined:** the payoff F, taken from the paper's section 5 formulas.
* **Proved:** unique integer optimum for every m >= 1 against every other cutoff; the rule in exception-list form; existence, uniqueness, strips and order of the switches; the full real maximizer set with ties; attainment.
* **Not in Lean:** that F is the success probability of the random-order game; optimality among all stopping rules; everything asymptotic, the surrogate, the displacement shape and the decimal cells.

RESULT.md and faithfulness.md describe this scope honestly.

## 6. Overclaiming in RESULT.md

Beyond issues 1 to 4, no sentence is stronger than what is proved. "In ratio, the conjecture holds" and the limit-set statements are correct. The novelty statement is properly hedged; I did not repeat the prior-work search.

## What was read and what was computed

Read: RESULT.md, proof.md, check.py, mutate.py, CONJECTURES.md, ESCALATION.md, PRIOR_WORK.md and all Lean files in full except about half of LargeBW.lean, which the kernel checks; journal sections 1, 2, 3 and 5 and the end of 4; arXiv v1 and v2 by targeted comparison of the relevant passages.

Computed: everything in sections 3 to 5, the convention table, lambda_0, lambda_m, the figure measurement and the counterexample.

Files here: `ref.py`, `conv.py`, `misc.py`, `surr.py`, `conj.py`, `conj2.py`, `conj_refute.py`, `runs.py`, `mut2.py`, logs, `src/` (PDFs), `copy/` (working copy with `lean/Bridge.lean`). The sweep folder's hashes were unchanged after my runs.
