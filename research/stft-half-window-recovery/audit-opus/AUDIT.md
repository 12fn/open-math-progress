SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *The referee's programs are now in [programs](programs/), and `certificate.json`, `check.py` and `mutate.py` are in [checks](../checks/). The rates are also reported, with later runs, in [random-signals.md](../random-signals.md). In F4 two words of the original are replaced by "survey", in square brackets. The verdict and the limits in README.md follow F1 and F2, but give the rates without the words "uncommon" and "succeeded", because no solver was run.*

The mathematics is correct. The fixes concern the reading of "most": this kind of failure is uncommon for random Gaussian signals (about 2.5 to 2.9 % at N = 16, about 1.5 to 2.2 % at N = 32). The page has no rate and must say this up front.

## Required fixes

**F1. RESULT.md, verdict paragraph.** Replace the paragraph beginning "**Verdict — false for almost-everywhere or generic recovery.**" with:

> **Verdict: false if "most" means almost every signal or a generic signal. Not refuted if "most" means with high probability.** At full frequency sampling with a length-eight rectangular window, hop four and signal length sixteen, a whole open ball of non-vanishing complex signals has at least two minimizers. One is the true rank-one matrix. The other is positive definite. Nearby windows can even make the true matrix strictly suboptimal. These failures are uncommon. In a floating-point experiment with 100,000 standard complex Gaussian signals at this size, a positive definite second minimizer was found for 2,499 (2.5 %), uniqueness was certified numerically for 97,104 (97.1 %), and 397 (0.4 %) were undecided. So recovery succeeded for about 97 % of random signals, and the authors' conjecture may still be right in a high-probability sense.

**F2. RESULT.md, "Boundaries and priority".** Replace the first two sentences and the third up to "particular solver." ("The open ball has positive Lebesgue measure ... particular solver.") with:

> The open ball has positive Lebesgue measure and rules out dense generic success and almost-everywhere success. The paper does not define "most". It uses "almost all" in its theorems and "most" in this conjecture, which it says is "based on extensive numerical simulations". Section V reports success "with very high probability" over 100 complex Gaussian trials for each parameter choice. Nothing here contradicts that. One of the plotted choices, N = M = 32, L = 8, W = 16 with the rectangular window, is covered by Theorem 2 with k = 2, so an open set of signals fails there too, although Figure 2 shows success probability 1. In 6,000 complex Gaussian trials at that size, 92 (1.5 %) had a positive definite second minimizer, 5,868 were certified unique and 40 were undecided. At a failure rate of 1.5 %, 100 trials show no failure about one time in five. These rates are numerical estimates for two sizes, one window shape and one distribution. They are not proved and say nothing about the limit of large N. No conclusion is drawn about uniqueness among rank-one matrices or the output of a particular solver.

**F3. RESULT.md, title.** Replace "Half-window overlap does not guarantee generic STliFT recovery" with:

> # Half-window overlap does not guarantee STliFT recovery of almost every signal

**F4. CONJECTURES.md.** Replace "There was no numerical [survey] of other hops, windows or signal distributions from which to infer a threshold or probability." with:

> The authoring run made no numerical [survey]. The referee's Monte Carlo estimate for Gaussian signals at two sizes is in audit-opus/AUDIT.md. It is not a proof and suggests no asymptotic rate.

**F5. proof.md, section 1 (optional clarity).** After "No time-domain indices wrap." add:

> This is the paper's convention (its Figure 1). The matrix P below does not cancel the measurements of a cyclic window model, so the result is not claimed there.

No proof step needs repair. Any title, index entry, email or post must carry the same limit. "Conjecture IV.1 is false" without the almost-every-signal qualifier says more than the paper allows.

## What I checked

**1. The model against the source.** Fetched arXiv v3 (SHA-256 c0d5e8a5...7743) and viewed pages 2, 5 and 6 as images.
- Equation (1) has w[rL-n], an N-point DFT and 0 <= r <= R-1 with R = ceil((N+W-1)/L). Here this is ceil(23/4) = 6. Figure 1 (N=7, W=5, L=4, R=3) confirms zero padding, the flipped window and the ceiling.
- Program (4) minimizes the trace over 1 <= m <= M, 0 <= r <= R-1, X PSD, as the page says. Bin m = N equals bin 0.
- The section count is right. For r from -3 to 11, exactly r = 0,...,5 meet the signal, so extra sections would add no information.
- Conjecture IV.1 is quoted correctly from page 4. The parameters meet 2L <= W <= N/2 and 4L <= M <= N with equality throughout. The conjecture includes these endpoints, and the paper singles out {L,W} = {N/4,N/2} as a success.
- Under a cyclic window the same P is not invisible. That is not the paper's model.

**2. Exact arithmetic** (exact.py, my own, reading the table in proof.md, which matches the JSON).
- In Z[zeta_16], every measurement of P is zero for r = -3..11 and m = 0..16. This covers all the paper's pairs.
- Trace P = 0, first moment -527363, norm squared 184.
- 100000 xx^T + P - 500 I is positive definite by integer Bareiss elimination in two orderings. The largest integer that works in place of 500 is 567.
- The factor 2N = 32 in the trace identity is right, since each index lies in exactly two sections. So every feasible matrix is optimal.
- The author's check.py and mutate.py pass in a scratch copy.

**3. The ball.** The operator-norm margin is above 1/200. The change in yy* is at most 2(13.565)(1e-4)+1e-8 < 0.0028. The bound printed in the proof is looser and correct. H is fixed, real symmetric and invisible, so complex y are covered. Coordinates stay nonzero because each |x_i| >= 1.

**4. Theorem 2, line by line.** All correct.
- Groups G_q, J_r = G_{r-1} union G_r, and R = 6 for every L.
- Dilation: the needed inequality is a(L-4k) < k for a = 0..3, which is 3L < 13k. Tested for every L <= 400 with every admissible k. It holds for all multiples of 4 and all L >= 40. L = 17, 21 and others below 40 are also covered.
- Diagonal transfers stay within one group, so section sums survive. The new matrix is block diagonal and positive definite for small epsilon.
- Section 5: the alternating row divided by 2t is (-1)^{q_i} b_{s_i}. It is independent of the first five rows because b is nonconstant and s_i takes every value on G_1. h satisfies the limit system by the choice of b. For positive lags the left endpoints 0, 1, L+1, 2L+1, 3L+1 increase strictly, so the rows have full rank for any non-vanishing window. Row 0 has no pairs.
- The column sum 2+2ts_i gives tr K(t) = -t sum s_i h_i(t) < 0. The sign follows from the negative first moment. The final inverse-minor step at fixed t > 0 is valid for complex windows.
- The claim is about windows near the rectangle, not the rectangle itself, where the true matrix is always one of the minimizers. The page says this correctly.

**5. "Most" and prior entries.**
- The paper never defines "most". Its theorems say "almost all" and the conjecture says "most". It then says it uses Theorem IV.1 (an "almost all" statement) "to prove Conjecture IV.1, with additional assumptions". That makes the almost-every reading fair but not forced. The thesis (Conjecture 5.4.1) has the same wording.
- The conjecture does not assume known entries. Theorem IV.1(iv) does: x_0[n] for 0 <= n <= floor(L/2). At L = 4 this is entries 0, 1, 2, and P changes the diagonal at index 1, so there is no conflict. Theorem IV.2 (L = 1) is also untouched.

**6. Failure rate** (num.py, jobs.txt, rates.txt; my own barrier solver). For each signal I look for one of two certificates and check it separately from the solver.
- Failure: an invisible H with least eigenvalue of xx*+H above 1e-7 after scaling |x| = 1.
- Uniqueness: a PSD matrix Y in the span of the measurement matrices, with Yx = 0 and second eigenvalue above 1e-7. This forces every minimizer to be xx*.

M = 4L in every row. The window is rectangular unless stated.

| N, L, W, M | signals | trials | failure | unique | undecided |
|---|---|---|---|---|---|
| 16, 4, 8, 16 | complex Gaussian | 100000 | 2499 (2.50 %) | 97104 | 397 |
| 16, 4, 8, 16 | real Gaussian | 100000 | 2929 (2.93 %) | 96617 | 454 |
| 32, 8, 16, 32 | complex Gaussian | 6000 | 92 (1.53 %) | 5868 | 40 |
| 32, 8, 16, 32 | real Gaussian | 3000 | 113 (3.77 %) | 2866 | 21 |
| 16, 4, 8, 16, random complex Gaussian window per trial | complex Gaussian | 10000 | 233 (2.33 %) | 9637 | 130 |
| 32, 4, 8, 16 | complex Gaussian | 1000 | 4 | 987 | 9 |
| 16, 2, 4, 8 | complex Gaussian | 5000 | 0 | 5000 | 0 |
| 32, 2, 4, 8 | complex Gaussian | 1000 | 0 | 1000 | 0 |

Limits:
- This is double precision, not interval arithmetic. Undecided cases have tiny margins or stalled iterations. Counting them all as failures gives at most 2.9 % (N = 16) and 2.2 % (N = 32) for complex signals, before sampling error (95 % ranges for the counted failures: about 2.4 to 2.6 % and 1.2 to 1.9 %).
- Most failures are thin. The median eigenvalue margin is about 1e-5 of |x|^2 at N = 16. The invisible change found at maximum margin has median Frobenius size about 0.1 |x|^2. A solver with a loose success tolerance could count some of these as recovered.
- One Gaussian failure at N = 32, L = 8 (seed 201, index 427) was rounded to rationals and certified exactly (ex32.py): zero section sums and positive definite. So the failure at the paper's own plotted size is not a rounding artefact.
- For the author's x, the solver returns margin 0.0055, consistent with the exact 0.00567.

**7. Lean.** Rebuilt all five files in a scratch copy, with no sorry or native_decide. The axioms are only propext, Classical.choice and Quot.sound. The mutation test rejects. The definitions match the paper: window i <= 4r < i+8, bins 1 to 16, six sections, trace form equal to squared STFT modulus (paper_feasible).
- Proved: for N=M=16, L=4, W=8 and the rectangle, an open set around x with two distinct minimizers, one positive definite (two_optima), and failure of almost-everywhere recovery for any measure positive on open sets (not_ae).
- Not in Lean: the radius 1e-4, Theorem 2, nearby windows, Baire and Zariski remarks, and any failure rate. RESULT.md and faithfulness.md already say this, apart from the rates.

## Not checked

- Priority and prior work. No GitHub pages were read. The Weizmann copy of the journal text reset the connection, so the journal wording was not compared.
- The appendix proofs of the paper's own theorems.
- Failure rates for N above 32, other window shapes at N = 32, or the W = o(N) regime.
- What a specific SDP solver returns on the failing signals.
