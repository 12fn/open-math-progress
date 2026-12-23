SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Referee audit of the melded paired interval (RESULT.md, proof.md, CONJECTURES.md, programs), 23 December 2026. No mathematical error found. All fixes are to wording and disclosure; none touches a proof step.

## 1. Fidelity to Fay and Lumbard (PMC9447366, read today)

- Equations 6 to 10 match proof.md section 1: beta parameters, point masses "at 0 and 1, respectively", T_U when p_U > alpha and T_L when p_U <= alpha, the mirror rule for L, independence ("A, A*, C and C* are independent uniform random variables"), and the central interval as the intersection of two limits at alpha/2.
- m = 0: B_U = 1, p_U = 1, T_U branch. The paper's Appendix B says the same. m = n and x = m are also right.
- Proposition 1 in full: "The one-sided 100(1 - alpha)% confidence intervals {-1, U(1 - alpha; x, m, n)} and {L(1 - alpha; x, m, n), 1}, as well as the two-sided 100(1 - alpha)% central confidence interval (equation 10) are valid (i.e., the coverage for each is at least 1 - alpha)." Next sentence: "This proposition is not yet proven, but we support it with calculations in Section 4." It has no further conditions. The paper's model is independent, identically distributed pairs with theta, beta in the open interval (0,1). proof.md also covers the closed square.
- R package: I read `mcnemarExactDP` in exact2x2 1.7.0. It picks T_L or T_U by the sign of Delta, not by p_U. The root is the same limit, because U < 0 exactly when p_U < alpha. So "uses the same construction" is right.

## 2. The imported theorem (arXiv:2607.08415v2, 4 December 2026)

- Theorem 1, quoted: "If X1, ..., Xn are independent, nonnegative, and satisfy E(Xi) <= 1 for every i, then P{K(X) <= alpha} <= alpha for every 0 <= alpha <= 1", with K(x) = P{sum (x_i - 1)E_i <= E_0}. No identical laws, no boundedness, no continuity. Ties are harmless (weak inequality throughout). A zero is appended with weight D_0.
- It applies. Take X_i = (1 - S_i)/(1 - Delta), that is, the signs reflected to 0, 1, 2 and scaled. Then E X_i = 1 and K is exactly K_Delta in proof.md (1). The appended zero is the largest value S = 1. The direction (upper limit, small p-value for low signs) is right.
- I checked its whole proof by hand for the case used: chain measures, transport lemma, weights, nonnegativity by log-concavity, the v-identity, the ordering of the gammas, the last step j = k-1 and the averaging over two-point laws. No gap. proof.md does not need its Lemma 4 (Kallenberg), since Lemma 3 gives the mixture explicitly.
- Status: a preprint whose first page says it "has been accepted for publication in Biometrika (Miscellanea)". The authors declare AI use. Our result does not depend on that status, because proof.md contains the full argument.
- Text search for McNemar, matched pair, sign test, meld, Lumbard: no hit in 2607.08415, 2611.29512, 2607.18661, 2607.22971, 2603.10329, 1905.06208, 2612.27913 or 2612.37368.

## 3. The proof, step by step

- **Lemma 1:** right, including m = 0, m = n and x = m. The shapes match because (x+1) + (m-x) = m+1.
- **Lemma 2:** right. For Delta >= 0 it uses only T_U > 0. For Delta < 0 the coupling T_L <= T_U makes W_L >= W_U when 2B_U - 1 < 0, the direction claimed.
- **Theorem 4, Delta = 0 and Delta = -1, 1; Lemma 3:** right. p_i = (hi - Delta)/(hi - lo) checked in all four cases, with b_i > 0 and 0 < a_i <= 1.
- **Lemma 4:** (5), theta_0 = 1, the four-point log-concavity step, step 3 (tails), the auxiliary R_k, the v-identity at v = c, 0, -d and identity (7) all re-derived. a >= c is needed and holds. With unsorted a_i my program finds negative steps, so the ordering matters when Delta < 0, as the text says.
- **Remark for Delta > 0:** right (a = c = 1 makes (7) zero).
- **Section 5:** L(x,m) = -U(m-x,m), with unique quantiles, is right. The two-sided claim is a union bound, and holds even at levels where L > U.
- **Theorem 2(b):** right, including m = n. **Theorem 2(c):** right as stated; see fix 3.
- **Proposition 3:** right, also for n = 1. The approach from inside (0,1)^2 is valid because the error set depends only on Delta.

## 4. Independent programs (in this folder)

- `ref_definition.py`: from equations 6 to 10 only, with no Dirichlet step. Beta integrals are solved exactly as rational + rational * log, evaluated at 80 digits. All levels in (0,1) at once; U, L (from equation 9, not by symmetry), the central interval and G. n = 1 to 10, 4,050 (n, Delta, theta) triples including the edges: **0 violations** (`results-ref-definition.txt`). Two wrong versions (B_L in place of B_U, T_L in place of T_U) are caught.
- `ref_gaffke.py`: exact rational. Lemma 1 as an equality on 10,293 cells (n <= 9); P(K <= k) <= k at every attained k for n <= 16, 12,784 parameter points, plus 4,512 random systems of non-identical pairs: **0 violations**. Identity (7) exact on 16,074 random steps (`results-gaffke.txt`).
- `ref_width_n26.py`: mean widths 0.5885 and 0.5820 and largest gain 0.0367 at n = 26, as RESULT.md says.
- The author's two programs, rerun in a scratch copy, reproduce both result files exactly.

## 5. Required fixes

**Fix 1 (disclosure, the important one).** A published paper is titled "Melded Confidence Intervals Do Not Provide Guaranteed Coverage" (Frey and Zhang, The American Statistician 78 (2024) 273-279, doi:10.1080/00031305.2023.2257253; it cites Fay and Lumbard). RESULT.md names it only as "Frey and Zhang 2023" in a list of unread texts. A reader will take it for a contradiction. In RESULT.md, add before "## Credit and novelty":

> **Not in conflict with Frey and Zhang.** "Melded Confidence Intervals Do Not Provide Guaranteed Coverage" (Frey and Zhang, The American Statistician 78 (2024) 273-279, doi:10.1080/00031305.2023.2257253) shows that melded intervals for a difference of population quantiles, from two independent samples, can cover less than claimed. That is a different problem. Our result is only about the paired interval of Fay and Lumbard and says nothing about melding in general. We have read the abstract, not the full text.

Add to proof.md section 8:

> - The theorem is about this one interval, not about melding in general. Melded intervals for a difference of quantiles from two independent samples can undercover (Frey and Zhang, doi:10.1080/00031305.2023.2257253; abstract read only).

**Fix 2 (model).** RESULT.md never states the sampling assumption. In "Proved", replace "Both one-sided errors are at most alpha for every n, every alpha in (0,1), every theta and beta. So the central interval covers with probability at least 1 - alpha." with:

> For n independent pairs with the same outcome probabilities (the paper's model), both one-sided errors are at most alpha for every n, every alpha in (0,1), every theta and beta. Using alpha/2 on each side, the central interval covers with probability at least 1 - alpha.

**Fix 3 (sign-test agreement at equality).** If p_U = alpha exactly, then U = G = 0, so the interval still contains 0 although the test rejects. (Example: n = m = 1, x = 0, alpha = 1/2.) The paper's Appendix B has the same edge case, where it passes from p_U <= alpha/2 to U < 0. Append to Theorem 2(c) in proof.md:

> (When p_U = alpha exactly, both limits equal 0, so the interval still contains 0. The published interval behaves the same way.)

In RESULT.md item 2, replace "It agrees with the same sign test" with "It agrees with the same sign test (limit <= 0 exactly when the test rejects)".

**Fix 4 (attribution of the small excesses).** The paper used exact2x2 1.6.4 and says the excesses at n = 71 and 72 are "probably due to computer numerical integration rounding error". proof.md section 8 puts them down to root-finding in 1.7.0. Replace "Reported errors a few 1e-5 above the level, as in the paper for n = 71 and 72, are what that rounding can cause." with:

> It also integrates numerically. The paper (version 1.6.4) reports errors above the level by less than 3.2e-5 at n = 71 and 72 and puts them down to "computer numerical integration rounding error". The root-search tolerance could also produce errors of that size. We did not test which it was.

**Fix 5 (pronoun).** RESULT.md: replace the pronoun: write "That note does not mention".

**Fix 6 (status lines).** "Read by its author only" (RESULT.md, proof.md) is now out of date: replace it with "Checked by one AI referee; no human has checked it." In RESULT.md replace "works citing 2607.08415 (DataCite shows 0; no other index used)" with "the full text of five of the nine works that Semantic Scholar lists as citing 2607.08415 (their titles concern Feige's conjecture, hypergraph matchings and tail bounds)".

Optional: in RESULT.md, "Exact rational test at all levels, n <= 16" could add "on a grid of parameter values".

The remaining wording is fair. The hard step is credited to Vlassis and Thomas, the result is called a short corollary, the R package's rounding is excluded, and no advice about patients or trials is given.

## 6. Not checked

- Full text of Frey and Zhang (closed access). It cites Fay and Lumbard and may comment on the paired case. Someone with access should look before publication.
- GitHub, Stack Exchange, MathOverflow, OpenAlex, Google Scholar, zenodo.org files, and Michael's 2025 report (github.io): off limits. Semantic Scholar returned 429 on my searches for "Gaffke" with "McNemar" or "sign test", so that search is still to do.
- Works citing Fay and Lumbard were screened by title (Semantic Scholar, Europe PMC). Three candidates were followed up (2607.01976 and 2211.05466 by text search, Frey and Zhang by abstract); none proves the proposition.
- Gaffke (2005) itself was not read; its statistic is taken from Vlassis and Thomas.
- No Lean check. There are no Lean files in the claim folder, and Towell's deposit was read only as a DataCite record.
- CONJECTURES.md: its items are marked as unproved, and I did not test items 2 and 3.
- The R package was read, not run.
