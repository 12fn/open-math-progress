# Audit: Efron's biased coin, maximum eigenvalue 2p

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

## Verdict: SOUND WITH FIXES

The mathematics is correct. The conjecture is proved for every n >= 2 and 1/2 <= p <= 1, on paper and in Lean. The simplicity claim, the second eigenvalue and the adjustable-rule sufficient condition are also correct (paper only). The required fixes concern credit and wording. Two are factual: the source already reports maximality for n = 3 and 4, and its Proposition 3.1 already gives the pair-contrast structure used in section 5.

## Per claim

| Claim | Verdict | Basis |
|---|---|---|
| Quoted conjecture and model | Correct | arXiv PDF, section 1, (1.4), section 4.3 (page 10) |
| "The source handles maximality at n = 2" | **Incomplete** | Appendix C, footnote 3 (page 21) also says n = 3 and n = 4 can be shown |
| Upper bound 2p, all n, all p in [1/2,1] | Proved | every step read; own exact computation; Lean rebuilt |
| Eigenvector (1,-1,0,...) | Correct, prior | source Theorem 4.1 and Appendix C, credited |
| Maximum simple for 1/2 < p < 1 | Proved on paper | step check and exact ranks |
| Second eigenvalue 2p - 2pq(2p-1), n >= 4 | Proved on paper | step check and exact elimination |
| Adjustable-rule sufficient condition | Proved on paper | algebra rederived; 1,233 random profiles |
| Priority | Unsettled, stated fairly | see "Not checked" |

## Findings

### Required

**R1. The source's n = 3 and n = 4 statement is missing (factual).** Footnote 3 of Appendix C, attached to the n = 2 maximality remark: "The same can be shown for n = 3 and n = 4 by solving for the zeroes of the characteristic polynomials."

* README.md. Replace "The source already proves this eigenpair, handles maximality at \(n=2\), and discusses the endpoints. The question settled here is the uniform finite upper bound." with
  > The source already proves this eigenpair for every \(n\ge2\), proves maximality at \(n=2\), states that maximality at \(n=3\) and \(n=4\) follows from the characteristic polynomials (Appendix C, footnote 3), and identifies the endpoint values. What was left open is the upper bound for general \(n\).
* PRIOR_WORK.md. Replace "Appendix C gives the first contrast and maximality for two trials." with
  > Appendix C gives the first contrast and maximality for two trials, and its footnote 3 states that the same can be shown for three and four trials.
* proof.md. Replace "Their Theorem 4.1 and Appendix C already give this eigenpair." with
  > Their Theorem 4.1 and Appendix C already give this eigenpair and maximality for \(n=2\), and a footnote there reports maximality for \(n=3,4\).

**R2. Proposition 3.1 of the source is not credited.** It states that when the covariance matrix is partitioned into 2 x 2 blocks, every off-diagonal block is constant. That immediately makes every complete-pair contrast e_r - e_{r+1} (r odd) an eigenvector, with eigenvalue 1 - sigma_{r,r+1}. The author's folder presents this as part of its own extra result and never mentions the proposition. What is new in section 5 is the closed form of these eigenvalues, the bound on the complement and the value of the second eigenvalue.

* proof.md section 5. Replace "For each odd \(r<n\), columns \(r,r+1\) of \(K\) agree outside those two positions." with
  > For each odd \(r<n\), columns \(r,r+1\) of \(K\) agree outside those two positions. This is Proposition 3.1 of Markaryan and Rosenberger, stated there without a written proof; we include one.
* README.md, append to the "Additional paper result" paragraph:
  > That complete-pair contrasts are eigenvectors follows at once from Proposition 3.1 of the source. The new part is that the second pair gives the second-largest eigenvalue.
* CONJECTURES.md. Replace "The extra patterns I pursued were complete-pair contrasts and the gap attained by the second pair. Both are proved in §5 of the paper proof." with
  > The extra patterns I pursued were complete-pair contrasts, which follow from Proposition 3.1 of the source, and the gap attained by the second pair. Both are proved in §5 of the paper proof.

**R3. Internal terms in reader-facing text.**

* README.md: "The supplied scout argument suggested writing the difference between \(2pI\) and the covariance as a sum of outer products of interval indicators." becomes
  > The idea is to write the difference between \(2pI\) and the covariance as a sum of outer products of interval indicators.
* README.md: "The supplied novelty audit and a fresh search found no earlier proof" becomes "Two literature searches found no earlier proof".
* README.md: "The additional result and the adjustable-rule observation in the escalation note have paper proofs only." becomes "The additional result has a paper proof only." (or publish the adjustable-rule proof and link to that).
* proof.md: "The interval decomposition and survival argument below develop the supplied scout proof. We include two checks" becomes "We include two checks".
* PRIOR_WORK.md, first paragraph: delete "I used the supplied scout's completed novelty audit, in particular its first entry and shared searches, as the starting bibliography and credit it for locating the following distinctions. The audit remains the record of its wider searches. The interval and survival proof idea was already in the supplied scout notes."
* PRIOR_WORK.md: "The supplied audit also records the GMU faculty listing" becomes "I also checked the GMU faculty listing" (only if that is true of the combined search).
* PRIOR_WORK.md, last paragraph: "left open by the source, developing the supplied argument. I make no claim of exclusive priority for that proof, the extra corollary or the extension." becomes "left open by the source. I make no claim of exclusive priority for that proof or the extra corollary."
* CONJECTURES.md: "The adjustable-probability question in the escalation note is a proposed direction." becomes "Adjustable allocation probabilities are a possible direction."
* check.py line 1: "No imports from the generator or scout." becomes "No imports from the generator."
* Do not publish scout/, .sweep-prompt.txt, ESCALATION.md or NOTES.md as they stand.

**Pronouns.** None for named people in the author's own files. scout/NOVELTY.md has "His linked industry page" (Markaryan) and "His MV paper" (Uddin). If that file is ever published use "The linked industry page" and "Uddin's MV paper".

### Recommended

**S1. Multiplicity at the endpoints.** README.md, after "The maximum is simple when \(1/2<p<1\)." add
> At \(p=1/2\) the covariance is the identity. At \(p=1\) the maximum has multiplicity \(\lfloor n/2\rfloor\).

The formula for the second eigenvalue gives 2p at both endpoints, consistent with this.

**S2. Earlier observation about n = 2.** Galbete's Remark 2.3.2 attributes to Smith (1984, JRSS B 46, 519-543) the remark that the contrast (1,-1)/sqrt2 at n = 2 already exceeds the stationary maximum. Add to PRIOR_WORK.md:
> According to Galbete's Remark 2.3.2, Smith (1984) had already observed that the first contrast at \(n=2\) exceeds the stationary maximum.

I read this in Galbete, not in Smith.

**S3. The decomposition device is standard.** An array whose mixed differences are nonnegative, with zero boundary, is a nonnegative sum of interval outer products by discrete integration. Add at the end of proof.md section 1:
> The passage from nonnegative mixed differences to (2) is a routine double summation; the content is the sign of \(w_{ij}\).

**S4. State the AI origin** of the proof in README.md. No file says it.

**S5. The adjustable question now has some nonconstant evidence.** ESCALATION.md says "I have no nonconstant numerical evidence." See computation 5: no violation of the cap 1+M was found. This is weak evidence, in floating point and at small n.

### Mathematical errors found: none

## Proof check, step by step

* **(1).** Means vanish by reflection. E[T_j | past] = -a sgn(S_{j-1}), so 2pI - Sigma = aK with diagonal 2p-1 = a. K is defined without dividing by a, so p = 1/2 is safe.
* **(2).** The telescoping uses D only on i <= s, which is where it is defined. The corner K_{0,n+1} is irrelevant. Correct.
* **Survival.** From 1, paths that have hit zero cancel by reflection. f_t = P_1(tau > t), f_0 = 1. Correct, including p = 1 (f_t = 0 for t >= 1) and p = 1/2.
* **(3).** At s = 1 the path (-1,+1) has probability p/2 because the second step starts at zero. The path (+1,-1) has probability qp. The difference is p - 2pq = pa. At |s| >= 2, including |s| = 2, both paths have probability pq. At s = 0 the later expected sign vanishes. The last column uses D_{i,n+1} = 0 and needs only D >= 0. Correct.
* **Diagonal.** b(0) = 1, b(+-1) = q, b = -a beyond. q + pa <= 1. Holds for i = n too. The parity alternative is also right, including i = 1 and either parity of n.
* **p = 1.** Transition formulas at unreachable states are used only as formulas and then averaged with weight zero. No conditioning on null events.
* **Section 5.** w_12 = p for n >= 3 and 1 for n = 2. On z_1 = z_2 the interval [1,2] alone gives at least 2p(z_1^2+z_2^2). Both singleton weights of a complete pair equal 2p P(S_{r-1} != 0) >= 2pq, since P(S_{r-1} = 0) <= p from an odd time. An unpaired last index gives w_nn >= p >= 2pq. For r = 3, P(S_2 != 0) = q. Correct.
* **Adjustable rule.** Rederived c(k) = 2[p_k(p_k-p_{k-1}) - q_k(p_{k+1}-p_k)] and 2(p_k q_{k-1} - q_k p_{k+1}) = c(k); order preservation for odd functions on positive states; and the diagonal budget u^2 + q_k(1-u)h(k+1) - p_k(1+u)h(k-1) <= u^2 + (1-u)M <= M. Correct. The sufficient condition does not need p_k to be monotone.

## Is it immediate from something known?

I found no two-line proof and no known theorem that gives it.

* **Reduction via the source.** Proposition 3.1 splits the space into pair contrasts, whose eigenvalues are at most 2p at once, and pair sums. So the open part was only the pair-sum block. Its largest eigenvalue is numerically well below 2p (n = 200: 1.043 against 1.2 at p = 0.6; 0.964 against 1.52 at p = 0.76).
* **Gershgorin.** On the full matrix it fails (2.0 against 1.5 at p = 0.75). On the pair-sum block it works numerically at p = 0.76, 0.80, 0.85 and fails at p <= 0.74. The best diagonal rescaling (spectral radius of the entrywise absolute value) fails at the same p, for example 1.87 against 1.2 at p = 0.6. So it cannot cover the full range.
* **Conditioning or induction on the state.** The bound for raw second moments is false from a remote start: from imbalance 5 at p = 0.75 the ratio to 2p is 1.47 with 40 trials. A naive backward induction over states therefore fails.
* **Stationary results** (Efron, Steele) concern a smaller limit and do not transfer.
* **Schur product.** I saw no useful factorisation. This is not a proof that none exists.

The argument is short and elementary, about a page. Present it that way.

## Lean

Rebuilt from a scratch copy with Lean 4.33.1. All four modules compile without errors. No sorry, admit, native_decide, declared axiom, implemented_by, extern, unsafe or option changes. Both theorems depend only on propext, Classical.choice, Quot.sound.

Exactly what is formalised:

* `Coin.maximum_eigenvalue`: for real p and natural n with 2 <= n, 1/2 <= p, p <= 1, the number 2*p is the greatest element (`IsGreatest`, so it is attained) of the set of real mu with `Module.End.HasEigenvalue (Matrix.toLin' (Sigma p n)) mu`.
* `Coin.bound`: for p in the same range, every n and every real vector x, x . Sigma x <= 2p * sum x_i^2.

**Are the definitions the real design? Yes.** `prob` is p, 1/2, 1-p for negative, zero, positive imbalance. `avg` is the recursive path expectation, `cov` is E[xy] - E[x]E[y], started at 0, and `Sigma` is its n x n matrix. `avg` is a recursion, not an explicit sum over paths, so I closed that gap in `Audit.lean`. There `avg_is_path_sum` proves that `avg p n s G` equals the sum over all sign vectors of the product of step probabilities times G, with total mass 1. It also checks four covariance entries as polynomials in p, including the (3,4) entry at n = 4. It compiles with the same three axioms.

**Vacuity:** none. Hypotheses are satisfiable, the set is nonempty and the entries are nontrivial.

**Not formalised:** the identity of the eigenvector as a separate statement (it is used inside `attain`), simplicity, the second eigenvalue, the parity argument, the adjustable rule. The documents state the paper-only scope correctly.

## My computations (exact unless noted)

1. `recompute.py`: all 2^14 paths, symbolic in p. The means vanish. Formula (3) times a holds as a polynomial identity in p for all 91 entries. The interval identity (2) and the parity form of the diagonal weights hold as polynomial identities for 2 <= n <= 14, and the off-diagonal 2 x 2 blocks are constant.
2. Exact elimination at 13 values of p (1/2, 1001/2000, 51/100, ..., 999/1000, 1) and n = 2..16, 23, 24, with matrices from an independent forward recursion that matches the brute force. 2pI - Sigma is positive semidefinite with rank n-1 inside the interval, 0 at p = 1/2 and n - floor(n/2) at p = 1.
3. After removing the top eigenvector, the shifted matrix confirms the second eigenvalue for all n >= 4 tested. At the interior p it has multiplicity one for the six values of n where I printed it.
4. Floating point, n up to 160, ten p values: both eigenvalue formulas hold to 3e-15.
5. `adjustable.py`, `alternatives.py` (floating point): 1,233 profiles meeting the sufficient condition, largest excess over the cap 7e-16. No violation of the open cap in 6,000 random nondecreasing profiles (n = 16) or 40 local searches (n = 12).
6. The author's checks, run on a copy: 126,269 weights pass, all five mutations are rejected, the certificate regenerates byte for byte.

Run each with the project's Python (numpy, sympy) from this folder, for example `python -B recompute.py`. For the Lean check, copy lean/ and Audit.lean into one directory, run `bash run.sh`, then `bash run.sh Audit.lean`.

## Not checked

* Full text of Baldi Antognini, Rosenberger, Wang and Zagoraiou (2015), the main priority risk.
* Markaryan's 2009 George Mason dissertation, which may contain more small cases. The author's files do not mention it. Rosenberger and Lachin's second edition was also not checked.
* Smith (1984) and Steele (1980) at first hand. The downloaded Steele file had no extractable text.
* The printed Annals version against arXiv v1. The 2021 EJS paper on final balance (the download was blocked).
* The author's long search trail link by link. I ran two web searches and confirmed that Galbete still calls the question a conjecture.
