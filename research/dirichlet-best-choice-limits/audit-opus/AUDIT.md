# Hostile referee report: dirichlet-best-choice-limits

Date 2026-12-22. Referee: an AI agent (Claude Opus), separate from the author run. This is not a human or journal review and there is no formal proof check.

## Verdicts

| Claim | Verdict |
|---|---|
| A. Symmetric Dirichlet arrays (sections 1-6) | SOUND |
| B. Counterexample laws (section 7) | SOUND |
| C. Continuous criterion (sections 8-9) | SOUND WITH FIXES (one credit) |
| D. Stable limit (sections 10-12) | SOUND WITH FIXES (one sentence of README.md) |
| E. Lattice laws (section 13) | SOUND |
| F. Bounded smooth laws (section 14) | SOUND WITH FIXES (credit) |

I found no failing proof step. All required fixes are to credit or wording.

## Required fixes

**Fix 1 (C), proof.md section 8.** The text presents the pilot-estimate rule without credit. Insert at the start of "Recovering sufficient accuracy from shares":

> The idea of estimating the scale from an initial stretch and then applying the full-information cutoffs is due to Petruccelli (1978 dissertation, Theorem 2.2, printed pp. 26-31), under a fourth-moment hypothesis and a summability condition on the cutoffs. The estimator below needs no moments, and the condition (11) replaces that summability condition.

Add to the "sharp continuous criterion" bullet of README.md:

> The lower bound uses the scale-estimation idea of [Petruccelli (1978, Theorem 2.2)](https://users.wpi.edu/~jdp/Papers/secretary%20problem/jdp_dissertation.pdf#page=33). The upper bound and the necessity of the tail condition are the new parts.

**Fix 2 (F), proof.md section 14 and README.md.** The value 1/e for uniforms of unknown scale has close precedents. Add after the statement of Theorem F, and in short form to the README.md bullet:

> Related results are known when the scale is unknown and no total is announced. Petruccelli (1980, Ann. Statist. 8, 1171-1174, p. 1172) reports that Samuels, extending Stewart (1978), showed that for the family of all uniform distributions a best invariant rule uses only relative ranks. Gnedin (1994, Ann. Probab. 22, 1588-1595) constructs exchangeable sequences for which a rank rule is optimal among all stopping rules. The new point here is that the exact normalized shares, which also reveal the normalized sum of the unseen terms, still give no asymptotic gain over ranks.

**Fix 3 (D), README.md section 3.** Replace "The total is recoverable from the fine jumps at any positive time." with:

> In that normalized game ($\beta<1$) the total is recoverable from the fine normalized jumps at any positive time.

As it stands the sentence reads as covering all beta below 2. The proof does not claim that.

**Recommended.** Cite Gilbert and Mosteller (1966), Samuels, and Gnedin (arXiv math/0510568) for v where it first appears in README.md. These credits are now only in base/NOVELTY.md. If README.md later mentions this audit, call it an AI referee pass, not independent human review.

## What I checked in the proofs

- **Section 2.** The independent player can simulate the total, rebuild the Dirichlet shares online, and run the optimal share rule. So Pr(I != K) bounds the gap for the optimum, not just for a fixed rule. The hazard bound given the winner, the Chernoff caps and (1) check. The rate follows.
- **Sections 3-4.** Conditioning at a record is legitimate through the Mecke formula with infinitely many small jumps, since only finitely many exceed any positive level. The recursion depth falls because 1/r drops by more than 1. Continuity, the single crossing and convergence of the discrete recursion check.
- **Section 5.** Formulas (5)-(7), the L2 domination that justifies the interchange, both cases of (8), and the strict step. The last uses positive probability of an indifference point plus continuity, which gives strict decrease on every interval and not only a.e.
- **Section 6.** Monotonicity directions and the bounds logic in the C++ and Python code.
- **Section 7.** Unique factorization of tags, the band growth, the swap that forces liminf below 1.
- **Sections 8-9.** The gain in the failing case is a fixed amount over v_n, so it beats v itself along the subsequence. Relaxing by blocks makes the upper bound cover all rules. The local limit is in total variation, jointly with the extremes, and needs only smoothing.
- **Sections 10-12.** (20), attainment, the recursion, strict bounds, continuity, both endpoints, and the "at most one record with x<Y<2x" argument.
- **Section 13.** Calibration by the minimum atom, tie conventions, the two-tied-entries event, the consistent rounding of the total. Every "any maximum wins" qualifier in README.md matches the proof.
- **Section 14.** The replacement game has value exactly r_k with the total included, so 1/e bounds every rule. The modulus o(sqrt t) is used in the likelihood-ratio step.
- C and F are consistent: (11) fails for densities with positive limit at the upper endpoint.

## Independent numerics

None of these files uses the authors' code. My reruns of their scripts also reproduced all three outputs, which is not independent evidence.

| Check | Result | File |
|---|---|---|
| v | 0.580164223921, and n(v_n-v) in [.277,.340] for n=2..200 | indep_dirichlet.py |
| W(1/4), W(1/2), W(1), W(3/2) | .987259, .964568, .924249, .893766. All inside the enclosures | indep_dirichlet.py |
| p(n,theta/n), exact finite model, n=10,40,160 | Tends to the W values above, to about 1e-5 after removing a 1/n term for theta<=1.5. Decreases in theta up to 12 | indep_dirichlet_dp.py |
| p(200,a), a=.5,1,2,5 | .6319, .6185, .6100, .6042. Above v and falling, but still far from the limit | indep_dirichlet_dp.py |
| Uniform shares p_n, n=3,10,40,160,640 | .9031, .6101, .4390, .3860, .3724. Excess over 1/e is about 2.9/n | indep_uniform.py |
| Uniform n=3 by Monte Carlo | .90316 against .90310 | mc_uniform3.py |
| Section 12, quadrature | B=.83120, correction .08836, loss .02853. So .91956 <= V*(1/2) <= .97147, strictly inside (21) | indep_stable_half.py |
| Section 12, Monte Carlo | B .8320, policy .9194, standard error about .001 | indep_stable_half.py |
| Closed form for q | Matches direct quadrature to 5e-8 | indep_stable_half.py |
| Lattice, raw draws, total known, beta=3, n=10,20,40 | .8641, .8094, .7650. The gap to v shrinks by a factor of about .81 per doubling (n^(-1/3) would give .79), consistent with limit v | indep_total_known.py |
| Same, beta=1.5, n=20,40,60 | In [.852,.855], [.818,.826], [.796,.813]. Without the total: .598, .589, .586 | indep_total_known.py, indep_raw_lattice.py |
| Same, beta=1, n=20,40 | In [.868,.890], [.820,.872]. Without the total: .597, .588 | same |

Notes. The narrower interval for V*(1/2) is ordinary floating-point quadrature, not certified. A first version of indep_uniform.py cut the grid too early and gave values below 1/e. That was my bug and is fixed. The lattice code was tested on a discretized exponential law and came within .004 of the exact continuous values for n<=20, as expected with small atoms.

The lattice runs are too small to establish a limit. They support C-E but do not test them sharply.

## Not checked

- Numerics for the necessity half of C, for laws other than pure powers, and for V* at any beta other than 1/2.
- V*(1-)=V*(1) and V*(2-)=v were checked by proof only.
- Samuels's report and 1981 paper, and Lin's full paper, were not accessible. I rely on Petruccelli's description and on Lin's abstract. Gnedin (1994) was checked by abstract only.
- Several secondary citations in base/NOVELTY.md (Nuti, Pitman-Tran, Last-Szekli) were not re-read.
- Novelty: no full new search. I only tested the credits above.
