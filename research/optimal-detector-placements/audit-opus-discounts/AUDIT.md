SOUND WITH FIXES

*This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`. In this report `proof.md` means [discounts-and-large-numbers.md](../discounts-and-large-numbers.md), and `base/` and "the page" mean the older part of this page. Section 11 there, on detectors that stand alone, was added after this report.*

Referee: fresh AI agent (Claude). No human review, no Lean. Part I (Conjecture D and more): correct. Part II (Conjecture B, fixed P_D, M >= 5*10^7): correct. All fixes are wording or one missing sentence; no mathematical step fails.

## 1. Fidelity

- **D.** The page's Conjecture D (beta > 0 fixed, B_n = 1 + beta max_{r<n}(1-f^{n-r})B_r, "every optimal sequence at f_2 majorizes every optimal sequence at f_1") is Corollary 2 word for word. beta >= 1 is harmless: every stage uses at least one detector, so n detectors give at most n stages and every value is a finite sum. "Infinitely many stages" never occurs. The every-against-every form is right with ties; I tested it with exact ties.
- **B.** The page asks, for every M >= 15, for a P_D with two *unique* incomparable optima, and also for a P_F. Theorem 4 plus the Addendum gives the P_D half for M >= 5*10^7, all N >= M. At exactly P_D = 18/25 the text proves "all optima against all optima" but not uniqueness; the Addendum gives uniqueness for all but countably many P_D near it. RESULT.md says this correctly.
- **N < M.** Corollary 3 is correct and contradicts nothing public. The page says "Fewer places than detectors, N < M, is not treated", and the source assumes M <= N (its section on sensor placement; checked in arXiv:1109.5466). So for N < M this is an addition, not a statement about the source's conjecture. The corollary also gives N = M (K = M-1) without the separate argument of equal-sites.md.

## 2. Part I, line by line

- Swap, strict growth in n, (2.2), (3.1): checked for arbitrary positive beta_j and K. At stage K only r = 0 is optimal, so the cap needs no extra case.
- **Lemma 3.** beta_k occurs only as V-1 = beta_k(1-f^c)V^{k+1}. It cancels in e^{l*} = (V_{r+1}-1)/(V_r-1), in both optimality comparisons, and in (3.1). What remains is e^l - 1 = u(e^{l*}-1) with 0 < u < 1. The base proof used beta = 1 only through u = 1-1/B, which still holds with the value V of the stage. The induction is on the stage, so stage-dependent beta is fine; the needed indices satisfy i <= r-b < M. The majorization of (l_i) over (m_j) with l* added is right in both cases (the t largest contain l* or not) and for t = g+1 the totals agree. Base Lemma 7.2 was re-derived; it has no beta.
- **(ii).** The strict sign needs u^{k+1} *strictly* increasing, which holds since k+1 <= K. One-sided limits, compactness and the final induction are right.
- **(iii).** Right. The hypothesis beta_j < beta'_j for *all* j >= 2 is needed for "every against every": if only one beta_j is raised, that form failed in 5 of 3000 exact cases, each time because the old optimum was tied.
- **Corollary 3.** Right, including v_N > 0 being strictly suboptimal.

## 3. Part II, line by line

- **Lemma 5.** Every constant re-derived: d/f for at most one alarm; pf/(d-f); x_s <= 2e^{-2}e^{0.2} = 0.331 < 1/2; theta^2 u(u-1)^2/(4M); the series 6/d^4 - 4/d^3. It holds for *every* partition with any part sizes, any N >= M, so no competitor is left out.
- **Lemma 6.** Right. Floors, fewer than 9 leftover detectors, the 3/M, eta, n <= M/2+9 and 2 d^2 f L_4 all check. Nothing is assumed about divisibility of M.
- **All M >= M_0.** Each term of e_U and e_L decreases in M (f/(d-f) increases in f). The left column of the table does not depend on M. So M = M_0 is enough.
- **What the certificate certifies.** For all share vectors with T_1 or T_3 on the wrong side, a tangent plus one multiplier bounds W; sizes >= 60 are covered by W_s <= 1/s. Coverage is over all placements, not nearby ones.
- **1.5e-5 against 3e-4.** Consistent: 1.471e-5 is what is left *after* subtracting e_U + e_L = 1.304e-4 + 1.651e-4 = 2.955e-4. For nu = 1/4 the errors are 5.584e-4 and the smallest margin is 3.798e-5. My own interval program gives all four rows, and the table is rounded the safe way.
- **Addendum.** The f = 0 argument is right (h(s) has degree exactly s in d). One sentence is missing, see fix 1. "Almost every P_D near 18/25" is right: countably many algebraic exceptions, over all M together.

## 4. Own programs (in this folder)

- ref_theorem1.py (exact fractions): enumeration of all ordered sequences, 150 cases; order in f, 1451 cases; order in beta, 1500 cases; M <= 26, random stage-dependent beta from 10^-5 to 10^5, random caps. Then 528 constructed *exact ties at the optimum* (148 with leftovers differing by more than 1), each compared on both sides in f and beta. No counterexample.
- ref_corollary3.py: P_D = 1 straight from the model, N = 2 to M+2, M <= 7, 744 cases. No failure.
- ref_certificate.py: the four inequalities again in interval arithmetic, plus the true constrained maxima of W by numerical optimisation: 0.26452862, 0.26378311, 0.22310912, 0.22272599. The bounds in the table are tight to 3e-8.
- ref_bounds_and_singles.py: V against the model exactly; Lemmas 5 and 6 at 648 points up to M = 10^10, sizes to 40. No violation. Least slack 5% of e_U and 88% of e_L.
- big.py: optimum of the exact V (45 digits, integer counts, sizes 1 to 9, five starts, all agree):

| M | nu | sites of size 1,2,3,4 | T_1 | T_3 |
|---|---|---|---|---|
| 5*10^7 | 1/4 | 18324, 35068, 16637180, 0 | 0.66619 | 0 |
| 5*10^7 | 1 | 201, 7741430, 8078013, 2570725 | 0.63219 | 0.05142 |
| 10^12+39 | 1/4 | 2591031, 4961258, 333329162164, 0 | 0.66666 | 0 |
| 10^12+39 | 1 | 27905, 154770505762, 161478239066, 51506060853 | 0.63225 | 0.05151 |

This is the claimed shape. Also incomparable at 50000001, 60000007, 123456789, 10^9+7, and already at 3000, 5000, 10^4, 10^5, 10^6; not at 300, 1000, 2000. That supports pattern B1.
- The author's checks were rerun in a separate copy: all pass, 3 false variants caught, 14 damaged certificates rejected.

## 5. Prior work (Sato 1997 only)

Abstract read (Crossref record); the full text was not opened. A hunter with i bullets over t periods meets targets of random value, collects rewards, and may retire. The abstract's results are that the firing rule is not always monotone in the number of bullets, and the form of the retirement rule. It has no discount in the abstract, no majorization, and nothing on changing the miss probability. No overlap with Part I seen; the full text could still hold related lemmas. "No novelty claim for Part I" should stay.

## Required fixes

**Fix 1. proof.md, section 10** (cell boundaries are skipped).
Old: `For d outside these roots all differences are nonzero polynomials in f. Then all but finitely many nu in J_1 and J_2 give unique optima. QED`
New: `For d outside these roots all differences are nonzero polynomials in f. For fixed d the ratio t(f,d) is strictly increasing in f, so only finitely many f lie on a cell boundary. Then all but finitely many nu in J_1 and J_2 give unique optima. QED`

**Fix 2. proof.md, section 11** (13 is not in the stated range).
Old: `* Conjecture B for 15 <= M < 5*10^7, except M = 13 (fixed P_D) and 16 (fixed P_F) from base.`
New: `* Conjecture B for 15 <= M < 5*10^7. In this range base/ proves only the fixed-P_F half for M = 16. (It also proves the fixed-P_D statement for M = 13, which is below the range.)`

**Fix 3. RESULT.md, "Open"** (the conjecture starts at 15, and the scan found nothing at 14).
Old: `B at fixed P_D for 14 <= M < 5*10^7 apart from what base/ has by scan; A; C.`
New: `B at fixed P_D for 15 <= M < 5*10^7 (base/ has only floating-point scans there, for M = 15 to 22); A; C.`

**Fix 4. RESULT.md, "Why D was easier"** (strictness is used).
Old: `Only u_n = 1 - 1/B_n depends on it, and the proof needs just 0 <= u_n < 1 and u_n increasing.`
New: `Only u_n = 1 - 1/B_n depends on it, and the proof needs just 0 <= u_n < 1 and u_n strictly increasing in n.`

**Fix 5. RESULT.md, "Prior work".**
Old: `Not opened: Sato, "On Optimal Ammunition Usage When Hunting Fleeing Targets" (1997, doi:10.1017/S0269964800004678), whose title is close to a discount, so read it before any novelty claim;`
New: `Only the abstract read: Sato, "On Optimal Ammunition Usage When Hunting Fleeing Targets" (1997, doi:10.1017/S0269964800004678). It is about when to fire or retire with targets of random value; the abstract mentions no discount, no majorization and no change of the miss probability;`

**Fix 6. RESULT.md, status and first line of proof.md.** They say no referee has read this. After applying fixes 1 to 5:
Old (RESULT.md): `Status: AI-generated, **read by its author only**. No referee, no human review, no Lean.`
New: `Status: AI-generated, read by one AI referee (audit-opus/AUDIT.md). No human review, no Lean.`
Old (proof.md): `AI-generated; read by its author only.`
New: `AI-generated; read by one AI referee; no human review, no Lean.`

Optional: the usual Python environment lacks python-flint, so check_fixed_PD_arb.py stops with an import error. It passes in another environment that has it; RESULT.md could name an environment.

## Not checked

- Full text of Sato, and any other prior work. Krieger and Samuel-Cahn (2013) not reopened.
- The base page beyond its sections 1, 2 and 7 and the statement of Proposition 8.1.
- Patterns B2 and B3 (floating-point scans). Pattern B1 was only supported at the M listed.
- Global optimality in big.py is by local search; the rigorous exclusion of competitors is Lemma 5 with the certificate.
- Uniqueness at exactly P_D = 18/25: neither claimed nor tested.
