# Referee report on ant trails, part 2 (sections 7 and 8), by an independent AI referee (Claude)

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *The report is edited. Local paths, remarks on how the runs were organised, and mentions of an extension that nobody has reviewed and that is not published here were removed. Nothing else was changed.*
>
> *Names: Theorem 7 is [Theorem Q](../proof-long-cycle-and-empty-starts.md#q-a-long-cycle-visited-by-two-bunches), its Corollaries A and B are Q1 and Q2. Theorem 8 is [Theorem P](../proof-no-cycles.md#p-blocks-in-series-small-evaporation-any-losses), 8.5 is Corollary P1. `check_7.py` is now `check_long_cycle.py`, `check_8.cpp` is `check_series.cpp`, `check_8s.py` is `check_smallest.py`. The working text `proof-part2.md` is now spread over the two proof files named above. `trap_range.py` was a search and is not published. `check_M.py` and `cert_M.py` (now `cert_mult_empty.py`) belong to the part covered by [the second report](AUDIT-2.md).*
>
> *After the report a test of the total scent after every step was added to `check_series.cpp`. The error with 90 percent deposits, which the referee found unnoticed, is now noticed (`altered.py`).*

**Verdict: SOUND WITH FIXES**. Every fix is about wording or a stated condition. No mathematical error found by hand.

| item | verdict |
|---|---|
| Theorem 7 | SOUND (also true for n=2 when (1+u/m)(u/m)<1) |
| Corollary A | SOUND; 1.4656, 1.297, 1.0847 right; delta=.9, A=1.1 is outside (.121 > .1) |
| Corollary B | SOUND, with fix 1 (wording: every w_i lossy) |
| Theorem 8 (a)-(d) | SOUND |
| 8.1 formula, 8.2 lag bound | SOUND; the bound is twice what is true (fix 3) |
| 8.4 case (d) | SOUND; the limit is invisible in direct simulation |
| 8.5 smallest graph, delta>=.93 | SOUND, delta=.93 included, with fix 2 (conditions missing) |
| RESULT.md, CONJECTURES.md | SOUND WITH FIXES 3-6 |

## Fixes (old -> new)
**1. proof-part2.md, Corollary B.**
OLD: `Then P* is the unique best path of C_n, every interior vertex loses ants,`
NEW: `Let every w_i have survival <1 (possible, since K<1). Then P* is the unique best path of C_n, every interior vertex loses ants,`

**2. proof-part2.md, 8.5.** As it stands, "all survivals and inflows" includes m_x=1 or m_y=1 with constant inflow, where the best path is not unique and the claim fails.
OLD: `the smallest open graph converges for all survivals and inflows**; the same proof covers the four cases of the theorem.`
NEW: `on the smallest open graph the shares of P* tend to 1 for all constant inflows f,b>0 and all survivals 0<m_v<=1, 0<m_x,m_y<1**, from every start with positive pheromone on all edges; the same proof covers the four cases of the theorem (in case (b) the condition is 1-delta/A<=0.07).`

**3. The factor 2 in the lag bound.** The maximum is exactly half of the bound, and it is reached (Lam=2). Reason: the first two terms of (8.3) partly cancel, so |th|<=(c/2)Lam^2 M.
proof-part2.md 8.6, OLD: `But the measured th never exceeds HALF of its bound, so a mistake by a factor 2 in 8.2 would not be noticed.`
NEW: `But the measured th never exceeds HALF of its bound, so a mistake by a factor 2 in 8.2 would not be noticed. (The referee found that half is reached for Lam=2, and that the bound with c/2 in place of c holds.)`
RESULT.md, OLD: `its measured value stays below half of the proved bound,`
NEW: `its measured value never exceeds half of the proved bound,`

**4. RESULT.md item 9.** The size and shape of the graph depend on the parameters.
OLD: `is enough for an open set of starts to miss the best path.`
NEW: `is enough for an open set of starts, with ants inside at time 0, to miss the best path. The number of vertices on the cycle must be large, depending on delta and A (or on delta, m, K).`

**5. RESULT.md item 10.**
OLD: `Smallest open graph: delta>=0.93.`
NEW: `Smallest open graph: delta>=0.93 (for growth A^t: 1-delta/A<=0.07).`

**6. CONJECTURES.md item 2.** Keep the limits next to the word FALSE.
OLD: `is FALSE: Corollary B of Theorem 7 gives failure with loss of order eps per vertex.`
NEW: `is FALSE for this model on graphs with long directed cycles: Corollary B of Theorem 7 gives failure with loss of order eps per vertex, for an open set of starts with ants inside at time 0.`

Small, optional:
- Theorem 7 (i). OLD: `has size 1 up to eta, the other forward ants` NEW: `(meaning all forward ants at that vertex at time t) has size 1 up to eta, the other forward ants`
- 8.1. OLD: `from some time on` + (8.4). Add after (8.4): `(If the bracket is 0, so is the left side, and the weight may be chosen freely in [0,om].)`
- 8.2. OLD: `over all bypasses and the last Lam steps.` NEW: `over all bypasses and the steps tau->tau+1 with t-Lam<=tau<t.`
- code/check_8s.py line 1. OLD: `# Remark 8.4:` NEW: `# Remark 8.5:`

## 1. Theorem 7 and corollaries (by hand)
- Order of constants: theta, then n (depends on u/m only), then eta (P0->(u+m)/m, P1->u/m; also c1 depends on eta and n), then C, then Y0. M is free. No circle.
- (i): losses at v at most 2Y/c1, arrivals at most Y, summed over n steps per period with the geometric series: (1+2/c1) n C^n Y0/(1-theta). Fine. The backward bunch at x_{n-i} is right. Ants from s reaching v at a time kn join the bunch; the budget counts them.
- (ii): at step kn+n-1 the bunches use x_{n-1}->v (forward) and v->x_1 (backward), each with a single choice. c0=(eps/m)(1-2eta) leaves room for the tolerance. c0 q^{n-1}=c1.
- (iii), (iv): fine. n>=3 is not used in the proof.
- Cor A: A(A^2+1) times (7.1) gives A^3-A^2<1-delta. P* has 2 edges, r=2 gives 3, so P* is the unique shortest path.
- Cor B: K->m gives 1-m^2<eps m, m>0.7808 at eps=.5.

## 2. Theorem 8 (by hand)
- (8.2), (8.3) recounted index by index at both ends. The oldest share used has time >= t-Lam+1, so the window of Lam steps in M(t) is long enough, and t>=Lam suffices.
- Lags from nothing: first two terms sig(h-1)M each at most, third sig n(h-1)M. h+2n<=Lam holds since each block to the right has a path of >=2 edges. (h-1)(1+n)<=Lam^2/4: Lam=2 gives 1=1, Lam=3 gives 2<=2.25, Lam=4 gives 3<=4.
- om0: heads of edges out of l are at most Lam-1 edges from d, beta<=(1-eps)^{-2(Lam-1)}, and the denominator >=1-eps gives the exponent 2Lam-1.
- 8.3: closed bypasses contribute o(1) since their share tends to 0 while X,Y have bounded steps. Equal gaps: one closes at a time, the proof needs only G_j=G*. Lower bound on w: R_0/r_0 is bounded because Z is. Step 3's sign argument is right (needs w1+w2<=1 and w2 Z<=om Z only with the exchange as written).
- (c): f1 and b1 may differ; only the ratio of inflows at two times enters. Leakage is allowed.
- (d): the factor of S(T) is 2c om Lam^2(1+eta)^2<1; t against t+Lam changes weights by 1+O(1/t); inflow term sign -(H_j-L)/t in th gives +g_j/t. Right.
- Simple bounds: 0.438<1/2, 0.19<1/4. Right.
- 8.5: lags 2M at all four ends; head of an edge out of s at most 3 edges from d, so beta<=(1-eps)^-6, exponent 7. At eps=.07: 0.1163<1/8, so delta=.93 is included.

## 3. Programs of my own
Written from the definition, on edge lists; nothing taken from the author's code.
- **Lags** (lag.cpp): 300 random graphs x 400 hill-climbed starts, any eps. |th|/(c Lam^2 M) at most 0.5000, reached at Lam=2. My sharper per-end bound is reached (1.0000), so the climb does find the extremes.
- **Case (d)** (addlim.cpp): direct to 3e7 steps and in log time to ln t about 3000. X/ln t agrees to about 5 digits with kappa=w g/(1+w(H-1)), w=2 eps a(1-a), a=b1/(f1+b1), g=H-L. **How slow:** smallest graph, eps=.07, f1=b1: kappa=.0338, so share 1/2 -> .01 takes a factor of about 10^59 in t. One log-time case (eps=.9) underflows at very large ln t and ends in nan; not used.
- **Theorem 7** (t7.cpp): 2000 runs with the proof's own constants, random corners of the open set, n from 2 to 61, 30 periods, invariants (i)-(iv) asserted, every fourth run with f!=b: 0 failures. The corollaries' numbers are confirmed (1.46557, 1.29716, 1.08495, 0.78078, 0.116337).
- **Search, Theorem 8 graphs**, cases (a) and (c), near ties and unbalanced starts, 21 min on 4 cores. eps is a multiple of the largest value allowed by (8.1):

| eps / bound | runs | share > .99 | unfinished |
|---|---|---|---|
| .4-1 | 4655 | 4545 | 110 |
| .9-1 | 6467 | 6354 | 113 |
| 1-2 (outside) | 9900 | 9776 | 124 |
| 2-8 (outside) | 23267 | 23060 | 207 |

- **Search, conjecture for graphs without directed cycles**, 21 min on 4 cores, delta mostly .1, .5, .9. Smallest graph: 1865393 runs, 2 unfinished. Random blocks in series: 67594 runs, 5 unfinished.
- **No counterexample.** All 561 unfinished runs were still rising between the two times compared (T/4 and T), but 244 of them ended with a share below .5. Followed further with fol.cpp (regenerated from the seed, up to 6.9e8 steps): all 7 of the conjecture search and, from the Theorem 8 search, the two with the lowest final share in the .9-1 range and the two lowest in the 2-8 range. All 11 rose at every checkpoint after 3e7 steps and passed .99. So every run of the conjecture search reached .99. The other 550 of the Theorem 8 search were not followed.
- Limits of the search: "done" means share > .99, not the limit; only blocks in series; (b) is (a) after rescaling and was not searched separately; (d) was tested by addlim.cpp only.

## 4. Author's programs and planted errors
Scratch copies. All originals pass: check_7.py, check_8s.py, trap_range.py as delivered, check_8.cpp with 48 cases, seed 1. The full run of check_8.cpp (160 cases, seed 1) also passes and gives the numbers stated in 8.6: one case stopped early with share .9642.

| program | planted error | caught? |
|---|---|---|
| check_8.cpp | leakage of backward ants left out | yes, lag bound |
| | sign of Z in (8.3) turned | yes, lag bound |
| | om0 replaced by eps/2 | yes, step bound |
| | lag bound halved (LAG=.5) | no, and rightly: the halved bound is true (fix 3). Quotient exactly 1.000 |
| | lag bound times .45 | yes |
| | backward ants deposit only 90 percent | **no** |
| check_8s.py | 2 percent of the backward ants on s->x lost | yes, lag bound |
| | om0 replaced by eps/2 | yes, step bound |
| | 2M replaced by M | no, and rightly: M is true for this graph at small eps in these runs (quotient .500 of 2M) |
| check_7.py | one cycle vertex with 2 percent more loss | yes |
| | backward bunch starts at x_1 instead of v | yes |
| | u too small by .05 (n chosen too short) | yes |
| trap_range.py | h=1/(1+m) instead of 1/(1+m^2) | **no**: the program has no assertion; its table changes (n=6, delta=.5: 1.1676 -> 1.2048) and passes silently |

- The missed 90 percent error: the factor is common to both arrivals a and b_j, so it cancels in log(b_j/a), and convergence also holds for that changed rule. The program therefore does not confirm the size of the deposits. The proof does not depend on it.
- trap_range.py supports only the guess in CONJECTURES.md item 2, which is labelled as one program without proof. That label must stay.
- check_M.py and cert_M.py belong to section 6 and were not run.
- My own programs:
  - t7: backward ants at v lose 30 percent: caught. c0 taken as (eps/m)(1+2eta) instead of (1-2eta): **not caught** in 200 runs. Likely reason: the other bunch also deposits on the same edge at each visit, and eta is small against that deposit, so (ii) stays true. So t7 does not test the sign of this tolerance; the proof was checked by hand there.
  - lag: backward ants do not leak: caught.
  - srch: control with bypasses better than P*: 116 of 116 runs reported as not converging to P*, as they should be.
  - addlim: no error planted.

## 5. Wording
- Model, not real ants: stated (RESULT.md status line). Conjecture is offered by its authors from simulations: no text here says they were wrong. No "first" claim found.
- "The values delta=0.9, A=1.1 of the paper's simulations are outside": right and must stay next to Corollary A.

## 6. Not checked
- The source paper: its wording, delta=.9 and A=1.1 are taken from the working text.
- Section 6 (used for notation only), sections 1-5, prior work.
- The guess that (7.2) is necessary on C_n with r=2.
