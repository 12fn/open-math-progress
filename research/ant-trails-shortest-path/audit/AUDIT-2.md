SOUND WITH FIXES

> *This is the report on [Theorem L](../proof-lossy-cycle.md) and [Theorem N](../proof-multiplicative.md), and on S1 to S3, R, T, L′ and N′, which were added to this page later. The referee read the author's working text, where L is called Theorem 5 and N is called Theorem 6. The files here say the same with the same constants, but no referee has read them in this form.*
>
> *Theorems 1 to 4, 5' and 6', M, "the base file's additive-growth example" and the programs named below belong to the working text. Since 24 December 2026 most of them are on this page too, under other names: 1, 1' and 2 are [S1, S2 and S3](../proof-no-cycles.md#s-bypasses-that-may-branch), 3 is [T](../proof-no-cycles.md#t-an-inflow-that-varies-periodically), 4 is [R](../proof-no-cycles.md#r-tied-paths), and 5' and 6' are [L′ and N′](../proof-long-cycle-and-empty-starts.md). M is not published here. In the text here the additive-growth example is I, and Theorems B, D and E are B, D and E; [the first report](AUDIT.md) covers them. The programs on this page have other names. Those for L and N were written again. `check_T3a.py`, `check_T3b.cpp`, `check_T4.py`, `cert_K.py`, `cert_M.py` and `check_K0.py` are now `check_periodic.py`, `check_periodic_run.cpp`, `check_ties.py`, `cert_lossy_empty.py`, `cert_mult_empty.py` and `check_empty_long.py`. The programs for Theorems 1, 1' and 2 are not published here.*
>
> *Fixes 5 and 9 are applied here. The sentences that the other fixes quote come from the working text and do not occur on this page; where the same point arises, the page follows the fix. Mentions of working folders were removed, and a few signs were changed so that GitHub shows them. Nothing else was changed.*

Verdict: sound with fixes (wording only; no error found in any proof, constant or certified table).

Referee: Claude Opus, independent of the author. Statements about a model, not about real ants. Novelty was not checked.

## One line per statement
| Statement | Verdict |
|---|---|
| Theorem 1 | Sound. Hand-checked, no gap. Does not cover the graph of Theorem 5: H meets P* only at s and d. |
| Theorem 1' | Sound. Hand-checked, no gap. No directed cycles allowed, so no conflict with Theorem 5. |
| Theorem 2 | Sound. Hand-checked, no gap. Acyclic bypasses and an explicit range of delta, not every delta. |
| Theorem 3 | Sound. Determinant confirmed symbolically; simulation just above and below K0 behaves as stated. Periodic inflow, so outside Conjecture 1. |
| Theorem 4 and (4.2) | Sound. Local statement only: tied states with every edge in use. |
| Theorem 5 | **SOUND.** Every line and constant. |
| Theorem 5' | **SOUND.** All 6 certified rows confirmed by a second interval program. |
| Theorem 6 | **SOUND.** Every line and constant (own section below). |
| Theorem 6' | **SOUND.** All 4 certified rows confirmed by a second interval program. |

## Theorem 5
- Every constant recomputed in exact fractions; identity (5.2) confirmed symbolically. The induction uses only times <= t.
- P* is the unique best path and walk: walks that go round the cycle survive with m^(2k+1).
- The set of starts is open and non-empty, also at omega=+1 and -1.
- Own simulator, corners of (5.1): 60 starts x 600 steps, 0 violations; largest group error 0.51 eta (allowed: 1).

## Theorem 5' and its programs
- Hand proof checks.
- cert_K.py: intervals are rounded outward and the program tests exactly the hypotheses (5.0), (5.1); its bound on M is on the safe side.
- check_K0.py is 60-digit floating point, not intervals. It illustrates; it certifies nothing.
- Certified: only eps .2, .5, .9, .99 at the printed m, K, Q, and the two extra examples (.9 and .5). Every other eps rests on the continuity proof, which is enough for the theorem but gives no numbers. Nothing is claimed beyond this.

## Theorem 6
**Verdict: SOUND. Theorem 6': SOUND.** 
- Constants, exact fractions at the worst corner, all hold: y/j .00946<=.01; 5.252<=5.3; 1060<=1100; 3.0151<=3.02; (6.6) q/15; C: .10697<=.107; C^2: .21687<=.217; product 1-.783q<=1-.78q; m^2(1-q/2)>=1-.667q; one step 1.5593<=1.6.
- (6.8) with delta->0: holds up to A=1.0915, so "about 1.09" is right. A0=1+(1-delta)^2/48 for f=b, L=3, sigma=1/2 is right.
- Invariants (i)-(iv) and (6.5): own program in the original growing model, 70 digits, L=3..9, f:b from .02 to .98, largest A allowed by (6.2), corners included. 80 starts x 500 steps, 0 violations. Largest group error .53 eta (allowed: 1). With 1-m six times too large it reports violations in 3 of 10 starts, so the test can fail.
- Theorem 6': limit argument checked, including the sign of the alternating sum. Own interval program (1500 bits, general graph step) gives the same first T (27, 32, 73, 235) and the same sigma, all hypotheses strict.
- check_M.py (40 starts) and cert_M.py rerun unmodified: both pass.
- **Does it contain my Theorem M?** In substance yes, in range no. Theorem 6 is more general: every ratio f:b and every L>=3. For f=b, L=3 it needs 1-1/A <= (1-delta/A)^2 omega^2/48 (omega = 2 sigma), while Theorem M allows 1-1/A <= (1-delta)^2 omega^2/21, about twice as far from A=1. Theorem M can be a remark; it needs no theorem of its own.
- Not re-refereed: the additive-growth example of the base file, on which "each of the three inflow rules" in 6.2 relies.

## Attempts to break Theorems 1-4
- Theorem 1: 120 random graphs with structured starts, R never increased. One run had not reached .999 by its last step (share .997, eps .0046).
- Theorem 1': 120 graphs, R never increased. Two runs were unfinished after 8,000,000 steps. Both were followed: the share on P* keeps rising. For eps .7724, f=.016, b=41.7 the pheromone on edge 4->5 is 7.5e-13, 1.8e-12, 1.7e-11 at 60,000, 250,000, 1,000,000 steps, and the smallest share is 9e-4 at 8,000,000. In both cases f and b differ by a factor above 2,000. This is slowness, not failure.
- Theorem 2: 60 graphs with eps just inside (2.1), 20,000,000 steps: 48 reached .999, 12 did not (eps from about .0001 to .0016, very uneven f:b, smallest shares near 0). I restarted the same graphs and compared the smallest P*-share at 100,000, 400,000 and 1,600,000 steps: wherever a run was still unfinished it rose every time. So this is slowness, not failure, but for those 12 runs the limit rests on the proof. My program did not test the step inequalities of Theorem 2; check_T2 mode 2 does.
- Theorem 4: own Jacobian test on 400 tied states, 0 bad, largest other modulus .99926.

## Their programs
Unmodified reruns: cert_K, check_K (30 starts), check_K0, moderate, check_T2, check_T3a, check_T3b, check_T4, check_M, cert_M all exit 0.
- **check_T1.py fails its own last assertion when T is too small** (more than 10% of runs below .999): 16 of 40 at T=1500, 6 of 40 at T=20000 (seeds 1-40). Those 6 runs all exceed .999998 at T=100000. No inequality assertion failed.
- check_T2 never fails on the final share; it only prints how many runs are below .99 (3 of 200 and 4 of 59 in my reruns).

Planted errors (one at a time):
| Program | Error | Result |
|---|---|---|
| cert_K | x sends no foragers to v | caught |
| cert_K | hypothesis on m loosened tenfold | **not caught** |
| check_K0 | returning ants at x deleted | caught |
| check_K | K range too wide; grid constant 1/10 -> 1/4; y0 2000 times too large | all caught |
| check_T1 | loss of returning ants dropped; bypass better than P* | both caught |
| check_T2 | bypass better than P* | caught, both modes |
| check_T2 | loss of returning ants dropped | mode 2 caught; **mode 1 exits 0**, with 5 of 40 final shares below .99 |
| check_T2 | eps three times above the bound of (2.1) | **not caught**, exits 0 with 9 of 39 final shares below .99 |
| check_T3a | e^2 dropped in Y; K dropped once | both caught |
| check_T3b | wrong K0; loss dropped on one return | both caught (shortened runs) |
| check_T4 | weights c and 1-c swapped; loss of returning ants dropped | both caught |
| check_M | A range 8 times too wide; y0 1100 times too large; no growth at d | all caught |
| cert_M | x sends no foragers to v | caught |
| cert_M | hypothesis on A loosened 32 times | **not caught** |

The two certificate programs cannot notice a hypothesis copied wrongly into them. That is why I compared the hypotheses with the text by eye and rewrote both checks.

## Source match (arXiv:2011.14722 PDF)
- Eqs. (1)-(5) agree with the model used here. "Converges" there means that the shares on the path tend to 1.
- Conjecture 1 speaks of general directed graphs and nowhere demands acyclicity. The authors' own G(n,p) families have edges in both directions. Pheromone and flow together are the state, and initial flows are not restricted. So Theorems 5 and 6 fall inside the conjecture as written.
- Must be disclosed: the paper says (p. 4) that ants are "unlikely to turn around on the trail" and uses directed edges for that reason. This speaks against u->x->u as a natural route.
- The paper's simulations (delta=.9, zero interior flow, pheromone at most 1, growth 1.1) lie far outside the range of these examples and are not contradicted.

**Most accurate one sentence:** "In the linear-rule model of Garg, Shiragur, Gordon and Charikar, for every decay parameter delta in (0,1) there is a small directed graph with a two-way pair of edges, leakage at every interior vertex and constant inflow at both ends, and an open set of starts with positive pheromone on all edges, from which the flow settles on a path that is not the least-leakage path; so Conjecture 1, read for all directed graphs and all such starts, does not hold in its constant-inflow part, while graphs without directed cycles stay open."

## Required fixes (exact text)
**1. proof.md 5.2, first bullet.**
Old: `The paper's own theorems (parallel paths) and simulations are not affected.`
New: `The paper's own theorems (parallel paths) and simulations are not affected. The paper does not exclude directed cycles, and its random graph families contain edges in both directions; but it also says that ants are unlikely to turn around on the trail, so a two-way pair is a feature of the model's generality rather than of the trails it was built for.`

**2. proof.md 5.2, third bullet** (the steady state on s-w-d is unstable, as the next sentence says).
Old: `Here two outcomes are both locally stable in the sense of open sets of starts.`
New: `Here both outcomes occur for open sets of starts.`

**3. proof.md 5.2, fourth bullet** ("K close to m" is not what (5.3) gives for large eps).
Old: `This construction needs small losses: by (5.3), 1-m^2 below eps^2/4 and K close to m.`
New: `This construction needs small losses: (5.3) forces 1-m^2<eps^2/4 and (1-K)/(1+K)<eps/4.`

**4. RESULT.md, item 1.**
Old: `So the open part of Conjecture 1 fails if "general graphs" includes directed cycles.`
New: `So the constant-inflow part of Conjecture 1 does not hold for every start with positive pheromone on all edges, if "general graphs" includes graphs with directed cycles.`

**5. check_T4.py, last line and header comment** (the text calls it (4.2)).
Old: `identity (4.3)`  New: `identity (4.2)`

**6. RESULT.md, "Checked by program".**
Old: `- Theorems 1-4: check_T1.py, check_T2.cpp, check_T3a.py, check_T3b.cpp, check_T4.py.`
New: `- Theorems 1-4: check_T1.py, check_T2.cpp, check_T3a.py, check_T3b.cpp, check_T4.py. The inequalities are asserted at every step. Final shares are weaker evidence: check_T1 accepts up to 10% of runs below .999 at the last step (short runs exceed that), and check_T2 only prints the runs below .99.`

**7. proof-part2.md, "Which edges, which limit"** (a little does leak out along v->d).
Old: `the ants in v,x are never lost, but their share of the colony tends to 0.`
New: `only a small part of the ants in v,x ever leaves the pair, and their share of the colony tends to 0.`

**8. proof-part2.md 6.2.**
Old: `the multiplicative half does not hold for every start with positive pheromone on the shortest path, for any delta, when A is close enough to 1.`
New: `the multiplicative half does not hold for every start with positive pheromone on the shortest path: for every delta in (0,1) and every A>1 close enough to 1 (depending on delta) there is an open set of starts that miss it.`

**9. Any public page** must say: a two-way pair of edges is needed for these examples; losses (or A-1) must be small; pheromone values are in scaled units (original = scaled x delta/(1-delta) with constant inflow); the starts without ants inside use enormous pheromone on the pair (1e10 to 1e200); it is a statement about a model.

## Not checked
- Novelty and prior work.
- The published PNAS version (only the arXiv PDF was read).
- The base file's additive-growth example and Theorems B, D, E beyond the places where they are cited.
- CONJECTURES.md as mathematics; sections 7 and later of proof-part2.md.
- long_M.py and explore_K0.cpp were not refereed.
- My own Theorem M still needs its own referee.
