SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *It is also older than [Theorem L](../proof-lossy-cycle.md) and [Theorem N](../proof-multiplicative.md) and does not cover them; [the second report](AUDIT-2.md) does. Later results are covered by the second and by [the third report](AUDIT-3.md). L gives a failure with constant inflow although every directed cycle loses ants, and N one with multiplicative growth. So some remarks below are out of date: the end of section 1 ("we know no counterexample"), and in fix 1 the words "otherwise it is open", "and is open otherwise", "are not decided here" and "all our simulations support them". Mentions of a working folder and of the referee's instructions were removed. Nothing else was changed, apart from one table cell that GitHub cannot show.*

Referee: a Claude agent (separate from the author agent). Every section of proof.md was checked by hand before any author program was opened; the main tests were then made with my own programs. No mathematical error was found. All fixes are to statements, disclosure and wording. Fixes 1 to 6 are required before anything goes out; the rest are advised.

## 1. Source
- Conjecture 1 is quoted exactly: "The provable convergence results in Theorem 1 and 2 hold for general graphs." The sentence before it reads "Based on our simulations, we conjecture ...".
- Text read: arXiv v3. The PNAS version was not seen.
- Model: equations (1)-(5) match section 0 of proof.md. l_v=0 is allowed. Vertices with zero leakage stand for longer edges.
- "Directed graph" is stated. "Acyclic" is never stated for general graphs, and nothing excludes u->x->u. Two random families in Appendix C each have an acyclic version and one "where the edges can go both ways".
- Against the reading: Section 2 motivates directed edges by ants not turning around. A 2-cycle sits badly with that. proof.md does not mention it (fix 3).
- The paper's simulations use delta=0.9, no ants inside, starting pheromone 1 or U(0,1), and growth only by the factor 1.1. Additive growth was not simulated.
- So "false on general directed graphs in the additive part" is a fair literal reading. It is not complete: J breaks the constant-inflow part too, under the same literal reading.
- Most accurate one sentence: **"Read for all directed graphs, including those with directed cycles, the additive-growth part of Conjecture 1 fails (for every delta), and the constant-inflow part fails if a directed cycle may have exactly zero leakage; for acyclic graphs, and for constant inflow with every directed cycle lossy, we know no counterexample."**

## 2. Line by line
| item | result |
|---|---|
| 0, conventions | correct. Convention 2 (edges into s, out of d) is a choice; H has no such edges |
| E1, E3, E4 | correct. Own test of E1: 40,000 random graphs near the hypotheses, none falling, all others rising. E4 must say f,b>0 (fix 8) |
| A1, B1, B2, B3 | correct |
| V1, V2 | correct |
| C | correct; clearly marked as not the authors' model |
| D1-D4 | correct, including the absorption in D4. eps0 needs a minimum over subgraphs (fix 2). Own test, eps 0.003 to 0.05: 20,000 graphs, 33 still falling at T=4000/eps, all 33 rising or done at 60000/eps |
| F1 | correct. Own test: 40,000 graphs, none falling. (Rest with cycles, outside F1: 40,000, none falling) |
| Lemma I.0 | correct |
| I1 | correct. "All of the flow" needs a small repair (fix 5). Size of the start set must be disclosed (fix 4). Own test: 114 starts, delta 0.05 to 0.95, 113-bit, no violation |
| Lemma I.3 | correct |
| I2 | correct |
| table of four certified starts | all four re-certified at the same T by my own interval stepper of the full model, without the symmetry shortcut, and my own check of Lemma I.3 |
| J | correct. Own test: 180 starts, delta 0.02 to 0.9, all go to the path with more leakage |
| G, H | correct apart from fixes 1, 3 and 4 |
| CONJECTURES 1-8 | fairly labelled; 3 and 5 need data added (fix 9) |

## 3. Required fixes (old -> new)
**1. RESULT.md, Short answer. J is left out.**
Old: "Read for all directed graphs, the conjecture is false in one of its three parts: Theorem 2 with additive growth. For the other two parts (Theorem 1 with leakage; multiplicative growth) it is proved on large classes and open in general."
New: "Read for all directed graphs, including those with directed cycles, the additive-growth part of the conjecture fails, for every delta. The constant-inflow part fails if a directed cycle may have exactly zero leakage. If every directed cycle loses something, the constant-inflow part is proved when the best path meets the rest only at s and d (every delta), and on all such graphs for delta near 1; otherwise it is open. The multiplicative part is proved when the shortest path meets the rest only at s and d, and is open otherwise. For acyclic graphs we know no counterexample to any part."

proof.md, end of G. Old: "So Conjecture 1, read for all directed graphs, is false in its additive part. Its Theorem 1 part (lossy cycles) and its multiplicative part are not decided here for all delta; they are supported by all our simulations."
New: "So Conjecture 1, read for all directed graphs, fails in its additive part, and its Theorem 1 part fails if a directed cycle may have exactly zero loss (J). With lossy cycles the Theorem 1 part, and the multiplicative part, are not decided here for all delta; all our simulations support them. For acyclic graphs we know no counterexample to any part."

**2. proof.md, after Theorem D.** Under convention 1, G is the graph of edges with positive start, so eps0 changes with the start.
Old: "eps0 does not depend on the start. It is explicit in the constants below, but tiny."
New: "For starts with zero pheromone on some edges, apply the theorem to the subgraph of edges with positive start and take the minimum of eps0 over the finitely many subgraphs that contain P*. With this minimum eps0 does not depend on the start. It is explicit in the constants below, but tiny."

**3. The paper's motivation, and the number of families.**
RESULT.md. Old: "The paper says "general graphs", its graphs are directed, and one of its simulated families has edges both ways."
New: "The paper says "general graphs", its graphs are directed, it never says acyclic, and two of its random families have a version with edges both ways. On the other side, it motivates directed edges by ants not turning around, and a cycle u->x->u does not fit that picture well."
RESULT.md. Old: "A reader who means acyclic graphs is not refuted." New: "On acyclic graphs the conjecture is untouched by this example."
proof.md G. Old: "one of the paper's own simulated families has edges in both directions" New: "two of the paper's random families have a version with edges in both directions"
proof.md G. Old: "Two honest limits: (1) in I1 ants are inside at time 0, and in I2 the cycle starts with very much pheromone; (2) someone who reads "general graphs" as "acyclic graphs" is not refuted."
New: "Three limits: (1) in I1 ants are inside at time 0, and in I2 the cycle starts with very much pheromone; from the starts the paper simulated we never saw a trap; (2) the paper motivates directed edges by ants not turning around, which a cycle u->x->u does not fit well; (3) on acyclic graphs the example says nothing."

**4. How special the starts are.** Not disclosed now. In I1 the bound on Y_s, Y_d contains kap(1-eps)^(-t1) with t1 >= 30(1+1/eps)/eps. For delta=0.9 that is t1>=3300 and a factor of about 1e151. (This is also why the share on s-u goes UP in several lines of logs/check_I1.txt: p_sa starts huge and shrinks.)
proof.md, after "(With strict inequalities this is an open set.)" add: "The factor (1-eps)^(-t1) is astronomically large (t1>=30(1+1/eps)/eps; about 1e151 for delta=0.9). It is not needed if f0 and b0 are large compared with al: if min(f0,b0)>=15 kap/eps, then Y_s(0),Y_d(0)>=max(0,f0+b0-2al-2al/eps) is enough, because then (eps/25)f(t)>=0.6 kap already at t=0."
RESULT.md, I1. Old: "an open set of starts, explicit constants; some ants are inside at time 0." New: "an open set of starts, explicit constants; some ants are inside at time 0, the shortest path starts with very little pheromone, and the longer path must start with a great deal unless f0 and b0 are large compared with alpha."
RESULT.md, I2. Old: "cycle edges start with much pheromone." New: "cycle edges start with very much pheromone (in simulations of this start about 1e10 to 1e13 times the rest was needed for delta 0.1 to 0.5 and small alpha). With the paper's own starting values (no ants inside, pheromone 1 or uniform in (0,1)) we never saw a trap."

**5. proof.md I1.** The two trapped groups never leave.
Old: "All of the flow, up to a part that tends to 0 exponentially in absolute size, goes through the longer path s-a-b-d."
New: "All of the flow that enters at s and at d, up to a part that tends to 0 exponentially in absolute size, goes through the longer path s-a-b-d; the two trapped groups, of size about c, stay on the cycle."

**6. RESULT.md, evidence for additive growth.** The log does not match the text: logs/hunt_add.txt has 13 runs with a DROP line, of which 9 drop at the last stage. I rebuilt the arguments (path length up to 6, delta 0.001 to 0.7) and ran all 13 on to 3e7 steps (theirs stopped at 1e5).
Old: "12 runs whose shortest-path share was falling, all with directed cycles. In 2 of them it collapsed (one below 1e-250). The other 10 fell by a factor of 1.3 to 3 per stage and were not followed further."
New: "13 runs whose shortest-path share fell at some stage, all with directed cycles. In 2 of them (runs 880 and 993) it collapsed, to 6e-247 and 5e-224 on longer runs. The other 11 fell by a factor of 1.3 to 3.1 per stage; followed to 3e7 steps, 8 stopped falling and 3 were still falling, more and more slowly."
Same section: the "200,000 of 200,000 acyclic runs" have no saved log. Add "(no log kept)" or rerun. I reran 30,000 acyclic runs with their program (seed 77): all converged. CONJECTURES 1 ("620,000 random runs") rests partly on the same missing log.

## 4. Advised fixes
7. proof.md, before the table of certified examples, add: "These starts differ from Theorem I2 (2, not 1, on the longer path). They are separate examples, not instances of the theorem."
8. E4. Old: "f(t)=A^t f, b(t)=A^t b with A>1." New: "f(t)=A^t f, b(t)=A^t b with f,b>0 and A>1."
9. CONJECTURES 5: the "1.6 to 3.5 percent" comes from starting pheromone spread log-uniformly over e^-6 to e^9 and alpha over e^-9 to e^2. Say so, and add: "With scaled pheromone in [0.1,10] none was trapped in our runs." CONJECTURES 3: add "slow falls over many decades of time occur and turn upward later".
10. proof.md, Limits after D. Old: "(see RESULT.md, "what fails")" New: "(see CONJECTURES.md, item 1)". RESULT.md has no such section.
11. Restrictions. RESULT.md states them in its table. They must stay in any shorter summary: E and F "best path meets the rest only at s and d", F "rest acyclic", D "delta near 1, depending on the graph", A, B, D "every directed cycle loses something".
12. Two places could be read as "the paper's Theorem 2 is false". It is not: the paper proves it for parallel paths. proof.md heading. Old: "Theorem 2 with additive growth FAILS on a graph with a directed cycle, for every delta" New: "The extension of Theorem 2 (additive growth) to general graphs fails on a graph with a directed cycle, for every delta". RESULT.md table, row I. Old: "additive growth: convergence FAILS" New: "additive growth: convergence fails for an open set of starts (graph with a directed cycle)". Any message to the authors should open with "you offered this as a conjecture from simulations; additive growth was not among them".

13. Checks section of RESULT.md: say that cert_I has no self-check, that check_climb and part D of check_CD only print, and that check_hunt overflows for multiplicative growth on long runs. Add a note to logs/check_I1.txt on the rising shares (fix 4).

Wording otherwise: no statement about real ants, no claim of being first, and no sentence that says the authors made a mistake.

## 5. Numerics on H, own programs (floating point unless marked)
- **Threshold in Q** (I2 start, 1 on the longer path): about 1e13, 1e10, 3e10 for delta 0.1, 0.3, 0.5 with alpha<=1e-4; 1e17, 3e13, 3e13 for alpha=0.01. One to two decades less with 2 on the longer path. For delta 0.7 and 0.9, or alpha=1, not decided within the runs.
- **Paper-type starts:** none trapped (2,000 per setting, plus 400 per setting to t=1e6). At delta=0.9 up to 20 of 400 were still falling slowly.
- **Scaled pheromone in [0.1,10], no ants inside:** none trapped among random, symmetric and corner starts. Lowest share about 5e-4. At delta=0.9 many runs were still falling slowly at 2e6 steps: not decided there.
- **A more natural start does fail** (numerically): pheromone within [1/30,30]. delta=0.1, alpha=0.01, f0=1, b0=0.5, no ants inside, scaled (s-u 1/30, u-d 1, u-x 1, x-u 30, s-a 30, a-b 1, b-d 1). Largest share on the shortest path falls to about 4e-12 by t=3e8, still falling. Enclosed by intervals to t=60000. Not proved for all time. 7 to 9 of 2,187 corners for delta 0.02 and 0.1 with alpha<=0.01; none found up to [1/25,25].
- **Control:** without the cycle the same starts converge.
- **Smallest repair:** leakage of 1% or 10% at x alone makes the share rise again. At 0.1% one start turns at t=2.6e5; another was still falling at 5e6 (not decided).

## 6. Search for other counterexamples
- **Acyclic, additive growth:** none found. 40,000 true additive runs and 1,500,000 in the slow limit (constant inflow, small uniform loss). Some runs were still falling at the end of the direct runs, e.g. edges 0-1, 0-3, 1-2, 2-3, 2-5, 3-4, 3-5, 4-5 with delta=0.707. Followed through the slow limit, every one turned upward and reached share 1. So a slow fall is no evidence by itself.
- **Smaller than H:** 4 vertices: none in 100,000 runs. 5 vertices: no persistent trap found in 400,000, but this is not fully settled. 44 runs had a share below 1e-15 at the end; I followed 16 of them to 3e7 steps or more. 15 turned upward, one after falling to 1e-187; one (delta=0.914) was still falling by about 2% per doubling of time. The deep ones contain two adjacent 2-cycles: s->u->w->d with u<->x and x<->w. Anyone who stops at a small share would report a false counterexample. H itself is safe because I1 and I2 are proved.

## 7. Their programs with planted errors (scratch copy)
All ran clean unmodified, with the stated output.
| program | caught | not caught |
|---|---|---|
| cert_I | 0 of 5 | wrong delay, leak in U, Gam too small, eta dropped, the abs(D) term doubled. It has no self-check; a wrong stepper would be seen only by check_I (3 of the 4 starts, x to 1e-5). A wrong lemma test would be seen by nothing. My own version closes this gap |
| check_I | 2 of 2 | - |
| check_I1 | 4 of 4 | - |
| check_llc | 1 of 2 | wrong backward arrival at x |
| check_E | 3 of 3 | - |
| check_AB | 3 of 4 | delay in the root formula (it does not move the threshold at 1, so harmless) |
| check_F | 1 of 3 | 2% error in a weight; 2% loss in the backward deposit. The bound C<200 is loose |
| check_CD | part C 1 of 1; part D 0 of 2 | part D prints a constant and asserts almost nothing |
| check_D2 | 4 of 6 | sign of the eps correction in W; C_E smaller by a factor of 120 |
| hunt + check_hunt | 2 of 2 | check_hunt overflows for multiplicative growth once A^T passes about 1e154; correct up to 200 steps |
| hunt, wrong best path | seen at once (0 of 200 converge) | - |
| climb + check_climb | - | prints only, asserts nothing; compared by eye. My planted 2% error was not visible in climb's own output |

## 8. Not checked
The PNAS version; prior work; an independent proof of D4 (read line by line, and tested only through (D.7) and random runs); tie_spectrum, quasi, oneside, region_test, vertex_*, freq and delta_test were not run; CONJECTURES 4, 6 and 8 were not tested. The hill-climb was not repeated in full (counts match its logs: 21 and 60 restarts, 71,461 evaluations, 17 end graphs).
