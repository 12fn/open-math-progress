SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *Notes in square brackets were added for publication. `proof.md` is now split into `star-sizes.md` (part I) and `convexity.md` (part II), `shape.md` is now `window-shape.md`, and `PRIOR.md` is now `PRIOR_WORK.md`. The commands `make finite` and `make lean` are now `verify.sh` and `lean/check.sh`.*

The mathematics holds. I re-derived every step of `proof.md` and `shape.md`, tested the statements with independent code, and found no error. Both fixes concern attribution: Boldi, Furia and Prezioso explicitly conjectured the necessity result, and the write-up does not say so.

## Required fixes

**1. RESULT.md, section 2. Credit the conjecture.** [The report gives replacement text here. It says that the authors state the conjecture directly after the proof of Proposition 4, p. 18. Applied in README.md.]

Reason: arXiv:2506.19670 v1 and v2 both contain this passage. At present a reader would think the authors only asked a question.

**2. PRIOR.md, line 9. Say what the “inconsistent wording” is.** [The report gives replacement text here. It quotes “but not necessary” and “We conjecture that they are also necessary”. Applied in PRIOR_WORK.md.]

## Optional fixes

1. **RESULT.md, section 2, after the displayed conditions.** “Propositions 3 and 4 state $`a\ge0`$ without excluding $`a_0`$. Since $`a_0`$ adds the same constant to every score, no condition on it is necessary.” The text already allows an arbitrary self contribution, so this only heads off a literal-minded objection.
2. **RESULT.md, section 2.** “This is the paper's Definition 11. Its footnote notes that earlier work calls this property strict rank monotonicity.”
3. **RESULT.md, section 1, after the density sentence.** “So the paper's remark that examples emerge when the real value is very close to an integer needs adjusting. For large $`k`$ the test is essentially whether $`B(k)`$ lies less than 1/2 above an integer.”
4. **RESULT.md, section 1, after the square-parity sentence.** “The restriction on $`m`$ matters: $`k=9`$, $`s=53`$ is a solution.”
5. **RESULT.md, Corrections.** The three wrong rows have a likely cause: “Applying the notebook's stopping rule (successive change below $`10^{-9}`$) to the seven class equations stops too early and gives $`x_1/x_0<1`$ for all three rows and for (78,5391) and (84,6282). Converged values exceed 1.” See `my_sharpness.log`. For (31,786) the early value is 0.999974 and the converged value is 1.0000047. I replayed the rule on the class equations and did not run the notebook itself.
6. **RESULT.md, Corrections.** The journal's Table 2 has the same 48 pairs as arXiv, so the correction applies to the published version too.

## What I checked

**Sources**
- The conjecture, Figure 6, Definitions 2 and 3 (ties count as bottom), Definition 11, Propositions 3 and 4, and the section 9 question match the quotes and the conventions used.
- Distances run from the source to the scored vertex, and unreachable vertices contribute nothing, as in the paper.
- I read Table 2 in both the arXiv and Cambridge PDFs. The pairs are identical.
- The notebook on GitHub contains the five extra pairs and lists $`k=66`$ twice.

**Star sizes, by hand.** I checked the eliminations before and after insertion, the factorisation $`(T+2)((T-k)(T-1)-1)`$, existence and uniqueness of both roots, the $`k=4`$ endpoint, inequality (1), the expansions with 13/8 and 17/8, exclusion of integer endpoints, all rivals for both endpoints, the drop of exactly $`k`$, the density argument and the square parity rule.

**Star sizes, by computer**

| Check | Result |
|---|---|
| $`B(k)`$ in the class equations, $`k=4,\dots,399`$, 1000, 5000, $`10^5`$ | bottom reversal every time |
| Every $`s`$, every rival and both endpoints, $`k\le22`$ | only the claimed solutions |
| $`8\le k\le300`$ | 167 solutions, at most one per $`k`$ |
| Eigenvectors of the actual graphs: (4,7), (5,13), all of Table 2, the notebook extras, (100,8995) | 51 bottom, 5 top |
| Top cases | (31,786), (61,3241), (69,4184), (78,5391), (84,6282), as claimed |
| Drop of vertex 1 | exactly $`k`$ in all 51 bottom cases, $`k+1`$ in the 5 top cases |
| Inequality (1), $`36\le k\le1500`$; shape claims, all $`k\le1500`$ | hold |
| Density at $`10^4, 10^5, 10^6`$ | 0.501, 0.496, 0.496 (asymptotic thresholds above $`k=1500`$) |

**Convexity, by hand.** I checked the distance tables for the witness graphs at every depth, the forced tie, the tests for $`a_i`$ and $`a_i-a_{i+1}`$, sufficiency with infinite distances, the strongly connected variant and the loop remark.

**Convexity, by computer**
- Sufficiency: 53,640 checks, covering all digraphs on up to 4 vertices and random ones on 5 to 9. No failures.
- Necessity: the final gap matched $`\sum_{j<i}D_j+ND_i`$ in every case.
- 300 weight sequences built to break a chosen condition were all defeated by a witness graph.
- 1,500 strongly connected cases with negative weights gave no failures, which supports dropping $`a_i\ge0`$ there.

**Their own checkers, on a scratch copy**
- `make finite` passes and all 13 mutations are rejected. The certificates regenerate byte for byte.
- `make lean` rebuilds on Lean 4.33.1 using only propext, Classical.choice and Quot.sound, with no `sorry`, added axiom or `native_decide`.
- The Lean statements say what RESULT.md and the faithfulness note say they do.

**Prior work.** A short search found no earlier settlement of either question. arXiv:2609.24683 does not discuss this graph family. PRIOR.md already credits the amplification idea to the basin-dominance paper.

## What I did not check

- Theorem 5.4 of the basin-dominance paper in its journal version. Every copy I tried was blocked or a stub, and the arXiv version (2309.00519) does not contain it. The credit given to it therefore rests on the project's own audit and the description in arXiv:2506.19670.
- The journal text of the linear-centralities paper (403). I used arXiv v1 and v2.
- Reverse citation lists (Semantic Scholar returned 429), the Zenodo archives, and the OEIS and AI-math site searches in PRIOR.md.
- A formal link from graphs to the scalar star model. It is proved on paper only, as RESULT.md states.
- The density theorem is a paper proof that I checked by hand. The numerics are only supporting evidence.

## Scripts

`my_stars.py`, `my_shape.py`, `my_graphs.py`, `my_digraphs.py` and `my_sharpness.py`, each with a `.log`. They share no code with the author's checkers. [Changed for publication: `my_stars.py` and `my_graphs.py` held a copy of Table 2. They now rebuild it from the referee's own classification and confirm it by its SHA-256. In `my_shape.py` one printed word was changed. All logs were made again with the published scripts.]
