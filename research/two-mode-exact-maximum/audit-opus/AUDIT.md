SOUND

> *This report was written on an earlier draft. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *`EXTENSION.md` is now [extension-three-rows.md](../extension-three-rows.md). Another AI agent has since checked it and redone its finite part in interval arithmetic. The folder `base/` is our page [two-mode-centralization](../../two-mode-centralization/README.md). The author's programs and tables are in [checks](../checks/). The logs are not published. Passages in square brackets shorten the original.*
>
> *Correction: optional note 3 is wrong about $`(24,12)`$. The score $`31.4972`$ belongs to an eigenvector with entries of both signs. With the positive eigenvector that tree scores $`-5.74`$. The function `tree_score` in `thm2.py` did not test for this. It does now.*

Audit of `two-mode-exact-maximum` by a hostile referee (Claude). I read every line of proof.md and ran only my own
programs, except for one run of the author's `verify.sh` in a scratch copy. No author file was changed.

## Verdict by statement

| Statement | Verdict |
|---|---|
| Theorem 1 (Sections 1-7, 9) | Proof correct as a statement about each fixed $m$ and $n$ beyond an effective, unevaluated threshold |
| Theorem 2 (Section 8) | Correct. The asymptotic range matters, see note 3 |
| Theorem 3 (Section 10) | Correct |
| Proposition 4 (Section 11) | Correct, all 57 pairs reproduced |

I found no fatal, major or minor mathematical error, and no overclaim in RESULT.md. **No correction is required.** The notes
below are optional.

## What I attacked in the proof

1. **Uniformity in (4), (5).** (4) is an identity. The bounds in (5) hold for all graphs that beat the trial path, with constants depending only on $m$.
2. **Section 4.** (8) and (9) use the same settled gaps, so the prefix cancels exactly and not just to leading order.
   Rounding the comparison path costs $O(1)$ in $\Phi$ since the first derivatives there are bounded. At the last level the
   error is still $O(1)$ against $L_{m-1}\to\infty$, which holds as $m$ is fixed. Extra vertices at a level, and shared weight at least 2,
   each cost a fixed positive multiple of $L_k$.
3. **(6)-(7) in $C^2$.** The remainder is analytic in $1/L_{m-1}$ and the scaled gaps, so derivatives obey the same bound by the implicit function theorem.
4. **(10)-(13).** The limit of the scaled Hessian and the rounding rule follow, including the residue condition on the first
   gap (spacing $m$) and the bound $2^{m-1}$.
5. **Ties, Section 6.** The conjugate argument needs irreducibility and separation of the conjugates. I rechecked the exceptional
   cases $q=3$ ($k=1$) and $m=24$ ($k=2$). Both are handled.
6. **Root on either side, Section 7.** The comparison between sides is correct for fixed $m$ and large $n$.
7. **Effectivity, Section 7.** Each test is a first-order real sentence, and the real relaxation keeps the only facts the proof
   uses (weights 0, 1 or at least 2). So the search stops. The threshold is computable but has no numerical value, and RESULT.md says so.
8. **Section 8.** (20), the path-length bound, the expansion of the maximum and the square-free-part argument against ties in $d$ are
   correct. The theorem fixes $d$ and the long path, and does not claim that the far end is a tree. RESULT.md says this.
9. **Sections 9-11 and citations.** The scalar recurrence, the reduction to a tree at $m=2$, the concavity and no-tie arguments, and
   the uses of the base theorems are correct. The interval arithmetic in `candidates.py` and `exhaustive.py` is sound.

## Independent computation (programs and logs in this folder)

* **Small sizes** (`small_enum.py`, `compare_small.py`): all 57 pairs of small.txt agree in number of graphs, value and winning
  orbit. The total 146805 is confirmed. `verify.sh` passes.
* **Rounding rule** (`large_n.py`): correct in all trials against boxes of integer gap vectors around the real optimum: $m=2$, $n$ to $10^{16}$; $m=3$, $n$ to $10^{14}$;
  $m=4$, $n$ to $10^{12}$. The Hessian limit, (3), (13) and the recurrence of Section 9 match at $n$ up to $10^{90}$.
* **Other graphs** (`local_search.py`): annealing over connected bipartite graphs, cycles allowed, $m=3,\ldots,6$, $n$ up to 3000. The best graph
  found was always an endpoint path, and none beat the rule's path for $n\ge200$. At $(6,60)$ the search beat my own descent
  reference by 0.013, with another endpoint path. That is a weak reference, not a counterexample.
* **Theorem 2** (`thm2.py`): the rule's $d$ was best among nearby $d$ for explicit trees at seven size pairs, $N=200$ to $10000$.
  The error times $u^3$ stays near $-0.5$. (The log row $N=10^{40}$ shows $-1283$. That is my 60-digit precision running out.)
* **Theorem 3** (`thm3.py`): all graphs for $n\le600$, no mismatch, least gap $7.1\cdot10^{-7}$ (at $n=178$). Trees near the rule up to $n=20000$ in steps of 37, no mismatch.

## Findings

### Fatal, major, minor
None.

### Optional notes
1. **CONJECTURES.md, item 1 can be upgraded.** See [EXTENSION.md](../extension-three-rows.md). If you accept it, replace item 1 with:
   [Replacement text for the item, now used in [CONJECTURES.md](../CONJECTURES.md).]

   If you do not accept it, the evidence can still read "exact at $7\le n\le12$, by independent double-precision enumeration with 60-digit rescoring
   at $13\le n\le26$, and eventual by Theorem 1".
2. **RESULT.md, "No new Lean formalization or independent referee review has been done."** This is now out of date. Replacement:
   > No new Lean formalization has been done. An AI referee checked the proofs and recomputed the examples
   > ([audit-opus/AUDIT.md](AUDIT.md)). No human referee has reviewed them.
3. **RESULT.md, Theorem 2.** A reader may try the formula at small sizes. At $(m,n)=(24,12)$ an explicit tree scores $31.4972$, above the
   limiting value $31.4210$ at the rule's $d$. This does not contradict the theorem, as $\min(m,n)/N^{3/5}$ is only 1.4 there. A useful extra sentence:
   > The threshold for Theorem 2 has not been evaluated, and the rule can fail at small sizes.
4. **RESULT.md, Theorem 1.** The rule fails below the threshold even where the shape is right: for $m=3$ it misses the best
   path at $n=13,\ldots,22,24,26$ when it uses the unrestricted real optimum. A useful extra sentence after "No search over graph topologies is needed.":
   > Below the threshold the rule can miss the optimum.

## Extension

[EXTENSION.md](../extension-three-rows.md): for $m=3$ and **every** $n\ge7$, every maximizer is the endpoint path. It is unique for $7\le n\le1200$. So
$(3,1000)$ with degrees $(358,292,352)$ is a global winner. The computation covers $n\le1200$ in double precision with
residual checks. Its least margin for the shape is 0.027. It is not interval arithmetic, and nobody else has refereed it.

## Not checked

* The proofs in `base/`. I read the statements used and confirmed that they are used correctly.
* Novelty and the literature search in PRIOR_WORK.md.
* A numerical value for any threshold in Theorems 1 or 2. The quantifier elimination was argued, not run.
* Exhaustive enumeration beyond $n\le60,26,9,5,4$ for $m=2,3,4,5,6$ (for $m=2$, $n\le600$ by the separate program). The annealing used one seed and is heuristic.
* For Theorem 2, optimality over all graphs at moderate sizes beyond short annealing runs up to $(30,30)$. At $(30,30)$ a graph with two extra edges ties the
  best tree to the printed digits, consistent with the author's caveat about cycles at the far end.
* No Lean formalization.

One of my first shell commands was refused by the harness's safety check as a possible file removal. It never ran and contained no removal. I wrote the
programs with the file tool and ran each one directly. Nothing in the audit was left undone because of it.
