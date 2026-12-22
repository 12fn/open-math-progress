# Hostile referee report: "Almost all trees have ABC below ABS"

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

22 December 2026. Files audited: README.md, proof.md, PRIOR_WORK.md, NOTES.md, CONJECTURES.md, ESCALATION.md, all checkers and lean/. No author file was changed.

## Verdict: SOUND WITH FIXES

The mathematics holds. No fatal issue was found in Theorems 1 to 4, in the interval arithmetic or in the Lean file. Every constant was reproduced by a different method. One fix is required and it concerns credit. The text never says that convergence of Theta/n to a constant is a routine consequence of known theorems, and it does not cite the literature that shows this. For the headline limit the new input is the sign of the constant.

| # | Class | Issue |
|---|---|---|
| F1 | must fix | The routine part of Theorem 1 is not identified as routine (README.md, proof.md section 2) |
| F2 | must fix | PRIOR_WORK.md omits the additive-functional and local-limit literature, and understates what Li and Li already did |
| O1 | optional | README.md line 28 can be read as importing Li-Li Corollary 4, which proof.md proves instead |
| O2 | optional | Theorem 3 should warn that its asymptotic is far off at moderate n |
| O3 | optional | The Lean summary could say that no tree object appears |

Fatal: none.

## Required fixes

### F1. Say which part of the main limit is routine

README.md line 28 says:

> Sections 3–5 prove the needed result independently, including its constants.

proof.md line 31 presents Li and Li only as a source for fixed pairs:

> explicitly count edges of each **fixed unordered** type \((i,j)\) in UA. Corollary 4 asserts convergence in probability after division by \(n\)

Neither file says that the whole sum was already handled this way. Li and Li (arXiv 1003.4810, Section 3) pass from fixed pairs to the full sum by truncation. Their Theorem 5 states, for the Randic index of almost all trees, (lambda-eps)n < R(T_n) < (lambda+eps)n. Corollary 6 does the same for the general Randic index with every alpha<0. The same truncation works for any bounded edge weight, so it covers ABC-ABS.

There is also a route that avoids the Li-Li proof the author criticizes. I read the statements of these theorems.

* Stufler, arXiv 1412.6333, Theorem 1.2: a uniform unlabelled unrooted tree with vertex degrees in a fixed set converges in the Benjamini-Schramm sense, in total variation on o(sqrt n) neighbourhoods. Since |f|<=1 and the mean degree tends to 2, E Theta/n converges to a constant.
* Same paper, Theorem 1.3: the unrooted tree is within exponentially small total variation of a large Polya tree with a tree of stochastically bounded size attached at the root. It is stated there as a tool for transferring properties, including degree distributions and subtree counts.
* Olsson and Wagner, arXiv 2211.12801, Theorem 3 and Section 5: a central limit theorem for log|Aut| of rooted and unrooted Polya trees. The unrooted case uses exactly that transfer.
* Ralaivaosaona, Sileikis and Wagner, arXiv 1810.00467, Theorem 1: a central limit theorem for almost local additive functionals of conditioned Galton-Watson trees. It extends Janson's theorem for local functionals and is the relevant framework for the labelled models.

A specialist will therefore regard "Theta/n tends to a constant" as expected. The text should say so before a reader does.

**Exact text for README.md**, as a new paragraph after line 8:

> That Θ/n converges in probability to some constant is a routine consequence of known methods. Li and Li pass from fixed degree pairs to a full edge sum by truncation in their Theorem 5, and local limits and transfer theorems for unrooted trees (Stufler) with central limit theorems for additive tree functionals (Janson; Wagner; Ralaivaosaona, Šileikis and Wagner; Olsson and Wagner) point the same way. What decides the question is the sign of that constant, which we certify. The new content is the certified constants, the exponential rate, the sharp exceptional count for chemical trees and the transition between caps 29 and 30.

**Exact text for proof.md**, as a new paragraph at the end of the first paragraph of Section 2 (line 31):

> Li and Li also pass from fixed pairs to a full edge sum. Their Section 3 truncates the Randić sum and obtains a linear law of large numbers (Theorem 5, and Corollary 6 for every negative exponent). The same truncation applies to any bounded edge weight. Independently of their proof, Stufler ([arXiv:1412.6333](https://arxiv.org/abs/1412.6333), Theorems 1.2 and 1.3) proves local convergence of uniform unlabelled unrooted trees with restricted degrees and a coupling with a large Pólya tree. Central limit theorems for additive functionals are known for conditioned Galton–Watson trees ([Ralaivaosaona, Šileikis and Wagner](https://arxiv.org/abs/1810.00467), extending Janson) and, for the automorphism count, for rooted and unrooted Pólya trees ([Olsson and Wagner](https://arxiv.org/abs/2211.12801)). Thus the existence of μ and a law of large numbers are not claimed as new. We give a self-contained proof because we need explicit constants, uniform exponential tails and all four models at once.

### F2. Add the missing literature to PRIOR_WORK.md

Line 9 says only:

> state the fixed double-star result and apply it to Randić indices.

A search of the author's files for Janson, Stufler, Wagner, Aldous, Otter, Robinson, Schwenk and Gittenberger finds nothing.

**Replace that sentence with:**

> state the fixed double-star result and, by truncating the edge sum, deduce a linear law of large numbers for the Randić index (Theorem 5) and the general Randić index with negative exponent (Corollary 6). The same argument gives a limiting constant for any bounded edge weight, including ABC−ABS, but they do not consider ABC or ABS or the sign of such a constant.

**Add a bullet:**

> * Background on random trees that already implies or strongly suggests a law of large numbers here: [Stufler](https://arxiv.org/abs/1412.6333) on local limits of unlabelled unrooted trees and their approximation by Pólya trees; [Ralaivaosaona, Šileikis and Wagner](https://arxiv.org/abs/1810.00467) on almost local additive functionals, extending Janson; [Wagner](https://dmtcs.episciences.org/2984/pdf) on additive functionals of random labelled trees with small toll functions; and [Olsson and Wagner](https://arxiv.org/abs/2211.12801) on automorphisms of rooted and unrooted Pólya trees. Degree distributions of free trees go back to Robinson and Schwenk (1975) and Drmota and Gittenberger (1999). We claim no novelty for the existence of the limiting constant.

The last sentence about degree distributions relies on Li and Li's bibliography. I did not open those two papers.

## Optional improvements

**O1.** README.md line 28: "The precise concentration statement of Li and Li, Corollary 4 is used in §5". proof.md proves that statement and says "there is no reliance on the questionable lemma application". Suggested: "Section 5 uses the statement of Li and Li, Corollary 4, for a fixed finite collection of degree pairs. We prove that statement here and do not import it."

**O2.** README.md line 40 and Theorem 3. The asymptotic is correct but it sets in slowly. From my exact generating function, A_n/(K n^17) is

| n | 100 | 300 | 1200 |
|---|---|---|---|
| unlabelled | 0.039 | 0.80 | 1.37 |
| labelled | 1660 | 633 | 95 |

Suggested: "The error term is large at moderate orders. In the labelled case the ratio to the leading term is still about 95 at n=1200."

**O3.** README.md line 45: "Lean verifies a conditional sign theorem." This is fair. Suggested addition: "No tree is defined in Lean. The recurrences, the critical bounds and the mean-square concentration enter as hypotheses."

## What was checked

### Source question and definitions
* The MATCH 91 p. 738 and MATCH 92 p. 305 (Problem 7) quotations match the papers word for word. The arXiv version has the same sentence.
* The definitions of ABC, ABS, Theta, T_n and t_n match. The sign is right: t_n counts trees with ABC-ABS<0.
* Trees are counted up to isomorphism. My brute force gives 1, 6, 31, 134, 564 trees with Theta<0 at n=11..15 and none for n=3..10, which is the paper's census.

### Theorem 1
Line by line, no error was found in: the dissymmetry identity (1), including the symmetric-edge term and its equivariance; identity (2) and the cancellation of the first square-root term; the nonzero 3/2 coefficient; analyticity in l^1 for infinitely many degrees; absence of other boundary singularities, uniformly near s=0; coefficient transfer, the quasi-power CLT and Berry-Esseen; nondegeneracy of the variance.

In verify.py I checked rounding directions, the degree tail, the Polya truncation, the radius and height brackets, the radical boxes, the downward recursion and the denominators. Dropped terms are always nonnegative, because of the shifted scores 1+f and 1-f, so truncation errs in the safe direction.

Constants from independent methods:

| Model | Claimed interval | Mine | Method |
|---|---|---|---|
| UA | (-0.02067708147, -0.02067708145) | -0.020677081457 | exact finite-n recursion, extrapolated |
| U4 | (-0.01907920691, -0.01907920689) | -0.0190792068995 | finite-n recursion, and separately the derivative of log rho(s) |
| LA | (-0.02054577993, -0.02054577991) | -0.02054577991892 | closed series sum f(i,j)e^-2/((i-2)!(j-1)!), exact finite-n count, and rho'(s) |
| L4 | (-0.01910354215, -0.01910354213) | -0.01910354213985 | closed form and rho'(s) |

The finite-n recursion agrees with brute force for n<=16. The variance slopes are positive in all four models, between about 3.7e-4 and 6.0e-4. My values are high-precision numerics, not interval proofs. The proof of the intervals is verify.py.

For UA the derivative method was run only with caps 10 and 13. It gives -0.0206773649 and -0.0206771978, approaching the claimed value from below.

### Theorem 2
The joining rule, the multiplicity bound 2 binom(n-1,b-1), existence of the pressure, the tilting argument, p(t)>0 and 0<I<log(1/rho) are all correct. In 3000 random joins the largest score change per join was 0.417, against the bound of 5 used. The rate is not evaluated numerically and the author says so.

### Theorem 3
Confirmed exactly.
* I built the generating function of all chemical trees with Theta>=0 without using the author's inequality (8). It matches brute force for every n=3..18: 1, 2, 3, 5, 9, 18, 35, 75, 159, 354, 795, 1817, 4148, 9462, 21327, 47534, and also the labelled weights.
* At most 18 length variables occur. There is one top class, with 50 fixed vertices and score 0.0036167. The leading constant divided by the claimed K is exactly 1 in both cases.
* The skeleton count is 98 shapes with total weight 2431/256 = 17!/(10! 8! 2^8).
* Ties count as exceptions (Theta>=0). No exact tie occurs among the exceptional states and the smallest nonzero |score| is 1.4e-5. The strict version has the same constant, as claimed.

### Theorem 4
Confirmed.
* At cap 29 a potential exists exactly for c in [0.202339032, 0.202469664]. The author's 0.20235 is inside.
* At cap 30 the window is empty: the lower end 0.202510874 exceeds 0.202469664. The gain is 4.12e-5, against the claimed 4e-5.
* Slopes at caps 3, 4, 5, 6, 10, 29, 30 are negative in the labelled model. The argument for all larger caps and for the unlabelled model was checked by reading.
* The appendix inequalities hold. The minima are 0.0148501 at (3,3) and 0.047123 at i=3.

### Lean
* Main.lean compiles in a replay on a copy. Axioms: propext, Classical.choice, Quot.sound. There is no sorry, native_decide or added axiom.
* **Proved:** the bound localMass>1.218 from the recurrences, hence mu<0, hence the negative proportion tends to 1.
* **Assumed:** the structure Critical (rows, recurrence, P(rho)=1, rho>=0.33832), Q<=1.218, localMass<=(1-mu)Q and convergence of the empirical mean square to zero.
* **Not vacuous.** At the true critical values every numerical hypothesis holds: rho=0.3383218569, Q=1.2160046, localMass=1.2186665, (1-mu)Q=1.2411480. The recurrence and first-term bounds were checked for finitely many powers. The concentration hypothesis is what Theorem 1 supplies.
* "Conditional sign theorem" is a fair description, and lean/faithfulness.md is accurate.

### Criticism of Li and Li
Accurate for the arXiv text. Their Lemma 1 requires nonnegative Taylor coefficients, while (13) subtracts a square. The index slip before (12) is real. The author rightly limits both remarks to that version.

### Replay
All author checks and mutation tests pass on a copy.

## Not checked

* Lists of citing papers. Semantic Scholar and OpenAlex both refused requests (rate limits). One web search and the arXiv listing for "atom-bond sum-connectivity" showed no earlier answer. Priority remains uncertain, as the author says.
* The journal version of Li and Li.
* Janson's original paper, and the papers of Robinson-Schwenk and Drmota-Gittenberger. Take their exact statements from the originals before citing theorem numbers.
* The search counts and archive scans reported in PRIOR_WORK.md.

## Scripts (all in audit-opus/)

| File | Purpose |
|---|---|
| a1_brute.py | brute force over free trees, census and exceptional counts |
| a2_finite_n.py | exact finite-n means, unlabelled |
| a3_rho_derivative.py | slopes from the marked critical system |
| a4_labelled.py | labelled closed forms and finite-n counts |
| b1_thm3.py, b2_brute4.py, b3_skeleton.py | Theorem 3 |
| c1_thm4.py, c2_thm2.py | Theorems 4 and 2 |
| d1_lean_hyp.py | true values against the Lean hypotheses |
| replay/, replay.log | author checks on a copy |
