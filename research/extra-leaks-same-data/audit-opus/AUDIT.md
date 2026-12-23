SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Hostile second reading of the proofs in this folder by an AI system (Claude), 23 Dec 2026. No error was found in Theorems A, B or C, or in the proofs of Conjectures 5.7 and 10.1. One claim about the source paper is too strong (fix 1). One side statement is false as written (fix 2). The rest are missing qualifiers and citations.

## Reading under which the claims hold

- The coefficient map is that of the 2022 paper: "the vector of all nonzero and nonmonic coefficient functions" of equation (5), taken as it stands and **not** divided by common factors.
- "Identifiable" means generic local identifiability.
- "Scaling reparametrization" means the 2014 definition with f_i = 1 on all of In ∪ Out. The 2014 paper covers only one compartment that is both input and output, and requires f_1 = 1 there. The 2022 paper does not restate the definition for the general case. The extension is the natural one, but it is a reading.
- Other readings:
  - *Coefficients reduced by a gcd.* Theorem A survives, because the rescaling preserves each coefficient and so any function of them. Theorem B, Parts 2 and 3, and Theorem C are statements about the unreduced map only.
  - *Outputs that no input reaches.* The paper's Theorem 2.9 assumes some input reaches the output. The proof also lists det(sI − A_H) when none does. Theorems A, B and C passed the checks with these rows kept and with them dropped.

## Required fixes

**1. The "correction" of the paper's remark is overclaimed** (`proof.md`, last paragraph of Section 5; `RESULT.md`, item 4).

The paper says of the models in Corollary 5.11 that they "will not have an identifiable scaling reparametrization since these models do not necessarily have every parameter appearing in a cycle or path from input to output". The claim calls this "wrong under the 2014 definition". That depends on the coefficient map. The 2014 paper divides the input-output equation by common factors. In Example 5.3 the factor (s − a_33) then cancels, the dimension drops from 4 to 3, and a_33 is not identifiable, so the remark is not contradicted. With the 2022 paper's unreduced map the counterexample is right, and that paper's own Example 5.3 lists a_33 as identifiable.

Replace the whole paragraph in `proof.md` that begins "**A remark in the source needs a correction.**" with:

> **On a remark in the source.** After Conjecture 10.1 the paper says that models of maximal dimension that are output connectable but not strongly input-output connected "will not have an identifiable scaling reparametrization". This depends on the reading. Take the 2022 paper's coefficient map (equation (5), not divided by common factors) and the 2014 notion of scaling, extended by requiring f = 1 on In ∪ Out. Then Theorem C gives an identifiable scaling reparametrization for every full-leak model of maximal dimension, and the remark does not hold. Example 5.3 (edges 1→2 and 3→2, In = {1}, Out = {2}) shows it: put X_3 = a_23 x_3. The system becomes X_1' = a_11 X_1 + u_1, X_2' = a_21 X_1 + a_22 X_2 + X_3, X_3' = a_33 X_3, and a_11, a_22, a_33, a_21 are the functions the paper lists as identifiable. If the input-output equation is first divided by common factors, as in the 2014 paper, the factor s − a_33 cancels, a_33 is no longer identifiable, and the remark is not contradicted. The authors may have had such a notion in mind.

Replace item 4 of `RESULT.md` with:

> 4. **Theorem C.** Conjecture 10.1 of the same paper holds, with scalings required to fix every input and output compartment: under its hypotheses, an identifiable scaling reparametrization exists exactly for identifiable path/cycle models. The equivalence with maximal dimension needs only that each compartment can reach In ∪ Out. A remark after that conjecture says otherwise for some models that are not strongly input-output connected. It does not hold for the paper's own coefficient map (its Example 5.3 shows this), but it is not contradicted if input-output equations are first divided by common factors.

**2. "The smallest example" is false in the stated generality** (`proof.md`, last paragraph of Section 4; `CONJECTURES.md`, question 1).

With no edges, V = {1, 2}, In = {1}, Out = {2}, L = {2}, both dimensions are 1, the maximum is 2, and (H) fails for X = {1}. (If outputs that no input reaches are dropped, both dimensions are 0 and the example still stands.) Among models with one output that every compartment can reach, the stated example is a smallest one; L = {2} works as well.

In `proof.md` replace "The smallest example has edges 1→2 and 2→1" with:

> A smallest example with one output that every compartment can reach has edges 1→2 and 2→1

In `CONJECTURES.md` replace "Smallest example: edges" with:

> A smallest example with one output that every compartment can reach: edges

**3. Say which numbering is used** (`proof.md`, header). arXiv v2 numbers the Section 2 results differently. Replace 'Numbers such as "Theorem 2.9" refer to that paper.' with:

> Numbers refer to the journal version. In arXiv version 2 the results cited here as Theorem 2.9, Definition 2.11 and Propositions 2.13 and 2.17 are numbered 2.8, 2.10, 2.11 and 2.15. Sections 3 to 10 are numbered alike.

**4. State the scaling definition as a reading** (`proof.md`, Section 5, "Definitions"). After "f_i = 1 on T." insert:

> (The 2014 paper treats In = Out = {1} and asks for f_1 = 1, so that input and output stay intact. Requiring f_i = 1 on all inputs and outputs is our extension; the 2022 paper does not spell one out.)

**5. Example 3.21: give the roles and cover both graphs** (`proof.md`, Section 4). The text gives only T = {1, 2}. The input and output matter: with them swapped the full model has dimension 3, not the maximal 7, and Part 3 says no two-leak model is identifiable. Replace "There T = {1, 2} and the edges are" with:

> There In = {1}, Out = {2} and the edges of the first graph are

and replace "This is the list in the paper." with:

> This is the list in the paper. For the second graph there (edges 1→2, 3→1, 4→1, 1→3, 2→4) condition (H) holds for {1,2}, {1,4}, {2,3}, {3,4} and fails for {1,3} and {2,4}, again as in the paper. Both full models have the maximal dimension 7.

**6. Relate Theorem A, Part 2, to work on indistinguishability** (`RESULT.md`, "Prior work"). c(S₊) = c(Λ_L⁺) is exactly indistinguishability in the sense of Bortner and Meshkat, arXiv:2309.10861, Definition 3.2 and Remark 3.3, over positive rates. That paper is listed only as "searched by keyword". Its Theorem 4.2 moves a single leak along a path model, and those leak sets do not contain In ∪ Out, so it neither contains nor is contained in Theorem A. Add:

> - Theorem A, Part 2, is an indistinguishability statement in the sense of Bortner and Meshkat, *Graph-based sufficient conditions for indistinguishability of linear compartmental models*, SIAM J. Appl. Dyn. Syst. 2024, [arXiv:2309.10861](https://arxiv.org/abs/2309.10861) (Remark 3.3: equal images of the coefficient maps), here over positive rates. Their Theorem 4.2 moves one leak along a path; its leak sets do not contain In ∪ Out, so the two results are different. Older work on indistinguishability was not read: Vajda, Godfrey and Rabitz 1989 (doi:10.1016/0025-5564(89)90024-2), Chapman and Godfrey 1989 (doi:10.1016/0025-5564(89)90056-4), Godfrey and Chapman 1990 (doi:10.1016/0378-4754(90)90185-l), Zhang, Collins and King 1991 (doi:10.1016/0025-5564(91)90092-w).
> - Lemma 1 is standard M-matrix theory. No novelty is claimed for it.

## Optional

- Section 3, "Remark (fibres)", last sentence: insert "up to birational equivalence" after "is".
- Also worth citing for the torus view: Baaijens and Draisma 2016, doi:10.1137/15m1038013 (existence confirmed in Crossref, text not read).
- From memory, not looked up: a positive diagonal similarity that turns a stable nonnegative system into a compartmental one is textbook material in positive-systems theory. This supports the claim's own caution that Part 2 may be known in some form.

## What was checked

- **Fidelity.** Conjectures 5.7 and 10.1, their hypotheses, Definition 3.4, Theorem 2.9 and Corollary 5.11 were compared with arXiv v2 and the open journal text. Quoted correctly. The rescaling fixes every coefficient separately, so no normalisation is hidden.
- **Section 2, Lemma 1, Theorem A.** Every step by hand. C never meets L, since each vertex reaches itself. Edges from C stay in C, so c ignores those columns. Both inclusions in Part 2 are correct, including the strict positivity of 1 − d and the ε step.
- **Theorem B.** Hall's theorem in both directions, the choice of a minimal X, the union-of-subspaces step, the dimension count and Part 3 are correct.
- **Theorem C.** The rank bound, the monomial scaling along paths, the kernel argument, the circulation argument and the match of (d) with Definition 3.4 are correct.
- **Own rank program**, `code/ref_ranks.py`, written from equation (5) with no code from the claim. Ranks are taken at random points modulo 2³¹ − 1, so this is evidence, not proof. No violation in any run:

| Run | Theorem A tests (non-maximal, Conj. 5.7 hypotheses) | B1 tests (T not inside L) | B2 tests ((H) false) | C, b⇔c / c⇔d |
|---|---|---|---|---|
| n = 1, all | 2 (0) | 2 (0) | 4 (2) | 2 / 2 |
| n = 2, all | 84 (4) | 84 (8) | 152 (102) | 60 / 24 |
| n = 3, all | 9,728 (1,302) | 11,960 (3,240) | 21,496 (16,451) | 5,216 / 1,548 |
| n = 4, 1,500 random (seed 5) | 5,877 (2,426) | 9,624 (4,909) | 1,904 (1,177) | 1,019 / 652 |
| n = 4, 15,000 random (seed 7) | 59,131 (24,650) | 97,942 (50,181) | 17,552 (10,237) | 10,308 / 6,581 |
| n = 5, 600 random (seed 8) | 1,891 (583) | 1,843 (642) | 182 (68) | 336 / 167 |

  For n ≤ 3 each model is counted under both conventions for outputs that no input reaches.
- **Exact check**, `code/exact_checks.py`: both inclusions of Theorem A, Part 2, in rational arithmetic on 250 random models with 2 to 5 compartments, 82 of them with C nonempty. No failure. It also confirms, by ranks at a random integer point, both graphs of Example 3.21 and the dimensions quoted in fixes 1, 2 and 5.
- **The author's scripts** were rerun from a copy. All five commands under "Reproduce" finish without failure, and the n = 4 counts match the table in `proof.md`.

## What was not checked

- Whether the results are new. The 1970s to 1990s compartmental literature, the works named in fix 6 other than arXiv:2309.10861, and Baaijens and Draisma were not read. arXiv:2309.10861 was read in part (introduction, definitions, geometric rules, Theorem 4.2).
- Semantic Scholar asked for a slowdown and the arXiv search interface was off limits, so neither was searched. OpenAlex, GitHub, zbMATH and MathSciNet were not used.
- The random 5 and 6 compartment run in the claim's table was not repeated. The working files were not audited line by line.
- The proof was not formalised, and no human has read it.
