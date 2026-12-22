# Referee audit: link signs in homogeneous streams

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Referee: an AI reviewer (Claude), 22 December 2026. Target: README.md, proof.md and the certificates in the parent folder, against Nguyen, Tang, Veprauskas, Wu and Zhou, arXiv:2503.13747v1. The author's files were not edited.

## Verdict: SOUND WITH FIXES

I found no mathematical error. Both counterexamples are correct and meet every hypothesis the authors state. I read every step of the general proofs, and they hold. The must-fix items are to README.md and the opening of PRIOR_WORK.md. README.md leaves out the evidence that the examples are in scope, miscounts the predictions it refutes, does not credit a theorem it uses, and does not say how small one effect is.

There are no fatal issues.

## Would the authors accept the counterexamples?

**Yes, as refutations of the conjectures as worded. No, as a criticism of their theorems or of Table 1.**

| What v1 says (pp. 16-19) | The examples |
|---|---|
| "we suspect that a number of these results may apply to more general homogeneous flow stream networks, as defined in Section 5. Specifically, we make the following conjectures." | The four-patch path 2-0-3-1 with levels 0,0,1,1 satisfies Definitions 5.1 and 5.2. All links run between adjacent levels, both directions are present, and the matrix is irreducible. |
| Downstream rate d+q, upstream rate d; level 0 is most upstream (A3, Section 5) | d=3, q=1, so 4 down and 3 up. The direction is right. |
| Common K; r_i >= 0 and not all zero (A1, A2) | K=1, all rates positive. |
| A sink is a patch with u_i* > K | 1.091 and 1.185, both on the most downstream level, which the authors themselves say consists of sinks. |
| Growth caveat: "if multiple patches are flowing into or out of this level, then this holds when these patches have the same growth rate" | Patches 2 and 3 are the only patches exchanging flow with the modified level. Both have rate 1. The string 0->1 covers the whole level. |
| Drift condition (d/(d+q))^(n-f(i)) > 1/2, with n the maximum level (fourth bullet) | It holds at both levels: the value is 1 on the bottom level and 3/4 on the top. Even the stricter table form d > q/(sqrt2-1) = 2.414q holds. |
| The third bullet is only for k near 0 | The derivative at 0 has the wrong sign. |

What the authors could fairly say in reply:

* They wrote "we suspect" and tested fourteen configurations. None has the 2-2 shape, and none links two patches with different neighbours other than G.3 and G.4, whose drawn graphs are mirror symmetric.
* The three-patch theorems, Theorem 5.4 and Table 1 are untouched. The new proof in fact confirms all fourteen rows, with equality in the B rows when the linked rates tie or in the zero-rate boundary cases.

**Honest framing:** "Three conjectured extensions to general homogeneous streams are false as worded. They hold for every configuration the authors tested, and the missing hypothesis is a symmetry between the linked patches."

Two findings of mine strengthen the case (`scope_checks.py`):

* The authors note that structure 1-2-2 (row G.3) is still a leveled graph if patches 3 and 4 are also joined. On that graph, with every condition in row G.3 met (link 4->5, r4>r5, r2=r3), the prediction fails. With d=8, q=9, r=(1,1,1,9,8), growth rises from 6.2066 to 6.2516 as k goes from 0 to 1. The rise is certified with exact rational eigenvalue bounds. So the failure is one edge away from their own table.
* Failures on the 2-2 path are not rare. With r, d, q uniform on [0,10], the initial sign was wrong in about 30% of samples for the two-way sink link, 8% for the faster-to-slower sink link, and 15% for the growth link. These are floating-point counts from 20,000 samples.

## Must fix (README.md, plus the opening of PRIOR_WORK.md)

**M1. Show that the examples are in scope.** README.md paraphrases the growth caveat and never mentions the drift condition or "we suspect". These are the first three things an author would check. After the three bullets under "The statements tested", replace the paragraph beginning "These are tests of the proposed extensions" with:

> The authors introduce these with "we suspect that a number of these results may apply to more general homogeneous flow stream networks". Their growth caveat reads: "if multiple patches are flowing into or out of this level, then this holds when these patches have the same growth rate". Their fourth bullet adds, for some scenarios, the condition $(d/(d+q))^{n-f(i)}>1/2$, where $n$ is the maximum level and $f(i)$ the level of a linked patch. Our examples use $d=3$, $q=1$ and satisfy all of this: the two patches exchanging flow with the modified level have equal growth rates, and the drift condition holds at both levels, even in the stricter form $d>q/(\sqrt2-1)$ used in Table 1. The examples therefore refute the general conjectures as worded. They do not contradict the authors' three-patch theorems, their Theorem 5.4 or the configurations in Table 1.

**M2. The count is wrong.** The file says "both general predictions" but refutes three: the two-way sink link, the faster-to-slower biomass link and the growth link. Replace the Verdict's first sentence, "Verdict — both general predictions are false.", with:

> **Verdict: three conjectured extensions to general homogeneous streams are false as worded.**

**M3. Credit the persistence of the growth sign.** README.md says "A rank-one perturbation argument gives $\rho'(k)>0$ throughout" with no source. This is Theorem 1 of Hadeler and Thieme, which the source paper quotes as Proposition 3.3 and uses. proof.md credits it; README.md must too. Replace that sentence with:

> By a theorem of [Hadeler and Thieme (2008)](https://doi.org/10.1007/s00285-008-0185-z), which the authors also use, the growth rate under one added directed link is strictly increasing, strictly decreasing or constant in $k$. So $\rho'(k)>0$ at every finite $k\ge0$.

**M4. State the size of the effects.** The table shows only long fractions, so a reader cannot see that the two-way gain is tiny. My exact brackets give M = 4.1090 at k=0, 4.1117 at k=1 and 4.1169 at k=5,000,000 for the two-way link, and 4.1090, 4.0228 and 2.7795 for the directed link. Add after the biomass table:

> The two-way effect is small: the derivative is about $0.0040$ against a total of $4.109$. Even at link rate $5\times10^6$ the total is only $4.117$, a gain of about $0.2\%$. The directed effect is larger: the derivative is about $-0.0462$, and the total falls to about $2.78$ at the same link rate. The two-way example settles a sign. It is not evidence of a large ecological effect.

**M5. The credit paragraph is unreadable to an outsider and does not say how the work was made.** "The supplied scout" means nothing to a reader. Replace "The supplied scout identified the candidate examples and the earlier work. The sign proofs, certificates and formal checks establish the conclusions independently of its numerical code." with:

> The conjectures, the model and the Table 1 configurations are due to Nguyen, Tang, Veprauskas, Wu and Zhou. The candidate examples, proofs and checkers were produced by AI systems. An earlier AI search found the two examples numerically, and the exact checks here do not use its code. The proofs have had an AI review but no human expert review.

(Change the last sentence if a human has reviewed them.)

PRIOR_WORK.md has the same problem. Replace its first two sentences, from "The supplied shortlist" to "belongs to that work.", with:

> An earlier AI-assisted search in this project found both candidate examples, the derivative test, the first eigenvalue brackets and the common-neighbour distinction, and made the first literature search.

## Optional

**O1. Say that the source half also fails.** The second sentence of bullet 2 predicts that linking two sources increases biomass. Proof section 4 shows this fails for every top pair with unequal neighbour sets, but README.md is silent, so a reader may think it survives. I checked an explicit example on the same graph with d=3, q=1. Add to "What survives":

> The companion prediction, that linking two sources increases biomass, fails in the same way on the top level. On the same graph, the equilibrium $(7850,8301,10112,10751)/10000$ with growth rates $(844/6751,\ 3170000/4701133,\ 11875/1264,\ 980000/8074001)$ has two top sources, and linking them both ways gives $M'(0)\approx-0.0212$.

**O2. Plainer criteria.** Replace the two bullets under "What survives" with:

> * **Biomass.** Take two patches on the most downstream level. The two-way prediction holds for every choice of positive growth rates exactly when the two patches have the same neighbours. The same is true of the initial faster-to-slower prediction. When they do share neighbours, a link from the faster to the slower raises biomass to a single peak and then lowers it. This covers B.1, B.2, B.5 and B.7. The matching statement for the most upstream level, under the authors' drift condition, covers B.3, B.4, B.6 and B.8. Biomass is unchanged by a two-way link if the linked rates are equal, and in the zero-rate boundary cases in proof §3.
> * **Growth.** Fix a set of patches on one level and all rates outside it. Remove the other patches algebraically, leaving a small matrix on the chosen set. Every link from a faster to a slower patch in the set lowers growth, whatever the rates on the set, exactly when that matrix has equal diagonal entries and equal off-diagonal entries. This holds for all of G.1–G.6. Equal rates on the neighbouring level are not enough.

**O3. State the limit of the biomass criterion.** It covers only the top and bottom levels. Add: "Pairs on intermediate levels are not classified."

**O4. "Independent".** The checkers and proofs come from the same AI run. In "Both counterexamples have Lean 4.33.1 proofs in explicit coordinates and independent exact checks", replace "independent" with "separate".

**O5. Context in PRIOR_WORK.md.** That dispersal can raise or lower total equilibrium population is well known. Add: "Dispersal is already known to raise or lower total equilibrium population in logistic patch models. See Arditi, Lobry and Sari (Theoretical Population Biology, 2018) and [Elbetch, Benzekri, Massart and Sari](https://arxiv.org/abs/2103.13144). Those works vary migration strength, not a same-level link in a stream." I have seen only a summary of the first, and skimmed the start and conjecture of the second, so read them before citing.

**O6. Reused letters in proof.md.** Section 7 uses S for a limiting density and P, Q, A, B for scalars; earlier they are a vertex set, a profile and matrices. Rename them in section 7.

**O7. Lean model link.** `Growth.characteristic` has the rates folded into a hand-expanded matrix, and `Biomass.F` is written coordinate by coordinate. I proved in Lean that both equal the matrix model (`BiomassX.lean`, `GrowthX.lean`). Copying those three short lemmas into the project would close the gap that faithfulness.md covers in prose.

## What I checked

**Source.** I read the TeX and PDF of v1. The three quotations, the B.1 row and the page and equation numbers (2.1)-(2.3), Definitions 5.1-5.2, Theorem 5.4, Figure 5, Table 1 are right. arXiv lists only v1.

**Proof, step by step.**

* Section 1. Existence, uniqueness with some zero rates, s(J)<0 and formula (1) are right. Formula (2) follows: the terms in t' cancel exactly.
* Section 2, "every finite k >= 0", directed link. (2) makes M'/t^2 nonincreasing and t = x_2 never vanishes, so a negative start stays negative. Correct.
* Section 7, symmetric link. Monotonicity runs the wrong way for a positive start, so the proof needs a positive sign along some sequence k -> infinity. The limiting three-patch system, the box, the elimination and the inequality PB > QA are all right, as is the step to v_2 > v_3. Correct.
* Section 5. The characteristic polynomial, the initial sign and the closed-and-open argument for persistence are right.
* Section 3, twins. The common right-hand sides, root ordering and factorisations (99) and (102) are right, including the zero-rate cases. Only the symmetric case needs X and Y to stay on one side of 1, and that is proved.
* Section 3, unique positive maximiser. The two first-crossing arguments (X=Y, and Y=1 with X<1) are right. The averaging step works because the twins have the same external rates. X -> 0 with Y > 1 forces a negative sign eventually, and strictness in (2) gives exactly one peak.
* Section 4, necessity. Expansions (4) and (5) are right. The delicate case is equal degrees with different neighbours; the identity (y-1)[D_p+s(2y-1)] = C_p-D_p+s(y-1)^2 rules out the cancellation as claimed. The sign bookkeeping is right on both levels.
* Section 6. The criterion is right in both directions. Prescribing the Perron vector gives necessity. Backward comparison of the left eigenvector gives sufficiency, including when some D_l is negative.
* Table rows. B.1-B.8 follow from section 3, with the stated ties. G.1, G.2, G.5 and G.6 follow from a common parent, and G.3 and G.4 from the arm swap. I redid each by hand.

**My own code, sharing nothing with the author's.**

* `exact_counterexamples.py` uses exact rationals and the standard library only. It reproduces all the hypotheses, both derivative fractions and both root brackets. It certifies strict monotonicity of biomass and growth between successive rates on a 40-point grid from k=0 to 5,000,000. Biomass is bracketed by scaled sub- and super-solutions, growth by Collatz-Wielandt bounds; neither method appears in the author's checker.
* `random_tests.py` uses 60-digit arithmetic (50 digits for growth) and three seeds, with growth rates spread over about six decades and link rates over up to eight, near-ties, zero rates and drift close to the threshold. Per seed it runs 150 level-bound tests, 1,000 twin-sign tests, 120 unique-maximum scans over 65 link rates, 480 constructed failures for unequal neighbours, 1,300 to 1,500 ordered strings, 28 to 40 searches for a violation where the growth criterion fails, and 120 samples of each of the fourteen rows. There were no violations of any claim, and every predicted failure was found.
* Early versions of my script raised false alarms on formula (2), and one crashed on a tolerance bug of mine. The alarms came from cases with some zero growth rates, where both sides of (2) are zero and only finite-difference roundoff (about 1e-45) was left. At 110 digits it shrank to 0 and 1e-111. The test now allows for this noise and logs each such case, 4 to 6 per seed.

**Author's checks.** `check.sh` passes in a copy (`author_check.log`), including all corrupted certificates being rejected.

**Lean.** Both files compile in a copy with Lean 4.33.1. There is no sorry, admit, native_decide or added axiom; the axioms are propext, Classical.choice and Quot.sound. The statements match README.md: biomass comparisons with existence and uniqueness for 0 < k <= 1/1000, and the growth comparison between k=0 and k=1 over complex eigenvalues. README.md correctly says that Lean does not cover the derivative values, the "every k" claims or the general theorems.

## What I could not check

* **The published journal version** (J. Math. Biol. 92:47, 9 March 2026). Springer serves only the abstract, which still says "conjectures for more general stream networks of n patches". If the wording was narrowed in print, the result refutes only v1. Someone with access should read its discussion section before anything is sent out.
* **Citing papers.** OpenAlex and Semantic Scholar both returned 429. I did not retry. An arXiv listing for "stream networks" with biomass showed only the source and the two related papers already cited; a short web search found no earlier resolution. Novelty stays unconfirmed, as README.md says.
* **Hadeler and Thieme's full text.** I confirmed title and DOI and relied on the statement of their Theorem 1 in the source paper.
* I did not repeat the author's searches of deposit sites and AI-math sites.
* The general theorems have paper proofs only. My numerical tests support them but do not prove them.
* The authors' simulation code and data, which I did not look for.
