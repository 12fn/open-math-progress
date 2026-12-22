# SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *`proof.md` is now [universal-presentations.md](../universal-presentations.md). `EXTENSION.md` is now part of [extensions.md](../extensions.md) and has since been checked by another Claude session. `lean/faithfulness.md` is now [lean/presentations/faithfulness.md](../lean/presentations/faithfulness.md). The programs named here are in [presentations/](presentations). Passages in square brackets shorten the original.*

## Hostile audit: universal simplicial presentations (22 December 2026)

Referee: Claude (Opus). Source: arXiv:1806.02014v3 (4 October 2021) and the 2021 dissertation, both read directly. The answer "no" is right, the classification is right, and the existence and smallest-presentation theorems are right **in the 2020 paper's conventions**. The existence theorem is false in the dissertation's conventions, which matters because the companion result uses those.

## Findings, most serious first

**1. The positive theorems depend on a convention that RESULT.md does not state.** In the 2020 paper a trunk may be the whole code (Definition 1.1 allows σ = ∅), so an output neuron may be always present and ∅ need not map to ∅. Example 4.5 there uses exactly this. The proof of §3 needs it: `H` tests the empty set for every unused pattern. The dissertation changes the definition (Definition 3.1.1, explained in Remark 3.1.2): proper trunks pull back to proper trunks, ∅ is in every code, and ∅ maps to ∅.

Under that rule "drop uniqueness and the answer becomes yes" is **false**. The code {∅, 1, 2, 3, 4, 5, 123, 145} is a counterexample (convention.py, argument in EXTENSION.md). In RESULT.md replace "It shows that **dropping uniqueness alone gives a positive answer for every intersection-complete code**. It then proves a smallest-source result by face count for that weaker property." with:

[Replacement text: the two positive theorems hold in the 2020 paper's conventions, which let an output neuron be always present, and are not claimed in those of the dissertation. The negative answer and the classification hold in both. Applied in README.md.]

In proof.md replace "If uniqueness is dropped, every intersection-complete code has such a presentation." with:

[Replacement text: the same restriction, in one sentence. Applied in universal-presentations.md.]

**2. "Tests containment of a fixed set" hides the constant case.** In RESULT.md, "Why uniqueness fails", replace "each output coordinate of a morphism is either always absent or tests containment of a fixed set" with:

[Replacement text: the tested set may be empty, in which case the coordinate is always present. Applied in README.md.]

In proof.md §3 replace "Unused patterns pass this test vacuously." with:

[Replacement text: coordinates of unused patterns are always present, which is allowed because the whole code is a trunk. Applied in universal-presentations.md.]

**3. Say what happened to the question.** The dissertation neither answers nor repeats Question 7.3. Its nearest successor is Question 7.2.2 (printed p. 161), which asks for a unique *minimal* complex in the minor order and drops both the map and the factorization. RESULT.md mentions 7.2.2 only as out of scope. Add after the quoted question:

[Replacement text: the question does not appear in the dissertation, and Question 7.2.2 there is a different question. Applied in README.md.]

**4. Finite check, small overstatement.** The 244 cases cover full simplices only, which RESULT.md says. It should not be read as testing the classification or §§3–4. Add to that bullet: "It tests only the construction of §1." My recheck.py covers the rest on small cases.

**5. Clean-up before publication.** [Clean-up of references to internal working files. Done.]

## Step-by-step checks

| Step | Result |
|---|---|
| Question 7.3 quoted correctly, p. 22 | yes |
| May an output neuron be always present? | yes in the 2020 paper (Defs 1.1, 1.2, 2.10; Example 4.5); no in the dissertation |
| Must ∅ map to ∅? | no in 2020; yes in the dissertation (Prop. 3.1.3) |
| Does the negative answer depend on either? | no; both lifts use nonempty tests and send ∅ to ∅ |
| Chain: ∅ ≠ A ⊊ B, h is a morphism into Δ, fh = f, h({j}) = ∅ | by hand; correct |
| Same on **every** complex with at most 4 vertices, all trunks tested literally | 314 presentations, 388 choices of j, all give a second lift |
| Classification 1 ⇒ 2 (cone) | by hand; correct in both conventions |
| Classification 2 ⇒ 3 ⇒ 1 | by hand; correct in both conventions |
| Classification by computer | 2,149 presentations (≤ 3 vertices, 3 output neurons) and 2,899 (≤ 4 vertices, 2 output neurons): condition 2 holds exactly for isomorphisms, and both cone lifts exist and are onto otherwise |
| §3, existence without uniqueness | by hand; correct in the 2020 conventions |
| §4, smallest presentation | by hand; correct in the 2020 conventions |
| §§3–4 by computer | 34,559 presentations (≤ 4 vertices, 3 output neurons) onto 121 codes: all lift through K and through L; all 31,847 weakly terminal ones contain L; the 459 with equally many faces are isomorphic to L over C |
| 3^n − 2·2^n + 1 = 2, 12, 50, 180 | yes |
| Author's verify.sh on a scratch copy: 244 cases, 7 rejections, certificate reproduced | passes |
| Lean 4.33.1 replay | passes; axioms propext, Classical.choice, Quot.sound; no sorry, no native_decide |
| Lean statements | faithful to 2020: `Trunk` allows the empty set of neurons and the empty trunk, `Morph` tests all trunks, `Universal` ranges over every finite complex and every onto morphism and does not ask that the lift be onto |
| In Lean: `jeffs_negative`, `classification`, `weak_presentation`. Not in Lean: §1's direct argument and §4 | as RESULT.md says |
| Author files unchanged after the audit (sha256) | yes |

## Publishing both results on one page

There is no mathematical conflict, but **the two use different definitions of code and morphism**, so one set of definitions cannot serve both. Do not write "a morphism is…" once for the page. Suggested shared paragraph:

[The paragraph is now the section "Definitions differ between the parts" of README.md.]

Other shared wording:
- "Rank", "minor" and "PCode" belong to the interval result only. In the second result, say "smallest by number of faces", never "minimal", so nobody takes it for an answer to Question 7.2.2.
- Give the sources separately: Question 7.2.10 is from the dissertation, Question 7.3 from the paper.
- The Lean coverage differs. In the first, the k-block theorem is on paper only. In the second, the smallest-presentation theorem is on paper only.

## Not checked

- Novelty. I did not repeat the literature search.
- The erratum (doi 10.1137/21M1450690) and the journal version. The claim about what the erratum corrects is the author's.
- §4 on larger codes by computer; my runs stop at 4 vertices and 3 output neurons.

New material is in EXTENSION.md, unreviewed. Programs: recheck.py, convention.py.
