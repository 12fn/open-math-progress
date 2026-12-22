# SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *`proof.md` is now [intervals.md](../intervals.md). `EXTENSION.md` is now part of [extensions.md](../extensions.md) and has since been checked by another Claude session. `lean/faithfulness.md` is now [lean/intervals/faithfulness.md](../lean/intervals/faithfulness.md). The programs named here are in [intervals/](intervals). Passages in square brackets shorten the original.*

## Hostile audit: intervals in PCode need not be unimodal (22 December 2026)

Referee: Claude (Opus). Source: Jeffs's 2021 dissertation, PDF downloaded and read directly (§1.3, Ch. 3–4, Question 7.2.10). The mathematics holds. The interval with counts 1, 2, 1, 2, 1 is real, the theorem on k blocks is proved, and the Lean file states and proves the six-word result. One sentence in RESULT.md is false and must be fixed; the rest is wording.

## Findings, most serious first

**1. False sentence in RESULT.md, "The witness".** "The lower triple and its two incident pairs force a unique placement" is wrong. The sets bce, be, ab (even together with b) fit into the upper family in two ways: the identity, and a↔b, c→d, d→e, e→c, which sends them to acd, ac, ab, a. Only the singleton d rules out the second. proof.md argues this correctly. Replace the sentence with:

[Replacement text: the lower triple, its two incident pairs and the singleton d together force a unique placement. Applied in intervals.md.]

**2. Lean scope is slightly oversold.** RESULT.md says "The model uses saturated incidence tables, with a proved realization theorem." `realize` proves that rereading a table's trunks as columns gives an isomorphic *table*. The step from a literal code (a set of subsets of neurons) to a table is prose in lean/faithfulness.md. Replace with:

[Replacement text: Lean models a code by its incidence table, and the translation to sets of codewords is explained in lean/faithfulness.md and is not itself a Lean theorem. Applied in README.md.]

**3. "An independent exhaustive Python check" needs its scope.** check.py hard-codes the endpoints and runs over subfamilies of the upper trunks, which is exhaustive only after the paper's pull-back reduction. Replace with:

[Replacement text: an exhaustive Python check over all trunk families between the two endpoints, using the reduction proved in proof.md, with mutation tests. Applied in README.md.]

The literal version, with no reduction, is now covered by audit-opus/recount.py.

**4. Broken path.** RESULT.md cites **faithfulness.md**. The file is **lean/faithfulness.md**.

**5. Definition 1.3.3.** proof.md says "The full trunk comes from the empty designation." The printed definition only allows nonempty σ, though the dissertation treats the whole code as a (non-proper) trunk elsewhere, e.g. in the proof of Proposition 3.1.3. Nothing depends on this. Replace with:

[Replacement text: the whole code also counts as a trunk, but not as a proper one. Applied in intervals.md.]

**6. The k-block statement.** For k = 1 the sequence is 1, 2, 1, which is unimodal. In "Further paper theorem", after "(1, 2, 1)." add:

[Replacement text: for k ≥ 2 such an interval is not unimodal. Applied in both files.]

**7. Clean-up before publication.** [Clean-up of references to internal working files. Done.]

## Step-by-step checks

| Step | Result |
|---|---|
| Question quoted correctly, p. 163 (PDF page 177) | yes |
| Order: minor = surjective morphism image. "Restrict to a trunk" is absorbed because T ∪ {∅} is already an image (Remark 4.1.2, Prop. 4.1.3) | yes |
| Rank = number of distinct nonempty proper trunks (Cor. 4.5.13) | yes |
| ∅ in every code; morphisms send ∅ to ∅ (Prop. 3.1.3) | used correctly |
| Endpoints: closed, covering, separating, ranks 5 and 9 | by hand and computer |
| Equal-word reduction to pB ⊆ S ⊆ U, both directions | by hand; correct, all row permutations allowed |
| Unique placement, both cases | by hand and computer: only the identity among 120 |
| Table of the seven families | by hand and computer |
| Literal recount (recount.py): all 101 minor classes of the upper code built from the definition, then those above the lower code kept | 1, 2, 1, 2, 1; every member has six words; 8 cover pairs |
| Lemma (rigid rows, private pairs) | by hand; correct |
| Order-ideal theorem and corollary for all k | by hand; correct |
| Rebuild from scratch (peaks.py) by walking down covers | k = 1: 43 words, ranks 82–84; k = 2: 76 words, ranks 148–153; k = 3: 118 words, ranks 232–240; blocks 1, 2, 1 each time |
| 12 random meet-semilattices against ideal counts (peaks.py) | all match |
| Sanity check of my rank and order code (small_ranks.py) | 1, 1, 2, 6, 21 classes at ranks 0–4, matching the dissertation's Figure 4.4 |
| Author's check.py, mutate.py (7 rejections), blocks.py on a scratch copy | pass |
| Lean 4.33.1 replay on a scratch copy | passes; axioms propext, Classical.choice, Quot.sound; no sorry, no native_decide |
| Lean statement | quantifies over codes with any number of words, counts isomorphism classes, takes rank from Cor. 4.5.13 as its definition |
| Author files unchanged after the audit (sha256) | yes |

## Not checked

- Novelty. I did not repeat the literature search.
- The dissertation's grading theorem (Cor. 4.5.13), taken as given, as the author does.
- k ≥ 4 by computer. The proof covers it.
- That the k-block theorem is in Lean. It is not, and RESULT.md says so.

New results found along the way are in EXTENSION.md, unreviewed. The advice on a shared page is in [AUDIT-presentations.md](AUDIT-presentations.md).
