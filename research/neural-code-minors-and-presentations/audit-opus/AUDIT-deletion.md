# SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *`proof.md` and `duplication.md` are now [deletion.md](../deletion.md). `EXTENSION.md` is now part of [extensions.md](../extensions.md) and has since been checked by another Claude session. `lean/faithfulness.md` is now [lean/deletion/faithfulness.md](../lean/deletion/faithfulness.md). The programs named here are in [deletion/](deletion). Passages in square brackets shorten the original. The search for earlier work was finished after this report. It found a 2020 paper on graphs that already implies the first claim; see [PRIOR_WORK.md](../PRIOR_WORK.md).*

## Hostile audit: deleting a neuron can destroy local greatness (22 December 2026)

Referee: Claude (Opus). Sources read directly: arXiv:1806.02014v3 (6 October 2021), Jeffs's 2021 dissertation, Chen–Frick–Shiu arXiv:1803.11516 §5, Barmak §4.1. I could not break any of the four claims. The example is right under both conventions, the duplication theorem is proved, and the Lean files prove what they say. The fixes are about how the headline is worded, one citation gap in the simple homotopy step, and clean-up.

## Findings, most serious first

**1. The headline must say what happens to the conjecture, and must not call the weak reading "literal".** RESULT.md opens with "Yes", which answers its own title, not Conjecture 7.2. It then says "Its literal set image in the quotient satisfies the conjectured closure", as if half the conjecture survived. The text of both sources points to the preservation reading:

- 2020 paper, after Conjecture 7.2: it "posits that the combinatorial notion of collapsibility—like intersection completeness and max-intersection completeness—is in some sense preserved by morphisms."
- 2020 paper, Proposition 5.4 speaks of "the set of convex isomorphism classes", a phrase that needs the property to be isomorphism invariant.
- Dissertation, p. 60: "We will often abuse notation and refer to codes, rather than isomorphism classes, inside PCode. When we are speaking of isomorphism-invariant properties of codes this does not cause any ambiguity."
- Dissertation, Definition 4.1.1 defines "minor" for **codes**, not classes, so Question 7.2.5 ("Do locally great codes form a minor-closed family?") has a plain answer: no.

Replace the opening line of RESULT.md with:

[Replacement text for the headline: the conjecture is false as it is naturally read, and the first half of Question 7.2.5 has the answer no. Applied in README.md.]

Replace the paragraph "Thus the preservation interpretation … Question 7.2.5" with:

[Replacement text: placing locally great codes in PCode assumes that local greatness does not depend on the chosen code, which also fails. Counting a class as soon as some code in it is locally great gives a true statement that says nothing new about collapsibility. Applied in README.md.]

In proof.md, replace "The literal image in the quotient" (section title) with "Classes with at least one locally great code", and in its introduction replace "If instead one takes the **image** of all locally great codes in the class poset, that image **is** a down-set." with:

[Replacement text: "that collection **is** a down-set". Applied in deletion.md.]

**2. The simple homotopy step cites a statement about CW complexes but uses one about simplicial complexes.** Barmak pp. 51–53 defines the simplicial moves, then says "contractible CW-complexes are simple homotopy equivalent to a point", which is about cellular moves. The simplicial form is classical (it goes back to Whitehead) and the step is true, but the appendix's argument needs simplicial moves. It should also say that no dimension bound is used, since readers will think of Andrews–Curtis. In duplication.md replace "Indeed its fundamental group is trivial, hence so is its Whitehead group. See [Barmak …] for the simplicial definition and the Whitehead theorem used here." with:

[Replacement text: a direct simplicial route through derived neighbourhoods, the PL h-cobordism theorem and stellar moves, with no bound on dimensions. Applied in deletion.md.]

**3. "Blowup" needs one clarifying sentence.** In poset topology a similar operation (inflation) forbids two copies of the same vertex in one face and does change the homotopy type. In duplication.md, after "Call the result a **blowup**", add:

[Replacement text: several copies of one vertex may lie in one face, and the homotopy type stays the same. Applied in deletion.md.]

**4. State contractibility of D.** RESULT.md calls D the dunce hat and uses this only through Sage's label. A one-line proof is available. In proof.md, after "The sole gap of $`F`$ has link $`D`$.", add:

[Replacement text: D is contractible because K is D with a cone attached along L, and both K and L are collapsible. Applied in deletion.md.]

**5. Credit Jeffs for the smaller codes.** Only the working notes [not published] say that the [smaller] codes are of a known kind. In RESULT.md, after the example is described, add:

[Replacement text: the 49-word code is an instance of Proposition 5.8 of the paper and the 50-word code of Theorem 4.4.3 of the dissertation. Applied in README.md.]

**6. Wrong path.** RESULT.md cites **faithfulness.md** ("The formalization's scope and definition mapping are in …"). The file is **lean/faithfulness.md**.

**7. Clean-up before publication.** [Clean-up of references to internal working files. Done.]

## Exact definitions in the sources

| Term | 2020 paper (arXiv v3) | 2021 dissertation |
|---|---|---|
| Code | "simply a subset of the Boolean lattice 2^[n]"; ∅ optional ("This is one reason why we allow for codes that do not contain ∅", p. 17) | "a subset of the power set 2^[n]" with "We will adopt the convention that every code contains the empty set as a codeword" (Def. 1.3.1) |
| Trunk | Tk_C(σ) := {c ∈ C : σ ⊆ c}; "a trunk in C if it is empty, or equal to Tk_C(σ) for some σ ⊆ [n]" (Def. 1.1) | same, "for some nonempty σ ⊆ [n]" (Def. 1.3.3) |
| Morphism | "for every trunk T ⊆ D the preimage f⁻¹(T) is a trunk in C" (Def. 1.2) | "for every proper trunk T ⊆ D the preimage f⁻¹(T) is a proper trunk in C" (Def. 3.1.1) |
| PCode | "the set of all isomorphism classes of codes, partially ordered via" images under morphisms **and replacement by a trunk** (Defs 5.1, 5.3) | classes, [D] ≤ [C] when there is a surjective morphism C → D (Defs 4.1.1, 4.3.1, 4.3.2) |
| Local obstruction | at σ ∈ Δ(C) "if σ ∉ C, and Lk_Δ(C)(σ) is not contractible" (Def. 5.6) | at σ ∈ Δ(C) \ C if the link "is non-contractible" (Def. 1.4.1) |
| Locally good / great | no local obstructions / none "of the second kind", i.e. no missing face with a non-collapsible link (Defs 5.6, 5.7) | same (Def. 1.4.1) |
| Reduced | no trivial or redundant neurons (Defs 3.1–3.3) | same (Defs 3.3.1–3.3.3) |

The 2020 paper does count the empty face: Remark 1.7 says "we may refer to the empty set as a local obstruction", and the proof of Proposition 5.8 uses "a local obstruction of the second kind at ∅" for exactly Δ \ {∅}. The published erratum concerns that remark; v3 states the corrected assumption that the ambient space is convex. The dissertation never meets the empty face because ∅ is always a word, and the 63-to-50 example covers that case.

## Checked by hand

| Step | Result |
|---|---|
| Quotations of Conjecture 7.2 (p. 22) and Question 7.2.5 (PDF p. 176, printed 162) | correct; the definition numbers cited in proof.md are correct |
| Three notions of collapse (codimension 1, interval, dissertation's collapse to ∅) agree | yes, by the toggle in proof.md; Chen–Frick–Shiu prove the same in their Appendix B |
| D has no free face: all edges lie in 2 or 3 triangles | yes |
| Marker construction: gaps, links, reducedness | correct |
| **duplication.md**, four collapse rules | correct. Rerooting is legal because postponed vertices and edges are never proper cofaces of a remaining lower face |
| Deletion lemma: map to W, both cases, steps 1–5, survivors A[2] | correct. I checked for each move that the support condition, the occupied indices and all remaining cofaces behave as stated. Step 4 never meets the leftover mixed faces, since {x} is not removed in the collapse of A |
| Subdivision step, both links are cones, both directions | correct; α = single vertex is fine |
| Label construction, both matchings | correct, including the case where the label ∪F is already present |
| Edge cases | {∅} and the void complex are excluded, and a missing face can never have link {∅}, because every facet is a word. A one-point A works. The last vertex of A gives a nonempty survivor |
| Dimension 2 | 2-complexes get no special treatment. Copies raise dimension, and no Andrews–Curtis type bound is assumed |
| "Only if" direction | X[m] collapses to X by removing spare copies, so a collapsible blowup forces X contractible. An acyclic X with nontrivial π₁ can never pass |
| Duplicating neurons is an isomorphism | yes, in both conventions: replace the copy by the original in any defining set |
| New missing faces after duplication | those with a partial block have a cone as link; the others are full blocks over old missing faces, with link the blowup of the old link. One m serves all, since every larger m also works |
| proof.md items 1–3: deletion, added coordinates, morphisms, trunks | correct, including always-present neurons (2020) and the trunk operation of the 2020 order |
| "Every representative great" equals "reduced one great" | correct |
| Locally good is preserved | the 2020 paper (after Conj. 7.2) and the dissertation (p. 161, via good covers and Theorem 4.3.4) both state it. The theorem also gives it directly: contractible X and contractible link of v make X − v contractible. Holds in both conventions |

## Computed with my own code

| Test | Result |
|---|---|
| example.py: complexes rebuilt from the printed facets; collapses found afresh | source 62 words, 64 faces, 2 missing faces, both links collapse; target 49 words, one missing face ∅, link D, no free face |
| Same with the empty word | 63 words with 65 missing faces, all links collapse; 50 words with 50 missing faces, only {marker} fails |
| Deletion: onto, morphism under **both** definitions with every trunk tested; all four codes reduced | yes |
| Isomorphic copy with neuron 1 doubled: both directions morphisms, inverse, locally great | yes, with and without the empty word |
| D cut open along its three triple edges | one disc, boundary word a a a⁻¹ with a the circle 1-2-3: it is the dunce hat |
| duplication_test.py: the lemma's matchings run literally, every pair checked legal when used | 2,416 instances, about 18 million pairs, every case and steps 1–5 exercised; survivors exactly A[2] |
| Same for the blowup-to-subdivision matchings | 222 complexes, 20,901 pairs, survivors exactly the chains |
| Dunce hat, one vertex doubled | collapses for vertex 1; not found for vertices 2–8 |
| Bing's house with two rooms (475 faces, no free face), bing_walk.py | no single doubling found; repeated "double a vertex, then collapse" reaches a point, so a collapsible blowup exists |
| Presentation complex of ⟨a,b : a⁵ = (ab)² = b³⟩ | mod 2, 3, 5, 7 homology of a point; a nontrivial A₅ cocycle survives doubling every vertex, so no blowup is contractible; no collapse found |
| codes_test.py: 1,500 random codes on 3–6 neurons | local goodness kept by all 1,288 random images and 1,020 trunks tried; good and great agree, as they must at this size |
| Author's check.py, mutate.py (8 rejections), search.py on a scratch copy | pass; certificate reproduced exactly |
| Lean 4.33.1 build on a scratch copy | passes in 50 s; axioms propext, Quot.sound; no sorry, no native_decide |
| Author files after the audit (sha256) | unchanged |

**Lean against lean/faithfulness.md.** Faithful. `Great` runs over every missing face including 0. `Collapses` is inductive, so ¬`Great` really rules out all collapse orders. `Morphism` tests all trunks, `Reduced` allows the empty σ, `source_spec` and `target_spec` tie the word lists to the facets. The dissertation's word "proper" is not in the Lean definition; the note says so and gives the correct reason (surjectivity). PCode, the duplication theorem and Claim D are not in Lean, as stated.

## Suggested public statement

[One paragraph with the statements that are now in part C of README.md.]

## Next to the two companion results

The three pages can stand together. Neuron deletion, isomorphism and the example mean the same thing in both conventions. Two points need care.

- Order: the 2020 paper builds "replace by a trunk" into ≤, the dissertation derives it (Proposition 4.1.3). This result covers both. The interval result uses the dissertation's order only.
- The suggested shared paragraph in [AUDIT-presentations.md](AUDIT-presentations.md) still works. Append: "The result on local greatness holds in both. It gives one example without the empty word and one with it."

Do not write "minimal" about the 62- and 49-word codes. Smaller word counts exist (EXTENSION.md).

## Not checked

- Novelty. Web search was unavailable; a few arXiv and Crossref queries found nothing on the duplication theorem, which proves little. Someone who knows simple homotopy theory should be asked whether it is folklore before it is called new.
- The text of the erratum beyond its Crossref abstract, and the journal version of the 2020 paper.
- The h-cobordism and stellar-move theorems, taken from the literature.
- Locally perfect codes, the second half of Question 7.2.5. Nothing here answers it.

New material is in EXTENSION.md, unreviewed.
