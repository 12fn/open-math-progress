# Three questions by R. Amzi Jeffs on neural codes, all answered no

> **Checking status (22 December 2026): AI-generated, checked by two separate AI referees, no human review.** The proofs were written by an AI agent (OpenAI GPT-6.3 Astra, via Codex). Separate sessions of Anthropic Claude refereed them, one for each part. Every report ended "sound with fixes", and the fixes are applied. Parts of the results are also proved in Lean, as listed [below](#what-lean-proves-and-what-it-does-not). The additions in [extensions.md](extensions.md) were found by the referees and checked by another Claude session. **Re-checked on our other machine by a separate AI session** of the same vendor's model, which reviewed all parts and the additions before seeing the earlier reports, with its own programs. It found no error in the proofs and asked for corrections of wording, which have been applied. It did not compare the quotations with the sources.

**A neural code is a list of the groups of nerve cells that can be active together. We answer three questions about how such codes sit inside each other.** First, count the codes of each size between a small code and a large one. The counts can go up, down and up again, as often as you like. Second, no code except the trivial cases has one best presentation by a simplicial complex, through which every other passes in exactly one way. Third, a code can pass a certain strong test for local obstructions to convexity and fail it after one cell is deleted. The last statement refutes a conjecture as it is naturally read. The refutation also follows from a 2020 paper on graphs, which does not mention neural codes; see [Credit](#credit).

**Links:** [proof for intervals](intervals.md) · [proof for presentations](universal-presentations.md) · [proof for deletion](deletion.md) · [additions](extensions.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · Lean scope for [intervals](lean/intervals/faithfulness.md), [presentations](lean/presentations/faithfulness.md) and [deletion](lean/deletion/faithfulness.md) · referee reports on [intervals](audit-opus/AUDIT-intervals.md), [presentations](audit-opus/AUDIT-presentations.md) and [deletion](audit-opus/AUDIT-deletion.md)

## In plain words

Some nerve cells in the brain of a rat fire only while the animal is in one part of its surroundings. They are called *place cells* and were found by [O'Keefe and Dostrovsky in 1971](https://doi.org/10.1016/0006-8993%2871%2990358-1). Suppose cells 1 and 2 have overlapping regions and cell 3 has a region far away. As the animal walks around we may see cell 1 alone, 1 and 2 together, 2 alone, 3 alone, or nothing. The *neural code* is the list of these groups. Each group is a *word*, and we write 12 for "cells 1 and 2 are active and no others". The *empty word*, written ∅, means that no cell is active. In this mathematics any finite list of finite sets counts as a code, wherever it comes from.

**Smaller codes from larger ones.** From a code you can make another one as follows. Choose some new cells. Each new cell fires exactly when a fixed group of the old cells fires together, or never. Then forget the old cells. The map from old words to new words is called a *morphism*. A code made in this way is a *minor* of the first one. Deleting a cell is the simplest case. This idea and the names are due to Jeffs. Minors matter because a code whose cells have convex open regions passes that property on to all its minors.

**Part A, counting between two codes.** Order all codes by "is a minor of", and treat two codes as the same if each can be turned into the other by maps that undo each other. Every code has a *rank*, a whole number that says how high it stands. Take a small code below a large one and count the codes in between, rank by rank. Jeffs asked whether these counts always rise to one peak and then fall. They need not.

**Part B, a best presentation.** A *simplicial complex* is a code in which every part of a word is again a word. Such codes are easy to understand. Many other codes are minors of them. Jeffs asked whether a code of a suitable kind has one best complex above it, so that every other complex above it maps to the best one in exactly one compatible way. We show that this happens only when the code is isomorphic to such a complex, that is, when the two can be turned into each other by maps that undo each other.

**Part C, deleting a cell.** If all regions are convex open sets, then every "missing" word of the code satisfies a condition on shapes: a certain complex attached to it, its *link*, can be shrunk to a point. "Shrunk" may mean continuous deformation (*contractible*), or a stricter step-by-step removal of faces (*collapsible*). Codes that pass the first test for all missing words are called *locally good*. Codes that pass the stricter one are called *locally great*. It was known that minors of locally good codes are locally good. Jeffs conjectured the same for locally great codes. It fails already when one cell is deleted.

## Definitions differ between the parts

Jeffs changed two conventions between the 2020 paper and the 2021 dissertation. In the paper a code need not contain the empty word, and an output neuron of a morphism may be always present. In the dissertation every code contains the empty word, every morphism fixes it, and no output neuron is always present. The result on intervals uses the dissertation's conventions, where its question was asked. The result on universal presentations uses the paper's. Its negative answer and its classification hold in both; its two positive theorems, on existence without uniqueness and on the smallest such presentation, are stated only for the paper's conventions. The result on local greatness holds in both. It gives one example without the empty word and one with it.

The plain description of a minor above is the dissertation's: a new cell watches a group of at least one old cell. In the paper the group may be empty, and then the new cell always fires.

## Three small examples

**A. Ranks 5 to 9 with counts 1, 2, 1, 2, 1.** The largest code has six words, ∅, 146, 346, 45, 23 and 123. Deleting cells 4 and 6 gives the smallest one. These are all codes in between, up to isomorphism. Each also contains ∅.

| Rank | Codes (leaving out ∅) | Count |
|---|---|---:|
| 5 | 1, 3, 5, 23, 123 | 1 |
| 6 | 14, 3, 5, 23, 123 — or — 1, 34, 5, 23, 123 | 2 |
| 7 | 14, 36, 5, 23, 123 | 1 |
| 8 | 16, 36, 5, 23, 123 — or — 14, 34, 45, 23, 123 | 2 |
| 9 | 146, 346, 45, 23, 123 | 1 |

The counts fall from rank 6 to rank 7 and rise again at rank 8. The reason is a small lock. The two steps from 5 to 7 are free choices, and so are the two steps from 7 to 9. But no step of the second kind is possible before both of the first kind are done.

**B. Two ways where only one was wanted.** Take the code ∅, 1, 12. A complex above it is ∅, p, q, pq, all sets made from two cells p and q. Let cell 1 watch p, and let cell 2 watch the pair pq. So ∅ and q go to ∅, p goes to 1, and pq goes to 12. Compare this complex with itself. The map that changes nothing is one compatible map. A second one sends q to ∅ and changes nothing else. It is compatible because q and ∅ both go to ∅. It is a morphism because each new cell still watches a fixed group: the new p watches p, and the new q watches pq. So there are two compatible maps and not one. The [proof](universal-presentations.md#1-direct-counterexample) finds such a second map for every complex above this code.

**C. One deleted cell.** Take eight cells and the 17 triangles

```text
135 235 245 124 134 348 128 178 127 237 367 136 156 456 468 678 238
```

together with their edges and corners. This complex D is a *dunce hat*, a surface-like shape that is contractible but has no free edge at which a step-by-step removal could begin. Now add a ninth cell and the tetrahedra 1279, 1289 and 1789 with all their faces. The new complex K can be removed step by step, starting inside the added part. The first code consists of all nonempty faces of K except 9 alone. It has 62 words, and only ∅ and 9 are missing. Their links are K and the three triangles 127, 128, 178, both collapsible, so the code is locally great. Delete cell 9. What is left are the 49 nonempty faces of D. Only ∅ is missing, its link is D, and D is not collapsible. So the smaller code is not locally great.

## Exact statements

A *trunk* of a code $`C`$ is the empty set or a set $`\mathrm{Tk}_C(\sigma)=\{c\in C:\sigma\subseteq c\}`$ for a set $`\sigma`$ of neurons. In the paper $`\sigma`$ may be empty, and a morphism is a function that pulls trunks back to trunks. In the dissertation $`\sigma`$ must be nonempty for a *proper* trunk, and a morphism pulls proper trunks back to proper trunks. An isomorphism is a morphism with an inverse that is also a morphism.

### A. Intervals (dissertation's conventions)

The rank of a code is the number of its distinct nonempty proper trunks. PCode is the set of isomorphism classes of codes, ordered by "is the image of a surjective morphism from". [Question 7.2.10 of the dissertation](https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf#page=177) reads "Are intervals in PCode unimodal? That is, do the number of codes of each rank in an interval of PCode always form a unimodal sequence?"

1. **No.** There is an interval between two codes with six words each, at ranks 5 and 9, that contains exactly 1, 2, 1, 2, 1 classes at ranks 5, 6, 7, 8, 9.
2. **Any number of peaks.** For every $`k\ge1`$ some interval has as its counts $`k`$ consecutive copies of the block (1, 2, 1). For $`k\ge2`$ such an interval is not unimodal.
3. **The construction behind it.** Let $`P`$ be a finite poset with a least element 0 in which any two elements have a greatest lower bound. The lattice of order ideals of $`P\setminus\{0\}`$ occurs as an interval of PCode, and the rank above the bottom is the number of elements of the ideal.

### B. Presentations (paper's conventions)

A *presentation* of a code $`C`$ is a surjective morphism $`f:\Delta\to C`$ from a simplicial complex. A *lift* of another presentation $`g:\Gamma\to C`$ is a morphism $`h:\Gamma\to\Delta`$ with $`g=f\circ h`$. [Question 7.3 of the paper](https://arxiv.org/pdf/1806.02014#page=22) asks whether every intersection-complete code has a presentation through which every presentation lifts in exactly one way. (*Intersection complete* means that the overlap of two words is always a word.) The question does not appear in Jeffs's 2021 dissertation. Question 7.2.2 there asks instead whether a unique minimal simplicial complex exists in the minor order. That question is different and is not answered here.

1. **No.** The code $`\{\varnothing,\{1\},\{1,2\}\}`$ has no such presentation.
2. **Classification.** Every presentation of $`C`$ lifts uniquely through $`f`$ if and only if $`f`$ is an isomorphism. So a code has such a presentation exactly when it is isomorphic to a simplicial complex. Statements 1 and 2 hold in the dissertation's conventions too.
3. **Without uniqueness, in the paper's conventions.** Every intersection-complete code has a presentation through which every presentation lifts in at least one way.
4. **The smallest one, in the paper's conventions.** Among the presentations in statement 3, the one with the fewest faces is unique up to isomorphism over $`C`$, and it sits as a subcomplex inside every other. "Smallest" means smallest by number of faces.

Statements 3 and 4 let an output neuron be always present. Statement 3 becomes false in the dissertation's conventions: the code ∅, 1, 2, 3, 4, 5, 123, 145 is a counterexample. This is one of the [additions](extensions.md#lifts-in-the-dissertations-conventions).

### C. Deleting a neuron (both conventions)

Write $`\Delta(C)`$ for the complex of all subsets of words. A missing face is a face of $`\Delta(C)`$ that is not a word. The code is locally good if the link of every missing face is contractible, and locally great if every such link is collapsible. [Conjecture 7.2 of the paper](https://arxiv.org/pdf/1806.02014#page=22) says "We conjecture that locally great codes form a down-set in PCode." [Question 7.2.5 of the dissertation](https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf#page=176) begins "Do locally great codes form a minor-closed family?"

**Conjecture 7.2 is false as it is naturally read: a surjective morphism, even the deletion of one neuron, can turn a locally great code into one that is not.** The first half of Question 7.2.5 has the answer no. The example works whether or not every code must contain the empty word.

1. **Deletion.** There is a locally great code with 62 words on 9 neurons for which deleting one neuron gives a code with 49 words on 8 neurons that is not locally great. Adding a marker neuron to every word, and then the empty word, gives an example with 63 and 50 words. All four codes are reduced, meaning that no neuron is redundant.
2. **Not an isomorphism invariant.** The 49-word code is isomorphic to a locally great code, made by adding a copy of neuron 1. The same holds for the 50-word code.
3. **What remains true.** The conjecture places locally great codes inside PCode, whose elements are isomorphism classes. That tacitly assumes local greatness does not depend on the chosen code in a class, and this assumption also fails. If one instead counts a class as soon as *some* code in it is locally great, the statement becomes true. That version adds nothing new about collapsibility, because these classes are exactly the locally good ones, which Jeffs already knew form a down-set.
4. **The theorem behind it.** A finite simplicial complex is contractible exactly when it becomes collapsible after its vertices are duplicated enough times. Copies of one vertex may lie in a common face. One direction, that the duplicated complex can be collapsible only if the first one is contractible, is known. We have not found the other direction stated, but it may be known to specialists in simple homotopy theory.

The second half of Question 7.2.5, on locally perfect codes, is not answered here.

## What Lean proves and what it does not

Lean is a proof checker: it accepts a theorem only if every step follows from its rules. The files compile with Lean 4.33.1, contain no gaps, and use only Lean's standard axioms.

| Part | Proved in Lean | On paper only |
|---|---|---|
| A | the interval of six-word codes and its counts 1, 2, 1, 2, 1 | the step from lists of words to incidence tables; that the number of trunks is the rank in PCode, which is Jeffs's theorem; everything for general k |
| B | statements 1, 2 and 3, in the paper's conventions | the direct argument with a second lift for statement 1; statement 4; the remarks on the dissertation's conventions |
| C | both deletions, with 62 and 49 and with 63 and 50 words; that the four codes are reduced; the two isomorphic locally great copies | statement 3 on isomorphism classes; statement 4 on duplicated vertices; that the usual definitions of collapsing agree |
| Additions | nothing | everything |

In part A, Lean models a code by its incidence table, closed under nonempty intersections, and proves that every such table comes from actual neurons. The translation between these tables and codes written as sets of codewords is explained in [lean/intervals/faithfulness.md](lean/intervals/faithfulness.md) and is not itself a Lean theorem.

In part B, each output coordinate of a morphism is either always absent or tests containment of a fixed set. That set may be empty, in which case the coordinate is always present.

## Credit

* **The questions, the definitions and the theory** are by R. Amzi Jeffs: [*Morphisms of Neural Codes*](https://doi.org/10.1137/18M1205509), *SIAM Journal on Applied Algebra and Geometry* 4 (2020), read here as [arXiv:1806.02014v3](https://arxiv.org/abs/1806.02014v3), and the dissertation [*Morphisms, Minors, and Minimal Obstructions to Convexity of Neural Codes*](https://hdl.handle.net/1773/48062) (University of Washington, 2021).
* **Part A.** The first block (1, 2, 1) is not ours. Figure 4.4 of the dissertation (printed p. 77) shows the interval from {1, ∅} to {12, 1, 3, ∅} with {12, 1, ∅} and {1, 2, ∅} in between, and p. 75 discusses it.
* **Part B.** Jeffs already used the code {∅, 1, 12} as an example, in the paper (Example 4.9) and in the dissertation (p. 75). Ordinary existence of a presentation is Corollary 3.13 of the paper. Jeffs thanks the referees for its short proof and says that Caitlin Lienkaemper and Alex Kunin had resolved it in a similar way. That a bijection between codes with equally many trunks is an isomorphism is in Jeffs's [*Sunflowers of Convex Open Sets*](https://arxiv.org/abs/1810.03741) and in work of Trong-Thuc Trang and Jeffs.
* **Part C.** The two smaller codes are instances of Jeffs's own constructions: the 49-word code is the complex D without its empty face (2020 paper, Proposition 5.8), and the 50-word code is the version with an extra neuron (dissertation, Theorem 4.4.3). The stricter test with collapsible links is due to Aaron Chen, Florian Frick and Anne Shiu. Jeffs credits Caitlin Lienkaemper with the proof that locally good codes form a down-set. Alexander Kunin, Lienkaemper and Zvi Rosen also prove it (Corollary 3.2 of [their paper](https://doi.org/10.5070/C63160427)). That a collapsible complex can collapse to one that is not collapsible is classical.
* **Part C was within reach since 2020.** Etienne Fieux and Bertrand Jouve, [*A hierarchy of dismantlings in graphs*](https://doi.org/10.1016/j.disc.2020.111914), *Discrete Mathematics* 343 (2020), add two vertices to a graph whose triangles form a dunce hat, and the result is collapsible (Remark 16 of the [arXiv version](https://arxiv.org/abs/1902.04508v2)). Their vertices are of the kind needed here. So their example already gives a locally great code that stops being locally great when one neuron is deleted. The paper is about graphs and does not mention codes. Our example has 9 neurons, and the one we read off from theirs has 18. The details are in [deletion.md](deletion.md#an-earlier-example-hidden-in-a-graph-paper).
* **What we add,** as far as we could find: the interval with two peaks and the construction for every k; the negative answer and the classification in part B with the two positive theorems; and in part C the link to Jeffs's conjecture, the explicit example on 9 neurons, the isomorphic locally great copies and the description of the classes. The theorem on duplicated vertices may be known.

We found no earlier paper that states an answer to these questions. The search was limited, and we do not claim to be first. For part A there is a particular doubt. Trong-Thuc Trang's dissertation (Florida Atlantic University, August 2026) computes covers in the same poset, and we could read only its [abstract](https://digitalcommons.fau.edu/etd_general/433/). Details are in [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* This is about finite lists of sets. Nothing here uses recordings of real neurons or says anything about brains.
* We do not say whether any code on this page has a realization by convex open regions, except where a theorem of Jeffs is quoted.
* Question 7.2.2 of the dissertation, on minimal complexes, and the question on locally perfect codes remain open here.
* The last theorem in part C rests on standard theorems about high-dimensional manifolds and simple homotopy, which are quoted and not proved.
* We do not claim that the codes in part C are the smallest possible. A version with 51 words in place of 62 is in [extensions.md](extensions.md).

## Running the checks

`bash verify.sh` runs everything below except the referee programs. It says which steps it skips.

| Command | What it does | Time |
|---|---|---|
| `python3 checks/intervals/check.py` | an exhaustive check over all trunk families between the two endpoints, using the reduction proved in [intervals.md](intervals.md); `mutate.py` tests it on damaged data, `blocks.py` checks the general construction for k = 1, 2, 3 | 1 s |
| `python3 checks/presentations/check.py` | tests only the construction of §1 for part B, on 244 cases with 2 to 5 vertices; `mutate.py` tests it on damaged data | 1 s |
| `python3 checks/deletion/check.py` | rebuilds the codes of part C and replays the step-by-step removals; `mutate.py` tests it on damaged data | 8 s |
| `python3 checks/graph_example.py` | the 18-neuron example that follows from the paper of Fieux and Jouve | 1 s |
| `python3 checks/small_examples.py` | the table above and the small intervals in [extensions.md](extensions.md) | 2 s |
| `python3 checks/strict_lifts.py` | lifts in the dissertation's conventions, and the table in [extensions.md](extensions.md) up to 7 words, or 8 with the argument 8 | 2 s |
| `python3 checks/small_deletions.py` | the 51-word and 52-word codes | 1 s |
| `checks/small_intervals.cpp` | all intervals below codes of rank at most 7, or 8 with the argument 8; needs a C++ compiler | 4 s |
| `bash lean/check.sh` | the Lean proofs; needs Lean 4.33.1 and a built [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) folder, named in the variable `FC` | 1.5 min |

The Python programs need only the standard library. The folder [audit-opus](audit-opus) holds the referees' own programs. The one for the literal version of part A, with no reduction, is `audit-opus/intervals/recount.py`.
