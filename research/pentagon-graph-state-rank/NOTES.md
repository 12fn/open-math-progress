# Research log (UTC, 20 Dec 2026)

## 06:59

Read Schatzki et al. arXiv:2209.06320v2, Eqs. (1), (7)–(8), Fig. 2, Thm. II.1, Prop. II.2 and §IV. The conjectural exponent on p. 9 conflicts with the stated bounds. Target the n=2 interval from Thm. II.1. Scout directory has the markdown files only. No assumption about the probes. Trying to simplify the triple projection strategy to use only the five consecutive triples, so it can be formalized without complex Pauli Y. Lean 4.33.1 and cached Mathlib are available via the requested FC.

## 07:01

Candidate complete argument. Apply H (unnormalized) to the middle of a consecutive triple. The four even rows decode to the four standard basis vectors by a Walsh transform on the two remaining sites. All odd rows lie in the kernel (dimension one) and have form λ_j v, j indexing the antipodes of the four even strings. Cover even rows by columns i with v_i = 0. Each such product is a single even vertex. If two rows are uncovered then the corresponding λ vanish, since e_ji o_ji is independent of j and the even rows are independent. Thus if N ≤ 2 columns have v_i = 0, at most N odd coordinates can be active. Give the two endpoints weight one and center weight two for a fixed bit. This forces at least 11 per triple versus capacity 50 overall. Avoids general line-lemma equality cases or Y axes. Plan a complete Lean proof with nonzero factor vectors and separate possibly zero weights.

## 07:05

Lean proof complete in five modules. Pentagon.rank_R5 proves Exact R5 6 with only propext, Classical.choice, Quot.sound in its dependency report. The local truth table uses decide +kernel. The proof handles arbitrary complex factors with separate weights, padding shorter expansions by zero weights. A first attempt to finish the sum with omega did not match definitionally equal sums. Switched to transitivity of explicit inequalities to avoid syntactic atom matching. Next write independent finite verification with corruptions, paper proof and faithfulness map, recheck priority, clean rebuild.

## 07:12

The six-term certificate, decoder, support table and cost bounds passed the independent integer checker. The black-box mutation test rejected 302 corruptions. A fresh temporary-directory compilation with Lean warnings as errors passed, including the normalized theorem. Written proof and definition map drafted. Rechecked arXiv, citations and public catalogues. Direct access to OpenAlex citing works, the PRA text and some search frontends failed. Used Semantic Scholar, OpenCitations, paper texts, public listings, Stack Exchange search and indexed site searches. Found the marginal calculations, a different five-cycle tensor, and an older statement of Schmidt measure 3 inconsistent with log2 of the explicit upper bound. No exact 5/6 resolution found. Recording sources and coverage limits separately.

## 07:15

Final clean rerun of the commands in RESULT.md passed. In addition to the 302 JSON corruptions, three independent Lean mutations were rejected (weight, transformation scale, local implication). Checked local document links. No heavy search, numerical approximations or external rank results were needed. Verdict DONE for exact CP rank over the complex numbers. No unsupported additional conjecture retained.
