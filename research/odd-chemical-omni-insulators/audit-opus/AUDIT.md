# Hostile audit: odd chemical ipso omni-insulators

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

22 December 2026. Overall verdict: **SOUND WITH FIXES**. I found no mathematical error. The fixes are to wording, credit and packaging.

## Verdict per claim

| Claim | Verdict | Basis |
|---|---|---|
| A 49-vertex simple 2-connected graph of maximum degree three, determinant −32, zero inverse diagonal | **SOUND** | Own rational inverse, NetworkX for the graph facts, Lean rerun |
| It answers MATCH Question 1 affirmatively | **SOUND** | Definitions on MATCH pp. 390–392 match exactly |
| It refutes the 2016 NSSD conjecture | **SOUND** | "Molecular graph" there (p. 449) means connected with degrees at most three. No planarity condition. Add fix 4 |
| Families: 2-connected from 49, girth at least 7 from 59, planar from 61, planar triangle-free from 71, any girth bound | **SOUND** | Identity rederived by hand, five consecutive orders computed exactly from every seed |
| 32 divides the determinant | **SOUND** | Proof rederived, random tests. One phrase in README.md is ambiguous (fix 3) |
| Smallest odd order at least 23 | **SOUND, computer-assisted** | My own scan of every connected subcubic graph finds no odd example through 19, with no reductions used. Order 21 rests on the author's program, which I read and reran with identical counters |
| At least 14 vertices of degree three | **SOUND, computer-assisted** | Own second program: complete for k = 2, 4, 6, 8, 10 and a sample of 9 of the 365 kernels at k = 12. The author's complete k = 12 run was read and repeated |
| Wording, credit, packaging | **NEEDS FIXES** | Fixes 1–9 |

## 1. Sources

Both PDFs were read.

* MATCH 93, p. 392: Question 1 is quoted correctly. Chemical graph is defined on pp. 390–391 (§3.3), connected with maximum degree at most three. P. 385 fixes base graphs as simple and connected. An ipso omni-insulator has no loop in its conduction graph (p. 392). Theorem 2 is on p. 388 and Theorem 3 on p. 392. Together they give exactly condition (1). The link anchor page 14 is p. 392.
* Croat. Chem. Acta 89, p. 454: the conjecture is quoted correctly. NSSD is defined on p. 450. The link anchor page 6 is p. 454.
* P. 451 of the 2016 paper says some of its degree-three NSSD graphs should not, for chemical reasons, be read as real conjugated systems. It still counts them as molecular NSSD graphs. So the conjecture is a graph statement and the refutation stands, but README.md should say it makes no claim about a real molecule.
* **Missing credit.** The odd-order question is older than either cited statement. [Fowler et al., J. Chem. Phys. 140, 054115 (2014)](https://doi.org/10.1063/1.4863559), p. 054115-9, call odd ipso omni-insulators rare or nonexistent and the question open. They already say that a smallest odd example has no pendant edge, and their Table V is the chemical census through 16. Fixes 1 and 5.
* The prior Lean proof by connoranderson exists at the cited link. It uses the 15-vertex example and a scaled inverse with scale four, as stated.

## 2. Seeds (seeds.py, seeds.log)

Own Gauss–Jordan over the rationals. Every seed is simple, connected, 2-connected and subcubic, with nonzero determinant and all inverse diagonal entries zero.

| Seed | Edges | Degree three | Determinant | Girth | Planar (NetworkX) |
|---|---:|---:|---:|---:|---|
| 49 | 61 | 24 | −32 | 3 | no |
| 51 | 65 | 28 | 32 | 3 | no |
| 59 | 75 | 32 | 512 | 7 | no |
| 61, girth seed | 78 | 34 | −512 | 7 | no |
| 61 | 79 | 36 | −32 | 3 | yes |
| 63 | 81 | 36 | 32 | 3 | yes |
| 71 | 89 | 36 | 32 | 4 | yes |
| 73 | 91 | 36 | −32 | 4 | yes |
| 97 | 122 | 50 | 512 | 4 | no |

All agree with the tables. The edge list printed in proof.md equals cert/odd49.edges, and the Lean graph is isomorphic to it.

## 3. Families

I checked the inverse of the path block, the Schur complement, the unit-vector columns and the "if and only if" by hand. They are correct. By program:

* From each of the eight seeds, four successive random replacements were made (five orders per seed). Determinant, zero diagonal, 2-connectivity, girth bound and planarity all survived. The orders obtained are 49–67, 59–77, 61–79 and 71–89, with **no odd order missing**.
* Replacing every edge of the 71 and 73 seeds gave orders 427 and 437, planar, 2-connected, with girth 20 as predicted.
* The equivalence also held on 298 random graphs, 19 of which had the property.
* The six-vertex crossing gadget was tested on 12 of its 892 eligible placements in the 49-vertex graph. The property always survived and the determinant changed sign.

## 4. Divisibility by 32 (div32.py, div32.log)

The proof is correct. The 2-rank is even, so the 2-nullity r is odd. The number s of invariant factors with the top exponent e is even and positive. Hence r ≥ 3, and e = 1 would force s = r. The exponent sum is at least r + s(e − 1) ≥ 5.

Only an even diagonal and an inverse diagonal vanishing to the right 2-adic order are used. I tested that stronger form on 39,789 random nonsingular matrices of orders 3, 5, 7 and 9. The hypothesis held 154 times, always with 32 dividing the determinant and with equality reached. It failed for most other matrices, so the test is not vacuous. A 150-step congruence walk from the 49-vertex matrix also agreed. That walk only changes the determinant by a square, so it is weak evidence.

## 5. Lower bounds

**Reading.** I checked the bridge reduction in both cases, leaves, odd cycles, loops, the loopless bridgeless kernel, the bounds on path lengths in each parallel class, the F2 and F3 filters, leaf stripping, fraction-free elimination and the integer ranges, in the text and in exclude.cpp. I found no gap. In degree.cpp I checked the sign transfer, tree and unicyclic components, the reduction to tree sums, the sign switching and the Gray-code updates. I also found no gap there.

**Kernels (kern.cpp, kernels.log, kernel18.log, mass20-rerun.log).** I generated connected loopless cubic multigraphs with nauty 2.8.9 (geng, multig) and removed those with a bridge one edge at a time. The counts for k = 4 to 18 are 2, 5, 16, 66, 365, 2602, 23811, 264993. They equal the author's. Their mass check was rerun through k = 20 and matches.

**Direct search without any reduction (scan.c, scan-2-15.log, scan-17-19.log).** Every connected graph of maximum degree three was generated by geng and tested by exact determinants, with no kernels, bridges or parity filters.

* Positive control, even orders: 1, 1, 6, 24, 132, 902, 7669 examples at n = 2, 4, …, 14. This is **exactly** Table V of Fowler et al. (2014). At n = 6 and 8 the nonbipartite counts are 1 and 4, as in the 2016 paper.
* Graph counts agree with MATCH Table 3 at every order run in full.
* Odd orders: no example at any odd order from 3 through 19. Order 17 has 16,996,157 graphs and order 19 has 317,558,689 (60 parts, all finished). So the bound "at least 21" is confirmed by a fully different method. Order 21 was too large for this method in the time allowed.

**Second degree check (three.cpp, three.log, three-10-12.log).** It takes kernels from nauty and tests all parities and signs on the full signed matrix, without contracting the trees. Results: no odd example for k = 2, 4, 6, 8 and 10 (all kernels), nor for 9 evenly spaced kernels out of 365 at k = 12.. Controls: the same code finds 4, 34 and 697 even-order patterns at k = 2, 4, 6, and its determinant test accepts the 49, 51 and 61 graphs.

**Reruns in a scratch copy.** small, degree, sample and lean all passed. Lean reports only propext, Classical.choice and Quot.sound, and rejects the corrupted graph. Order exclusion: exclude.cpp was rerun for every k from 2 through 20 at limit 21. All 55 counter lines are identical to cert/exclusion.txt (exclusion-rerun.txt).

## 6. Fixes, with exact text

**Fix 1. README.md, "Credit and limitations", first paragraph.** Replace the sentences from "The supplied scout already contains" through "as reported by MATCH." with:

> Fowler, Pickup, Todorova, Borg and Sciriha already raised the odd-order question in [J. Chem. Phys. 140, 054115 (2014)](https://doi.org/10.1063/1.4863559), p. 054115-9. Their Table V reports no odd example among chemical graphs through 16 vertices, and they note that a smallest odd example has no pendant edge. This project first found a 97-vertex example, by splitting the high-degree vertices of the published 15-vertex graph into paths and repairing parities. The smaller examples came from applying the same splitting idea to the unrestricted 11-vertex graphs in the 2016 paper.

**Fix 2. README.md, "Evidence and trust", second bullet.** Replace "The 97-vertex witness supplied with the problem was reconstructed exactly." with:

> The first example found in this project, on 97 vertices, is rebuilt exactly by a separate script.

**Fix 3. README.md, "What is proved".** "Odd integral symmetric matrix" can be read as having odd entries. Replace "For any odd integral symmetric matrix with zero diagonal and zero inverse diagonal, 32 divides its determinant." with:

> For every nonsingular integral symmetric matrix of odd order whose diagonal and inverse diagonal are both zero, 32 divides the determinant.

**Fix 4. README.md, after "Both use connected subcubic graphs."** Insert:

> Neither requires planarity. Both statements are about graphs, and nothing is claimed here about whether such a molecule could exist.

**Fix 5. PRIOR.md, first bullet.** Replace "developed the conduction criteria." with:

> developed the conduction criteria, tabulated chemical graphs through order 16 (Table V), described odd ipso omni-insulators as rare or nonexistent with the question open, and noted that a smallest odd example has no pendant edge (p. 054115-9).

**Fix 6. PRIOR.md, references to internal files.** Replace as follows.

* Opening sentence "I used the supplied NOVELTY audit, item 1 and its shared search record. This is a targeted recheck." becomes "These notes combine two rounds of searching on 22 December 2026."
* The bullet beginning "The supplied scout deserves credit" becomes "The 97-vertex example was the first found in this project. The unrestricted odd examples and the test by a scaled integer inverse are earlier work by others."
* "returned the same two works as the supplied audit," becomes "returned two works,"
* "again returned four works. The audit describes" becomes "returned four works:"
* "I rely on the supplied audit for detailed coverage of the citing texts." becomes "The citing texts were not all read in full."
* Delete the last sentence, "See also the supplied audit for its wider author and tracker searches."

In README.md, "The accompanying prior-work report credits the supplied audit and records the renewed searches of 22 December 2026." becomes "The accompanying prior-work report records the searches of 22 December 2026."

**Fix 7. proof.md.** Table row label "97 (supplied)" becomes "97 (first example)". Under "Provenance and construction", replace the first three sentences with:

> The 97-vertex graph was the first example found in this project. Its starting point is the 15-vertex example cited by MATCH Fig. 2 ([House of Graphs 35457](https://houseofgraphs.org/graphs/35457)). A dependency-free script records the reconstruction.

Later in that paragraph, "compares the full output with the supplied list" becomes "compares the full output with the stored edge list".

Under "Bridges and paths", after "in particular no leaf." add: "(Fowler et al. (2014), p. 054115-9, already state that a smallest odd example has no pendant edge.)"

**Fix 8. Code that reads the internal folder.** cert/odd97.edges is identical to scout/odd97.edges, so the scout folder is not needed. I tested these edits in a copy without it, and `verify.sh small` passes.

* verify.py: change the key `'scout/odd97'` to `'cert/odd97'`, and delete the last line (`require(read('cert/odd97.edges')==read('scout/odd97.edges'),'reconstruction mismatch')`).
* rebuild.py: read `Path('cert/odd97.edges')`, change the comment to `# Expansion choices found in the first search of this project.`, and the message to `Rebuilt the 97-vertex graph exactly`.
* verify.sh: `ln -s "$PWD/cert" "$temp/"`.

**Fix 9. Do not publish** .sweep-prompt.txt, NOTES.md, ESCALATION.md, scout/, prior/ or audit-opus/. The scout folder also contains unrelated shortlisted problems. Then delete "Scripts and search logs are retained in the prior folder." from PRIOR.md.

**Optional.** The dashes in the proof.md planarity column can become "nonplanar" for 49, 51, 59, the girth-61 seed and 97 (NetworkX, no certificate shipped).

## 7. Not checked

* Order 21 has no independent program behind it. The bound 23, as opposed to 21, depends on the written reductions and exclude.cpp.
* At k = 12, 356 of the 365 kernels were checked only with the author's degree.cpp.
* Kernel completeness at k = 20 rests on the author's mass count. nauty confirmed the counts for k = 4 through 18 only.
* I ran the components of `verify.sh all` separately, not that command as a single run.
* The MathOverflow page 471969 could not be opened. I relied on the source notes in the prior Lean file.
* No full priority search was done. One web search and the sources above showed no earlier chemical example.
* The discovery scripts were not audited, since no proof depends on them.
* The translation from the papers to the Lean statement was read, and is right, but is not itself formal.
