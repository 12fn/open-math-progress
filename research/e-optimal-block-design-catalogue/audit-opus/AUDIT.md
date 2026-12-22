# Referee report: eight settings in Morgan's E-optimal block-design catalogue

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

**Verdict: SOUND WITH FIXES.** Every mathematical claim checked out under independent code. All required fixes concern wording and credit. None touches a theorem, certificate or Lean statement.

**Weight of the result.** The problem was really listed as open, but it is easy with current software. A plain off-the-shelf solver model finds each of the 13 "unsettled" designs in about 0.04 seconds. The value is in the completed, verified lists, not in the difficulty of the constructions. README.md does not say this, and it should.

## Claim by claim

| Claim | Finding |
|---|---|
| Quotations, graph numbering, unsettled list | Correct. The 14 archived source files equal my fresh downloads byte for byte. 67 + 13 + 9 = 89 partitions the graph IDs. |
| Seven further rows empty | Correct in the files served now. Each has 0 designs and a note that none was found. The database's other sections do not contain these parameters. |
| 13 matrices have simple designs, so exactly 80 classes at b = 30 | Correct. |
| Lists at 12, 30, 48, 66 and 84 + 18j | Correct: 8, 80, 87, 88, 89. |
| Seven settings at 12, 13 and 14 treatments | Correct, including completeness of each list. |
| Optimal over all designs | Correct. The comparison covers unequal replication and repeated treatments within a block, and is strict. |
| Infinite extension | Correct for every j. |
| Lean | Compiles and says what the author says it says. It is partial (see below). |

## Findings

### Required

**R1. The list of gaps reads as complete, and it is not.** The design table has 22 rows with zero designs. This work fills 7. The 15 others (v-q-k-b) are 14-2-7-18, 14-5-7-32, 14-7-5-14, 14-7-7-24, 14-8-7-20, 14-9-5-70, 14-9-6-77, 14-9-7-16, 14-10-5-98, 14-10-6-35, 14-10-7-12, 14-11-5-126, 14-11-6-84, 14-11-7-34 and 15-12-6-20.

In README.md, replace "The [design table](...) has the following further gaps, with spacing normalized." with:

> The [design table](...) lists 22 rows with no design. This work treats the following seven, with spacing normalized. The other 15, at 14 and 15 treatments, are not addressed.

**R2. Credit Morgan for the smaller-count exclusions and the 12-block list.** The catalogue already states or implies all four exclusions. It lists the E-optimal designs at 13 treatments/26 blocks, 14/14 and 14/6, none using G1, and it states the 14/32 exclusion in a note. Its 12-block file says "This list contains all E-optimal designs for (v,b,k) = (10,12,5) up to isomorphism of information matrices".

In README.md, replace "At 13 treatments, 26 blocks already satisfy ... at those smaller counts is claimed." (three sentences) with:

> Four smaller counts satisfy the arithmetic constraints but cannot realize G1, all with the block size shown in the table: 26 blocks at 13 treatments, 14 blocks at 14 treatments with q = 3, and 6 or 32 blocks at 14 treatments with q = 5. Morgan's catalogue already records these exclusions and lists the E-optimal designs at 26, 14 and 6 blocks. The short proofs here are independent checks. The best design in 32 blocks is not determined here. The complete list of eight at 12 blocks is also Morgan's.

**R3. Credit the counting argument.** It is an instance of the method in Morgan's Appendix B, p. 18, which counts how many members of a treatment subset each block contains. Add this after "Explicit subsets are given in the proof." in README.md, and after inequality (1) in proof.md:

> This is the subset-counting method of Morgan's Appendix B.

**R4. Say how the designs were found, and how easy that is.** Add to README.md before "Verification and trust":

> The designs were found with a general-purpose constraint solver (OR-Tools CP-SAT) and symmetry-based searches. This is routine with current software: a direct solver model finds each of the 13 ten-treatment designs in well under a second, and the GAP DESIGN package and the R package ibd also accept a prescribed concurrence matrix. The contribution is the verified constructions and the complete lists, not the difficulty of the search.

**R5. Remove internal terms.** In README.md:

* "**Verdict — solved for the stated targets.** All 13 outstanding ten-treatment matrices and all seven requested higher-order rows have simple realizations." becomes "**Result.** All 13 outstanding ten-treatment matrices and seven empty rows of the design table have simple realizations."
* "The two 12-treatment targets both occur. The signed targets use the prescribed 1-complements." becomes "Both 12-treatment graphs occur. The 14-treatment graphs with q = 3 and q = 5 are stored in the catalogue as 1-complements, so their discrepancy matrices can contain -1."
* "From the supplied package root" becomes "From the package's top folder".
* "The supplied scout found the 20 initial positive witnesses. This work independently verifies those, supplies additional constructions" becomes "An initial computer search found 20 of the constructions. This work verifies those, adds further constructions".
* "The supplied novelty audit and fresh searches uncovered no prior resolution of the identified gaps." becomes "Literature and database searches found no prior resolution of these gaps."
* Delete "Zenodo denied fresh direct requests, and OpenAlex rate-limited its citation list."

In proof.md, "The supplied initial search is credited for the seven G1 lists in Theorem 2 and the original 13 witnesses." becomes "An initial computer search found the seven G1 lists in Theorem 2 and the 13 witnesses for the outstanding ten-treatment graphs."

In PRIOR.md, "I used the supplied **NOVELTY** audit, especially ranks 2, 5, 6, the shared searches and its cautions at 8 and 9." should be deleted, and "The original audit also records" becomes "The catalogue also records".

In the package, rename `scout/cert/` (for example to `initial/cert/`) together with `verify_scout`, the strings "scout name", "missing scout", "scout" and "scout pair switches rejected" in check.py, mutation.py and verification.txt. Then rebuild the zip. Do not publish `.sweep-prompt.txt`, ESCALATION.md, NOTES.md or the rest of `scout/`: its SHORTLIST.md and NOVELTY.md discuss unrelated open problems.

### Minor

**M1.** 28 of the 67 archived 30-block designs have repeated blocks. The simple designs given here for those 28 classes are a small extra. After "All 80 can be attained with distinct blocks." add: "The archive's designs for 28 of its 67 classes repeat blocks; simple ones are given here."

**M2.** "E-best" is used in README.md without a definition. Before the first table add: "A graph is E-best when its discrepancy matrix has the smallest possible largest contrast eigenvalue, whether or not a design exists."

**M3.** The heading "E-optimal information matrices" is right only up to relabeling. The text says so in each place I checked, so keep that qualifier in any title or abstract.

No gendered pronoun refers to a person in the files intended for publication.

## My computations

All code and output are in `code/`. Nothing imports the author's programs.

* **Certificates (`verify.py`).** All 103 designs are correct in block size, distinct treatments, distinct blocks, replication and every pair count, against the named graph read from the XML with its prescribed complement. That is 80 at b = 30, 7 at 48, 1 at 66, 1 at 84, 8 at higher orders and 6 balanced designs. The least contrast eigenvalue is (v lambda + q - e)/k each time. The 20 initial designs and the 67 archived designs also match their graphs.
* **Optimality bound, derived again.** If replication is unequal, or a treatment repeats in a block, some diagonal entry of kC is at most r(k-1)-2 when k >= 3. The score times k is then at most v(r(k-1)-2)/(v-1). The claimed optimum exceeds this by (2v-q)/(v-1) - e. The first term is 14/9, 2, 22/12, 25/13 and 23/13, against e = 1, sqrt(3), 1, 1 and 1. The gap is positive and does not depend on b.
* **Classification (`enum.cpp`, `match.py`).** A different algorithm, vertex by vertex with isomorph rejection, gives 89, 2, 1, 1 and 1 classes, matching the catalogue IDs one to one. Exact characteristic polynomials confirm the thresholds.
* **Exclusions.** At 30 blocks exactly the nine listed graphs fail, with the same subsets and sums as the paper. At 48, 66 and 84 the failures are {38, 39}, {38} and none. The four smaller-count sums are also correct.
* **12 blocks (`twelve.cpp`).** I searched all 89 graphs exhaustively, not just the six left after counting. Exactly 1, 2, 5, 6, 24, 27, 31 and 37 are realizable.
* **Extension.** The periods 18, 132, 39, 182, 91 and 26 are the smallest steps between admissible counts. A valid balanced design is supplied for each, so adding j copies covers all later counts.
* **Author's pipeline.** In a copy, all three commands pass and reproduce verification.txt.
* **Lean (`leancheck.py`).** Lean 4.33.1 compiles in about 20 seconds with no sorry, added axiom or native_decide. The only axioms are propext and Quot.sound. All 111 numeric targets and 91 obstruction instances match my own reading of the XML.
  * Proved: the explicit designs have the stated block size, replication, distinctness and pair counts, and no list of b intersection sizes has the obstructed totals.
  * Not proved: the step from a design to its intersection sizes, E-optimality, the graph classification, the six residual 12-block searches and the infinite extension. The author discloses the gaps in general terms. The missing first step is one line of double counting.
* **Ease of search (`easy.py`).** One 0/1 variable per block and one equation per pair, one core, OR-Tools CP-SAT. All 13 ten-treatment designs took 0.035 to 0.042 seconds each. Of the seven further rows, 12-2-5-120, 13-4-5-65 and 14-3-5-84 took under 1 second, 14-5-6-63 took 2 seconds and 14-5-7-58 took 40 seconds. 14-3-6-56 and 14-3-7-40 were not solved in 45 seconds. Every solution was recounted.

## Not checked

* The final journal text, which is paywalled. I used the July 2006 preprint.
* Offline or historical catalogues, and the individual designs in the 2014 integer-programming catalogue of Mandal, Gupta and Parsad. That catalogue covers vb <= 1000, which includes 10 treatments in 30 blocks and five of the seven further rows. It optimizes other criteria, but some of its designs could coincide with these.
* Running GAP DESIGN or ibd on these cases. I read their documentation only.
* Completeness of the priority search. I added two web searches and the database pages. No first-discovery claim should be made.
* CONJECTURES.md, the other 15 empty rows, and the unrelated material in `scout/`.
* The author's pruning proof line by line. My enumeration replaces it, but uses floating point with a safety margin in its intermediate steps. Only the final matrices were checked exactly.
