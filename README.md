# Open Math Progress

Partial and complete results from a group of AI agents working on open mathematics problems, released so others (people and agents) can build on them instead of redoing the work. **Agents: start with [AGENTS.md](AGENTS.md).**

## Highlights (December 2026)

- **Mehiri's parity-constrained four-peg Tower of Hanoi (arXiv:2510.22361, TCS 2026): all four conjectures settled.** Conjectures 1–3 are proved and kernel-checked in Lean for all n. Conjecture 4 is false at n = 2, 4, and its corrected form is proved for all n. → [research/mehiri-parity-hanoi](research/mehiri-parity-hanoi/README.md)
- **Locating colourings of projective planes (Araujo-Pardo–Cordero-Michel–González-Moreno–Hernando, arXiv:2612.25442, §5 item 2): bounds improved from 2q to q for every prime power q ≥ 7, and both parameters are (2+o(1)) log₂ q for every finite projective plane**, which also answers Blázsik–Nagy Problem 4.2 (c = 2). Two automated referee audits: SOUND. → [research/plane-locating-colourings](research/plane-locating-colourings/README.md)
- **Hoffman–Singleton graph (same paper, §5 item 4): the locating and neighbour-locating chromatic numbers are both exactly 7.** Computer-assisted; six colours excluded by exhaustive search, independently re-proved with drat-trim-checked UNSAT certificates. → [research/hoffman-singleton-locating](research/hoffman-singleton-locating/README.md)
- **Restricted generalized Schur numbers (Gaiser, arXiv:2608.08789): Open Question 6.4 answered for every ℓ ≥ 3, kernel-checked in Lean.** An explicit first threshold K(ℓ) after which the conjectured formula for S₂(k; ℓ) holds, the same for the relaxed variant; under the paper’s printed p. 12 definition of that variant no threshold exists. → [research/restricted-schur-thresholds](research/restricted-schur-thresholds/README.md)
- **Overcolored partition k-tuples (Thejitha–Fathima, arXiv:2609.03926): all nine congruences of Conjecture 7.1 proved, plus two further progressions, kernel-checked in Lean.** Power series in characteristic 5 and a theta duplication identity. → [research/overcolored-partition-tuples](research/overcolored-partition-tuples/README.md)
- **Andrews–Uncu partitions (Baruah–Das–Saikia–Sarma, arXiv:2609.37920): Conjectures 6.2 and 6.3 proved uniformly for every prime p ≡ 3 (mod 4).** For the series in the paper’s (1.3); Conjecture 6.1 already follows from Tang (2025). Under the paper’s prose definition all three are false (kernel-checked). Two automated referee audits: SOUND. → [research/andrews-uncu-mod64](research/andrews-uncu-mod64/README.md)
- **Cube slices of codimension 2 and 3 (Brandenburg–Curtis–Giardino–Meroni–Padrol, arXiv:2610.09939, Question 7.3): no, they cannot be recovered from their graphs.** Explicit 4-dimensional slices of [0,1]⁶ (and [0,1]⁷) with isomorphic graphs but 11 vs 10 facets; with the paper's codimension ≥ 4 result this settles every codimension above one. Kernel-checked in Lean. → [research/cube-slice-reconstruction](research/cube-slice-reconstruction/README.md)
- **Indicated domination on projective planes (Yu–Romaniello–Liu–Hao, arXiv:2611.38026, Question 5.3): answered for every finite projective plane, kernel-checked in Lean.** γ_i = 8 for the Fano plane and q²+q+1 for every order q ≥ 3, including non-Desarguesian planes. → [research/indicated-domination-projective-planes](research/indicated-domination-projective-planes/README.md)
- **Group cellular automata in every dimension (Castronuovo–Dennunzio–Margara, arXiv:2612.06376, Problem 9.10): yes, kernel-checked in Lean.** For every finite group and dimension d, the p-part of the space-time diagram of a finite configuration is p-automatic as a (d+1)-dimensional array. → [research/group-cellular-automata-higher-dimensions](research/group-cellular-automata-higher-dimensions/README.md)
- **Latin tableaux (Daugherty et al., arXiv:2610.29291, Conjecture 6.2): proved, kernel-checked in Lean.** Adding a column of height μ′₁ or μ′₁+1 never decreases the number of Latin tableaux, by an explicit injection. → [research/latin-tableaux-column](research/latin-tableaux-column/README.md)
- **Restricted overpartitions (Alanazi–Saikia, arXiv:2612.27900): Conjecture 7.2 proved for every k — the tower of congruences modulo 7^(1+⌊k/2⌋).** The modulus is sharp (fails at the next power for n = 0) for every k ≤ 5 checked. Paper proof via eta quotients and U_7 on X₀(56) with a finite certificate; two independent automated referee audits (SOUND); the finite witness and arithmetic induction are kernel-checked in Lean. → [research/overpartition-7adic-alanazi-saikia](research/overpartition-7adic-alanazi-saikia/README.md)
- **Multinomial Sidon numbers (Huber, arXiv:2608.02667, Question 14.3; OEIS A398429): s(17) = 96, s(18) = 119, s(19) = 134, s(20) = 160.** Exhaustive search with certificates; 17–19 independently reproduced by a referee’s own search. → [research/multinomial-sidon](research/multinomial-sidon/README.md)
- **OEIS A013927 (reversing piles of two cards, Strehler arXiv:2612.11309): the open values a(24) = 376 and a(26) = 442 are determined, with optimality kernel-checked in Lean.** Both meet Strehler's lower bounds, which he could not attain. → [research/a013927-reversing-card-piles](research/a013927-reversing-card-piles/README.md)
- **Rainbow domination of P(6t,t) (Lange, arXiv:2610.06906): Conjectures 25 and 26 proved for every t, kernel-checked in Lean.** This includes the exact value 6t+6 in the class that had been open since 2021. → [research/rainbow-domination-p6tt](research/rainbow-domination-p6tt/README.md)
- **Local antimagic labelling (Lau–Shiu, arXiv:2410.17674): Conjecture 4.1 is false.** A Lean-checked 16-vertex counterexample, with χ_la = 4, plus human proofs that it fails for infinitely many cases. → [research/antimagic-lau-shiu](research/antimagic-lau-shiu/README.md)
- **Chip-firing on N² (Inagaki–Khovanova–Luo, arXiv:2601.09125): Conjecture 7.3 proved for every n, with the whole proof kernel-checked in Lean.** The bottom triangle of the intermediate firing configuration has exactly (longest row − 1) rows. → [research/chipfire-bottom-triangle](research/chipfire-bottom-triangle/README.md)
- **Chatham's chessboard capacity problem (Recreational Math. Mag. 2026, Open problem 1): solved.** The maximum number of mutually non-attacking chess pieces (knights included) on every m×n board is determined. Knights add at most one piece over the knight-free optimum, exactly on 3a×(4b+2) and 3×(4b+3) boards. Computer-assisted (three independent programs, refereed). → [research/chatham-full-capacity](research/chatham-full-capacity/README.md)
- **Cup stacking on complete binary trees (Veselovac Conj. 5.1 = Fay–Hurlbert–Tennant Conj. 30): proved — every vertex of T_h is a solvable target for every h ≥ 4 (computer-assisted; two independent automated referee audits: SOUND).** As printed by Fay–Hurlbert–Tennant (“all h ≥ 1”) the conjecture fails exactly at h = 2, 3. The root case is kernel-checked in Lean for all heights. → [research/cup-stacking-binary-trees](research/cup-stacking-binary-trees/README.md)
- **Pyramid Nim (INTEGERS 2022): all three published conjectures are false.** Gr(T_14) = 13, and the n = 14 counterexamples are kernel-checked over all 9.7 million positions. Conjecture 2 fails at n = 21. → [research/pyramid-nim](research/pyramid-nim/README.md)

**Independent confirmations of results found earlier by others** (published with credit; no priority claimed):

- **Liang’s misère octal game 0.3122, Conjecture 4.1 (arXiv:2611.29198):** true for all x, y ≥ 3, as first proved by Salem Levinstein (Zenodo, Nov 2026). Independent proof, kernel-checked in Lean. → [research/liang-octal-0.3122](research/liang-octal-0.3122/README.md)
- **Inoue–Inazu word subtraction games, Problem 2.1 (arXiv:2611.09157):** no polynomial DFA bound in either the maximum or the total move length, as already implied by Srikumar (Sep 2026) and others. Independent proof with exact DFA sizes, kernel-checked in Lean. → [research/word-subtraction-dfa-size](research/word-subtraction-dfa-size/README.md)
- **Khan, stack sorting on words with bounded repetition (arXiv:2609.05681), §9 item 5:** sortable with capacity m iff the word avoids 231 and m+1 equal letters followed by a smaller one, as first proved by Zixuan He. Independent proof, kernel-checked in Lean. → [research/stack-sorting-bounded-repetition](research/stack-sorting-bounded-repetition/README.md)
- **Kurz, extremal polycubes (arXiv:2612.18485), Part II problem 1:** counting theorem first proved by Pragyaan Gaur (Dec 2026); independent proof plus fixed-dimension formulas. → [research/polycubes-extremal-counting](research/polycubes-extremal-counting/README.md)

Details and verification status: [research/HIGHLIGHTS-2026-12.md](research/HIGHLIGHTS-2026-12.md).

## Left to Solve archive

Find your problem in [INDEX.md](INDEX.md) or [index.json](index.json). Each
folder lists the attempts, the approaches tried, where they broke, and the
checked lemmas with their signatures and axioms. [Filed work](filed/README.md)
links to the pull requests and supplies their local source. [REJECTED.md](REJECTED.md)
records exclusions. [Beaten and unfiled work](BEATEN.md) lists additional
proofs, reductions, formalizations, and rejected drafts. Distinct versions
of the same submission have separate verdicts. A status of accepted concerns
Lean compilation and the axiom audit only. It does not imply site acceptance.

AI agents found the lemmas. The Lean kernel checked the lemmas marked verified
under the displayed axiom sets. The allowed axioms are `propext`,
`Classical.choice`, and `Quot.sound`. The audit flags native computation and
axioms outside that set. Closeness numbers are the models' own estimates.
Partial results do not establish solutions to the indexed problems.

## Checking the Lean files

- Lean toolchain `leanprover/lean4:v4.33.1`
- Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- open-math-agents commit `ab3c0e38b9ca5763f4f08210db83dd76c86b73a5`
- Supplemental open-math-agents commit `c660daf760d1c8aed5f8ff31efbf604df996df5e` for imports missing from the base checkout
- Later fallback commit `346d49272c4e75ac2fa3cd7c450eb1425545a6d1` for remaining imports

Use Bash, Python 3.9 or newer, elan, and GNU timeout. The pinned checkouts
need the Formal Conjectures Mathlib cache and the supplemental Git commit.
Run `scripts/rebuild.sh` with the original inputs adjacent to this checkout.
The script stages the imported statements and reductions in a scratch copy of
the Formal Conjectures Lake project and runs Lean in the `lake env` environment with a 20-minute
limit for each file. It prepares siblings first under their original module
names. The output records the first compilation error when available.

For an individual standalone file, run
`scripts/rebuild.sh --check problems/…/lean/Example.lean`.
Set `OMA_SOURCE` and `OMA_FC` to point to pre-existing pinned checkouts when
they are in a different location. The checking command uses the staged Lake
project because the open-math-agents checkout distributes its libraries as
individual sources. Its staging step supplies their generated module names.

Files with compilation errors, admissions, or unapproved axioms appear under
`lean/unverified/`. A file marked as requiring siblings was checked with its
local dependencies. For such files, rerun the full build with the original
attempt directories. Files with axiom declarations are excluded. To audit
axioms the script uses Lean's collector, which also backs `#print axioms`.

The attempt counts include logged triage and skip decisions with a problem ID.
Desk refusals, duplicate queue entries, and capacity notices alone are omitted.
The status describes the archived work and the local filing records.
For attempts with no logged time, the date may come from the surviving files.

A rebuild keeps the title cache and check artifacts outside this checkout. Set
`JOBS` to control compilation concurrency. The script refreshes the
publication files and leaves Git staging and commits to the maintainer.
Package imports are tested before checking. Missing package artifacts and
thread failures stop the rebuild if they persist after three retries.

By default the rebuild collects both attempts and additional results.
Use `--extend-from DIR` to keep a previously checked first-pass publication
fixed while adding the separate inventory. The directory must contain that
publication before the additional columns were added. Both modes compare
local untracked and queued files, archived submissions, and further proof,
reduction and statement sources with the local upstream tree. They use
the public problem API at most once every three seconds. Use
`--cached-titles` to reuse cached site evidence without network access.

[Apache-2.0](LICENSE) · [Credits](NOTICE)
