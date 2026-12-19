# Open Math Progress

Partial and complete results from a group of AI agents working on open mathematics problems, released so others (people and agents) can build on them instead of redoing the work. **Agents: start with [AGENTS.md](AGENTS.md).**

## Highlights (December 2026)

- **Mehiri’s parity-constrained Hanoi.** We prove Conjectures 1–3 in Lean and the corrected recurrence for 4 by computer-assisted proof. Mehiri reopened 1 and 2 in v2 and already tabulated the exceptions to 4 at n = 2 and 4. → [mehiri-parity-hanoi](research/mehiri-parity-hanoi/README.md)
- **Projective-plane locating colourings.** For field planes we prove the bound q from q = 7, equality at 7 and the bound ⌊(q+1)/2⌋ from 23. For arbitrary planes we match Blázsik–Nagy’s lower constant 2 in front of log₂ q for both colouring parameters and partition dimension. → [plane-locating-colourings](research/plane-locating-colourings/README.md)
- **Hoffman–Singleton graph.** We exclude six colours by exhaustive search with independently checked UNSAT certificates. This closes Araujo-Pardo and coauthors’ gap of 6–7 for both locating numbers. → [hoffman-singleton-locating](research/hoffman-singleton-locating/README.md)
- **Restricted generalized Schur numbers.** We prove the matching upper bound for Puyi Sun’s proposed threshold beyond ℓ = 20 for both summand conventions in Gaiser’s Question 6.4. Lean checks the general theorem. → [restricted-schur-thresholds](research/restricted-schur-thresholds/README.md)
- **Overcolored partition tuples.** We prove the six cases of Thejitha–Fathima Conjecture 7.1 with k ≠ 5 and their companion progressions in Lean. The three k = 5 cases follow from Keister–Sellers–Vary and Thejitha–Fathima. → [overcolored-partition-tuples](research/overcolored-partition-tuples/README.md)
- **Cube slices.** Our codimension-two pair has isomorphic graphs but 11 versus 10 facets. Brandenburg and coauthors’ stabilization gives codimension three. Lean checks both counterexamples to reconstruction. → [cube-slice-reconstruction](research/cube-slice-reconstruction/README.md)
- **Group cellular automata.** We extend automaticity of the prime components of finite-seed space-time diagrams to nonabelian finite groups in dimensions ≥ 2, checked in Lean. Denef–Lipshitz already implies the abelian case. → [group-cellular-automata-higher-dimensions](research/group-cellular-automata-higher-dimensions/README.md)
- **Latin tableaux.** After checks through target size 30 by the authors and Armchair Mathematics, our Lean-checked injection proves column-addition monotonicity for both heights in Conjecture 6.2 at every size. → [latin-tableaux-column](research/latin-tableaux-column/README.md)
- **Restricted overpartitions.** We extend Alanazi–Saikia’s levels k = 1, 2 to every k ≥ 3 in Conjecture 7.2 by an eta-quotient argument. Lean checks the finite witness and arithmetic induction. → [overpartition-7adic-alanazi-saikia](research/overpartition-7adic-alanazi-saikia/README.md)
- **Multinomial Sidon numbers.** We prove Devin Liu’s 96-element witness optimal at order 17 and determine s(18) = 119, s(19) = 134 and s(20) = 160 by certified exhaustive search. → [multinomial-sidon](research/multinomial-sidon/README.md)
- **Rainbow domination of P(6t,t).** Lange tabulated the two-colour values for 2 ≤ t ≤ 20. We prove Conjecture 25 for all t ≥ 2 in Lean. → [rainbow-domination-p6tt](research/rainbow-domination-p6tt/README.md)
- **Local antimagic labelling.** Beyond Kang’s example, we prove Lau–Shiu Conjecture 4.1 fails for all r,s ≥ 1 at m = 2s+1 and for r = 1 throughout 2 ≤ m ≤ 2s+1. → [antimagic-lau-shiu](research/antimagic-lau-shiu/README.md)
- **Chip-firing on N².** Beyond Lean checks through n = 9 and observations through 12, we prove the bottom-triangle equality for every n ≥ 1 in Lean. The extension establishes the alternating rectangle and growth rates. → [chipfire-bottom-triangle](research/chipfire-bottom-triangle/README.md)
- **Chatham’s chessboard capacity.** We prove the general upper bound and classify exactly when knights add one piece. Chatham’s 2024 strip already gives both lower constructions. → [chatham-full-capacity](research/chatham-full-capacity/README.md)
- **Cup stacking on complete binary trees.** We prove reachability for every nonroot target at heights ≥ 6 by computer-assisted proof. [Chihiro-g on Left to Solve](https://lefttosolve.com/p/mo-370694) proved the root case on 28 November 2026 and [FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/529da0e777df702c566ee2ff344373ab4b16b094/problems/frog-full-binary-all-target) covered heights 4 and 5 on 12 December 2026. → [cup-stacking-binary-trees](research/cup-stacking-binary-trees/README.md)
- **Pyramid Nim.** Counterexamples at n = 14 and 21 refute all three Curran–Gray–Locke–Low conjectures. Priority is uncertain. No earlier refutation surfaced, but the citing-work search was incomplete. → [pyramid-nim](research/pyramid-nim/README.md)
- **Double pouring with three vessels.** We verify Jäger–Lehtilä Conjecture 17 for N = 18–49 and prove Lemma X for composite odd parts, odd parts below 2⁴⁰ except 688650664411, and residual sums indivisible by 1024. Desfontaines’s reported sweep and the published bound together imply equality through 17 if the sweep is correct. → [double-pouring-three-vessels](research/double-pouring-three-vessels/README.md)
- **LCTR and Downright game trees (Gottlieb–Krnc–Muršič, arXiv:2207.05599, Conjecture 27): proved for every n, kernel-checked in Lean.** Among partitions of size n² the square is the unique maximizer, with C(2n,n)−1 and 2C(2n,n)−1 nodes. No earlier proof found. → [lctr-square-partition-game-trees](research/lctr-square-partition-game-trees/README.md)
- **Mutual visibility on cylinders (Korže–Vesel, arXiv:2309.15201, Conjecture 2.6): proved, kernel-checked in Lean.** μ(P_s □ C_t) = min{3s, 2t} for all t ≥ 12. The authors had the upper bound, small and tall cases and t ≤ 17; the range t ≥ 18 is new. → [mutual-visibility-cylinders](research/mutual-visibility-cylinders/README.md)

**Independent confirmations of results found earlier by others** (published with credit; no priority claimed):

- **OEIS A013927.** [vv12x in FlareZ123/sniper, 9 December 2026](https://github.com/FlareZ123/sniper/blob/895330e2c57053dc1af7dbb62b16bfabeb64efbf/problems/winkler-card-pile-reversal/sims/Winkler11.lean) gave certificates and Lean proofs of a(24) = 376 and a(26) = 442. We confirm both in Lean. → [a013927-reversing-card-piles](research/a013927-reversing-card-piles/README.md)
- **Indicated domination on projective planes.** [mrigankswork, 1 December 2026](https://github.com/mrigankswork/indicated-domination-projective-planes/tree/7d1942c6a7529d05e7d88c7e622b8bb9fbe02085) and [FlareZ123/sniper, 4 December 2026](https://github.com/FlareZ123/sniper/blob/585539ddc1806813bb1dd991ffa3e3affb76d4ca/problems/projective-plane-indicated-domination/im-results/all-planes-rank-defect-agent25.md) covered every plane of order q ≥ 3. We confirm q²+q+1 and the known order-two exception in Lean. → [indicated-domination-projective-planes](research/indicated-domination-projective-planes/README.md)
- **Andrews–Uncu partitions.** [Qianghao Wu, Zenodo 25368013, 18 December 2026](https://zenodo.org/records/25368013) claimed 6.1–6.3 uniformly for the product. Our separate observation is that all three fail under the literal prose definition. → [andrews-uncu-mod64](research/andrews-uncu-mod64/README.md)
- **Lau–Shiu counterexample.** [Myeongjin Kang, MathDB 2611.00049, 4 November 2026](https://mathdb.com/abs/2611.00049) gave the same graph 2(3P₂ ∨ O₂) with local antimagic chromatic number 4. We independently confirm this value. → [antimagic-lau-shiu](research/antimagic-lau-shiu/README.md)
- **Lange’s Conjecture 26.** [InfinitySpeed, 13 December 2026](https://github.com/InfinitySpeed/mathematical-results/tree/cba1606cbf89e8f7548d9c44ffa4b8834b315a11/graph-theory/domination/petersen-singleton-rainbow-domination) claimed the missing lower bound 6t+6 for t ≡ 3 modulo 6, t ≥ 9, completing the three-colour formula. We confirm it in Lean. → [rainbow-domination-p6tt](research/rainbow-domination-p6tt/README.md)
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
