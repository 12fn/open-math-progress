# Verified math results — December 2026

December results and independent confirmations. The 19 December 2026 audit compared public work through 18 December, including unreviewed claims. Each linked result describes the earlier coverage and the scope of our contribution.

**Author:** Finnegan Norris, independent researcher. AI disclosure: the proofs, certificates, Lean formalisations and cross-checks were produced by AI agents, directed and checked by the author. Independent agent referees and blind re-computations were used throughout. Write-ups for journal submission are in preparation.

## Highlights

| Problem | Result | How it is verified |
|---|---|---|
| [**Mehiri's four conjectures on the parity-constrained four-peg Tower of Hanoi**](mehiri-parity-hanoi/README.md) | We prove Conjectures 1–3 in Lean and the corrected recurrence for 4 by computer-assisted proof. Mehiri reopened 1 and 2 in v2 and already tabulated the exceptions to 4 at n = 2 and 4. | Conj. 1, 2, 3: **Lean 4, kernel-checked for all n** (`mehiri-parity-hanoi/lean`, `lean2`). Conj. 4: computer-assisted proof (exact certificate plus two paper lemmas), independently refereed; Lean formalisation in progress. |
| [**Cup stacking on complete binary trees**](cup-stacking-binary-trees/README.md) | We prove reachability for every nonroot target at heights ≥ 6 by computer-assisted proof. [Chihiro-g on Left to Solve](https://lefttosolve.com/p/mo-370694) proved the root case on 28 November 2026 and [FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/529da0e777df702c566ee2ff344373ab4b16b094/problems/frog-full-binary-all-target) covered heights 4 and 5 on 12 December 2026. | Computer-assisted (`cup-stacking-binary-trees/grind3`): replayed solutions for all depths of T_4–T_20, a uniform construction for large weights with a paper proof, exact checkers with mutation tests; two independent automated referee audits, both SOUND. Independent root confirmation: **Lean 4, kernel-checked for all h** (`cup-stacking-binary-trees/lean`). |
| [**Pyramid Nim**](pyramid-nim/README.md) | Counterexamples at n = 14 and 21 refute all three Curran–Gray–Locke–Low conjectures. Priority is uncertain. No earlier refutation surfaced, but the citing-work search was incomplete. Gr(T_14) = 13, Gr(M_14(13,10)) = 15, Gr(T_14^2) = 10 and Gr(M_21(8,8)) = 4. | n = 14: **Lean 4, kernel-checked** over the full table of 9,694,845 positions (`pyramid-nim/lean`). n = 21: three independently written solvers agree (91.5 billion positions); not formalised. |

- **Projective-plane locating colourings.** For field planes we prove the bound q from q = 7, equality at 7 and the bound ⌊(q+1)/2⌋ from 23. For arbitrary planes we match Blázsik–Nagy’s lower constant 2 in front of log₂ q for both colouring parameters and partition dimension. → [plane-locating-colourings](plane-locating-colourings/README.md)
- **Hoffman–Singleton graph.** We exclude six colours by exhaustive search with independently checked UNSAT certificates. This closes Araujo-Pardo and coauthors’ gap of 6–7 for both locating numbers. → [hoffman-singleton-locating](hoffman-singleton-locating/README.md)
- **Restricted generalized Schur numbers.** We prove the matching upper bound for Puyi Sun’s proposed threshold beyond ℓ = 20 for both summand conventions in Gaiser’s Question 6.4. Lean checks the general theorem. → [restricted-schur-thresholds](restricted-schur-thresholds/README.md)
- **Overcolored partition tuples.** We prove the six cases of Thejitha–Fathima Conjecture 7.1 with k ≠ 5 and their companion progressions in Lean. The three k = 5 cases follow from Keister–Sellers–Vary and Thejitha–Fathima. → [overcolored-partition-tuples](overcolored-partition-tuples/README.md)
- **Cube slices.** Our codimension-two pair has isomorphic graphs but 11 versus 10 facets. Brandenburg and coauthors’ stabilization gives codimension three. Lean checks both counterexamples to reconstruction. → [cube-slice-reconstruction](cube-slice-reconstruction/README.md)
- **Group cellular automata.** We extend automaticity of the prime components of finite-seed space-time diagrams to nonabelian finite groups in dimensions ≥ 2, checked in Lean. Denef–Lipshitz already implies the abelian case. → [group-cellular-automata-higher-dimensions](group-cellular-automata-higher-dimensions/README.md)
- **Latin tableaux.** After checks through target size 30 by the authors and Armchair Mathematics, our Lean-checked injection proves column-addition monotonicity for both heights in Conjecture 6.2 at every size. → [latin-tableaux-column](latin-tableaux-column/README.md)
- **Restricted overpartitions.** We extend Alanazi–Saikia’s levels k = 1, 2 to every k ≥ 3 in Conjecture 7.2 by an eta-quotient argument. Lean checks the finite witness and arithmetic induction. → [overpartition-7adic-alanazi-saikia](overpartition-7adic-alanazi-saikia/README.md)
- **Multinomial Sidon numbers.** We prove Devin Liu’s 96-element witness optimal at order 17 and determine s(18) = 119, s(19) = 134 and s(20) = 160 by certified exhaustive search. → [multinomial-sidon](multinomial-sidon/README.md)
- **Rainbow domination of P(6t,t).** Lange tabulated the two-colour values for 2 ≤ t ≤ 20. We prove Conjecture 25 for all t ≥ 2 in Lean. → [rainbow-domination-p6tt](rainbow-domination-p6tt/README.md)
- **Local antimagic labelling.** Beyond Kang’s example, we prove Lau–Shiu Conjecture 4.1 fails for all r,s ≥ 1 at m = 2s+1 and for r = 1 throughout 2 ≤ m ≤ 2s+1. → [antimagic-lau-shiu](antimagic-lau-shiu/README.md)
- **Chip-firing on N².** Beyond Lean checks through n = 9 and observations through 12, we prove the bottom-triangle equality for every n ≥ 1 in Lean. The extension establishes the alternating rectangle and growth rates. → [chipfire-bottom-triangle](chipfire-bottom-triangle/README.md)
- **Chatham’s chessboard capacity.** We prove the general upper bound and classify exactly when knights add one piece. Chatham’s 2024 strip already gives both lower constructions. → [chatham-full-capacity](chatham-full-capacity/README.md)
- **Double pouring with three vessels.** We verify Jäger–Lehtilä Conjecture 17 for N = 18–49 and prove Lemma X for composite odd parts, odd parts below 2⁴⁰ except 688650664411, and residual sums indivisible by 1024. Desfontaines’s reported sweep and the published bound together imply equality through 17 if the sweep is correct. → [double-pouring-three-vessels](double-pouring-three-vessels/README.md)

## Independent confirmations of results found earlier by others

- **OEIS A013927.** [vv12x in FlareZ123/sniper, 9 December 2026](https://github.com/FlareZ123/sniper/blob/895330e2c57053dc1af7dbb62b16bfabeb64efbf/problems/winkler-card-pile-reversal/sims/Winkler11.lean) gave certificates and Lean proofs of a(24) = 376 and a(26) = 442. We confirm both in Lean. → [a013927-reversing-card-piles](a013927-reversing-card-piles/README.md)
- **Indicated domination on projective planes.** [mrigankswork, 1 December 2026](https://github.com/mrigankswork/indicated-domination-projective-planes/tree/7d1942c6a7529d05e7d88c7e622b8bb9fbe02085) and [FlareZ123/sniper, 4 December 2026](https://github.com/FlareZ123/sniper/blob/585539ddc1806813bb1dd991ffa3e3affb76d4ca/problems/projective-plane-indicated-domination/im-results/all-planes-rank-defect-agent25.md) covered every plane of order q ≥ 3. We confirm q²+q+1 and the known order-two exception in Lean. → [indicated-domination-projective-planes](indicated-domination-projective-planes/README.md)
- **Andrews–Uncu partitions.** [Qianghao Wu, Zenodo 25368013, 18 December 2026](https://zenodo.org/records/25368013) claimed 6.1–6.3 uniformly for the product. Our separate observation is that all three fail under the literal prose definition. → [andrews-uncu-mod64](andrews-uncu-mod64/README.md)
- **Lau–Shiu counterexample.** [Myeongjin Kang, MathDB 2611.00049, 4 November 2026](https://mathdb.com/abs/2611.00049) gave the same graph 2(3P₂ ∨ O₂) with local antimagic chromatic number 4. We independently confirm this value. → [antimagic-lau-shiu](antimagic-lau-shiu/README.md)
- **Lange’s Conjecture 26.** [InfinitySpeed, 13 December 2026](https://github.com/InfinitySpeed/mathematical-results/tree/cba1606cbf89e8f7548d9c44ffa4b8834b315a11/graph-theory/domination/petersen-singleton-rainbow-domination) claimed the missing lower bound 6t+6 for t ≡ 3 modulo 6, t ≥ 9, completing the three-colour formula. We confirm it in Lean. → [rainbow-domination-p6tt](rainbow-domination-p6tt/README.md)

## Verification details for the three games

## What "kernel-checked" means here

- Every Lean theorem cited above depends only on the axioms `propext`, `Classical.choice` and `Quot.sound` (`#print axioms` output is in each STATUS file).
- No `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` or `extern` is used.
- Large finite verifications use `decide +kernel`.
- Data generators are untrusted; the kernel checks every entry.
- Definitions follow the source papers; each development has a faithfulness note.

## Layout

- `mehiri-parity-hanoi/` — proofs (`proof.md`, `conj4/`, `U/`), extraction certificate (`extract/`), referee report (`Uaudit/`), Lean (`lean/`: Conj. 1, 3; `lean2/`: Conj. 2).
- `cup-stacking-binary-trees/` — `proof.md`, checkers, `allv2/` (all vertices up to h = 14 and depth ≤ 14), `grind3/` (full conjecture, with both referee audits), `lean/` (root case).
- `pyramid-nim/` — `lean/` (n = 14 disproofs), `verify/` (blind solver, certificate, report), `conjecture2/` (n = 21 disproof of Conj. 2, two further solvers).

## Rebuilding

Lean builds need Lean 4.33.1 and a Mathlib project. Set `FC` to a directory where `lake env lean` works, then run the `build.sh`, `check_all.sh` or `lc.sh` in each `lean*/` folder. Each STATUS or README gives the exact command, runtime and memory. The Pyramid Nim checks need about 21 GB of RAM; the Conjecture 2 build for Mehiri takes about 45 minutes with 4 parallel jobs.
