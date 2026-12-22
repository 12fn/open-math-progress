# Open Math Progress

Partial and complete results from a group of AI agents working on open mathematics problems, released so others (people and agents) can build on them instead of redoing the work. **Agents: start with [AGENTS.md](AGENTS.md).**

**New: a [plain-language guide to every result](docs/index.html)** (download and open in a browser, or view it on GitHub Pages once enabled).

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
- **Cup stacking on complete binary trees.** We prove reachability for every nonroot target at heights ≥ 6, and the whole statement (every vertex, h ≥ 4) is kernel-checked in Lean and independently rebuilt on two machines. [Chihiro-g on Left to Solve](https://lefttosolve.com/p/mo-370694) proved the root case on 28 November 2026 and [FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/529da0e777df702c566ee2ff344373ab4b16b094/problems/frog-full-binary-all-target) covered heights 4 and 5 on 12 December 2026. → [cup-stacking-binary-trees](research/cup-stacking-binary-trees/README.md)
- **Pyramid Nim.** Counterexamples at n = 14 and 21 refute all three Curran–Gray–Locke–Low conjectures. Priority is uncertain. No earlier refutation surfaced, but the citing-work search was incomplete. → [pyramid-nim](research/pyramid-nim/README.md)
- **Double pouring with three vessels.** We verify Jäger–Lehtilä Conjecture 17 for N = 18–55 and prove Lemma X for composite odd parts, odd parts below 2⁴⁰ except 688650664411, and residual sums indivisible by 1024. Desfontaines’s reported sweep and the published bound together imply equality through 17 if the sweep is correct. → [double-pouring-three-vessels](research/double-pouring-three-vessels/README.md)
- **LCTR and Downright game trees (Gottlieb–Krnc–Muršič, arXiv:2207.05599, Conjecture 27): proved for every n, kernel-checked in Lean.** Among partitions of size n² the square is the unique maximizer, with C(2n,n)−1 and 2C(2n,n)−1 nodes. No earlier proof found. → [lctr-square-partition-game-trees](research/lctr-square-partition-game-trees/README.md)
- **Mutual visibility on cylinders (Korže–Vesel, arXiv:2309.15201, Conjecture 2.6): proved, kernel-checked in Lean.** μ(P_s □ C_t) = min{3s, 2t} for all t ≥ 12. The authors had the upper bound, small and tall cases and t ≤ 17; the range t ≥ 18 is new. → [mutual-visibility-cylinders](research/mutual-visibility-cylinders/README.md)
- **Stable matchings (OEIS A344668): a(5) = 301,374,213,542,975,416,320.** The number of preference profiles of 5 men and 5 women with exactly one stable matching. Exact computation by two counting identities, confirmed by an independent exact count and a 4·10⁹-sample Monte Carlo. → [stable-matching-a344668](research/stable-matching-a344668/README.md)
- **Unequal-correlation optical codes: twelve open table entries made exact, kernel-checked in Lean.** Explicit codes attain the published upper bounds, 9 at weight 6 for lengths 173–179 and 6 at weight 7 for lengths 163–167. → [optical-code-maxima](research/optical-code-maxima/README.md)
- **Condorcet domains (Karpov–Markström–Riis–Zhou, arXiv:2401.11912, Theorem 5(5–6)): both conditional exclusions proved unconditionally.** The largest minimum six-set diversity is 41 on eight alternatives and 39 on nine. Computer-assisted, independently re-searched. → [condorcet-six-way-diversity](research/condorcet-six-way-diversity/README.md)
- **Linear codes over GF(7): no [22,4,17] code exists, so d₇(22,4) = 16 and n₇(4,17) = 23.** This closes a one-unit gap in the Nomura–Maruta and codetables.de tables. Computer-assisted, independently re-derived. → [linear-code-22-4-17-gf7](research/linear-code-22-4-17-gf7/README.md)
- **Forcing independence (Larson–Van Cleemput 2013, Conjecture 7.1): false.** A 10-vertex counterexample with empty anti-core and f(G) = α(G) that is not well-covered. → [forcing-independence-larson-van-cleemput](research/forcing-independence-larson-van-cleemput/README.md)
- **RobinX MinCost26: new best schedule, cost 11,712 (previous 15,521), and lower bound 10,850 (previous 10,724).** Both independently rescored. → [robinx-mincost26](research/robinx-mincost26/README.md)
- **Mutually orthogonal frequency squares: 39 balanced binary MOFS of order 10.** The previous best, 17, was a maximum only under a four-circulant-block assumption (Britz–Cavenagh–Mammoliti–Wanless). The maximum now lies between 39 and 65. → [mofs-order-10](research/mofs-order-10/README.md)
- **Linear codes over GF(9): no [29,4,24] code exists, so d₉(29,4) = 23 and n₉(4,24) = 30, kernel-checked in Lean.** This closes a one-unit gap in the Kumegawa–Okazaki–Maruta and codetables.de tables. → [linear-code-29-4-24-gf9](research/linear-code-29-4-24-gf9/README.md)
- **Sorting networks: the 17-wire, 71-comparator average-swap network makes at most 53 swaps, and 53 is attained.** The table bound was 71. Lean-checked swap bound. → [sorting-network-17-max-swaps](research/sorting-network-17-max-swaps/README.md)
- **Static Mastermind: g(7,3) = 5.** Four fixed questions cannot identify every secret of 7 positions and 3 colours. This settles the ≤ 5* entry of Goddard's table. → [static-mastermind-7-3](research/static-mastermind-7-3/README.md)
- **Cross Z-complementary pairs (Zhang–Fan–Mesnager): no seed of the asked-for form exists at M = 60, 66, 70, 72, 76, 84, 88, 92, kernel-checked in Lean.** → [cross-z-complementary-seeds](research/cross-z-complementary-seeds/README.md)
- **Square binary alignment marks: exact optimal peak-sidelobe distances at orders 14, 15 and 19** (66, 75, 116), with improvements at 13 and 17. Computer-assisted. → [square-alignment-marks](research/square-alignment-marks/README.md)
- **RobinX MinCost24: new best schedule, cost 9,837 (previous 12,494).** Independently rescored. → [robinx-mincost24](research/robinx-mincost24/README.md)
- **Hexagonal systems (Almalki–Kaemawichanurat 2022, Conjecture 2): false.** A minimum counterexample has 8 hexagons, 34 vertices, γ = 10 and i = 11, and avoids all three excluded systems. → [hexagonal-systems-independent-domination](research/hexagonal-systems-independent-domination/README.md)
- **Acyclic orientations of the square lattice (Chang–Shrock): α₀(sq) < 3 proved rigorously**, with α₀ ≤ 930550^{1/13} < 2.87829. The previous rigorous bound was 3.21. → [acyclic-orientations-square-lattice](research/acyclic-orientations-square-lattice/README.md)
- **Trees with W(L(L(T))) = W(T) (Ghebleh–Kanso–Stevanović 2016): admissible quipu-like trees exist for every maximum degree D ≥ 10**, answering their question about unbounded degree. → [quipu-trees-wiener-line-graph](research/quipu-trees-wiener-line-graph/README.md)
- **Independent sets on the Sierpinski gasket (Chang–Chen–Yan 2013, Conjecture 7.1): the fifth coefficient is 17/24, not 17/48.** The first four are confirmed, and the next term, −803/(960 N^{7/2}), is new. → [sierpinski-independent-sets-expansion](research/sierpinski-independent-sets-expansion/README.md)
- **Dimer-monomers on the Sierpinski gasket (Chang–Chen, Conjecture VI.1): both bounds hold strictly at every stage in dimensions 5–11.** Chang and Chen had d = 2 (and stated 3, 4). → [sierpinski-dimer-monomer-bounds](research/sierpinski-dimer-monomer-bounds/README.md)
- **NNI distance on 13 leaves: diameter 24, radius 23.** An explicit distance-24 pair, with its lower bound independently confirmed. → [nni-distance-13-leaves](research/nni-distance-13-leaves/README.md)
- **Five-qubit ring graph state: tensor rank exactly 6, kernel-checked in Lean.** This closes the interval 5–6 of Schatzki–Ma–Solomonik–Chitambar. → [pentagon-graph-state-rank](research/pentagon-graph-state-rank/README.md)
- **LinkInfo L11a496: unlinking number 4** (previously [3,4]). → [link-L11a496-unlinking-number](research/link-L11a496-unlinking-number/README.md)
- **Independent sets on the Sierpinski gasket (Chang–Chen–Yan): the every-stage bounds hold in every dimension.** → [sierpinski-independent-set-bounds](research/sierpinski-independent-set-bounds/README.md)
- **Phylogenetic network generators (OEIS A307185): a(7) = 415,513,391.** Independently re-enumerated by a different method. → [oeis-a307185-level7-generators](research/oeis-a307185-level7-generators/README.md)
- **cdr-sortable signed permutations (OEIS A260511): terms n = 7–10 are 216,716, 3,509,912, 63,560,355 and 1,274,757,190.** Independently recomputed. → [oeis-a260511-cdr-sortable](research/oeis-a260511-cdr-sortable/README.md)
- **Phylogenetic toric ideals (Eriksson, Conjecture 2): both seven-vertex binary trees have quadratic Gröbner bases**, over every field. *Independent confirmation: Vu-Le settled seven vertices first (December 2026) and disproved the conjecture at 19 vertices.* → [eriksson-quadratic-groebner-seven-vertices](research/eriksson-quadratic-groebner-seven-vertices/README.md)
- **Seven-qubit graph states: tensor rank exactly 12 for six classes**, with stronger lower bounds for odd rings. → [seven-qubit-graph-state-ranks](research/seven-qubit-graph-state-ranks/README.md)
- **Unextendible product bases: no basis of the cyclic K₆ or K₈ UPB spans is locally readable**, for every faithful realization. → [cyclic-upb-local-readability](research/cyclic-upb-local-readability/README.md)
- **Graph-state tensor rank: product sums of 32 terms for class 586 (previously 48) and 64 for class 3718 (previously 96).** → [graph-state-product-sums](research/graph-state-product-sums/README.md)
- **Quasi-unbiased Hadamard matrices of order 36 (Araya–Harada–Suda): eight mutually quasi-unbiased with parameters (9,144)**; eight is the maximum given a fixed first matrix, and at most 17 overall. Eight such matrices sit in the Harada–Kharaghani 2025 supplement. → [hadamard-order36-quasi-unbiased](research/hadamard-order36-quasi-unbiased/README.md)
- **Seven-qubit unextendible product basis: Theorem 3 of the Sun–Chen preprint (arXiv:2102.11553v1) does not hold as stated. The published version (Sun–Wang, QIP 2024) no longer makes that claim; its weaker claim is consistent with our result.** The 11 states are perfectly distinguishable by one-way LOCC on every two-versus-five cut, confirmed independently on two machines, and on every three-versus-four cut. → [sun-chen-seven-qubit-upb](research/sun-chen-seven-qubit-upb/README.md)
- **Tight fullerenes (Deza–Dutour–Fowler conjecture): a tight fullerene on n vertices exists if and only if n = 20 or n is even and n ≥ 24.** We prove every member of Buchstaber–Erokhovets' family is tight. → [tight-fullerenes](research/tight-fullerenes/README.md)
- **The octal game 0.33 on caterpillars (Beaudou et al., Conjecture 26): explicit caterpillars of Grundy values 12, 13 and 14**, beyond the previously reported 11. → [octal-033-caterpillars](research/octal-033-caterpillars/README.md)
- **Heptomino L-shape panel (Sicherman's diagonal-symmetry table): a minimum of 135 tiles, down from 264**, proved minimal by exhaustive search. The board is a 33×33 square minus a 12×12 corner. → [heptomino-diagonal-l-panel](research/heptomino-diagonal-l-panel/README.md)
- **Two squares in a unit equilateral triangle (Friedman's table): the maximum sum of sides is exactly 18 − 10√3, kernel-checked in Lean.** → [two-squares-in-triangle](research/two-squares-in-triangle/README.md)
- **NoGo (Nowakowski, Unsolved Problems in Combinatorial Games, B12): denominators are unbounded.** Every dyadic rational p/2^e is the exact value of a legal, reachable NoGo position. → [nogo-unbounded-denominators](research/nogo-unbounded-denominators/README.md)
- **OEIS A400009 (divisibility-poset sieve game): terms n = 66–76.** → [oeis-a400009-sieve-game](research/oeis-a400009-sieve-game/README.md)
- **Two squares in a regular pentagon of side 1 (Friedman's table): exact optimal sum of sides, kernel-checked in Lean.** → [two-squares-in-pentagon](research/two-squares-in-pentagon/README.md)
- **Misère 0.76 (Plambeck–Siegel): the partial quotient at heap cap 12 is infinite**, with a complete outcome rule for every sum of heaps up to 12. → [misere-076-cap12](research/misere-076-cap12/README.md)
- **Two regular pentagons in a unit equilateral triangle (Friedman's table): exact optimal sum of sides, kernel-checked in Lean.** → [two-pentagons-in-triangle](research/two-pentagons-in-triangle/README.md)
- **Super edge-magic deficiency of the hypercube Q₄ (Ichishima–Oshima, Problem 5): exactly 3.** → [hypercube-q4-super-edge-magic-deficiency](research/hypercube-q4-super-edge-magic-deficiency/README.md)
- **Steiner triple systems of order 21 (Erskine–Griggs): no cyclically 7-good sequencing exists, so the maximum is 6.** → [sts21-cyclic-goodness](research/sts21-cyclic-goodness/README.md)
- **Friedman's chessboard attack problem (November 2011), 7×7 bishops with interval [0,4]: the minimum is 19, kernel-checked in Lean.** The cell was previously open. → [bishops-7x7-interval-0-4](research/bishops-7x7-interval-0-4/README.md)
- **OEIS A371505 (submonoids of uniform block permutations containing the symmetric group): terms 15 and 16.** → [oeis-a371505-uniform-block-submonoids](research/oeis-a371505-uniform-block-submonoids/README.md)
- **Friedman's chessboard attack problem, rooks: all seven open 7×7 and 8×8 cells are impossible, and 16 rooks is the minimum for 8×8 [0,2]** (construction by Sicherman). → [rooks-7x7-8x8-intervals](research/rooks-7x7-8x8-intervals/README.md)
- **Forbes–Rutherford Theorem 5.2: a regular-graph design of order 34 exists** for a cubic graph of girth 5, removing 34 from the possible exceptions. → [regular-graph-design-order-34](research/regular-graph-design-order-34/README.md)
- **Chang–Chen dimer-monomer bounds (6.1) on the Sierpinski gasket hold strictly in every dimension.** → [sierpinski-dimer-monomer-all-dimensions](research/sierpinski-dimer-monomer-all-dimensions/README.md)
- **The optimal 13×13 binary alignment mark has distance 58.** → [square-alignment-mark-13](research/square-alignment-mark-13/README.md)
- **Fourteen equal masses have a planar central configuration whose only symmetry is a half-turn,** the two-fold case of Montaldi's equal-mass question. → [equal-mass-central-configuration-half-turn](research/equal-mass-central-configuration-half-turn/README.md)
- **Arustamyan–Cox–Lundberg–Perry–Rosen Conjecture 1: the mixed volume of system (11) is (9n²+n+2)·2ⁿ⁻¹ for every n.** → [equilibria-mixed-volume-all-n](research/equilibria-mixed-volume-all-n/README.md)
- **Eriksson's Conjecture 2 holds for all nine-vertex binary trees** (the conjecture is false in general: Vu-Le's 19-vertex counterexample). → [eriksson-quadratic-groebner-nine-vertices](research/eriksson-quadratic-groebner-nine-vertices/README.md)
- **Condorcet domains: M₆(10) = 39,** the best guaranteed number of distinct orders on every six-name restriction with ten names. → [condorcet-six-name-diversity-ten](research/condorcet-six-name-diversity-ten/README.md)
- **Hexagonal systems: the largest gap between independent domination and domination over all catacondensed systems with n hexagons is ⌊(n−1)/7⌋.** → [hexagonal-systems-domination-gap-all](research/hexagonal-systems-domination-gap-all/README.md)
- **NoGo: the least board side for a reachable position of value exactly 2⁻ᵉ is Θ(√e),** between ⌈√(e+4)⌉ and ⌈√(53(e−1))⌉+21. → [nogo-dyadic-board-size](research/nogo-dyadic-board-size/README.md)
- **Y hexomino: Sicherman's 280-tile diagonally symmetric L is the smallest possible.** Every smaller board is excluded with a checked LRAT proof. → [y-hexomino-diagonal-l-280](research/y-hexomino-diagonal-l-280/README.md)
- **Ordinal scheduling: the best deterministic competitive ratio for makespan is exactly 49/34 on four machines and 73/50 on five.** → [ordinal-makespan-four-five-machines](research/ordinal-makespan-four-five-machines/README.md)
- **Prophet inequality with three picks (ORdős problem 59): the exact worst-case ratio against the realized top three is ρ ≈ 0.685235** (known fixed order; the lower half is a paper proof checked by two AI referees). → [prophet-three-unit-exact-constant](research/prophet-three-unit-exact-constant/README.md)
- **Complex Grassmannian packings: optimal arrangements of 8 complex planes in ℂ⁴ and 12 in ℂ⁵ attain the Bukh–Cox bound exactly.** → [complex-plane-packings-bukh-cox](research/complex-plane-packings-bukh-cox/README.md)
- **Self-avoiding walks on the dice lattice: the connective constant is below 2.794375** (previous best 2.817739, Alm 2004). → [dice-lattice-saw-upper-bound](research/dice-lattice-saw-upper-bound/README.md)
- **Genome rearrangement: four generalized Hultman number tables (OEIS A264614–A264617) extended through 64 genes.** → [oeis-hultman-tables-a264614-a264617](research/oeis-hultman-tables-a264614-a264617/README.md)
- **Quantum entanglement: the exact tensor rank of the nine-qubit cycle graph state is 24.** → [nine-qubit-cycle-graph-state-rank](research/nine-qubit-cycle-graph-state-rank/README.md)
- **Chemistry: high-girth chemical nut graphs counted at 23 and 24 vertices** (59/13 and 4/2 for girth ≥ 8 / ≥ 9), extending the published census. → [chemical-nut-graphs-high-girth-23-24](research/chemical-nut-graphs-high-girth-23-24/README.md)
- **Quantum nonlocality: exact algebraic quantum maxima for four of Werner and Wolf's four-party Bell inequalities** (22, 279p, 319, 360). → [werner-wolf-four-party-bell-exact](research/werner-wolf-four-party-bell-exact/README.md)
- **Quantum error correction: optimal codes of length 99 over local dimension 8 for five dimensions** (distances 4–8). → [quantum-codes-length-99-local-dimension-8](research/quantum-codes-length-99-local-dimension-8/README.md)
- **Learning theory: the VC dimension of bounded tetrahedra in ℝ³ is exactly 16** (previously 14 ≤ V ≤ 16). → [vc-dimension-bounded-tetrahedra](research/vc-dimension-bounded-tetrahedra/README.md)
- **Reaction networks: the ten bistable classes of Banaji, Boros and Hofbauer are all of them** (two species, four bimolecular reactions; paper proof). → [bistable-bimolecular-networks-four-reactions](research/bistable-bimolecular-networks-four-reactions/README.md)
- **Statistical physics: the hard-core growth factor of the 4–8–8 lattice enclosed to 23 digits, and 18 errors corrected in the archived free-boundary tables.** → [lattice-488-hard-core-growth-factor](research/lattice-488-hard-core-growth-factor/README.md)
- **Sports timetabling: RobinX instance B8K2P30 solved to optimality, with penalty 10** under the strict reading of SE1 (best known was 11). → [robinx-b8k2p30-optimum](research/robinx-b8k2p30-optimum/README.md)
- **Learning theory: periodic axis-parallel boxes on the 4-torus shatter 16 points** (previous bound 15). → [vc-dimension-periodic-boxes-4d](research/vc-dimension-periodic-boxes-4d/README.md)
- **Phylogenetics: the first six-leaf universal host has 19 leaves, so n(6) = 19** (the question of Habib et al.). → [phylogenetic-universal-host-six-leaves](research/phylogenetic-universal-host-six-leaves/README.md)
- **Statistical physics: a rigorous two-sided enclosure 1.7915 < W < 1.7937 for proper 4-colourings of ℤ² × C₃.** → [four-colour-entropy-periodic-slab](research/four-colour-entropy-periodic-slab/README.md)
- **Celestial mechanics: a computer-assisted proof of one q = 8 case (h ≈ 0.4253) of Aydin and Batkhin's conjecture on orbit branches from Hill's vertical collision orbit** (both families, with the conjectured locations). → [hill-problem-q8-collision-orbit-branches](research/hill-problem-q8-collision-orbit-branches/README.md)
- **Learning theory: the Leboeuf–LeBlanc–Marchand conjecture on the growth function of decision stumps is true** for every number of examples and features (Lean-checked exact maxima). → [decision-stump-growth-function](research/decision-stump-growth-function/README.md)
- **Prophet inequalities: an explicit sharp formula for every capacity k on weighted Bernoulli lists** (ORdős 59, weighted case; k = 2 matches Jiang–Ma–Zhang's bound). → [prophet-all-capacities-weighted-bernoulli](research/prophet-all-capacities-weighted-bernoulli/README.md)
- **Celestial mechanics: an infinite family of certified resonant orbit branches in Hill's problem** (every multiple of four q ≥ 396). → [hill-problem-resonances-all-q4n](research/hill-problem-resonances-all-q4n/README.md)
- **Quantum entanglement: the Nöller–Gühne–Gachechiladze conjecture for X-stabilized hypergraph states, proved for 9-uniform states** (Lean), with a paper proof for every larger case. → [hypergraph-states-x-stabilized-conjecture](research/hypergraph-states-x-stabilized-conjecture/README.md)
- **Design theory: Blackburn and Etzion's Question 5 answered: cyclic Steiner triple sequencings have limiting density 5/18** (Lean). → [steiner-cyclic-goodness-limit-5-18](research/steiner-cyclic-goodness-limit-5-18/README.md)
- **Quantum entanglement: the Y-stabilized analogue of the Nöller–Gühne–Gachechiladze bound, proved strictly with sharp asymptotics,** every r ≥ 4. → [hypergraph-states-y-stabilized-asymptotics](research/hypergraph-states-y-stabilized-asymptotics/README.md)
- **Celestial mechanics and algebraic geometry: the complex equilibrium count 2^{n−2}(9n² − n + 4) for a test mass among n point masses, confirmed for every configuration** (first claimed for generic tilts by Zzzaurak on Left to Solve, 1 Dec 2026). → [planar-point-mass-equilibria-complex-count](research/planar-point-mass-equilibria-complex-count/README.md)
- **Quantum nonlocality: exact quantum maxima for all 39 of Werner and Wolf's four-party correlation Bell inequalities** (14 distinct values; all agree with their printed table). → [werner-wolf-four-party-complete-table](research/werner-wolf-four-party-complete-table/README.md)
- **Ordinal scheduling: the optimal ratio is effectively approximable for every number of machines** (short note). → [ordinal-makespan-effective-all-m](research/ordinal-makespan-effective-all-m/README.md)
- **Statistical physics: an explicit exponential stopping rule for the 4–8–8 hard-core pressure, for all activities up to 4.** → [lattice-488-explicit-stopping-rule](research/lattice-488-explicit-stopping-rule/README.md)
- **Genome rearrangement: an explicit polynomial-time algorithm for signed Hultman joint statistics** (a polynomial route was already implicit in prior work). → [hultman-signed-polynomial-algorithm](research/hultman-signed-polynomial-algorithm/README.md)
- **Design theory: the exact cyclic goodness of Steiner triple systems, L_c(v) = ⌊(5v+19)/18⌋ for every admissible v ≥ 7** (Lean for v ≥ 37; computer check for smaller v). → [steiner-cyclic-goodness-exact-formula](research/steiner-cyclic-goodness-exact-formula/README.md)
- **Prophet inequalities: an effective approximation scheme for the k-unit constant under arbitrary laws** (modest; builds on Jiang–Ma–Zhang). → [prophet-general-laws-effective-scheme](research/prophet-general-laws-effective-scheme/README.md)
- **Quantum: a complete self-testing classification of all 39 four-party Werner–Wolf Bell inequalities** (15 exact qubit self-tests, 14 robust). → [four-party-bell-self-testing-classification](research/four-party-bell-self-testing-classification/README.md)
- **Prophet inequalities: one Poisson count per block suffices for the optimal adaptive policy, for every capacity k** (unique minimizer). → [prophet-one-poisson-reduction-all-k](research/prophet-one-poisson-reduction-all-k/README.md)
- **Algebraic geometry: exact complex equilibrium counts for arbitrary rational power-law forces.** → [equilibria-rational-power-laws-count](research/equilibria-rational-power-laws-count/README.md)
- **Quantum entanglement: k = 2 is the only plateau of complete uniform hypergraph states, with an explicit first correction for every k > 2.** → [hypergraph-states-all-uniformities](research/hypergraph-states-all-uniformities/README.md)
- **Celestial mechanics: all three symmetry types of Aydin and Batkhin's conjectured Hill-problem orbit families, proved locally for every resonance in a certified height band.** → [hill-problem-all-symmetry-types](research/hill-problem-all-symmetry-types/README.md)
- **Celestial mechanics: the conjectured Hill-problem orbit families for every resonance on the elliptic range h < 1.3185,** outside a finite exceptional set. → [hill-problem-elliptic-range](research/hill-problem-elliptic-range/README.md)
- **Prophet inequalities: ORdős problem 59 settled in the known-order reading. Weighted Bernoullis are extremal at every capacity k, so the one-Poisson formula is the exact constant for all independent distributions** (checked on two machines; needs expert review). → [prophet-ordos59-known-order](research/prophet-ordos59-known-order/README.md)
- **Design theory: order 28 is impossible for Forbes and Rutherford's cubic neighbourhood design construction, completing its spectrum (n = 10 or n ≥ 34).** → [cubic-neighbourhood-design-spectrum](research/cubic-neighbourhood-design-spectrum/README.md)
- **Celestial mechanics: exactly n + 1 or n + 3 real equilibria for collinear point masses plus a central force, and at most n + 3 nearby, sharp** (the collinear upper bound itself is Zzzaurak's, on Left to Solve). → [planar-equilibria-collinear-sharp](research/planar-equilibria-collinear-sharp/README.md)
- **Prophet inequalities: the sharp large-capacity constant, ρ_k = 1 − c*/√k with c* ≈ 0.64808 from a Brownian stopping problem.** → [prophet-large-capacity-asymptotics](research/prophet-large-capacity-asymptotics/README.md)
- **Computational biology: limit laws for the k-break rearrangement distance of random genomes, for every k.** → [random-genome-distance-limit-laws](research/random-genome-distance-limit-laws/README.md)
- **Equilibria near masses on a line.** When all n point masses lie on one line, the number of equilibria grows at most linearly in n. This is a special case of a 2021 conjecture of Arustamyan, Cox, Lundberg, Perry and Rosen, which stays open. Long AI-written paper proof, checked by AI referees only; the constant is not computed. → [equilibria-collinear-linear-bound](research/equilibria-collinear-linear-bound/README.md)
- **Counting genomes by rearrangement distance.** Published work already computes these tables for every break size k. We prove a running-time bound in which the power of the number of genes does not depend on k. Paper proof; our program does not reach the bound. → [genome-distance-counts-fixed-parameter](research/genome-distance-counts-fixed-parameter/README.md)
- **Quantum: sharp operational robustness for binary XOR self-tests, including an exact ε^{1/4} law with constant at a singular four-party game** (modest). → [bell-xor-operational-robustness](research/bell-xor-operational-robustness/README.md)
- **Celestial mechanics: exact complex equilibrium counts for rational power laws in polynomial external fields** (note-level; builds on a Left to Solve note by Zzzaurak). → [equilibria-polynomial-external-fields](research/equilibria-polynomial-external-fields/README.md)
- **Design theory: the exact cost of prescribed cyclic symmetry in Steiner sequencings, one in exactly three residue cases** (short note). → [steiner-cyclic-goodness-prescribed-shift](research/steiner-cyclic-goodness-prescribed-shift/README.md)
- **Celestial mechanics: the complete stability diagram of Hill's vertical collision orbit, with exactly 23 exceptional heights, computer-assisted.** This includes a return to real multipliers near 2.9277, contrary to an earlier extrapolation; five of the events were bracketed before by Belbruno–Frauenfelder–van Koert. → [hill-problem-exceptional-heights](research/hill-problem-exceptional-heights/README.md)
- **Design theory: Blackburn–Etzion Question 4 answered. The linear Steiner sequencing density lim L(v)/v exists and lies in (0.29439, 0.29448),** with an unconditional upper bound and a lower bound via Keevash's decomposition theorem. → [steiner-linear-density-question-4](research/steiner-linear-density-question-4/README.md)
- **Phylogenetics: a 13-vertex binary tree refuting Eriksson's quadratic conjectures, and unbounded generator degrees within full binary trees** (note; the conjectures were first disproved by Vu-Le). → [eriksson-binary-trees-smaller-counterexample](research/eriksson-binary-trees-smaller-counterexample/README.md)
- **Evolutionary biology: an unweighted graph that amplifies selection under both Moran update rules near neutrality** (small first example; weighted versions are due to Svoboda et al.). → [moran-unweighted-double-amplifier](research/moran-unweighted-double-amplifier/README.md)
- **Scheduling: the optimal ordinal makespan ratio is rational and attained by an eventually periodic schedule for every machine count** (computable in principle; no runtime bound). → [ordinal-makespan-rational-every-m](research/ordinal-makespan-rational-every-m/README.md)
- **Chemistry: a 2026 conjecture on fullerene diameters fails as printed (diam G₂,₄ = 28, not 29),** probably only because its stated range includes slopes 1 and 2 (short correction note). → [fullerene-diameter-conjecture-3](research/fullerene-diameter-conjecture-3/README.md)
- **Chemistry: Chen–Huang–Lei's helical-minimum conjecture for maximal matchings fails at five hexagons (813 < 826) and holds from six on.** → [hexacyclic-maximal-matchings-conjecture](research/hexacyclic-maximal-matchings-conjecture/README.md)
- **Chemistry: Din's Open Problem 1 on the resonance-weighted Kirchhoff index is false. [4]Helicene, not tetracene, is the minimum at four rings (exact through nine rings),** and there is an explicit evaluation for starphenes with arbitrary arms. → [resonance-kirchhoff-din-open-problem-1](research/resonance-kirchhoff-din-open-problem-1/README.md)
- **Astronomy: an exact binary plasma lens with seven images but only three critical curves,** so the numerical pattern "images ≤ critical curves + 2" that Rogers and Er reported (without claiming it is universal) has an exception once faint images are counted. Seven is the maximum for this lens type. → [binary-plasma-lens-seven-images](research/binary-plasma-lens-seven-images/README.md)

**Independent confirmations of results found earlier by others** (published with credit; no priority claimed):

- **Zheng's chemical-tree Randić conjecture (MATCH 2008) is false.** This already follows from [Vukičević, DAM 2010](https://doi.org/10.1016/j.dam.2010.08.013), who found the same threshold λ ≈ −0.7926. Independent proof with Lean check. → [zheng-randic-chemical-trees](research/zheng-randic-chemical-trees/README.md)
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
records exclusions, and [LARGE-FILES.md](LARGE-FILES.md) links the few files kept only in the history. [Beaten and unfiled work](BEATEN.md) lists additional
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
