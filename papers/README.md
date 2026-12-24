# Draft papers

One folder per result. Each folder has a README in plain words, the paper as PDF and TeX, and programs that check the statements (`check/run.sh`). Folders marked **Lean** also have a Lean 4 file; the README there says which statements it proves.

**What to know before you use them**
- The proofs were found and written with AI (Claude and GPT models). Other AI sessions refereed them. **No human expert has checked them, and nothing is peer reviewed.** Each README says what was checked and how.
- Each README names the people who asked the question and the earlier work that we found. If you know an earlier proof, please open an issue, and we will credit it.
- A paper may later move to a repository of its own. The folder here stays.

## Geometry

- [Covering a diamond-shaped body by smaller copies of itself](covering-crosspolytope/) (**Lean**)
- [Covering the octahedron and its relatives with more, smaller copies](crosspolytope-more-copies/) (**Lean**)
- [When are the points closer to a than to 0 closed under addition?](bisector-semigroup-inner-product/) (**Lean**)
- [Grasshoppers on the corners of an icosahedron](grasshoppers-icosahedron/) (**Lean**)
- [Which pairs of points have these distances?](pairs-from-summed-distances/)
- [When does an extra junction help to move masses between three points?](lipschitz-free-p-spaces-three-points/)
- [How long is a piece of a closed geodesic on a doubled polygon the shortest way?](doubled-polygon-geodesics/)

## Points, masses and charges in balance

- [Which Archimedean solids are central configurations?](archimedean-solids-central-configurations/)
- [Three rings of equal masses in space: exactly one shape keeps its shape](double-antiprism-central-configurations/)
- [Two rings of masses that circle a common centre: three shapes, or two if all masses are equal](twisted-crowns-central-configurations/)
- [Balance points of a charged polygon with a charge in the middle](polygon-central-charge-equilibria/)

## Words and patterns

- [Words with more than n^(3/2) inequivalent abelian squares](abelian-square-types/)
- [Thresholds for powers and antipowers in binary words](antipower-thresholds/)
- [The diagonal threshold for powers and antipowers has exponent four](antipower-diagonal-exponent/)
- [The exact five-block antipower threshold for binary words](five-block-antipower-threshold/)
- [How many extra digits fit into a string without too much repetition?](binary-insertion-seven-thirds/)
- [How many places in a repetition-free word accept one more letter?](squarefree-insertion-density/)
- [Larger twins in ordered uniform matchings](twins-ordered-matchings/)
- [How many different neighbours are there in a random word?](distinct-pairs-geometric-words/)

## Graphs, trees and networks

- [Finite abelian groups that are not critical groups of non-separable maps](critical-groups-of-maps/) (**Lean**)
- [On the integrity of Kneser graphs](kneser-graph-integrity/)
- [Minimum coprime labelings of generalized Petersen graphs](minimum-coprime-petersen/)
- [Larger homometric sets in trees](homometric-sets-trees/)
- [Hausdorff distances between partially resolved trees are NP-hard](hausdorff-tree-distances/)
- [The fewest digitally convex sets in k-trees and block graphs](digitally-convex-sets-minima/)
- [How many randomly placed sensors watch over a tree-shaped power network?](power-domination-random-sets-trees/)

## Games and moves

- [The domination game on large king graphs](domination-game-king-graphs/)
- [The four-pile pebbling game: the exact threshold for even k](four-pile-pebbling-game/)
- [A chess piece that always goes exactly k steps](prince-tours-even-boards/) (**Lean**)
- [The shortest lost game of 2048 on boards with even sides](shortest-lost-game-2048/)
- [Flipping checkerboards in one direction only](switching-checkerboards-one-direction/) (**Lean**)

## Probability and statistics

- [At least one of many events: what if only every four of them are independent?](k-wise-independent-union-constants/) (**Lean**)
- [When does the average say nothing about the spread?](mean-and-spread-independence/)
- [The median and the mode of the Poisson distribution of order k](poisson-order-k-median-mode/)
- [Correlation of paths in random orientations of G(n,p)](random-orientation-path-correlation/)
- [First-fit deposition on finite graphs: the average density of a multilayer parking model](first-fit-deposition-graphs/)
- [When does a stretched random error contain the original error?](generalized-gaussian-zeros/)
- [Will a favourable mutation survive the first n generations? Bounds for generalized Poisson offspring](survival-bounds-generalized-poisson/)
- [Constrained-degree percolation on regular trees: exact critical time and monotonicity](constrained-degree-percolation-trees/)
- [The partition function of the two-species open exclusion process at roots of unity](asep-partition-function-roots-of-unity/)
- [Herd immunity in a model with households: an epidemic needs more immune people than vaccination at random, and more still if people meet more at home](household-herd-immunity/) (**Lean**)
- [How many steps from any state to any other? The lifted TASEP, a particle model on a ring](lifted-tasep-diameter/) (**Lean**)
- [Which network spreads a product most slowly? Bounds for the Bass model with recovery](bass-sir-network-bounds/)
- [Can every simple dependence between two quantities be mixed from associative ones? Two questions on copulas](associative-copula-mixtures/) (**partly Lean**)
- [How likely is a beta variable to stay below its mean, or below a point near it?](beta-distribution-shifted-mean/) (partly computer-assisted)
- [Baccara: is there only one optimal way to play?](baccara-equilibrium-uniqueness/) (computer-assisted)
- [How far is a normal pair from independence, if we count the work of moving probability?](earth-movers-correlation-normal/) (**partly Lean**)
- [How far from the binomial law are data that vary too little? Quadratic bounds for the information divergence](divergence-orthogonal-polynomials/) (main theorem in **Lean**, one part computer-assisted)
- [Many transmitters and a receiver that hears only plus or minus: taking turns is optimal for up to 102328 transmitters, not for 102329](one-bit-receiver-many-users/) (computer-assisted)
- [How many ways can a B-tree grow? A conjectured formula that is right up to m = 28 and wrong from m = 29](b-tree-histories-asymptotics/) (from 29 on in **Lean**, up to 28 computer-assisted)
- [How far from its mean can a sum of many small symmetric effects be? A sharp Chebyshev inequality for symmetric infinitely divisible laws](chebyshev-infinitely-divisible/) (computer-assisted, two independent programs; by hand for small distances)
- [How long does a fair game keep you ahead? Long positive stretches of mean-zero random walks](pathak-random-walk-series/) (main theorem in **Lean**)

## Analysis, polynomials and recurrences

- [How far does a polynomial with rotational symmetry keep away from zero?](fold-symmetric-polynomials-boundary-value/) (**Lean**)
- [How fast can a polynomial of odd degree grow?](odd-degree-polynomial-growth/)
- [When does the ratio vector determine a real-rooted polynomial?](ratio-vectors-real-rooted-polynomials/) (**Lean**)
- [Take terms out of 1 − x + x²/2 − x³/6 + …, and divide 1 by the rest](thinned-exponential-reciprocals/)
- [Do these sequences settle down? Nine conjectures on rational recurrences](rational-recurrences-finite-limits/) (**Lean**)
- [Does it always settle down? Stable equilibria and eight-cycles](stable-equilibria-and-eight-cycles/)
- [The Hornich–Hlawka inequality for functions of the norm](hlawka-functions-of-the-norm/) (**Lean**)

## Applied models

- [Who gets the vaccine first, in a model with a very infectious disease](asymptotic-allocation-final-size/) (**Lean**)
- [When can antenna panels work on their own without losing information?](wax-decomposition-sparse-modules/)

> **Note on links (24 December 2026).** Five of these papers credit work of Zixuan He on Zenodo: [mean-and-spread-independence](mean-and-spread-independence/) (records 25211505 and 25209933), [k-wise-independent-union-constants](k-wise-independent-union-constants/) (24803546), [pairs-from-summed-distances](pairs-from-summed-distances/) (24766715), [binary-insertion-seven-thirds](binary-insertion-seven-thirds/) (25117633) and [lifted-tasep-diameter](lifted-tasep-diameter/) (24701785). On 24 December 2026 the pages of these records were no longer available. We do not know why. The titles, dates and abstracts are still in the DataCite index, for example at [api.datacite.org/dois/10.5281/zenodo.24701785](https://api.datacite.org/dois/10.5281/zenodo.24701785). The credit in the papers stays as it is.
