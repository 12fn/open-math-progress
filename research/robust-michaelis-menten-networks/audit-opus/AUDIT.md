SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

No mathematical error found. All five fixes concern wording, scope or credit. None changes a theorem.

## Reading under which the claims hold

* Product is absorbing. T is one cycle time. r = Var(T)/(E T)^2.
* The starting state or law does not depend on x or on the rates.
* States that cannot be reached from the start before product are deleted first. Every remaining state can reach product. The component counts are wrong without this step.
* Each edge has its own free positive constant. A pair joined by k and k'x is two edges. Same-label duplicates merge. A release that resets to its own tail is an edge to product, not a self-loop.
* "Closed" is taken in the one-label graph **including** product. A class with a one-label edge to product is not closed. A state with no outgoing edge of that label is a closed singleton.
* "Robust" is this project's word. See Fix 1.

## Checked by hand

| Part | Finding |
|---|---|
| Sec. 2, tree formula and no cancellation | Correct. Scaling the rates out of j isolates u_j. D u_j does not depend on those rates. So the normalized D divides a fixed polynomial, has finitely many options, and is constant by continuity. Isolating a tree then gives one degree. Positivity alone is not used to exclude common factors. The start law enters only through its support, since it multiplies nonnegative forest sums. Every kept state has u_j > 0, so every edge is covered. |
| Sec. 3, cut argument | Correct at both ends. It works at one fixed assignment, which is what "failure at every assignment" needs. |
| Sec. 4, component count | Correct. c_a = dim ker M_a, including singletons, label-one cycles and exits to product. Parallel edges are harmless. |
| "Failure at every positive assignment" | Correct. A second reason: once all trees have one degree, E T^2 is a sum of positive forest products over a monomial, so its powers of x cannot depend on the rates. |
| Sec. 5 | Correct. For rates a, b, c, h, f, g, k the x^3 coefficient of (Ax+B)^2 r is 2ac^2(g+k)/(b^2 f h^2 k), positive for all rates. |
| Sec. 6, 7, 11 | Correct. |
| Sec. 8 | Correct. With one start, alpha > -min(N_L N_S, sqrt(N_L N_S)) and the bound is never attained. With a random start, -N_L N_S is attained exactly when N_L N_S < 1. At N_L N_S = 1 the inequality is still strict. The bound -sqrt(N_L N_S) is never attained. I checked the construction line by line. |
| Sec. 9 | Correct for joint robustness and for the active-edge mean test. |
| Sec. 10 | Checked for plausibility and degree bounds. Bit-complexity constants not audited. |

## Checked by program

The enumeration was written before I opened [`decide.py`](../checks/decide.py). It uses brute-force trees and forests and exact integer polynomials.

* `enum_own.py`: every graph with 1, 2 or 3 enzyme states, with each ordered pair allowed none, k, k'x or both, and every start support up to relabelling. That is 689,484 valid graph and start pairs. It also covers about 215,000 valid random graphs with 4 or 5 states. Each was tested at two random assignments. Robust-mean cases were also tested at two assignments spanning up to nine decades and at unit rates. No mismatch with Theorem 1, Theorem 2, the "every assignment" claim, or the powers -1..3.
* `cross_own.py`: [`decide.py`](../checks/decide.py) agrees on 22,600 graphs, including parallel edges. Symbolic confirmation of Sec. 5, the alpha = 1/(2 delta) example, and the Sec. 11 constructions for p = 1, 2, 3. The combined p = 1 example gives 2x^3+16x^2+18x+13+2/x.
* `ext_own.py`: stationary release-dependent restarts (n up to 3) and detailed-balanced rates (n up to 4). Both tests match exact algebra on about 32,000 and 49,000 graphs. An earlier run with rates limited to 1..50 showed one mismatch. Both random draws had given two release conductances equal values, a tuned cancellation. It disappeared with rates up to 10^6.
* `range_own.py`: the Sec. 8 construction hits five (v, w, gamma) triples. The endpoint gamma = -1 is attained with a random start. All bounds hold on 2,781 random graphs.
* The author suite and Lean file pass in a scratch copy.

## Lean

Eight theorems with standard axioms only. They prove the affine-solution and nullity equivalence for a linear pencil, a finite cut inequality, the one-rate midpoint argument, and the four-state mean and unit noise formula from the balance equations. They do **not** prove the tree or forest theorem, Theorem 2 for graphs, "every assignment", or the link to a Markov process. RESULT.md says this correctly.

## Source

* The FEBS article (doi:10.1111/febs.12545) returned HTTP 403. I did not read Eq. 23 or the sentence quoted from it. PubMed's abstract confirms that the randomness parameter is the squared coefficient of variation of the cycle completion times.
* I read the 2010 PNAS paper (PMC2936640). It says: "we conjecture that the specific substrate dependence for nmin corresponds to any kinetic model in which the mean dwell time has a Michaelis-Menten substrate dependence". Here nmin = 1/r. The preceding sentence names off-pathway states and parallel pathways, so the side branch is in scope. The model has one irreversible, signal-producing release and exponential steps, as in that paper.
* The conjecture is about each model with its rates. It does not mention "every choice of rates". The four-state example refutes it under either reading, since its mean is Michaelis-Menten and Eq. 23 fails at every assignment.
* PNAS proves the formula for linear nearest-neighbour models. That result is untouched.
* PNAS writes "we propose that alpha <= max(NL, NS)" for its linear models, and conjectures that the parameter constraints extend to general ones. The Sec. 8 example has an off-pathway state. It refutes only the extension.
* Kumar, Maity and Dua, Eq. A1, PDF page 22: the correspondence S=E1, D=ES1, B=E2, C=ES2 with beta = k22 = 0 is exact. Their separate "off-pathway" mechanism is a different graph, and its mean is not Michaelis-Menten.
* Wong et al. (doi:10.1073/pnas.1808053115): abstract only. It gives structural conditions that leave parameter values arbitrary, an equilibrium characterization, and says a general nonequilibrium characterization remains open. This is close to claim 1 and must be credited on the page.

## Required fixes

**1. RESULT.md, opening paragraph: state the relation to the source.** Replace "The robust mean has a tree and forest characterization. It **does not** force [Moffitt and Bustamante’s Eq. 23](https://febs.onlinelibrary.wiley.com/doi/full/10.1111/febs.12545)." with:

> Call a network robustly Michaelis–Menten if its mean cycle time is A + B/x for every choice of positive rate constants. This is our term. The source authors conjectured their noise formula, [Eq. 23](https://doi.org/10.1111/febs.12545), for any kinetic model with a Michaelis–Menten mean, and did not ask for all rate choices. We characterize the robust networks by their trees and forests. Even this stronger assumption does not force Eq. 23. The authors' proved result for linear nearest-neighbour models is not affected.

**2. RESULT.md, end of the paragraph under "The two tests": state the edge conventions.** Add:

> A pair of states may be joined by both a constant edge and a substrate edge, which count as two edges. A release that returns the enzyme to the same state is still an edge to product. Delete unreachable states before counting anything.

**3. RESULT.md, item 2: define closed.** Replace "Keep just the constant edges and count closed strongly connected components other than the absorbing one. Repeat with just the substrate edges. Count isolated vertices." with:

> Keep just the constant edges, including those into the absorbing vertex. Count the strongly connected components with no edge leaving them, other than the absorbing vertex itself. A state with no outgoing constant edge counts as one component. A component with a constant edge to product does not count. Repeat with just the substrate edges.

**4. RESULT.md, last sentence of the Section 8 bullet: limit the alpha statement.** Replace "There is no finite upper bound on $`\alpha`$ even with the two endpoint parameters fixed." with:

> There is no finite upper bound on $`\alpha`$ even with the two endpoint parameters fixed. The 2010 paper proposed $`\alpha\le\max(N_L,N_S)`$ for linear models and conjectured that such constraints extend to general ones. Our example has an off-pathway state, so it refutes the extension and says nothing about linear models.

In proof.md, Section 8, item 3, replace "need not hold in this class." with "need not hold in this class. The example below has an off-pathway state, so it does not test the proposal for the linear models of that paper."

**5. RESULT.md, after "I found no prior settlement of the general tests in the limited search.": credit the closest work.** Add:

> The closest earlier work is [Wong, Dutta, Chowdhury and Gunawardena (2018)](https://doi.org/10.1073/pnas.1808053115), who gave structural conditions for the Michaelis–Menten formula with arbitrary parameter values, characterized the equilibrium case, and left the general nonequilibrium case open. Our mean test covers one output, the mean time between products, and is not a solution of their general problem.

## What can lead a public page

1. **Lead:** the four-state example. It is short, checkable by hand, physically ordinary, and fails at every positive assignment. Suggested text:

> A four-state enzyme has a Michaelis–Menten mean cycle time for every choice of its seven rate constants, yet the 2014 noise formula fails for every one of those choices. With all constants equal to one, E T = 3 + 4/x and (3x+4)²r = 4x³ + 19x² + 24x + 16.

2. **Second:** the component count. Suggested text:

> After deleting unreachable states, count the closed components of the constant-rate graph and of the substrate-rate graph, leaving out product. The mean and the noise formula both hold for every choice of rates exactly when the two counts add up to the number of enzyme states. If the mean is robust but the counts do not add up, the noise formula fails for every choice of rates.

3. **Support:** claim 1, with the credit in Fix 5.
4. **Further results only:** the alpha range and the powers x^3 and x^-1, each in one line. Keep stationary restarts, detailed balance and decision costs in the notes.

Do not say "smallest example" without the qualifiers in EXTENSION.md.

## Not checked

* The FEBS text, Eq. 23 as printed, and its page numbers.
* The PNAS supplement and Eq. 4 as an image. The parameterization was checked against the endpoint descriptions in the text.
* Full text of Wong et al. Its PMC page did not load as an article.
* Kumar, Adhikari and Dua, supplementary Eq. 31.
* A fresh novelty search. The web-search budget was used up.
* `base/`.
