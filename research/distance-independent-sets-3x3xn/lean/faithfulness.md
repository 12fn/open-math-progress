# Formal scope and interpretation

Use `make lean` from the project root. The runner chooses Lean 4.33.1, reads prebuilt Mathlib dependencies from FC (default `$HOME/lean/formal-conjectures`), and checks both files in sequence with a single Lean worker. It writes Tube.olean within this project. No package downloads or updates are needed.

## All-distance formula

`Tube.lean` proves `Tube.formula (r n : ℕ) : bases r n = dp (start r) n`. The definitions correspond to §1 on page 532 of the [article](https://bibliotekanauki.pl/articles/30146434.pdf#page=2) and §5 of our proof.

* The paper's $\ell$ is $r+1$. All positive integers are represented. The paper uses coordinates starting at 1. Subtract 1 from each to get `Site = Fin 3 × Fin 3` and a layer index in `Fin n`. Each subset corresponds uniquely to the function `Word n` assigning each layer its finite set of selected sites. Pointwise inclusion equals inclusion of the vertex sets.
* `diff` adds the two truncated subtractions. `d` and `D` are the transverse and full Manhattan distances. They equal shortest-path distances by the coordinate argument in §1 of the proof. Lean takes these numerical distances directly.
* `Sep` forces two selected vertices at distance at most $r+1$ to coincide. `Maximal` asserts separation and the reverse inclusion for every separated superset. `bases` is the cardinality of the filtered finite universe of words. `maximal_iff` proves equivalence with separation and `Dom`, explicitly adding a missed vertex in one direction.
* `Profile` is a predicate on radii 0 through $r$ and sites. A `State` holds forbidden and required profiles in that order. `Past` tests forbidden coverage. `Clear`, `Covered` and `Due` implement the three suffix conditions alongside separation in `Accept`. `Allow` tests the first layer. `New` and `NextDue` give the two updated profiles in `step`. `split` is the transition equivalence. `count` sums over words via the head-tail bijection. The recurrence `dp` is defined solely by finite first-layer sums, terminal tests and local updates. It uses classical decisions, so it is a mathematical recurrence rather than an optimized evaluator.
* `initial` relates the empty profiles to maximality. At $n=0$ there is one empty word. Only $n\ge1$ enter the paper's series, which uses a zero constant coefficient.

## Large-distance characterization

`Gaps.lean` proves `Tube.Ordered.characterization`. Here $L=\ell$, $N=n-1$, and the selected centers have indices $0,\ldots,k$ with positions `p` and sites `a`. Values past $k$ are immaterial. The assumptions are $L\ge7$, positions within bounds and strict ordering. `Separated` tests all pairs and `Dominating` tests every site of every layer. `Local` expresses the two end tests, consecutive separation and gap upper bounds for each site. The statement covers the one-center case $k=0$. The conversion to such lists uses the paper proof that a positive-length maximal set is nonempty and no layer can contain two centers in this regime. The Lean lemma starts with the ordered list.

The two printed axiom lists are subsets of propext, Classical.choice (printed as choice), and Quot.sound. The files contain no large finite computations. The mask implementation, coefficient certificates, generating-function algebra, general graph version and minimality are covered by the paper proof and independent arithmetic checks outside Lean.
