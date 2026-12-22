# Prior work

Two AI searches were made on 22 December 2026, one for every number of distances and one for three distances at all large orders. Neither found a single circle that is balanced at three or more distances for all large orders. Both searches had gaps, listed below, so we make no claim about priority.

## One circle

* **[Aldred, Bailey, McKay and Wanless](https://doi.org/10.1093/biomet/asu036)** (*Biometrika* 101, 2014, 943–956; [open copy](https://users.cecs.anu.edu.au/~bdm/papers/CircularDesigns.pdf)) are the source of the question. They call the circles *idempotent Eulerian circular sequences*.
  * [Theorem 1, p. 948](https://users.cecs.anu.edu.au/~bdm/papers/CircularDesigns.pdf#page=6) gives distances 1 and 2 for every order from 6 on. They report an exhaustive computer search that rules out order five or less.
  * [Proposition 1](https://users.cecs.anu.edu.au/~bdm/papers/CircularDesigns.pdf#page=5) is the construction from one developed row.
  * [Section 5, p. 949](https://users.cecs.anu.edu.au/~bdm/papers/CircularDesigns.pdf#page=7) gives the example of order 17 at three distances and asks about further examples and greater distances.
  * [Section 8, p. 955](https://users.cecs.anu.edu.au/~bdm/papers/CircularDesigns.pdf#page=13) comes back to three distances: "Are there other such designs with only $`n(n-1)`$ inner plots?"
  * Conjecture 1 of that paper is a different question. It allows equal neighbours, has length $`n^2`$ and concerns two distances.
* **Distance 1 alone** is easy: take an Euler circuit through all ordered pairs of different treatments.
* **[McKay's MathOverflow answer](https://mathoverflow.net/a/457919)** (2023) is about unordered pairs at two distances. It also prints the ordered example of order 17.
* **Order 18.** [A deposit by Adam Henriksson](https://doi.org/10.5281/zenodo.25361393) (17 December 2026) gives a family of quasigroups. With $`p=17`$, $`c=14`$ in its formula (1) and its second list, follow $`(x,y)\mapsto(y,F(x,y))`$ from $`(0,1)`$. This gives one circle of length 306 that is balanced at distances 1, 2 and 3. It fails at distance 4, where only 204 different pairs occur. The draft does not mention circles. The observation is ours. Two other tables give order 18 after a relabelling: [one by Taggart Tufte](https://github.com/taggarttufte/algebra-hunt/blob/af17deecbd54023ac5d4950cc6ece112d65fbd97/verify/W20-q14-q18/tables/w20_q18_ansatz_m17.table) (August 2026) and [one by Eli Davarashvili](https://doi.org/10.5281/zenodo.25183878) (14 December 2026). Details are on our [earlier page](../three-distance-circular-designs/PRIOR_WORK.md).
* **Orders 19 to 33 and all odd multiples of 243** are on our [earlier page](../three-distance-circular-designs/README.md).

## Many circles: already known

If the ordered pairs may be shared among several circles, the statement for every fixed $`k`$ and all large $`n`$ is **not new**.

* **Circles of two lengths.** [Lamken and Wilson](https://doi.org/10.1006/jcta.1999.3005) (*J. Combin. Theory Ser. A* 89, 2000, 149–200) proved a general theorem on decompositions of edge-coloured complete graphs. We use the form stated by [Hartmann](https://doi.org/10.1002/jcd.10013) (*J. Combin. Des.* 10, 2002, 239–255; [preprint, Theorems 2 and 3](https://www.math.uni-rostock.de/math/pub/preprints/preprint/2001/pre01_02.pdf#page=4)). Give each ordered pair one arc of each of $`k`$ colours, and take as patterns the circles on $`2k+1`$ and on $`2k+2`$ vertices, where colour $`d`$ joins each vertex to the one $`d`$ steps ahead. With at least $`2k+1`$ vertices no two vertices are joined by two arcs, as the theorem requires. Every vertex has one arc in and one out of each colour, and $`2k+1`$ and $`2k+2`$ are coprime, so the numerical conditions hold for every $`n`$ and a decomposition exists for all large $`n`$. It also follows from Wilson's theorem alone, see §2 of [the proof](proof-every-distance.md). This short deduction was made in our search.
* **Circles of one fixed length** $`s>k`$, for large $`n`$ with $`s\mid n(n-1)`$. These are *perfect Mendelsohn designs*. See [Corollary 21 in Hartmann's preprint](https://www.math.uni-rostock.de/math/pub/preprints/preprint/2001/pre01_02.pdf#page=16), which credits Zhang for the earlier existence result for large orders. This is not the Zhang of 2020 below. There is a [survey by Bennett](https://doi.org/10.1016/S0378-3758%2800%2900245-7) (*J. Statist. Plann. Inference* 94, 2001, 121–138).
* **Explicit families:** [Hsu and Zhou](https://arxiv.org/abs/1307.7455), and [Klimov](https://arxiv.org/abs/2604.01105), whose example of order 26 uses 130 cycles of length 5.

**Why this does not give one circle.** Two circles that share a treatment can be cut there and joined. This keeps all pairs at distance 1, but it changes pairs at distance 2 and beyond. The theorems above say nothing about this. The proofs on this page are about exactly this step.

## Tools

* **Wilson's theorem.** For every set $`K`$ of block sizes, pairwise balanced designs with block sizes in $`K`$ exist for all large orders that satisfy two divisibility conditions. It is due to R. M. Wilson, [*An existence theory for pairwise balanced designs*, parts I](https://doi.org/10.1016/0097-3165%2872%2990028-3) and [II](https://doi.org/10.1016/0097-3165%2872%2990029-5) (*J. Combin. Theory Ser. A* 13, 1972) and [III](https://doi.org/10.1016/0097-3165%2875%2990067-9) (18, 1975, 71–79). Theorem 1 uses it as an outside result. The referee did not see part III itself. The use was compared with the statement in the [Encyclopedia of Mathematics](https://encyclopediaofmath.org/wiki/Pairwise_balanced_design).
* Transversal designs from finite fields, and Hall's theorem, are standard.

## What the searches could not settle

* **[Xiande Zhang, *Short k-radius sequences, k-difference sequences and universal cycles*](https://doi.org/10.1002/jcd.21711)** (*J. Combin. Des.* 28, 2020, 509–524) cites the source paper. We could read only the abstract. The k-radius sequences there ask only that each pair occurs *somewhere* within a distance. We could not read how "k-difference sequences" are defined or for which orders they are built. So we cannot exclude an overlap with our theorems.
* **Papers that cite the source.** OpenAlex counts eight. We could identify six, and its lists of citing works did not load. None of the six, as far as we could read them, has a single circle at three or more distances.
