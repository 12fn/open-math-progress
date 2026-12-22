# Prior work (22 December 2026)

Published results already compute the entire chromosome-by-distance table for every break size. The signed cycle inventory of Alexeev, Pologova and Alekseyev counts genomes by chromosome number and breakpoint cycle lengths. Their §2 explains that the inventory suffices for every $`k\ge2`$. Apply the distance theorem of Alekseyev and Pevzner to each inventory and sum the counts within each table cell. Their §3.3 also uses Gröbner-basis normal forms to compute the optimal packing score for a single pair of genomes. [Alexeev, Pologova and Alekseyev, §2, Theorem 3.1 and Lemma 3.2](https://arxiv.org/pdf/1503.05285v3#page=4) · [Alekseyev and Pevzner, Theorems 4 and 10](https://doi.org/10.1016/j.tcs.2008.01.013)

The one-chromosome, distance-one slice is also known for every break size. A nonreference adjacency matching is one move away if it omits at most $`k`$ reference adjacencies. Matchings cannot differ at exactly one adjacency. For single-chromosome outcomes, summing the published exact-cut counts gives
```math
H_k^1(n,1)=\sum_{s=2}^{\min(k,n)}\binom ns \,\mathrm{A061714}(s)
```
whenever the distance-one column is present. The formula uses the single-coset counts, which count outcomes. [Stevenson, Terauds and Sumner, Proposition 4.7 in the preprint](https://arxiv.org/pdf/2202.01968v2#page=17) · [journal article](https://doi.org/10.1007/s11538-023-01209-5)

The prior-work audit found no uniform fixed-parameter running-time bound for computing the whole table, including the $`2^{O(k^2\log(2k))}(n+1)^{10}`$ bit bound proved here. The inventory formula can visit every partition of $`n`$ even at fixed $`k`$. Citation searches were incomplete. Citation indexes returned different lists, some requests were rate-limited and some records lacked abstracts. The [full audit](AUDIT-PRIOR.md) records the searches, the $`k=2`$ specialization and related work on special breakpoint graphs.
