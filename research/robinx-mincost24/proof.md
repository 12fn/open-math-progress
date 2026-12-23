# A schedule and a lower certificate for the priced MinCost24 instance

## The precise instance

Take the bytes of [MinCost24.xml](sources/MinCost24.xml) from the [RobinX instance link](https://robinxval.ugent.be/validator/Repository/CostOptimization/Instances/MinCost24.xml). The league contains teams 0 through 23. The format is one compact round robin, there are no additional games, the constraint groups are empty, and the objective is CR. Following [the repository paper, §§2, 4.4](https://biblio.ugent.be/publication/8660937/file/8660938.pdf), let $`p(h,a,r)`$ be the XML cost with team1 equal to the home team $`h`$, team2 equal to the away team $`a`$, and slot $`r`$.

**Domain qualification.** The slot resource list runs from 0 to 45. This conflicts with literal compactness if every listed resource is deemed available. The table supplies exactly one price for each of the $`24^2\cdot23`$ triples on slots 0 through 22, including unused diagonal entries, with no prices at all thereafter. These facts are checked in [check.py](check.py). The first 23 rounds of the [original Uthus data](http://daviduthus.org/srrmvp.zip), after subtracting one from the round index, agree entry for entry by [compare.py](compare.py). The [public solution](sources/incumbent.xml) uses precisely this prefix and scores exactly its stated value there. We take the 23 priced slots as the playable rounds. Both certificates in this paper concern that fully specified problem. There is no assumption that an absent price is zero. Even for an extension allowing extra slots which preserves the old prices and admits the same schedules, the witness would still give an upper bound. Extending the lower bound would need a separate argument.

An admissible schedule is a list of triples with distinct endpoints in the team set and a playable round, covering each unordered pair once and each (round, team) once. These are exactly the match and team-round requirements of [Problem 1, p. 2](https://arxiv.org/pdf/2210.08292#page=2) with the home choice retained. If using the paper's undirected formulation, give each match the cheaper orientation in its assigned round. Because each pair occurs only once and there are no other restrictions on the home team, this gives the same minimum as the directed formulation. We evaluate actual directed prices on the witnesses.

## Upper bound by construction

The full construction is [the XML list of games](certificates/MinCost24.xml). For each game, append its endpoints in increasing order to a list of pairs, and append both corresponding (round, team) entries to a list of appearances. The first list consists of all $`\binom{24}{2}=276`$ pairs with no repetition. The second, sorted, equals the full ordered list of $`23\cdot24=552`$ round-team combinations. In particular each round contains exactly 12 disjoint games. Summing the directed prices by round gives the following vector in order from slot 0.

```
151 533 335 268 431 331 470 409 485 412 360 377 413 424 211 236 387 648 541 664 465 578 708
```

The sum is **9837**. Applying the same checks to the public file gives **12494**. Thus the witness is feasible and saves **2657**. This is a finite computation on the two supplied lists. [check.py](check.py) carries it out using exact integer arithmetic. Independently, [compare.py](compare.py) checks the game count and collects a bit for each opponent and each date for every team. All bits required are present. With 552 appearances this implies exact multiplicity. It prices each game directly from Uthus's file and prints the vector. [Lean](lean/Result.lean) checks both schedules and totals via permutation proofs and kernel reduction.

## Lower bound by weighted counting

Number 828 rows starting from zero. The first 276 are increasing pairs in lexicographic order. Row $`276+24r+i`$ is the occurrence of team $`i`$ in round $`r`$. A directed game $`g=(h,a,r)`$ covers a set $`I_g`$ of three rows, its unordered pair and its two occurrences. A legal schedule partitions the rows.

Assign an integer $`u_i`$ to every row. For any odd set $`S`$ of rows define $`b_S(g)=1`$ if at least two rows of $`I_g`$ lie in $`S`$, zero otherwise. In a legal schedule $`A`$,

```math
\sum_{g\in A} b_S(g)\le \lfloor |S|/2\rfloor .
```

Indeed each counted game uses at least two different rows of the set, and different games cannot use the same row. This includes the case that one game uses three rows of the set, in which case it still counts once. These are standard inequalities: halving and adding the row equations of $`S`$ and rounding down gives a $`\{0,1/2\}`$-Chvátal–Gomory cut (Caprara and Fischetti, *Mathematical Programming* 74 (1996), 221–235, [doi:10.1007/BF02592196](https://doi.org/10.1007/BF02592196)). When $`S`$ is an odd set of teams in one round, it is the odd-cut inequality for matchings, which van Doornmalen, Hojny, Lambers and Spieksma add to the traditional formulation in [§4.2, inequality (6)](https://arxiv.org/pdf/2210.08292). Only the particular sets and multipliers are from this work.

Let $`D>0`$ be integral and let $`w_S\le0`$ be an integer for each of a supplied list of such sets. Suppose for every possible directed game with distinct teams we have

```math
\sum_{i\in I_g}u_i+\sum_S w_S b_S(g) \le D p(g).
```

Summing over a legal schedule uses each $`u_i`$ once. Multiplication of the counting inequality by the nonpositive $`w_S`$ reverses its direction. Consequently

```math
D\sum_{g\in A}p(g) \ge
\sum_i u_i + \sum_S w_S \lfloor |S|/2\rfloor.
```

In [lower.dual](certificates/lower.dual) the first line contains $`D`$ and the number of sets. The next 828 lines give the row integers. Each subsequent line gives one multiplier followed by the distinct row indices of its set. [check_bound.py](check_bound.py) verifies signs, indices, odd cardinalities and all $`24\cdot23\cdot23=12696`$ price inequalities. For each game it takes the union of the three pairwise intersections of the sets of cut indices incident to its rows. These are exactly the cuts with indicator one, counted once each. With 265 cuts the right hand side is 8,872,601,668 and $`D=1,000,000`$. Since all costs are integral, rounding up proves **8873**. Neither convergence of an LP algorithm nor validity of a floating-point solver report is an assumption of this proof.

This leaves $`8873\le\mathrm{OPT}\le 9837`$ independently certified. The higher lower bound 9040 is a repository report only. The computation does not exclude cheaper schedules.
