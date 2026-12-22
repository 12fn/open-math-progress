# Further cases: a plan with three blocks, and three more pairs

> **Checking status (22 December 2026): AI-generated, no human review.** Everything on this page was written by an AI referee and checked by two more AI sessions, the second on our other machine. The referees (Anthropic Claude) found these cases while reading the two main results. The session that prepared this page (also Claude) followed the arguments and confirmed every number with its own programs, which share no code with the referees'. Nothing here is in Lean. No separate search for earlier work was made.

Notation is as in the [README](README.md): $`n=4p-1`$ objects, $`m=nt+r`$ weighings, $`P(n,r,t)`$ the formula that is exact for large $`t`$.

## A. A complete plan with three blocks

**There is an anomaly for $`n=1279`$ objects at $`t=3`$, $`r=1029`$, that is with $`m=4866`$ weighings.** The plan has been built and checked in full.

Theorem 2 needs $`h\ge65536`$. The same construction works here with $`h=128`$, so $`p=320`$, $`d=2h+1=257`$ and $`z=pt+d=1217`$. The steps are those of [proof.md](proof.md#realizing-the-competing-graph-at-a-controlled-number-of-weighings):

1. **The plan.** Part I uses Hadamard matrices of orders 28 and 128. Part II uses $`s=1`$, one Hadamard matrix of order 640, and 640 columns of one of order 644. The last one exists because 643 is a prime of the form $`4k+3`$. The program builds all 4866 rows and confirms equation (3) entry by entry. By (4), the determinant is $`4(t+1)\,c_F(z)^2/t^2`$.
2. **The formula.** Here $`d<p`$ and $`d>2\cdot640/5`$. So $`P=4(t+1)\,c_D(z)^2/t^2`$ for a bipartite graph $`D`$ of degree $`d`$ on 640 vertices, exactly as in the proof.
3. **The comparison.** By (1), $`\log(c_F(z)/z^{640})`$ is bounded below with the exact numbers of closed walks in $`F`$ of length up to 12, and a geometric series for the longer ones. For $`D`$ the odd traces vanish, the second trace is $`640d`$, and every even trace is at least $`2d^k`$. In exact fractions this gives

```math
\log\frac{\det(X^{\mathsf T}X)}{P(1279,1029,3)}>7.96\cdot10^{-6}.
```

The advantage is tiny but strict. The program is [explicit_1279.py](checks/explicit_1279.py).

## B. Three more pairs

The [reduction for the six optima](six-optima/proof.md#reduction-to-four-sparse-graph-problems) works for $`r=n-10`$ whenever $`p\ge16`$. It asks only for a trace-minimal graph among the cubic bipartite graphs on $`2p`$ vertices. If its characteristic polynomial is $`(z^2-9)\,Q_{2p}(z^2)`$, then for all sufficiently large $`t`$

```math
P(4p-1,4p-11,t)=4p^2(t+1)\,(pt+2p-6)^2\,Q_{2p}\bigl((pt+p-3)^2\bigr)^2 .
```

| $`(n,r)`$ | $`p`$ | $`Q_{2p}(u)`$ | rests on |
|---|---:|---|---|
| $`(83,73)`$ | 21 | $`u^2(u-1)(u-2)^2(u-5)^4(u^2-5u+2)^4(u^3-9u^2+20u-4)`$ | a list of 2510 graphs, see below |
| $`(139,129)`$ | 35 | $`(u-1)^4(u-2)(u-6)(u^2-6u+2)^5(u^2-6u+3)^4(u^2-6u+6)^5`$ | the 2006 paper, Lemma 4.11 |
| $`(251,241)`$ | 63 | $`u^{14}(u-2)^{27}(u-6)^{21}`$ | the 2006 paper, Lemma 4.8 |

**The pairs (139,129) and (251,241)** need no new search. The [2006 paper](https://www.csun.edu/~ba70714/publications/tracemin.pdf#page=14) already shows which graphs are trace-minimal among all cubic graphs on 70 and on 126 vertices, and prints their characteristic polynomials (Lemma 4.11 with the table on manuscript p. 15, and Lemma 4.8 with $`q=2`$). These graphs are bipartite. So only the step from sparse to dense graphs is added. As a test, [more_orders.py](checks/more_orders.py) builds one graph for each order, the Harries graph and Tutte's 12-cage, and finds the same polynomials.

**The pair (83,73) depends on a computer enumeration.** The graphs that matter are the cubic bipartite graphs on 42 vertices without cycles shorter than eight. The referee's program found 2510 classes and confirmed by a weighted count that none is missing. It took 21 minutes on ten processor cores and is [included](six-optima/audit-opus/enum_vertex_rooted.cpp). The second session did not repeat that exhaustive run. With a different method, random removal and repair of edges, it also found 2510 classes and no more. A later referee session repeated the exhaustive search with a separate program: it fixes a root and its 22 nearest vertices, lists the ways to join the remaining 20 vertices, and again finds exactly these 2510 classes, in about 70 seconds on one core. This is the number published as [OEIS A260813](https://oeis.org/A260813). The graphs are in [order42.txt](checks/order42.txt). In exact arithmetic the program confirms that:

* they are 2510 graphs, no two of them isomorphic,
* the least number of eight-cycles is 56, and 13 of the graphs have it,
* the full comparison of traces has a single winner, and its polynomial is the one in the table.

So the formula for $`(83,73)`$ holds if no class is missing from the list. Two exhaustive programs of different design say so, and no proof assistant has checked them. Less would do: only graphs with at most 56 eight-cycles matter. Every vertex lies on at least ten eight-cycles, because 24 paths of four steps end in at most 14 vertices, and $`56\cdot8/42<11`$. So it is enough to search from a vertex that lies on exactly ten.
