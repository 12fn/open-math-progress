# Proofs for the generalized books

The [README](README.md) has the credits and the checking status. Sections 1 to 4 were checked by one AI referee in an earlier wording. Section 5 is newer. A second AI referee checked all five sections in the present wording.

## 1. The graph and the labels

$`S_n`$ is the star with a centre and n leaves, $`P_m`$ the path with m vertices, and × the Cartesian product. So $`S_n\times P_m`$ has $`N=m(n+1)`$ vertices:

- the *spine* $`c_1,\dots,c_m`$, a path that comes from the centre of the star;
- for each leaf $`r=1,\dots,n`$ a *row* (page) $`v_{r,1},\dots,v_{r,m}`$, also a path;
- the edges $`c_iv_{r,i}`$.

There are no edges between different rows. We need a bijection to $`\{1,\dots,N\}`$ such that adjacent labels are coprime.

As in Theorem 5.1 of Diefenderfer and coauthors, label $`c_i`$ by i. For each row r choose a permutation $`x=(x_1,\dots,x_m)`$ of 1, …, m, and label $`v_{r,i}`$ by $`mr+x_i`$. Row r then uses exactly the labels mr + 1, …, mr + m. So all labels from 1 to N are used once, and the spine is fine because it carries consecutive numbers. What is left to check for row r is

```math
\gcd(i,\,mr+x_i)=1\quad(1\le i\le m),\qquad \gcd(mr+x_i,\,mr+x_{i+1})=1\quad(1\le i<m).\qquad\text{(1)}
```

## 2. Only small primes matter

For a prime $`p\le m`$ and a permutation x, *mark* the remainder of $`x_i`$ modulo p whenever

- p divides i, or
- $`i<m`$ and p divides $`x_i-x_{i+1}`$.

**Lemma 1.** The permutation x satisfies (1) in row r exactly when, for every prime $`p\le m`$, the remainder of $`-mr`$ modulo p is not marked.

*Proof.* A prime that divides both i and $`mr+x_i`$ is at most m, and then $`-mr\equiv x_i`$ is marked. A prime that divides both $`mr+x_i`$ and $`mr+x_{i+1}`$ divides their difference. That difference is not zero and has absolute value at most $`m-1`$. So the prime is less than m, and again $`-mr\equiv x_i`$ is marked. Conversely, if $`-mr\equiv x_i`$ is a marked remainder, then p divides $`mr+x_i`$ and also i or $`mr+x_{i+1}`$, so (1) fails. ∎

**Period.** Let L be the product of the primes $`p\le m`$ that do not divide m. If p divides m, then $`-mr`$ is always 0 modulo p. Otherwise it depends only on r modulo p. So the test in Lemma 1 depends only on r modulo L. Going from r to r + L adds mL to the labels.

**Consequence.** If a finite list of permutations contains, for each r = 1, …, L, one that passes the test, then $`S_n\times P_m`$ is prime for **every** $`n\ge1`$. As a rule, take the first permutation on the list that passes.

## 3. Width 12 by hand

Here $`-12r\equiv0`$ modulo 2 and 3, and only 5, 7 and 11 depend on r. For the four orders, the marks for 5, 7 and 11 come from the columns 5 and 10, the column 7, the column 11, and the jumps between neighbours that are divisible by one of these primes:

| Order | columns 5, 10 | column 7 | column 11 | jumps divisible by 5, 7 or 11 | marks mod 5, 7, 11 |
|---|---|---|---|---|---|
| 2 3 4 5 6 7 8 9 10 1 12 11 | 6, 1 | 8 | 12 | 1 to 12 (11) | 1, 1, 1 |
| 6 7 10 9 8 5 12 11 2 3 4 1 | 8, 3 | 12 | 4 | 5 to 12 (7) | 3, 5, 4 |
| 12 11 2 3 4 5 6 7 8 9 10 1 | 4, 9 | 6 | 10 | none | 4, 6, 10 |
| 12 11 8 9 10 1 2 3 4 5 6 7 | 10, 5 | 2 | 6 | none | 0, 2, 6 |

In the first two lines the jump gives the mark that is already there: 1 and 12 are both 1 modulo 11, and 5 and 12 are both 5 modulo 7.

*The primes 2 and 3.* All jumps in the four orders are 1, 3, 7, 9 or 11, so none is even. In the even columns there are only odd numbers. So for 2 only the remainder 1 is marked. The jumps divisible by 3 are

- 10 to 1 in the first and third line,
- 7 to 10, 8 to 5, 11 to 2 and 4 to 1 in the second,
- 11 to 2 in the third,
- 11 to 8 and 10 to 1 in the fourth,

and all these numbers have the remainder 1 or 2. The columns 3, 6, 9, 12 contain 4, 7, 10, 11, then 10, 5, 2, 1, then 2, 5, 8, 1, then 8, 1, 4, 7. None is divisible by 3. So for 3 exactly the remainders 1 and 2 are marked. In no line is 0 marked for 2 or 3, and these primes never exclude an order.

*Conclusion.* The four marks modulo 5 are 1, 3, 4, 0. Modulo 7 they are 1, 5, 6, 2, and modulo 11 they are 1, 4, 10, 6. In each case they are different, so for a given r each of the three primes excludes at most one of the four orders. At least one order passes. **Hence $`S_n\times P_{12}`$ is prime for every $`n\ge1`$.** ∎

## 4. Widths 8 to 16

[CERTIFICATES.md](CERTIFICATES.md) prints a list of permutations for each width from 8 to 16, with all marks. The files `rows8` to `rows16` contain the same lists for the programs. For each r = 1, …, L at least one line of the list passes. This is a finite check of

```math
105+70+21+210+385+2310+2145+2002+15015=22263
```

classes. It is done by [verify.py](verify.py) directly from (1), by [tables.py](tables.py) from the marks and from (1), and by the referee's program [audit/books.py](audit/books.py). By Section 2 this proves:

**Theorem.** For $`8\le m\le16`$ and every $`n\ge1`$, $`S_n\times P_m`$ has a prime vertex labeling.

**Why 16?** The search was not continued beyond this width. The source quotes a theorem of Pillai (Proposition 6.1, p. 687): for every $`k\ge17`$ there are k consecutive integers of which none is coprime to all others. This does not forbid orders in which only *neighbours* are coprime. So it is no obstacle for the method used here.

## 5. What the theorem of Haxell, Pikhurko and Taraz gives

The deduction in this section was made by the prior-work audit, checked again for this page, and then checked by a second AI referee. All three are Claude agents. No human expert has checked it.

**Definitions** ([p. 482 of their paper](https://opikhurko.warwick.ac.uk/E/HaxellPikhurkoTaraz11jc.pdf#page=2)). A graph is *d-degenerate* if every non-empty subgraph has a vertex of degree at most d. A graph G is *s-separable* if for every subgraph G′ there is a set S of at most s vertices of G′ such that each component of G′ − S has at most half of the vertices of G′.

**Their Theorem 2.** For every $`d\ge1`$ there is a number n′ such that every bipartite d-degenerate graph of order $`N\ge n'`$ that is s(N)-separable is prime, where

```math
s(N)=N^{\,1-\frac{10^6d}{\ln\ln N}} .
```

**Corollary for books.** There is a number $`N_0`$ such that $`S_n\times P_m`$ is prime for all $`m,n\ge1`$ with $`m(n+1)\ge N_0`$. So all but finitely many generalized books, over all widths together, are prime.

*Proof.* We check the three assumptions with d = 2, for all m and n at once. Let $`N=m(n+1)`$.

*Bipartite.* Colour $`c_i`$ with the parity of i, and $`v_{r,i}`$ with the parity of i + 1. Along the spine, along a row, and from the spine to a row the colour changes. The theorem asks nothing about the sizes of the two classes. For the record: they are equal if m is even, and differ by n − 1 if m is odd. In every bipartite graph the larger class has at least N/2 vertices, so there is room for the even labels.

*2-degenerate.* Let H be a non-empty subgraph. If H contains a vertex of some row, take the one with the smallest column in that row. Its left neighbour is not in H, so its only possible neighbours are the one to the right and the one on the spine. If H contains no row vertex, it is part of the path $`c_1\cdots c_m`$ and has a vertex of degree at most 1.

*Separable.* We show that every generalized book of order N is $`2\sqrt N`$-separable. Let G′ be a subgraph with $`N'`$ vertices.

- If $`m\le\sqrt N`$ and $`N'\ge2m`$, let S be the set of spine vertices in G′. There are at most m. What is left lies in the separate rows, so each component has at most $`m\le N'/2`$ vertices.
- If $`m\le\sqrt N`$ and $`N'<2m`$, let S be all of G′. It has fewer than $`2m\le2\sqrt N`$ vertices.
- If $`m>\sqrt N`$, choose a column i such that at most $`N'/2`$ vertices of G′ lie in the columns before i, and at most $`N'/2`$ in the columns after i. Let S be the set of vertices of G′ in column i. There are at most $`n+1=N/m<\sqrt N`$. Edges join only equal or neighbouring columns, so each remaining component lies on one side of column i.

It remains to compare $`2\sqrt N`$ with s(N) for d = 2. We have $`s(N)\ge2\sqrt N`$ as soon as

```math
\frac{2\cdot10^6}{\ln\ln N}+\frac{\ln2}{\ln N}\le\frac12 ,
```

which holds for all large N. So Theorem 2 applies to every book with N at least some $`N_0`$. For given $`N_0`$ there are only finitely many pairs (m, n) with $`m(n+1)<N_0`$. ∎

**What this does not give.**

- *No threshold is stated.* On p. 483 the authors quote an estimate of Spiess for the case of trees: $`10^{10^{100}}`$ vertices are enough. They add that they "make no attempt to optimize the constants".
- *As it is stated, the theorem says nothing about books of moderate size.* Let $`m\ge2`$, so that $`N\ge4`$. If $`\ln\ln N<2\cdot10^6`$ then $`s(N)<1`$ for d = 2, and also for every larger d. Then the set S would have to be empty, and a connected graph is not separable in this way. Such a book contains a cycle, so it is not 1-degenerate, and d = 1 cannot be used. So for $`m\ge2`$ the assumption can hold only for at least $`e^{e^{2000000}}`$ vertices. (The books of width 1 are stars, and for them nothing is needed.) This concerns the statement, not the best that the method can do.
- *No labeling is written down.*

So for each width from 8 to 16 the case of large n was known since 2011 without a bound. Section 4 gives all n.
