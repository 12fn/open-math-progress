# Proofs: the asymmetry gap

## 1. Notation

Everything follows B. Jeromin and F. Körner, *Some remarks on two degrees of asymmetry in the traveling salesman problem*, RAIRO Rech. Opér. 22 (1988), 301–308.

Let n ≥ 3, and let C = ($`c_{ij}`$) be a real n × n matrix. Only the entries with i ≠ j matter. We always assume the triangle inequality

```math
c_{ij}\le c_{ik}+c_{kj}\qquad\text{for all distinct }i,j,k.\qquad\text{(TI)}
```

For a vector u put $`c(u)_{ij}=c_{ij}-u_i+u_j`$. Then C(u) also has (TI). The paper defines

- S(C) = +∞, if some pair has sign($`c_{ij}`$) ≠ sign($`c_{ji}`$), and otherwise S(C) = the maximum of $`c_{ij}/c_{ji}`$ over all pairs with $`c_{ji}\ne0`$,
- S(C(u*)) = the minimum of S(C(u)) over all u,
- ST(C) in the same way for round trips: the maximum of V(T)/V(T′) over all tours T with V(T′) ≠ 0. Here V is the length, and T′ is the tour T in the opposite direction,
- d(C) = S(C(u*))/ST(C).

If all numbers in question are 0, we read the maximum as 1.

A *circle* Z is a directed cycle through k ≥ 2 different nodes. Z′ is the same circle in the opposite direction, and c(Z) is the length, the sum of its k entries. A tour is a circle with k = n. A change from C to C(u) does not change the length of any circle.

## 2. A circle and its reversal

**Lemma 1.** Let Z be a circle with k nodes. Then c(Z) ≥ 0. For k ≥ 3 we have c(Z) ≤ (k − 1) c(Z′), and for k = 2 we have c(Z) = c(Z′).

*Proof.* By (TI), used several times, $`c_{ij}`$ is at most the length of any path from i to j through different nodes.

*Two nodes.* Let i, j, k be distinct. Add $`c_{ij}\le c_{ik}+c_{kj}`$ and $`c_{ik}\le c_{ij}+c_{jk}`$. This gives $`0\le c_{kj}+c_{jk}`$. So c(Z) ≥ 0 for k = 2. The second statement for k = 2 is clear.

*k ≥ 3, sign.* Let i → j be an edge of Z. The rest of Z is a path from j to i, and its length is at least $`c_{ji}`$. So c(Z) ≥ $`c_{ij}+c_{ji}`$ ≥ 0.

*k ≥ 3, upper bound.* Let i → j be an edge of Z. The circle Z′ consists of the edge j → i and of a path from i to j. So $`c_{ij}\le c(Z')-c_{ji}`$. Add this over all k edges of Z. The sum of the $`c_{ji}`$ is c(Z′), so c(Z) ≤ k c(Z′) − c(Z′). ∎

So c(Z′) = 0 implies c(Z) = 0. In particular ST(C) is finite. It is at least 1, because T and T′ can be exchanged.

## 3. A formula for S(C(u*))

**Proposition 2.** Let R be the maximum of c(Z)/c(Z′) over all circles with c(Z′) > 0 (and R = 1, if there are none). Then S(C(u*)) = R.

*Proof.* Exchanging Z and Z′ shows R ≥ 1.

*S(C(u)) ≥ R for every u.* Let s = S(C(u)) be finite. By Lemma 1 for two nodes $`c(u)_{ij}+c(u)_{ji}\ge0`$. The two numbers have the same sign, so both are positive or both are 0. Hence $`c(u)_{ij}\le s\,c(u)_{ji}`$ for all i ≠ j. Add this along a circle Z. The numbers u cancel, and c(Z) ≤ s c(Z′). So s ≥ R.

*Some u has S(C(u)) ≤ R.* We look for a vector u with

```math
c(u)_{ij}\le R\,c(u)_{ji}\qquad\text{for all }i\ne j.\qquad(1)
```

This is the same as

```math
w_{ij}\le u_i-u_j,\qquad w_{ij}=\frac{c_{ij}-R\,c_{ji}}{1+R}.
```

The sum of w along a circle Z is (c(Z) − R c(Z′))/(1 + R). This is ≤ 0, by the definition of R if c(Z′) > 0, and by Lemma 1 if c(Z′) = 0. Let $`u_i`$ be the largest sum of w along a path with different nodes that starts at i (the path without edges has the sum 0). Take a best path from j and put the edge i → j in front. If the result passes i a second time, cut out the circle from i to i. This does not make the sum smaller, since the sum along a circle is ≤ 0. So $`u_i\ge w_{ij}+u_j`$, which is (1).

*The signs.* Use (1) for ij and for ji:

```math
c(u)_{ij}\le R\,c(u)_{ji}\le R^2\,c(u)_{ij}.
```

If R > 1, then $`c(u)_{ij}\ge0`$ for all i ≠ j, and $`c(u)_{ij}=0`$ if and only if $`c(u)_{ji}=0`$. If R = 1, then $`c(u)_{ij}=c(u)_{ji}`$. In both cases S(C(u)) is finite in the sense of the definition, and by (1) it is ≤ R. ∎

As tours are circles, ST(C) ≤ R. So **d(C) ≥ 1**, and d(C) = 1 if R is attained at a tour or if R = 1.

**The case n = 3.** Every circle has two nodes or is a tour. So d(C) = 1. The conjectured bound for n = 3 is (n + 1)/4 = 1, and the conjecture is true.

## 4. If all tours are as long as their reversals

**Proposition 3.** Let n ≥ 4 and ST(C) = 1. Then S(C(u*)) = 1.

(The source quotes this from W. Schiebel, J. Terno and G. Unger, 1979.)

*Proof.* From ST(C) = 1 we get V(T) = V(T′) for every tour T. Put $`a_{ij}=c_{ij}-c_{ji}`$. So $`a_{ji}=-a_{ij}`$, and the sum of a along every tour is 0. For distinct x, y, z let

```math
t(x,y,z)=a_{xy}+a_{yz}+a_{zx}.
```

This does not change if x, y, z are moved around in a circle, and it changes its sign if two of them are exchanged.

Let p, i, j, q be distinct. There is a tour that contains p → i → j → q, and we compare it with the tour that contains p → j → i → q instead. Both sums are 0, and so is their difference:

```math
0=(a_{pi}+a_{ij}+a_{jq})-(a_{pj}+a_{ji}+a_{iq})=t(i,j,p)+t(i,j,q).\qquad(2)
```

*n ≥ 5.* For given i, j there are at least three further nodes. By (2) any two of the numbers t(i, j, ·) have the sum 0. With three such numbers all of them are 0. So t = 0.

*n = 4.* Let τ = t(1, 2, 3). By (2):

- t(1, 2, 4) = −t(1, 2, 3) = −τ,
- t(1, 3, 4) = −t(1, 3, 2) = t(1, 2, 3) = τ,
- t(2, 3, 4) = −t(2, 3, 1) = −t(1, 2, 3) = −τ.

If one writes out the sums, everything cancels in

```math
t(1,2,3)-t(1,2,4)+t(1,3,4)-t(2,3,4)=0 .
```

So 4τ = 0, and t = 0.

In both cases t = 0. With $`v_i=a_{i1}`$ and $`v_1=0`$ the equation t(i, j, 1) = 0 says $`a_{ij}=v_i-v_j`$. So the sum of a along every circle is 0, that is, c(Z) = c(Z′) for every circle Z. Hence R = 1. ∎

## 5. The upper bound

**Theorem 1.** Let n ≥ 4. Then d(C) < n − 2 for every matrix C with (TI).

*Proof.* If d(C) = 1, there is nothing to show. Otherwise R > 1, and R is attained at a circle Z which is not a tour. By Lemma 1 it has k ≥ 3 nodes, and k ≤ n − 1. So R ≤ k − 1 ≤ n − 2, and

```math
d(C)=\frac R{ST(C)}\le\frac{n-2}{ST(C)}\le n-2 .
```

If d(C) = n − 2, then ST(C) = 1 and R = n − 2 ≥ 2. This contradicts Proposition 3. ∎

## 6. The examples

**Theorem 2.** For every n ≥ 4 there are matrices C with (TI) for which d(C) is as close to n − 2 as we like. They can be chosen with positive entries.

*Proof.* Let M ≥ 1. The nodes 1, …, n − 1 form a group with $`c_{ij}=1`$ for i < j and $`c_{ij}=0`$ for i > j. For the last node put $`c_{in}=c_{ni}=M`$.

*(TI).* Let i < j be in the group. If k is in the group, then i < k or k < j, so $`c_{ik}+c_{kj}\ge1=c_{ij}`$. If k = n, the sum is 2M ≥ 1. For i > j we have $`c_{ij}=0`$. And $`c_{in}=M\le c_{ik}+c_{kn}`$, in the same way for $`c_{ni}`$.

*S(C(u\*)).* The circle 1 → 2 → … → n − 1 → 1 has the length n − 2, and its reversal has the length 1. So R ≥ n − 2. Circles with at most n − 1 nodes give at most n − 2, by Lemma 1. Tours give at most ST(C), which is computed next and is ≤ n − 2.

*ST(C).* A tour passes the last node and then runs through the group in some order, with n − 2 steps. If r of these steps go up, the tour has the length 2M + r, and its reversal has the length 2M + (n − 2 − r). The largest quotient is that for r = n − 2:

```math
ST(C)=1+\frac{n-2}{2M}.
```

For M ≥ 1 and n ≥ 4 this is at most n/2 ≤ n − 2. So S(C(u*)) = n − 2 and

```math
d(C)=\frac{n-2}{1+\frac{n-2}{2M}}=\frac{2M(n-2)}{2M+n-2}\ \longrightarrow\ n-2\qquad(M\to\infty).\qquad(3)
```

*Positive entries.* Add ε > 0 to all entries with i ≠ j. (TI) remains true, since ε ≤ 2ε. By Proposition 2, S(C(u*)) and ST(C) are maxima of finitely many quotients. The denominators are positive for ε > 0 and remain positive for ε → 0, except those of circles with c(Z) = c(Z′) = 0 for ε = 0. In this example there are no such circles, since every circle in the group has a step up. So d depends continuously on ε ≥ 0. ∎

**Corollary.** The conjectured bound is not true for any n ≥ 4.

*Proof.* Take M = n in (3): d = 2n(n − 2)/(3n − 2). For even n compare with n²/(4(n − 1)):

```math
\frac{2n(n-2)}{3n-2}>\frac{n^2}{4(n-1)}\iff 8(n-1)(n-2)>n(3n-2)\iff 5n^2-22n+16>0 .
```

This holds for n = 4, where the left side is 8, and for n ≥ 5, because 5n² − 22n = n(5n − 22) > 0. For odd n the conjectured bound (n + 1)/4 = (n² − 1)/(4(n − 1)) is even smaller than n²/(4(n − 1)). ∎

## 7. Four towns

**Distances 1, 0 and M = 3.** Here

```math
C=\begin{pmatrix}\cdot&1&1&3\\0&\cdot&1&3\\0&0&\cdot&3\\3&3&3&\cdot\end{pmatrix}.
```

- S(C(u*)) = 2. The circle 1 → 2 → 3 → 1 has the length 2, its reversal 1. The value 2 is reached with u = (2/3, 1/3, 0, 1/3), which gives

```math
C(u)=\frac13\begin{pmatrix}\cdot&2&1&8\\1&\cdot&2&9\\2&1&\cdot&10\\10&9&8&\cdot\end{pmatrix}.
```

  The quotients of opposite entries are 2, 2, 2 and 10/8, 1, 10/8 (or their inverses).
- ST(C) = 8/6 = 4/3.
- d(C) = 3/2 > 4/3 = n²/(4(n − 1)).

By (3) the gap for four towns is 2M/(M + 1). It is larger than 4/3 exactly for M > 2.

**Positive distances: 10 up, 1 down, 100 to the far town.** The circles inside the group have the lengths 21 and 12 (three towns) or 11 and 11 (two towns). A circle through the far town and two others has the length 210 or 201. The tours have the lengths 220 and 202, or 211 and 211. So

```math
S(C(u^*))=\frac{21}{12}=\frac74,\qquad ST(C)=\frac{220}{202}=\frac{110}{101},\qquad d(C)=\frac{707}{440}=1.606\ldots>\frac43 .
```
