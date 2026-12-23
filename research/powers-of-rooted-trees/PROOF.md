# Proof: a sum of nontrivial powers of rooted trees is never a power

## 1. Notation

All trees are finite, rooted and unordered. 1 is the tree with one vertex. $`n_T`$ is the number of vertices of T.

- **Sum.** A + B: glue the two roots together.
- **Product.** A·B: hang a copy of B at every vertex of A (glue the root of B to that vertex).
- **Power.** $`T^k=T\cdot T\cdots T`$ with k factors. The product is associative, so brackets are not needed.

So $`n_{A+B}=n_A+n_B-1`$ and $`n_{A\cdot B}=n_A\,n_B`$.

The *branches* of T are the trees that hang at the root of T, each with the child of the root as its own root. S(T) is the multiset of the branches (equal branches are counted as often as they occur). T is determined by S(T), and S(T) is empty exactly for T = 1. Every branch of T has fewer than $`n_T`$ vertices. We write ⊎ for the union of multisets with multiplicities.

From the definitions:

```math
S(A+B)=S(A)\uplus S(B),\qquad S(A\cdot B)=S(B)\uplus\{C\cdot B: C\in S(A)\}.
```

A tree of the form D·T, with any tree D, is called a **multiple of T**. It has at least $`n_T`$ vertices.

**(P)** For a ≥ 1, $`S(T^a)`$ consists of S(T) and of multiples of T. *(Apply the second formula to $`T^{a-1}\cdot T`$.)* The members of S(T) have fewer than $`n_T`$ vertices and the multiples have at least $`n_T`$, so the two parts can be told apart by size. If a ≥ 2, then $`C\cdot T^{a-1}`$ is a member of $`S(T^a)`$ for every C in S(T). *(Apply the formula to $`T\cdot T^{a-1}`$.)*

## 2. Two lemmas

Both are known: they follow from the unique factorisation of rooted graphs, see the README. The proofs are written out so that the page is complete.

**Lemma 1.** If P·X = Q·Z and $`n_X\le n_Z`$, then Z is a multiple of X.

*Proof.* Induction on the number of vertices of P·X.

- If Q = 1, then Z = P·X.
- If P = 1, then X = Q·Z, so $`n_X\ge n_Z`$. With $`n_X\le n_Z`$ this gives Q = 1 and Z = X = 1·X.
- Otherwise S(Q) is not empty. Take C in S(Q). The tree C·Z is a branch of Q·Z = P·X, so it is a member of S(X) or of the form B·X with B in S(P). It has at least $`n_Z\ge n_X`$ vertices, so it is not in S(X). Hence C·Z = B·X, and this tree has fewer vertices than P·X. By induction Z is a multiple of X. ∎

**Lemma 2.** If P·X = Q·X, then P = Q. So a multiple of X determines its other factor.

*Proof.* Induction on the number of vertices of P. Remove S(X) from both sides of $`S(P\cdot X)=S(Q\cdot X)`$. What remains is {B·X : B ∈ S(P)} = {C·X : C ∈ S(Q)}, as multisets. By induction B·X determines B. So S(P) = S(Q) and P = Q. ∎

(Lemma 2 is not needed for the theorem. It is used only for the remark in Section 5.)

## 3. The theorem

**Theorem.** Let r ≥ 2, let $`X_1,\dots,X_r`$ be trees different from 1, and let $`a_1,\dots,a_r`$ and c be integers ≥ 2. Then there is no tree Z with

```math
X_1^{a_1}+X_2^{a_2}+\dots+X_r^{a_r}=Z^c .
```

*Proof.* Suppose there is such a Z. The left side has more than one vertex, so Z ≠ 1. By the first formula

```math
S(X_1^{a_1})\uplus\dots\uplus S(X_r^{a_r})=S(Z^c).\qquad(1)
```

**Step 1. There is a tree V ≠ 1 such that, after renumbering the $`X_i`$, every branch of $`X_2^{a_2}`$ is a multiple of V.**

*Case A: $`n_Z>n_{X_i}`$ for every i.* Take C in S(Z). As c ≥ 2, the tree $`C\cdot Z^{c-1}`$ is in $`S(Z^c)`$. By (1) it is a branch of some $`X_i^{a_i}`$; renumber so that i = 1. It has at least $`n_Z>n_{X_1}`$ vertices, so by (P) it is a multiple of $`X_1`$. It is also a multiple of Z. Lemma 1 gives $`Z=W\cdot X_1`$ for some W.

So $`S(Z)`$ consists of $`S(X_1)`$ and of multiples of $`X_1`$. The other members of $`S(Z^c)`$ are multiples of Z, and so of $`X_1`$. Hence

- $`S(Z^c)`$ consists of $`S(X_1)`$ and multiples of $`X_1`$,
- $`S(X_1^{a_1})`$ consists of $`S(X_1)`$ and multiples of $`X_1`$, by (P).

Remove $`S(X_1^{a_1})`$ from both sides of (1). On the right the part $`S(X_1)`$ disappears completely, because its members are exactly those with fewer than $`n_{X_1}`$ vertices. Only multiples of $`X_1`$ are left. So every branch of $`X_2^{a_2}`$ is a multiple of $`V=X_1`$.

*Case B: $`n_{X_i}\ge n_Z`$ for some i.* Renumber so that i = 1. Take C in $`S(X_1)`$. As $`a_1\ge2`$, the tree $`C\cdot X_1^{a_1-1}`$ is a branch of $`X_1^{a_1}`$, and by (1) it is in $`S(Z^c)`$. It has at least $`n_{X_1}\ge n_Z`$ vertices, so by (P) it is a multiple of Z. It is also a multiple of $`X_1`$. Lemma 1 gives $`X_1=W\cdot Z`$ for some W.

As before, both $`S(X_1^{a_1})`$ and $`S(Z^c)`$ consist of S(Z) and of multiples of Z. Remove $`S(X_1^{a_1})`$ from (1). Every branch of $`X_2^{a_2}`$ is a multiple of $`V=Z`$.

**Step 2. This is impossible.** The branches of $`X_2`$ are among the branches of $`X_2^{a_2}`$, so they are multiples of V. As $`X_2\ne1`$, there is at least one branch C, and $`n_{X_2}>n_C\ge n_V`$.

As $`a_2\ge2`$, the tree $`C\cdot X_2`$ is a branch of $`X_2^{a_2}`$: it is a branch of $`X_2\cdot X_2`$, and by the second formula $`S(X_2^{2})\subseteq S(X_2^{a_2})`$. So it is a multiple of V as well as of $`X_2`$. Lemma 1 gives $`X_2=E\cdot V`$. Hence $`S(V)\subseteq S(X_2)`$. But the members of S(V) have fewer than $`n_V`$ vertices, while all members of $`S(X_2)`$ are multiples of V and have at least $`n_V`$. So S(V) is empty and V = 1. This is a contradiction. ∎

**Corollary.** Let k ≥ 2 and $`X^k+Y^k=Z^k`$. Then X = 1 and Z = Y, or Y = 1 and Z = X.

*Proof.* By the theorem X = 1 or Y = 1. If X = 1, then $`Y^k=Z^k`$, so $`n_Y=n_Z`$. Lemma 1 gives Z = W·Y with $`n_W=1`$, so Z = Y. The other case is the same. ∎

**Ordered trees.** If the children of each vertex have an order, then forgetting the order turns every solution into a solution for unordered trees. So the theorem and the statement "X = 1 or Y = 1" hold there too.

## 4. The exponents must be at least 2, and negative trees

**An exponent 1.** Let Y be the tree with two vertices, and let Z be the tree with S(Z) = {1, Y}, with four vertices. Then $`S(Y^2)=\{1,Y\}`$ and $`S(Z^2)=\{1,Y,Z,Y\cdot Z\}`$. So $`X+Y^2=Z^2`$ for the tree X with S(X) = {Z, Y·Z}, which has 13 vertices.

**Negative trees.** The source also has negative trees. A negative tree −A has the shape of A, equal branches of opposite sign cancel in a sum, and a product is positive if both factors have the same sign, and otherwise negative. So a power of ±A is $`A^k`$ or $`-A^k`$ with A positive. Suppose that X, Y, Z are different from 1. Bring the negative terms of $`X^k+Y^k=Z^k`$ to the other side. Either one side is a sum of two powers of positive trees and the other side is one such power, which the theorem excludes, or a positive tree with more than one vertex would be equal to a negative one. So there is no solution. If one of the three trees is 1, one gets only the solutions with X = 1 or Y = 1 (then Z is the other tree, up to the sign if k is even) and

```math
X^k+(-X)^k=1\qquad\text{for odd } k .
```

## 5. Remark: the number of trees without a proper factorisation

A tree T ≠ 1 is *mult-prime* if it is not a product of two trees different from 1. Let t(n) be the number of trees with n vertices and p(n) the number of mult-prime ones. By Lemmas 1 and 2 each T ≠ 1 has exactly one form P·X with X mult-prime. (If P·X = Q·Z with X and Z mult-prime and $`n_X\le n_Z`$, then Z = W·X, so W = 1.) Counting by the size d of X gives

```math
t(n)=\sum_{d\mid n,\ d\ge2}t(n/d)\,p(d)\qquad(n\ge2),
```

which determines p(n) from the well-known numbers t(n). The source asks for the number p(n) for composite n (p. 23:7). The formula is an immediate consequence of the unique factorisation proved there.
