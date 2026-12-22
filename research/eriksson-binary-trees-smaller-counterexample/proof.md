# An isolated cube and unbounded generator degrees

**Theorem.** In the fully observed binary model of [Eriksson, Section 2](https://arxiv.org/pdf/math/0401175#page=2), a full rooted binary tree on 19 vertices disproves both Conjectures 1 and 2 over every field. Moreover, for each integer \(d\ge3\) there is a full rooted binary tree for which every generating set has a member of degree at least \(d\). After equal columns are identified, that tree has an indispensable binomial of degree \(d\).

The idea is to choose a column whose first few powers have unique factorizations. When there are no transitions from 0 to 1, a leaf labeled 1 forces all its ancestors to be 1. Placing the leaves at selected depths lets us control the first power that has a second factorization.

## The model and an obstruction

Take a finite full rooted binary tree with \(m>0\) internal vertices. Each labeling by 0 and 1 of **all** vertices gives a column of counts in order \(00,01,10,11\), with the parent first. Write \(I\) for the kernel over a field of the map taking each variable to the corresponding monomial in the same four indeterminates, as in [Eriksson, equation (1)](https://arxiv.org/pdf/math/0401175#page=1). Start with one variable \(X_D\) per distinct column \(D\). Each column sums to \(2m\), so each fiber (monomials with the same image) has one total degree. A polynomial belongs to the kernel exactly when its coefficients sum to zero separately in every fiber, by linear independence of the target monomials.

Suppose the fibers of \(X_A^j\) are singletons for \(0\le j<d\), but \(X_A^d\) shares its fiber with a different monomial \(M\). Evaluate \(X_A\) at 1 and every other variable at 0. This kills every kernel element of degree less than \(d\), since each of the indicated singleton monomials has coefficient zero. Hence it kills their ideal. It takes \(X_A^d-M\in I\) to 1. This rules out **every** generating set of degree less than \(d\), including nonbinomial sets, and therefore rules out every Gröbner basis of that degree bound for every term order. In fact every generating set must have a member containing a pure power of \(X_A\) of degree at least \(d\).

For the original variables indexed by labelings, identify equal columns by the surjective substitution \(p_u\mapsto X_{D(u)}\). The original model map factors through this substitution. The original kernel maps onto \(I\), since each polynomial in \(I\) lifts by choosing one labeling per column. The substitution preserves or lowers total degree, so the same lower bound holds there too.

## Counting on one face

Let \(k\) be the number of internal vertices labeled 1. Then \(a_{10}+a_{11}=2k\). Write \(x=a_{01}\) and \(y=a_{10}\). We only need the face \(x=0\), since any factor of a monomial with total \(x=0\) must have \(x=0\) by nonnegativity. Its columns have the form
\[
 D(k,y)=(2m-2k,0,y,2k-y).
\]
The ones are closed under taking ancestors. For \(k=0\) the whole tree is zero and we write \(Z=D(0,0)\). Otherwise the ones contain the root. If \(\ell\) leaves are labeled 1 then there are \(k+\ell-1\) edges of type 11, one entering each nonroot one. Consequently
\[
 y=k+1-\ell.\qquad\text{(1)}
\]
Conversely, every ancestor-closed choice of ones gives such a labeling.

## The 19-vertex counterexample

Use two internal vertices in succession, each with one side leaf, then a perfect binary subtree of height 3 (three edges from its root to each leaf). This has \(m=2+7=9\). Equivalently the parents of vertices 1 through 18, with root 0, are
```
0 1 2 2 3 3 4 4 0 1 5 5 6 6 7 7 8 8
```

* Label the two initial vertices and their side leaves 1, and all others 0. This gives \(A=D(2,1)=(14,0,1,3)\).
* For the second labeling, put 1 on the two initial internal vertices, the root of the perfect subtree and the entirety of one of its two child subtrees. Put 0 everywhere else. The selected child subtree has three internal vertices and four leaves. This gives \(k=6,\ell=4\), hence \(B=D(6,3)=(6,0,3,9)\).
* Now \(3A=B+2Z=(42,0,3,9)\).

To factor \(2A\), the two factors have total \(k=4\) and total \(y=2\). With \(k\le4\) no leaf in the perfect subtree can be 1, since it has five internal ancestors. Thus \(\ell\le2\) and for \(k=1\) even \(\ell\le1\). Equation (1) gives \(k\le 2y\) for every such factor, strictly for \(k=1,3,4\). Equality is possible only for \(Z\) and \(A\). Both factors must attain equality, and only \(A+A\) works. The degree-one fiber is a singleton by identification. Thus \(X_A^3\) is isolated under quadratic moves, and the obstruction above applies with \(d=3\).

The independent check in [check.py](check.py) enumerates all \(2^{19}\) words directly by edges, deduplicates to 488 columns and checks every unordered pair with repetition. It also enumerates the cubic fiber by discarding only columns exceeding its target in some coordinate. Its three monomials are
\[
 X_A^3,\qquad X_B X_Z^2,\qquad X_{D(5,2)} X_{D(1,1)} X_Z.
\]
The last two are connected by a quadratic move. The two explicit factorizations and the square argument suffice without this enumeration.

## Every degree from three onward

Fix \(d\ge3\). Make a path of internal vertices \(v_1,\ldots,v_{2d}\), beginning at the root. At each vertex attach one side child. Make this child a leaf at positions
\[
 1,2,\quad d+2,d+3,\ldots,2d.
\]
At the other positions make it the root of a fresh perfect binary tree of height \(2d\). Also give \(v_{2d}\) a continuation child that roots another such perfect tree. This finite tree is full. For its value of \(m\), keep \(Z=D(0,0)\) and set
\[
 A=D(2,1),\qquad B=D(2d,d).
\]
The first two path vertices with their side leaves give \(A\). The whole path with all \(d+1\) side leaves and nothing else gives \(B\) by (1). Thus
\[
 dA=B+(d-1)Z.
\]

Consider any column on the face with \(1\le k\le 2d\). A leaf in an attached perfect tree would require more than \(2d\) internal ancestors, so it cannot be 1. Each side leaf at position \(i\) requires at least \(i\) internal ones. Hence
\[
 \ell\le \min(k,2)+\max(0,k-d-1).
\]
For \(k=1\), this gives \(2y\ge2>k\). For \(2\le k\le d+1\), it gives \(2y\ge 2k-2\ge k\), with equality only at \(k=2, y=1\). For \(d+2\le k\le2d\), it gives \(2y\ge 2d\ge k\), with equality only at \(k=2d,y=d\). Including \(k=0\), the equality columns are precisely \(Z,A,B\).

A factorization of \(jA\) for \(j\le d\) has \(j\) factors with total \(k=2j\) and total \(y=j\). Each has \(k\le2d\), so equality must hold in every factor. If \(B\) occurs it uses the whole budget of internal ones, forcing \(j=d\) and all remaining factors equal to \(Z\). Without \(B\), every factor must be \(A\). This proves the singleton assertion below degree \(d\), and exactly two monomials at degree \(d\).

These two monomials are coprime. In any binomial generating set of the distinct-column ideal, a monomial multiple of some generator must contribute to the coefficient of \(X_A^d\) in an expression of \(X_A^d-X_B X_Z^{d-1}\). Its other term necessarily belongs to the same fiber, so must be \(X_B X_Z^{d-1}\). Coprimality forces the multiplier to be scalar. This proves indispensability up to nonzero scalar. The evaluation argument proves unbounded degree even for arbitrary polynomial generators and in the original presentation.
