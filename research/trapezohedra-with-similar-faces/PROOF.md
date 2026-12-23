# Proofs: trapezohedra whose upper and lower faces are similar

## 1. The solids

Let n ≥ 3. The top corner A and the bottom corner B lie on a vertical axis. Around the axis there are two rings of n corners each:

- $`P_0,\dots,P_{n-1}`$ on a circle of radius r > 0, at height 0,
- $`Q_0,\dots,Q_{n-1}`$ on a circle of radius s > 0, at height −k.

Seen from above, the points $`P_0,Q_0,P_1,Q_1,\dots`$ follow each other in this order, once around the axis, and the rotation by 360°/n about the axis moves each P to the next P and each Q to the next Q. The faces are

- the n **upper faces** $`A\,P_k\,Q_k\,P_{k+1}`$,
- the n **lower faces** $`B\,Q_{k-1}\,P_k\,Q_k`$ (indices modulo n).

They are plane quadrilaterals in which no three corners lie on a line. Then k ≠ 0, because otherwise all points lie in one plane. We allow k to be negative. The solid is called **untwisted** if $`Q_k`$ lies half-way between $`P_k`$ and $`P_{k+1}`$, that is, if the solid is also symmetric in vertical planes. This is the shape in the source. **Unequal** means that the upper faces are not congruent to the lower ones.

In an untwisted solid all faces are symmetric quadrilaterals. We use the word *kite* for both kinds, the convex one and the *dart* with a corner that points inwards. The **cross diagonal** of a kite joins the two corners that the symmetry exchanges. For an upper face it is $`P_kP_{k+1}`$, for a lower face $`Q_{k-1}Q_k`$.

**Two meanings of "similar".**

- *Similar* in the usual sense: one figure is a scaled copy of the other, mirror images allowed.
- *Weakly similar*, for two kites: they are similar, or they become similar if in one of them two adjacent equal sides are reflected in the cross diagonal. The reflection turns a convex kite into a dart or the other way round. It keeps the four sides and the cross diagonal.

The two equations of the source compare squares of lengths and express the weak meaning.

**Theorem 1.** For n ≥ 4 there is no unequal untwisted solid whose upper and lower faces are weakly similar. So there is none with similar faces.

**Theorem 2.** For n = 3 there is, up to scaling and turning upside down, exactly one unequal untwisted solid with weakly similar faces. Its upper faces are darts and its lower faces are convex kites, or the other way round. So they are not similar in the usual sense.

**Theorem 3.** For n ≥ 3, all solids as above, twisted or not: if the upper faces are similar to the lower faces in the usual sense, they are congruent.

**Theorem 4.** Let n ≥ 3, and take a *convex* polyhedron with faces arranged as above, without any assumption of symmetry. Suppose that the n upper faces are congruent kites with their axis of symmetry through A, and the n lower faces are congruent kites with their axis through B. If the upper faces are similar to the lower ones, they are congruent.

## 2. Two equations (untwisted solids)

Put C = cos(π/n) and u = s/r, so ½ ≤ C < 1. Scale so that r = 1 and s = u.

**Heights.** The face $`A\,P_k\,Q_k\,P_{k+1}`$ and the vertical plane through $`Q_k`$ and the axis meet in a line. It contains A, $`Q_k`$ and the midpoint of $`P_kP_{k+1}`$, which has distance C from the axis and height 0. So if a is the height of A, then a(u − C) = kC. In the same way, if B lies b below the Q ring, then b(1 − uC) = kuC. As k ≠ 0, we have u ≠ C and uC ≠ 1.

**Lengths.** All edges between a P and a Q have the same length c. With $`\ell=AP_k`$ and $`m=BQ_k`$,

```math
c^2=k^2+1+u^2-2uC,\qquad \ell^2=1+\frac{k^2C^2}{(u-C)^2},\qquad m^2=u^2+\frac{k^2u^2C^2}{(1-uC)^2}.
```

The upper kite has the sides ℓ, ℓ, c, c and the cross diagonal 2 sin(π/n). The lower kite has the sides m, m, c, c and the cross diagonal 2u sin(π/n).

**Which sides correspond.** If u = 1, then a = b and ℓ = m, and all faces are congruent. So let u ≠ 1. Suppose first that ℓ ≠ c and m ≠ c. In a weak similarity the cross diagonals correspond, so the ratio from the upper to the lower face is u. The pair of sides c, c of the upper face goes either to c, c, and then u = 1, which is excluded, or to m, m. Then ℓ, ℓ goes to c, c, and

```math
c=u\,\ell,\qquad m=u\,c .
```

If ℓ = c or m = c, one face is a rhombus, so the other is one too, and all sides are equal to c. The ratio of the sides is 1, so the similar rhombi are congruent. This is excluded. (Reflecting two sides of a rhombus gives no quadrilateral, so the weak meaning adds nothing here.)

**The equations.** Insert the lengths and write $`X=k^2>0`$:

```math
(1)\qquad X\,\bigl(u^2C^2-(u-C)^2\bigr)=(1-2uC)(u-C)^2,
```

```math
(2)\qquad X\,\bigl(C^2-(1-uC)^2\bigr)=u(u-2C)(1-uC)^2 .
```

**Elimination.** Multiply (1) by $`C^2-(1-uC)^2`$ and (2) by $`u^2C^2-(u-C)^2`$. The left sides are now equal. The difference of the right sides has the factorisation

```math
(1-C^2)\,(u^2-1)\,\bigl(Cu^2-u+C\bigr)\,\bigl(Cu^2-(1+2C^2)u+C\bigr)=0 .
```

(Expand both sides. The program tests the identity at enough points to prove it.) As C < 1, u > 0 and u ≠ 1, one of the last two factors is 0.

## 3. Proof of Theorem 1

Let n ≥ 4. Then $`C^2\ge\tfrac12`$. Turning the solid upside down exchanges u and 1/u, so we may assume u < 1.

- The factor $`Cu^2-u+C`$ has the discriminant $`1-4C^2<0`$. It is never 0.
- So q(u) = 0 with $`q(x)=Cx^2-(1+2C^2)x+C`$. We have

```math
q\Bigl(\frac C{1+C}\Bigr)=\frac{C^2(1-2C^2)}{(1+C)^2}\le0 .
```

The two roots of q are positive with product 1, and C/(1+C) lies between them or is one of them. As u is the smaller root, **u ≤ C/(1+C)**.

Now look at (1).

- *Right side.* C/(1+C) < 1/(2C), because $`2C^2-C-1=(2C+1)(C-1)<0`$. So 1 − 2uC > 0. As u ≠ C, the right side is positive.
- *Left side.* $`u^2C^2-(u-C)^2=\bigl((1+C)u-C\bigr)\bigl(C-(1-C)u\bigr)`$. The first factor is ≤ 0. The second is larger than C − (1 − C) = 2C − 1 > 0, as u < 1. So the left side is ≤ 0.

This is a contradiction. ∎

## 4. Proof of Theorem 2

Let n = 3, so C = ½. Then $`Cu^2-u+C=\tfrac12(u-1)^2`$ is not 0. The last factor gives $`u^2-3u+1=0`$. With u < 1 this is

```math
u=\frac{3-\sqrt5}2=0.38196\ldots=\varphi^{-2},\qquad \varphi=\frac{1+\sqrt5}2 .
```

Using $`u^2=3u-1`$, equation (1) becomes X(2 − 5u)/4 = (5 − 13u)/4. As u(2 − 5u) = 2u − 15u + 5 = 5 − 13u and 2 − 5u ≠ 0, we get **X = u,** so k = ±1/φ. In equation (2) we have $`C^2-(1-uC)^2=(u-2)/4`$ and also $`(u-1)(1-u/2)^2=(u-2)/4`$, again by $`u^2=3u-1`$. So (2) reads u · (u − 2)/4 = u · (u − 2)/4 and is true. So there is exactly one candidate up to mirror images. Take k = −1/φ, so that the Q ring lies above the P ring. The heights are

| P | Q | B | A |
|---|---|---|---|
| 0 | 1/φ = 0.618… | 2u = 0.763… | 3 − u = φ² = 2.618… |

**It is a proper solid.** Consider the tetrahedron $`A\,P_0P_1P_2`$. The point $`Q_k`$ lies on its face $`A\,P_kP_{k+1}`$, and the upper face of our solid is this triangle without the triangle $`P_kQ_kP_{k+1}`$, a dart. B lies inside the tetrahedron, on the axis. The lower faces are convex kites with one corner at B. Each of them lies in the tetrahedron, over its own sector of 120° around the axis, and touches the surface of the tetrahedron only along two edges PQ. So our solid is the tetrahedron with a hollow in its base, and its surface does not cross itself.

**The faces are not similar.** The upper ones are darts, the lower ones are convex. In numbers: the sides and the cross diagonals have the ratio u = 0.3819…, but the other diagonals BP and AQ have the ratio 1/φ = 0.618…. ∎

## 5. Proof of Theorem 3

Let the upper face $`A\,P_k\,Q_k\,P_{k+1}`$ have the sides ℓ, $`c_1`$, $`c_2`$, ℓ in this order. By the rotation, the lower face $`B\,Q_{k-1}\,P_k\,Q_k`$ has the sides m, $`c_2`$, $`c_1`$, m. Let a similarity with ratio q take the upper face to the lower face. It may reverse the orientation. It takes corners to corners and opposite corners to opposite corners.

- **A goes to B.** The two sides at $`Q_k`$ go to the two sides at $`P_k`$. So $`\{qc_1,qc_2\}=\{c_1,c_2\}`$ and q = 1.
- **A goes to one of the two Q.** The sides there are m and one of $`c_1,c_2`$. Call it $`c_i`$, and the other one $`c_j`$. So $`q\ell=m=c_i`$. The corner $`Q_k`$ of the upper face goes to the other Q, with the sides m and $`c_j`$. So $`\{qc_1,qc_2\}=\{m,c_j\}`$. Multiply the two numbers on each side: $`q^2c_ic_j=m\,c_j`$, so $`q^2c_i=m=c_i`$ and q = 1.
- **A goes to $`P_k`$.** Then $`q\ell=c_1=c_2`$. So $`Q_k`$ has the same distance from $`P_k`$ and $`P_{k+1}`$. As it lies between them as seen from above, it lies half-way, and the solid is untwisted. Then Theorems 1 and 2 say that the faces are congruent.

If q = 1, the faces are congruent. ∎

## 6. Proof of Theorem 4

The two sides of an upper kite at A are equal, and neighbouring upper faces share an edge at A. So all edges at A have the same length ℓ. In the same way all edges at B have the same length m.

*Rhombi.* If the upper kites are rhombi, then the lower ones are rhombi too, as they are similar to them, and the other way round. Each edge PQ belongs to an upper and to a lower face, so ℓ = m, the ratio is 1, and the faces are congruent. From now on no face is a rhombus. Then a congruence between two upper kites takes A to A, because the two sides of length ℓ meet only there. The same holds for the lower kites and B.

At each $`P_k`$ three faces meet: two upper faces and one lower face. The angle of an upper kite is the same at both of its P corners, and all upper kites are congruent. The angle of the lower kite at $`P_k`$ is the same for all k. So the three face angles at $`P_k`$ are the same for all k. Three face angles determine the dihedral angles of a corner with three edges. The edge $`AP_k`$ lies between the two equal face angles, so the dihedral angle along $`AP_k`$ is the same for all k.

Now cut the solid by a small sphere around A. The section is a convex spherical polygon with n equal sides (the angle of the upper kites at A) and n equal angles (the dihedral angles). So it is regular. The edges $`AP_k`$ have equal length. Hence the $`P_k`$ form a regular polygon, and A is above its centre. Each $`Q_k`$ is determined by its kite: it lies in the plane of $`A,P_k,P_{k+1}`$ on the axis of symmetry of the kite. So the $`Q_k`$ form a regular polygon too, half-way between the $`P_k`$. B has the same distance from all $`Q_k`$ and so lies on the same axis. The solid is an untwisted one as in Section 1, with convex faces, and Theorems 1 and 2 apply. ∎

## 7. Remark: star forms

If the faces go around the axis more than once, the solid crosses itself, and it is not a polyhedron in the sense of this page. For such star forms the answer can be different. Replace C by cos(2π/5), so that the P ring is a five-pointed star. Then the factor $`Cu^2-u+C`$ has the root u = 0.34601…, and all six distances between the corners of the lower face are u times those of the upper face. So the faces are similar convex kites of different size. This is a numerical check, to 12 digits.
