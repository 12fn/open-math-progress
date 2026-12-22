# A singly exponential bound in a polynomial of the break size

**Strengthening of the theorem.** There is a deterministic algorithm for the full table using
\[
                    2^{O(k^2\log(2k))}(n+1)^{10}
\]
bit operations. All implied constants are absolute. This version uses [proof §§1–5](proof.md), with a bounded construction of the canonical boxes and an overdetermined version of (5)–(6). In particular the bound does not require a quantitative termination theorem for rewriting, a bound on a general Presburger elimination algorithm, or an estimate for roots of arbitrary polynomial recurrences.

Below \(q=k-1\), \(N=n+1\). Write \(E=2^{O(k\log(2k))}\) and \(F=2^{O(k^2\log(2k))}\) as size bounds with possibly different absolute constants at each use. Fixed powers of either preserve its form, and \(E^{O(k)}\) is \(F\). We distinguish the **value** of a cutoff from its bit length. Inventories have \(q\) coordinates throughout, including the easy residues.

## A. Bounded canonical boxes

Use the minimal groups and unit discards of §2. Their matrix \(V\) has \(t\le 4^q+q\) columns, each nonnegative with coordinate sum from 1 to \(q\), by the weak composition bound \(\binom{2q}q\) for all vectors of sum at most \(q\). Group generation, including testing minimality by comparing all pairs, takes at most \(E\) bit operations. The convention at \(q=1\) is the singleton. Use the same additive preference order within fibers as in §2. Call the unique preferred vector of each fiber canonical.

The canonical representatives are the standard monomials from the toric optimization in [proof §2](proof.md#2-compiling-optimal-packings), using the Gröbner-basis method of Conti and Traverso. The coordinate bound below specializes the usual Graver-basis argument, which bounds primitive integer relations by decomposing them into conformal circuits and bounding the circuits by minors. We give the details for \([V,-V]\) to specify the cap used in the box construction. [Conti and Traverso, “The Problem, and Its Translation”](https://page-one.springer.com/pdf/preview/10.1007/3-540-54522-0_102#page=2) · [Sturmfels, Theorem 4.7 and Lemmas 4.8–4.10](https://math.berkeley.edu/~bernd/GBCP.pdf#page=22)

Set
\[
                  H=2t\,q!\,q^q.
\]
Every noncanonical vector \(a\) contains a noncanonical subvector with every coordinate at most \(H\). Here are details.

1. Consider the matrix \(M=[V,-V]\). Every nonzero nonnegative real kernel vector is a positive real combination of at most \(2t\) nonnegative integer kernel vectors, each with coordinates at most \(q!\,q^q\). Indeed take a nonempty minimal support admitting such a real vector inside the original support. On that support the kernel is one dimensional. Otherwise perturb a strictly positive vector in a nonproportional kernel direction, reversing sign if needed and going until the first entry vanishes. This leaves a smaller nonempty support. Thus if the support size is \(s\), its restricted matrix has rank \(s-1\le q\). Choose \(s-1\) independent rows and take the vector of signed maximal minors. It spans the same kernel by cofactor expansion, has one sign and meets the bound by the determinant formula. Extend by zeros and choose its positive sign. Subtract the largest feasible nonnegative multiple of this vector from the given vector. At least one coordinate leaves the support, proving the claim by iteration.
2. A coordinatewise minimal nonzero **integer** kernel vector in the nonnegative orthant therefore has all entries at most \(H\). In the representation just obtained either some coefficient is at least one, in which case minimality forces equality to the corresponding small vector, or every coefficient is below one. Every nonnegative integer kernel vector is a sum of these minimal ones, by repeatedly subtracting such a subvector, decreasing total size.
3. If \(a'\) is preferred to \(a\), decompose \((a,a')\) as in step 2. Some summand \((u,u')\) must have \(u'\) preferred to \(u\), since otherwise addition of the weak reverse comparisons contradicts the preference for \(a'\). This gives the required subvector \(u\le a\).

Consequently canonicity depends only on the vector of coordinates capped at \(H\). A forbidden subvector survives capping, and a replacement for the capped vector also works in the original by translation. Thus a box is given by each canonical \(a\) with \(0\le a_i\le H\), with the coordinates equal to \(H\) free to increase. Every start has inventory of total size at most
\(B_0=tqH\le E\). Avoid enumerating the high-dimensional cube. Instead compute the canonical vector for every inventory of size at most \(B_0\), in increasing size. For each feasible last column, add its unit multiplicity to the already canonical predecessor and take the preferred result. This is exact by additivity of comparisons, starting from zero. Keep precisely results with every multiplicity at most \(H\). This produces all the boxes, each once, in \((B_0+1)^q\operatorname{poly}(t,q,\log(2B_0))\le F\) indexed bit operations. Even fixed polynomial overhead for scans stays within \(F\). Uniqueness gives independent free columns, as in §2.

## B. All rows through a bounded degree

Consider a box with \(d>0\) columns, using the notation \(v(l)=b^0+Gl\) of §3. Use all shifts from the signed cofactor construction of [proof §7](proof.md), with the orientation in §3. In detail, take \(d-1\) independent rows of \(G\) and their cofactor vector \(c\) of length \(d\), with \(c=1\) for \(d=1\) before orientation. Every minimal support of a nonzero vector \(Gc\) is represented, since for a minimal support the rows outside it have rank \(d-1\). If they had smaller rank one more nonzero coordinate could be made zero while retaining a nonzero vector. Write \(Gc=a-b\) in disjoint parts and \(\Delta=|a|-|b|\ge0\). We can use the following uniform bounds:
\[
 C_0=q!\,q^q,\qquad P=q^2 C_0,\qquad M=qP .
\]
Indeed \(|c_i|\le C_0\) and \(|(Gc)_i|\le P\). Smaller common positive integer bounds for the actual shifts in all boxes and their descendants also suffice.

Take unknowns for all monomials in \(l\) through degree \(M\). Include (6) for degrees up to \(M-1\) and (5) for **every** monomial \(p\) of degree at most \(M-|a|\). Thus all moments on either side, including on faces after affine substitution, have degree at most \(M\). Each child has a proper subset of the free columns. Its start inventory increases in total size by at most \(q^2 C_0\) because the shift in each parameter is at most \(C_0\). The starts at every depth thus have size at most
\[
                        B_1=B_0+q^3C_0\le E.
\]
Generate recursively, merging identical tuples (start, score, ordered free columns with scores). Use the inherited column order. There are at most \(F\) tuples by the bounds on starts, scores and the at most \(q\) free columns selected from \(t\). A point box needs no shift equations.

Set \(z=1\), take \(A_i=\epsilon^{w_i}\) for \(1\le i\le q\), with \(w_i=(2P+1)^{q-i}\), and divide each (5) by \(A^b\) for the purpose of examining the **current unrestricted matrix**. For \(\Delta>0\) the other term uses an earlier index. For \(\Delta=0\) it has a strictly positive power \(w\cdot(a-b)\) of \(\epsilon\), since the first nonzero coordinate is positive and the later terms are bounded by a geometric sum. Thus this normalized matrix is polynomial in \(\epsilon\). At zero, its rows, identified with polynomials in \(l\), are exactly the allowed monomial multiples of
\[
 h_m(l)=m-\sum_i v_i(l),\qquad
 D_a(l)=\prod_i v_i(l)^{\underline{a_i}}
\]
through the stated degree limits. The right side of the system is irrelevant for rank.

### Full rank outside an explicit initial interval

Set
\[
                   B_*=B_1+q^2 C_0(B_1+P+1).
\]
We prove that the matrix at zero has full column rank at every \(m>B_*\).

Let \(W\) be the span over \(\mathbb Q\) of these rows. For nonnegative vectors \(e\) of total size at most \(M\), put \(D_e=\prod_i v_i^{\underline{e_i}}\). These span the polynomial space through degree \(M\), since the linear parts of the affine forms \(v_i\) span all linear forms and ordinary powers are linear combinations of falling factorials through the same degree. If \(e\ge a\) for any shift, \(D_e\) is in \(W\), as it is \(D_a\) times a polynomial of degree at most \(M-|a|\).

In every other case put \(S=\{i:e_i\ge P\}\). The rows \(G_{i,*}\) for \(i\notin S\) span the dual space. Otherwise a nonzero \(Gl\) would be supported inside \(S\), hence one of the chosen shifts would be supported there, implying \(e\ge a\).

First treat \(0\le e_i\le P\), in descending order of total size. If no \(a\) is covered then \(|e|<M\), because the all-\(P\) vector covers every \(a\). The affine forms
\[
               h_m,\quad v_i-e_i\quad(i\notin S)
\]
have no common zero for \(m>B_*\). Indeed choose \(d\) independent rows outside \(S\). The corresponding equations \(G_{i,*}l=e_i-b^0_i\) fix \(l\) uniquely, with \(|l_j|\le C_0(B_1+P+1)\) by Cramer's rule. The determinant in the denominator is a nonzero integer and each numerator uses just **one** replaced column, with other entries at most \(q\). The absolute value of \(\sum_i v_i(l)\) is then at most \(B_*\). It follows by elementary linear elimination that the constant 1 is a linear combination of the displayed affine forms. In fact subtract a suitable combination of the independent forms from \(h_m\) to leave a constant, nonzero at their common solution. Multiply this identity by \(D_e\). The term \(h_m D_e\) belongs to \(W\), and each \((v_i-e_i)D_e=D_{e+E_i}\) belongs to \(W\) by descending induction. Here \(E_i\) is the \(i\)-th unit vector.

For the remaining \(e\), induct on \(\sum_i\max(0,e_i-P)\). Again suppose no \(a\) is covered. Choose \(i\) with \(e_i>P\). As the outside rows span, \(v_i-e_i+1\) is a linear combination of 1 and the forms \(v_j-e_j\) for \(j\notin S\). Multiply by \(D_{e-E_i}\). This expresses \(D_e\) by \(D_{e-E_i}\) and \(D_{e-E_i+E_j}\), all of degree at most \(M\) with strictly smaller excess. This completes the span proof, including \(d=1\).

## C. Integer specialization and bit cost

All symbolic equations and initials are independent of \(n\). For \(0\le m\le B_*\) take the defining moment sums. There are at most \((B_*+1)^q\le F\) parameter vectors per box and index. The inventories, scores and exponents are bounded by \(E\), the moment weights and multinomials have at most \(E\) bits, and all these polynomials can be recorded as term lists in \(F\) bit operations. A point box is zero beyond the cutoff.

For numerical evaluation choose a single integer center as follows. The normalized current matrices at \(\epsilon=0\) have integer entries of the form \(a m+b\). Let \(J\ge1\) bound their numbers of columns and \(K_0\ge1\) bound all \(|a|+|b|\), taken directly from the compiled rows. For \(m\le n\) every square minor has absolute value at most \(J!(K_0N)^J\). Put
\[
 U=1+J!(K_0N)^J,\qquad A_i^*=U^{w_i},\qquad z^*=1.
\]
At \(\epsilon=U\), the normalized current matrix is integral and reduces entrywise to the matrix at zero modulo \(U\). For each \(B_*<m\le n\) one maximal minor at zero is nonzero and has magnitude less than \(U\). Thus that minor is also nonzero at \(U\). This uses only congruence of integer determinants, with no primality condition. Undoing the row divisions preserves rank. Select independent rows of the **original** numeric matrix by rational elimination. Use those equations for every layer of [proof §4](proof.md) at this index. Consistency holds because the complete set of equations is satisfied by the defining polynomial moments. The numerical choice of point and rows changes neither the symbolic recurrence nor its initial polynomials.

We detail the dependence on \(k\).

* The number of shifts per box is at most \(2^q\) and the number of faces per shift is at most \(2qC_0\). The numbers of moment monomials and rows are bounded by \((1+2^q)(M+1)^q\le F\). Each equation uses only coefficients obtained by products and sums of at most \(E\) linear factors per term before expansion, with integer entries bounded by \(E\). This includes translating the moment polynomial to a face, which can be done by substitution into the individual factors. The logarithm of the product of the norms is at most \(E\). Dense coefficient arithmetic in these fixed degree bounds costs at most \(F\) by ordinary multiplication of arrays of length at most \((M+1)^q\), with at most \(E\) bits per entry. Keep \((m)^{\underline\Delta}\) factored and the \(A,z\) parts as monomials. The \(\Delta\)'s and all these monomial degrees are at most \(O(qP+q C_0)\le E\). Over the entire list of at most \(F\) systems this is still \(F\) preprocessing. The bound \(F\) on the number of systems uses merging, so the expansion of the same descendant need not be repeated down different paths.
* Consequently \(J\le F,\ \log(2K_0)\le E\). Also \(w_i\le (2P+1)^q\le F\). The bit lengths of \(U\), every \(A_i^*\) and every evaluated numeric matrix entry are at most \(F\log(2N)\). These integers can be built by at most \(F\) multiplications at that bit size. Although some have very large values, none is used as a loop bound. The chosen point enlarges the logarithm of the norm of the inputs to (8) by at most \(F\log(2N)\). For each stored moment the norm estimate in §5 now gives at most \(FN\log(2N)\) bits per slot. The same bound covers all partial chains, their multiplicities, the initial polynomials, degree scalings and final sums.
* For clarity about the cost of rank selection and inversion, use Gaussian elimination with row and column exchanges, reducing rational numbers. Entries of each remaining Schur complement are bordered minors divided by the chosen pivot-block determinant. Indeed eliminating that block in the bordered matrix leaves the single Schur entry and preserves the determinant. Thus numerator and denominator sizes are bounded by the determinant estimate \(s!L_0^s\) for minors of order \(s\le J+1\) with entry magnitude at most \(L_0\), hence have \(F\log(2N)\) bits. Products and differences in one pivot update cost at most a constant factor more bits before reduction. The inverse of the selected square matrix may be computed as integer cofactors over the determinant, computing each determinant by elimination, multiplying the pivots with the permutation sign. No enumeration of minors or permutations is needed to find the independent rows. This uses at most \(F\) arithmetic operations per system and index. Even quadratic arithmetic with an extra linear bit factor for Euclidean reductions here costs at most \(F N\log^3(2N)\) overall across all indices. Applying an already computed inverse to the layer uses integer operations and exact division, with no gcd loop on the long layer entries.
* Chain lengths, previous-index lags, polynomial term counts, row operations per auxiliary slot after inversion, and numbers of initial monomials are bounded by fixed powers of \(F\). There is no loop raising \(F\) to a power depending on the number of inventory variables at this stage. The layer and scan counts of §5 are therefore bounded by \(FN^7\) arithmetic operations and \(FN^8\) slot visits, respectively. At \(FN\log(2N)\) bits per slot, schoolbook arithmetic and linear copying give at most \(F N^9\log^2(2N)\) bit operations, absorbed by \(F N^{10}\). This includes computing all chromosome rows and writing the table. The same bounds cover the small-index case \(n\le B_*\), for which no numeric system solve is needed.

This proves the strengthening. The explicit bounds are intended to control the parameter dependence. For computation the smaller independent row selections in the main proof usually save considerable work.

## Finite checks of the enlarged systems

[rank_audit.py](rank_audit.py) uses the residual coordinates of §7 and the smaller boxes from the executable. It takes a local bound \(P\) from the actual shifts, and a local \(B_*\) with the actual start size in place of \(B_1\). For each sampled matrix it checks rank at \(B_*+1\) for the normalized rows, both in the limit at zero and at \(\epsilon=2\). Full rank modulo 1,000,000,007 (primality checked by trial division) certifies full rank over the rationals. The [log](certificates/rank.log) covers every root box at \(q=3,4,5\), and nine two-column faces with equal-degree shifts at \(q=6\). For these faces the smaller systems are also compared with direct sums at \(n=16\). These computations illustrate the argument. They do not test the worst-case preprocessing sizes or establish a rank theorem by extrapolation.
