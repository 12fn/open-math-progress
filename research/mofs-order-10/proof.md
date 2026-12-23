# Thirty-nine mutually orthogonal binary frequency squares

## Statement and conventions

**Theorem.** For every integer $b\ge0$ there is a $39$-MOFS of order $10+4b$ in the balanced binary sense of Britz, Cavenagh, Mammoliti and Wanless (BCMW). In particular more than 17 are possible at order ten. In addition, at order ten there are inclusion-maximal families of sizes 33, 36 and 39 among balanced binary squares.

The existential assertion, including the quantifier over $b$, is also proved in Lean. The maximality assertion uses separate finite computations in §4. No maximum at order ten is determined here.

Represent a bit $x$ by $s(x)=(-1)^x$. Line balance means sign sum zero. If two squares of even order $n$ are balanced, both margins of their $2\times 2$ table of pair counts are $n^2/2$. Consequently, if the count for 11 is $a$, the count for 00 is also $a$, the two others are $n^2/2-a$ each, and the sign inner product is $4a-n^2$. Thus zero inner product is equivalent to all four counts being $n^2/4$. In particular orthogonal squares are different.

## 1. Explicit order-ten certificate

Use indices 0 through 9. Let $p_t(i)=5\lfloor i/5\rfloor+((i+t)\bmod 5)$ and
$(S^t X)_{ij}=X_{p_{-t}(i),p_{-t}(j)}$. This moves both coordinates forward within their own halves. It commutes with transposition and has fifth power the identity.

Each line of the first table gives rows 0 and 5 of one square. For $0\le r<5$, row $5h+r$ is row $5h$ shifted right by $r$ within each half. These nine squares are fixed by $S$.

~~~fixed
0010101011 1100100101
0110010110 0111000101
0100111100 1001100110
0011010101 1010101100
1000100111 1011010100
1100011001 0110110100
0100100111 0110101010
1010010110 1100110010
0001011011 1111000010
~~~

The next table has three squares side by side. For each square $U$ in left-to-right order, append $S^t U$ followed by $S^t(U^\top)$ for $t=0,1,2,3,4$. This gives $9+3\cdot10=39$ squares.

~~~reps
1000111100 1101001010 1000111100
1100010110 0011100011 1001101001
1010110001 1010110001 1100010110
0001110011 0111000101 1011101000
0011010101 0000011111 0100010111
0101001101 0001111100 0011101010
1111000100 1010100110 1011010010
0111001010 1100011001 0110100101
1000101011 0111100010 0100001111
0110101010 1100011100 0111010001
~~~

Here is the full finite calculation, given as reproducible loop bounds and outputs. Flatten each square by rows, so $x[10i+j]$ is its bit at $(i,j)$.

| Quantity | Indices | Result at every index |
|---|---|---|
| $\sum_j x[10i+j]$ | 39 squares, $0\le i<10$ | 5 |
| $\sum_i x[10i+j]$ | 39 squares, $0\le j<10$ | 5 |
| $\sum_{p=0}^{99} [x[p]=u][y[p]=v]$ | each of the 741 unordered pairs in list order, $u,v\in\{0,1\}$ | 25 |

Brackets denote indicators. [check_table.py](check_table.py) expands the tables and matches [the 39 lines](cert/mofs39) byte for byte. [check.py](check.py) evaluates these counts directly. [Mofs.lean](lean/Mofs.lean) verifies the counts in the kernel and proves a set of cardinality 39 exists. This proves the order-ten assertion independently of how the tables were found.

## 2. Construction principle

This section explains discovery. Define $D(X)$ for a sign square to be the 20-vector of sums over the five-cell orbits of $S$. Order the four blocks by block row and then block column, and order their diagonals by $j-i\pmod5$. A fixed square is the repetition of a 20-vector $X$ of signs, with $D=5X$. The inner product of a general square $U$ with this fixed square is $D(U)\cdot X$.

Suppose $X,Y$ label two orthogonal fixed squares in a family. To replace them we can look for a balanced $U$ with
$$D(U)=2X+Y.$$
All five translates automatically work against the other fixed squares. The complementary target $2Y-X$ is orthogonal to $2X+Y$ since $X,Y$ have equal norm. More generally
$$\sum_{t=0}^4\langle U,S^t V\rangle = D(U)\cdot D(V),$$
by expanding the sums on each diagonal. For $U=V$ the target gives squared norm 100, so the zero-offset term already accounts for the total. The two nontrivial autocorrelations at offsets 1 and 2 occur twice each and sum to zero. One test suffices for both to vanish. For different representatives with orthogonal targets, four successful offset tests force the fifth.

An earlier trial of ours suggested the first target, starting from BCMW §5. We reconstructed [26 squares](cert/mofs26) this way. Using complementary targets and a clique search gave the families of [33](cert/mofs33) and [36](cert/mofs36). For 39 we used a different fixed family chosen to have transpose pairs. We sought three representatives along with their transposes. For the pair $U,U^\top$, the correlations at $t$ and $-t$ agree by transposition and simultaneous translation. Testing offsets 0 and 1 therefore suffices when the projected targets are orthogonal. This reduces the number of conditions on an individual representative. The retained nine fixed squares need not themselves be closed under transposition. The final certificate checks every pair without using these reductions.

## 3. Extension to all indicated orders

We use the idea of filling a hole from [BCMW §6](https://arxiv.org/pdf/1912.08972#page=16). Here every border will support 39 labels. All arguments in this section use signs. For each label start with a different square from §1 in the top left $10\times10$ hole. It suffices to have zero line sums in the filled part outside the hole and to have zero inner products there between different labels. The two contributions add on disjoint cells. Use labels $(a,d)$ with $1\le a\le 13$ and $1\le d\le3$. Write $h_d$ for the three balanced, mutually orthogonal length-four vectors
$$ (++--),\quad (+-+-),\quad (+--+). $$

**Order 14.** Take the first 13 rows $v_a=(x_a,y_a)$ of [split24](cert/split24), reading 0 as $+1$ and 1 as $-1$, with lengths 10 and 14. Both pieces of each row are balanced. Different full rows have dot product zero. These are finite facts checked by [check_vectors.py](check_vectors.py), which counts zeros separately in each piece and checks Hamming distance 12 between every two rows. It checks all 14 supplied rows, though only 13 are needed.

Fill the upper right $10\times4$ rectangle with $x_a h_d^\top$ and the bottom $4\times14$ rectangle with $h_d y_a^\top$. All lines in either rectangle balance. The total new inner product between two labels is
$$ (h_d\cdot h_{d'})(x_a\cdot x_{a'}+y_a\cdot y_{a'}). $$
The first factor vanishes for different directions and the second for different row labels.

**Orders $n=10+4b$, $b\ge2$.** Tile the upper right $10\times 4b$ rectangle by $2\times4$ tiles and the bottom $4b\times n$ rectangle by $4\times2$ tiles. Their total number is
$$ m=(n^2-100)/8=2b(b+5). $$
This is a multiple of four since $b$ and $b+5$ have opposite parity. It is at least 28. Every multiple of four of size at least 16 is a sum of members of $\{16,20,24,28\}$, by subtracting 16 while the remainder exceeds 28.

For each of these four lengths $q$ use the first 13 rows of [H16](cert/H16), [H20](cert/H20), [H24](cert/H24) or [H28](cert/H28), respectively. The same vector checker verifies the dimensions, signs and Hamming distance $q/2$ directly on all rows. Thus no general Hadamard existence assumption is needed. Concatenate corresponding rows for the summands of $m$ to obtain 13 sign vectors $w_a$ of length $m$, orthogonal in pairs because inner products add.

Number the tiles in any common order. At tile $t$ in the upper right use
$$ w_a[t]\begin{pmatrix}h_d^\top\\-h_d^\top\end{pmatrix}, $$
and in the bottom rectangle use its transpose. Each tile balances both ways. Summing the tile inner products gives
$$ 2(w_a\cdot w_{a'})(h_d\cdot h_{d'}), $$
again zero for distinct labels. This completes the proof including $b=0$ from §1. [extend.py](extend.py) implements the construction. [Counts.lean](lean/Counts.lean) proves the exact counts for all $b$.

## 4. Certifying inclusion-maximality at order ten

Here a mate would be **any** balanced binary square orthogonal to the entire input family. The three inputs are [mofs33](cert/mofs33), [mofs36](cert/mofs36) and [mofs39](cert/mofs39). Each checker first verifies that the input is a MOFS and closed under $S$. The proof imposes no symmetry on a putative mate.

### 4.1. Reducing the possible diagonal sums

Write $Z$ for a mate in signs. Its vector $D(Z)$ is orthogonal to $D(U)$ for each family member $U$, since all five summands in the identity of §2 vanish. Each coordinate is in $\{-5,-3,-1,1,3,5\}$. It lies in the space $V$ of 20-vectors for which the four block totals form a matrix
$$\begin{pmatrix}a&-a\\-a&a\end{pmatrix}.$$
Indeed the sums over both block rows and both block columns vanish by balance. Taking four block totals is surjective from $\mathbb R^{20}$ to $\mathbb R^4$, so $\dim V=16+1=17$.

For each file [check_max.cpp](check_max.cpp) forms the set of distinct traces $D(U)$. It checks that adjoining the following extra directions gives 17 distinct, pairwise orthogonal nonzero vectors in $V$. Thus the extra directions span all possibilities for $D(Z)$. Coordinates are grouped by block.

* Size 33 requires no extra direction. A zero trace is impossible.
* Size 36 uses one vector
  $$R=(3,-3,3,-1,-3;\ 1,-1,1,-3,3;\ 1,-1,1,-3,3;\ -1,-1,1,-3,3).$$
  Both 1 and 3 occur, so any allowed multiple has an odd integer coefficient of absolute value at most $5/3$, hence is $\pm R$.
* Size 39 uses two vectors
  $$P=(3,1,3,-3,-1;\ -1,1,-3,1,-1;\ 1,-1,1,-1,-3;\ -3,3,3,3,-3),$$
  $$Q=(3,-1,-3,3,1;\ 1,-3,-1,1,-1;\ -1,-1,1,-3,1;\ -3,-3,3,3,3).$$
  For $D(Z)=uP+vQ$, coordinates 9 and 0 (zero-based) are $-(u+v)$ and $3(u+v)$, while 1 and 2 are $u-v$ and $3(u-v)$. The same integrality and magnitude argument gives $u+v,u-v\in\{-1,1\}$, so the trace must be $\pm P$ or $\pm Q$.

Negating a mate gives a mate. We need only check $R$ for size 36 and $P,Q$ for size 39.

### 4.2. Vertical strips and a necessary congruence

For a proposed trace, consider the left and right $10\times5$ strips separately. In one strip the ten diagonals are disjoint and each meets every strip column exactly once. For each diagonal the C++ checker loops over the 32 possible signs in column order, retaining exactly those with the specified sum. It joins them one diagonal at a time, keeping a running count of plus signs per column. With $r$ diagonals assigned, it discards a branch if some count $c$ violates $c\le5\le c+10-r$. This cannot discard a balanced completion. At depth ten the column counts are all five. These loops therefore cover every strip of a mate.

To exclude joins across the two strips, assign each cell the weight
$$ A_{ij}=a_i+\sum_{U} b_U U_{ij}\pmod{2^{64}} $$
for fixed coefficients common to both strips. The checker generates the coefficients deterministically by unsigned shifts and XOR. **Any** coefficients suffice for soundness. Indeed, the row equations and orthogonality imply
$$ \sum_{ij} A_{ij}Z_{ij}=0\pmod{2^{64}}. $$
Unsigned 64-bit arithmetic implements this ring, including conversion of a negative sign. Record the weighted sum of each completed left strip and the negative weighted sum of each completed right strip. A mate forces equality across the lists. After sorting, advance the smaller of the two current entries until either a match occurs or a list is exhausted. Advancing past a smaller entry is safe because all remaining entries of the other list are larger. An accidental collision would prevent certification, with no possibility of concealing a mate.

| Size | Trace | Left list | Right list | Common entry |
|---|---|---:|---:|---|
| 36 | $R$ | 1,387,010 | 4,725,180 | none |
| 39 | $P$ | 4,725,180 | 1,387,010 | none |
| 39 | $Q$ | 4,725,180 | 1,387,010 | none |

These are the outputs of the three strip checks, including repeated entries in the list sizes. With §4.1 this proves all three maximality claims.

### 4.3. Independent computation with exact counts

[maximal.py](maximal.py) works with bits and does its own elimination. If $z_d$ is the number of ones of a mate on diagonal $d$ and $c_d$ that of a family member, then $\sum_d c_d z_d=5\cdot25$. This follows by summing the five 11 counts against the translates. The two block rows and the first block column each contain 25 ones. Gaussian elimination over the rationals on these necessary equations, followed by looping over all values 0 to 5 for each free variable, covers every possible count vector. The code checks bounds, integrality and the original equations and keeps the representative with $z_0\le 2$ under complementation. The surviving counts are exactly the vectors $(5-D)/2$ from §4.1 with $D=R$ or $P,Q$ as applicable.

Now split into top and bottom five-row bands. Within a band, each row meets each of its ten diagonals once. If $r$ rows remain, a diagonal still needing $r$ ones is forced and one needing zero ones is forbidden. Taking all weight-five masks subject to just those restrictions covers every row of a mate. Subtract the chosen ones and recurse. After five rows every quota has been met.

For each completed band, record all ten column counts and the counts of simultaneous ones with all the input squares. The program packs them in base 64. Even after addition of two bands no digit can exceed 50, so there is no carry. A mate exists for the quotas exactly when a top record and a bottom record sum to the target with digits 5 for columns and 25 for intersections. No such pair was found in any case. This second computation uses neither the supplied complementary directions nor the modular compression.

The conclusions concern extension by one additional balanced square of the same order. They give no exclusion for unrelated families of size 40 or larger.

## 5. A short proof of the known upper bound

For context, here is a direct argument for the numerical bound of [Nyam-Osor, Theorem 1](https://zenodo.org/records/23615151/files/binary_frequency_squares_bound.pdf#page=2). We only need its weakest uniform form. Let $n=2\lambda$ with $\lambda$ odd. If the family is nonempty, index it by $0,\ldots,k$. Work with the **bits** $A_i$ over $\mathbb F_2$ and the cellwise dot product. Every line sum equals 1 in this field. The diagonal inner products vanish since there are $2\lambda^2$ ones in each square, and all off-diagonal inner products equal $\lambda^2=1$ in the field.

For $i=1,\ldots,k$, set $B_i=A_0-A_i$. Every linear combination $Y=\sum_i c_i B_i$ has zero line sums, and
$$\langle A_j,Y\rangle=c_j\qquad (1\le j\le k).$$
Normalize it by setting
$$ N(Y)_{rs}=Y_{rs}-Y_{0s}-Y_{r0}+Y_{00}. $$
This still has zero line sums, since $n=0$ in the field and the first row and column of $Y$ each sum to zero. Also $\langle A_j,N(Y)\rangle=c_j$. Indeed the two subtractions contribute zero by the unit line sums of $A_j$ and zero line sums of $Y$, while the constant term contributes zero by the even total weight of $A_j$.

Row and column 0 of $N(Y)$ are identically zero. Its entries with both indices in $\{2,\ldots,n-1\}$ determine it. Use row sums to restore column 1 in the rows indexed at least 2, then column sums to restore row 1. The inner products above now recover every coefficient. Thus we have an injection from $k$ bits into $(n-2)^2$ bits. It follows that the family has size
$$ k+1\le(n-2)^2+1. $$
The empty family satisfies the same inequality. In particular the maximum at order ten is between 39 and 65 inclusive. [Upper.lean](lean/Upper.lean) verifies the parity argument and the application to the order-ten definition.
