# Exact cyclic goodness of Steiner triple systems

A Steiner triple system (STS) is a family of triples covering each unordered pair of distinct points exactly once. Let $L_c(v)$ be the greatest $k$ for which some STS of order $v$ admits a cyclic ordering with no triple contained in any $k$ consecutive positions.

**Theorem.** For every $v\ge37$ with $v\equiv1,3\pmod6$,
$$
\boxed{L_c(v)=U(v)=\left\lfloor(5v+19)/18\right\rfloor.}
$$
Moreover a maximizing system on $\mathbb Z/v$ with the natural cyclic order can be invariant under addition of one precisely when $v\not\equiv9,15\pmod{18}$. In these two exceptional residues we obtain invariance under addition of three.

The proof first assigns a weight to every pair distance. The sum rules out a longer window for any STS and identifies the obstruction to full translation symmetry. To attain the bound we cover nearly all pair distances by simple families of triples. In the two exceptional residues we split each remaining distance into three classes of starting positions. This leaves at most 48 classes to fill at any order.

All intervals below are inclusive. Write $v=18t+r$ with $0\le r<18$ and $H=(v-1)/2$. Then $t\ge2$.

## 1. Upper bound and a symmetry obstruction

Here is the [base upper bound](base/proof.md#1-the-upper-bound) and its application one step lower. For a triple with sorted circular gaps $a\le b\le c$, its shortest containing window has length $v-c+1=a+b+1$ by omitting the largest gap and including both endpoints. Indeed, trimming any containing window to the first and last triple points leaves the complement of one gap. Since $2b<v$, its pair distances, always measured on the shorter arc, are $a,b,d$, where $d=\min(c,a+b)\ge b$.

Put $M=H-2t$, $B=4M-2t$, $C=B-6t>0$. For $K=U+1$ or $K=U$ define
$$
 w(i)=\begin{cases}\max(-C,6i-B)&i<K,\\
 \max(C/2,2B-6i)&i\ge K.\end{cases}
$$
We have $t<K\le M$ and $K\le v/3$ by substitution. In a $K$-good ordering $a+b\ge K$ and $c\ge v/3$, so $d\ge K$. If $b\ge K$, the block weight is at least $-C+2(C/2)=0$. Otherwise it is at least $6(a+b-d)\ge0$.

For $S=\sum_{i=1}^H w(i)$, the constant pieces on $[1,t]$ and $[M+1,H]$ cancel. Summing the intervening linear pieces gives
$$
S=(K-1-t)(3(t+K)-B)+(M-K+1)(2B-3(K+M)).
$$

| $r$ | 1 | 3 | 7 | 9 | 13 | 15 |
|---|---|---|---|---|---|---|
| $U-5t$ | 1 | 1 | 3 | 3 | 4 | 5 |
| $S$ at $U+1$ | $-12(t-1)$ | $-2(t-1)$ | $-18t$ | $-8t-4$ | $-6t-6$ | $-14t-16$ |

There are $v$ pairs per distance $i$, namely $\{p,p+i\}$ for all starting points $p$, each listed once since $2i<v$. The total block weight is therefore $vS$, negative at $U+1$. This is impossible, independently of any symmetry. A longer good window would imply $(U+1)$-goodness as well.

For $r=9,15$ let $q=v/3$. If translation by one preserves the blocks, every block orbit has length $v$ unless the stabilizer has order three, since the stabilizer acts freely on the three points. The latter blocks must be cosets of $\{0,q,2q\}$ and constitute one orbit. It is forced, since the block count $v(v-1)/6$ is not a multiple of $v$. The cosets use precisely the distance-$q$ pairs, since the endpoints of each such pair are in a common coset and every two points in a coset have that distance. At $K=U$ the two sums $S$ are $10t+8$ and $4t+8$, respectively. Removing $w(q)$ leaves $-6t-6$ and $-12t-18$. This contradicts nonnegativity on the remaining blocks. Since $v$ is odd, translation by two would also imply translation by one. The obstruction concerns the stated symmetry in the good ordering. It does not rule out a cyclic automorphism in some other labeling.

## 2. Building blocks

For positive $x,y\le H$, write a row $(x,y)$ for the triple $\{0,x,x+y\}$. Its distances are $x,y,z$ with $z=\min(x+y,v-x-y)$. Normally develop by all translations. Each entry of the distance list covers every pair of that distance exactly once. Thus a partition of $[1,H]$ by lists gives an STS. Any row with $z\ge U$ is safe since a window of $U$ points has pair distances at most $U-1$. For $3\mid v$ one may instead supply distance $q$ just once by the coset orbit above, safe when $q\ge U$.

For $r=9,15$ we also use individual rows developed by translations congruent to $i$ modulo three, called color $i$. A pair has key $(d,p\bmod3)$ when its unique shorter clockwise arc starts at $p$ and has length $d$. Adding $i+3j$ for $0\le j<v/3$ to the start of an arc runs once through its translated residue class, since $3\mid v$. Thus each starter pair covers every pair of its translated key exactly once. The keys of a row of color $i$ are, with second coordinates reduced modulo three,
$$
(x,i),\quad(y,i+x),\quad
\begin{cases}(z,i)&x+y=z,\\ (z,i+x+y)&x+y+z=v.\end{cases}\qquad\text{(1)}
$$
This follows by orienting the last pair from $0$ or from $x+y$ as appropriate. An ordinary row contributes all three colors at each distance. Using every key exactly once covers every pair exactly once, and also rules out repeated developed triples.

### Endpoint rows

Set $N=H-2s$. For $H>3s$ and $s\ge1$, use position pairs $(a,b)$ with $a<b$ and take rows $(b-a,N+a)$. Their distances are $b-a,N+a,\min(N+b,v-N-b)$. The positions will be $[1,2s-1]$ together with $2s+\delta$ where $\delta=0$ or $1$. Since $H+1$ folds to $H$, the last two distances cover $[N+1,H]$ exactly and the rows are safe if $N+1\ge U$.

The ordinary pairs have differences $[1,s]$ and $\delta=\mathbf1_{s\bmod4\ge2}$. The appendix below gives explicit pairs from the [base construction](base/proof.md#appendix-explicit-position-pairs). We need a variant only for $r=1$. Here the differences are $[1,s-1]\cup\{s+1\}$, with $\delta=\mathbf1_{s\bmod4<2}$. For $s=1$ take $(1,3)$. Otherwise write $s=4a+b$, $0\le b<4$. Each run $(p,q,L)$ denotes $(p+i,q-i)$ for $0\le i<L$.

| $b$ | Runs | Single pairs |
|---|---|---|
| 0 | $(a+1,3a-1,a-1),(5a+1,7a-2,a-1),(2,4a-1,a-1),(4a+1,8a-1,a)$ | $(4a,8a+1),(1,2a),(3a,7a-1)$ |
| 1 | $(a+2,3a,a-1),(5a+3,7a+2,a-1),(1,4a+1,a+1),(4a+2,8a+1,a-1)$ | $(2a+1,6a+3),(5a+1,5a+2),(6a+2,8a+3)$ |
| 2 | $(a+1,3a,a),(5a+3,7a+3,a),(1,4a+1,a),(4a+3,8a+4,a)$ | $(4a+2,6a+3),(3a+1,7a+4)$ |
| 3 | $(a+2,3a+2,a),(5a+6,7a+5,a),(1,4a+2,a),(4a+4,8a+6,a+1)$ | $(2a+2,4a+3),(a+1,5a+5)$ |

To verify, the two position intervals are $[p,p+L-1]$ and $[q-L+1,q]$. Differences run from $q-p-2L+2$ through $q-p$ in steps of two. Substitution, combining the even and odd differences separately, leaves the following gaps in the specified sets.

| $b$ | Missing positions | Missing differences |
|---|---|---|
| 0 | $1,2a,3a,4a,7a-1,8a+1$ | $2a-1,4a-1,4a+1$ |
| 1 | $2a+1,5a+1,5a+2,6a+2,6a+3,8a+3$ | $1,2a+1,4a+2$ |
| 2 | $3a+1,4a+2,6a+3,7a+4$ | $2a+1,4a+3$ |
| 3 | $a+1,2a+2,4a+3,5a+5$ | $2a+1,4a+4$ |

The single pairs fill these gaps, and the total number of pairs is $s$, excluding any repetition.

### Middle rows

For each $0\le j\le2t$ set
$$
 l=(j+t+e)\bmod(2t+1),\qquad m=3t-j-l.
$$
Use $e=1$ for type C and zero otherwise, except where specified. A middle row has the following two arguments.

| Type | $x$ | $y$ |
|---|---|---|
| A | $X+j$ | $Y+m$ |
| B | $X+j$ | $Y+l$ |
| C | $X+m$ | $Y+l$ |

Each of $j,l,m$ runs through $[0,2t]$ once. For $e=0$, $j+l-t$ runs through the evens from $0$ to $2t$ then the odds from $1$ to $2t-1$. For $e=1$ the pairs $(j,l)$ are interchanged because $t+1\equiv-t\pmod{2t+1}$. As $j+l+m=3t$, the full multiset of entries $x,y,x+y$ is
$$
 F=[X,X+2t]+[Y,Y+2t]+[Z,Z+2t],\qquad Z=X+Y+t,\qquad\text{(2)}
$$
where $+$ means multiset union. We delete whole rows before use. In all the new cases $Z\ge U$, and coverage below ensures retained sums do not exceed $H$.

## 3. Ordinary translations

Write $t=2n+h$, $h\in\{0,1\}$. For $r=3,7$ and for $r=13$ with $h=1$, use the [base constructions](base/proof.md#3-uniform-lower-bound-and-the-full-limit). For completeness their middle data follow. Use $s=t$ and ordinary endpoints. For $r=3$ take type A with $e=1$ instead of zero (the permutation argument still holds).

| Case | Type | $X,Y$ | Omit $j$ | Add |
|---|---|---|---|---|
| 3 | A | $t+1,3t$ | $2t$ | coset orbit at $6t+1$ |
| 7 | B | $t+1,3t+2$ | none | none |
| 13 odd | A | $t+1,3t+3$ | $n$ | $(3n+2,11n+10),(6n+5,8n+8)$ |

For all cases below, odd and even refer to $t$. In case 3 the omitted entries are $3t+1,3t,6t+1$, removing the overlap and freeing the coset distance. In case 7 the intervals in (2) concatenate. In 13 odd, the added entries less the omitted entries are $3t+2,7t+5,7t+6$, exactly the gaps of (2) in $[s+1,N]$. In each case $Z\ge U$ and the added triples are safe.

A parity check motivates the change of endpoints in the other two cases. To use only rows with $z=x+y$ in the middle, the sum of the required middle distances must be even. At $r=1$ the ordinary endpoints with $s=t-1$ would leave $[t,7t+2]$ of sum $(6t+3)(4t+1)$, which is odd. Exchanging $t-1$ for $t$ in the endpoint differences reverses that parity. At $r=13$ and even $t$ the ordinary choice $s=t$ leaves $[t+1,7t+6]$ of sum $(3t+3)(8t+7)$, again odd. Taking $s=t-1$ gives sum $(6t+9)(4t+4)$.

For the two remaining ordinary cases set $s=t-1$, so $N=7t+2$ or $7t+8$. Use the variant endpoints for $r=1$ and ordinary ones for $r=13$. Use type B.

| Case | $X,Y$ | Omit $j$ | Add |
|---|---|---|---|
| 1 even | $t,3t+1$ | $0,n,t,3n+1$ | $(t-1,6t+2),(3n,7n+1),(4n,8n+1),(5n+1,9n+1)$ |
| 1 odd | $t+1,3t+1$ | $n,t,3n+2,2t$ | $(t-1,6t+2),(3n+2,7n+4),(4n+3,8n+4),(5n+4,9n+5)$ |
| 13 even, $n\ge2$ | $t+1,3t+3$ | $0,t+1,3n+1,3n+2$ | $(t,6t+5),(t+1,6t+7),(4n+2,6n+2),(5n+2,5n+3),(6n+3,8n+3),(7n+3,7n+4)$ |

The required middle multiset $T$ is $[t+1,N]+\{t-1\}$ in case 1, and $[t,N]$ in case 13. All added rows have $U\le x+y\le H$ by substitution. The following check gives both $T-F$ and the multiset of added entries less omitted entries. For the former cancel the three intervals in (2) against $T$. For the latter substitute $l=j+t$ up to $j=t$, and $l=j-t-1$ thereafter, then cancel equal terms.

| Case | Plus | Minus |
|---|---|---|
| 1 even | $t-1,7t+2$ | $t,5t+1$ |
| 1 odd | $t-1$ | $3t+1$ |
| 13 even | $t,3t+2,[7t+5,7t+8]$ | none |

At $r=13,t=2$ the two added rows beginning with $t,t+1$ in the even table would share distance 19. Instead keep the ordinary endpoints with $s=1$. The entire middle list is
$$
 (2,19),(3,17),(5,13),(4,11),(7,9),(6,8),(10,12).
$$
Their sums are $21,20,18,15,16,14,22$, all at least $14$, and the lists partition $[2,22]$. All endpoint choices in this section satisfy $H>3s$ and $N+1\ge U$.

## 4. Translation by three

Here $r=9,15$. Take $s=t$ and ordinary endpoints. Then $H>3s$, $N=7t+\lfloor r/2\rfloor$ and $N+1\ge U$. The ordinary middle rows use the following data with $c=t\bmod6$. This modulus fixes both the parity of $t$ and the residue of $n=\lfloor t/2\rfloor$ modulo three. Retain every index except the set $J$.

| $r$ | $c$ | Type | $X,Y$ | $J$ |
|---|---|---|---|---|
| 9 | 0 | A | $t+1,3t+2$ | $n,t$ |
| 9 | 1,3 | A | $t+1,3t+2$ | $n+1$ |
| 9 | 2 | A | $t+1,3t+2$ | $0,n,t,3n+1,2t$ |
| 9 | 4 | A | $t+1,3t+2$ | $n+1,t-1$ |
| 9 | 5 | C | $t+1,3t+2$ | $0,n-1,t,2t$ |
| 15 | 0,1,3,4 | A | $t+2,3t+4$ | $0,n+h,3n+h+1$ |
| 15 | 2,5 | A | $t+2,3t+4$ | $0,n+h,t,3n+h+1$ |

At $r=9$ the repeated index at $t=2$ or $4$ is omitted only once. Otherwise the displayed lists are strictly increasing in $[0,2t]$. By (2) all three intervals are disjoint and contained in $[t+1,N]$. The unused distances $D$ are precisely the three entries at each omitted index together with
$$
 \begin{cases}
 N & r=9,\\
 t+1,3t+3,5t+5,N & r=15.
 \end{cases}
$$
In particular $|D|\le16$. Name the members of $D$ in increasing order A, B, C, and so on. A word such as ADF2 means use the first and fourth distances as $x,y$, with sixth distance as the claimed $z$, and color 2. Use all words in the corresponding row. The two singleton cases override the lines for their residue.

| $r$ | $c$ or singleton | Colored rows |
|---|---|---|
| 9 | 0 | ADF0 ADF2 BCE0 BCE1 CDG0 EBG2 FAG1 |
| 9 | 1 | ABC0 ABC2 ACD1 BDD1 |
| 9 | 2 | AJM0 AJM2 AKN1 BJO0 CFK0 CFK2 CIM1 DEL0 DHO1 DHO2 FIP0 GEN0 GEN2 GHP1 IBL1 LBP2 |
| 9 | 3 | ABC0 ABC1 ACD2 BDD2 |
| 9 | 4 | ADF0 ADF1 BCE0 BCE2 CDG0 EBG1 FAG2 |
| 9 | 5 | AFI0 AJM1 BCI2 BHK0 BHK1 CGL1 CGL2 DEJ0 DGM2 EDJ2 EFM0 FAI1 KHL2 |
| 15 | 0 | AKM1 AKM2 BFI0 BFI1 DEJ0 DEJ2 DFL1 GAI2 GCJ1 GEM0 HBK1 HCL0 HCL2 |
| 15 | 1 | AKM2 BFI0 BFI1 BHK2 CFJ1 CHL0 CHL2 DEJ0 DEJ2 DGL1 GAI2 GEM1 KAM0 |
| 15 | 2 | AIK1 ANP0 ANP2 BHK2 BJN1 CIM0 CJO1 CJO2 DFK0 DGL1 DGL2 EHO0 FEM1 FEM2 HGP1 IBL0 |
| 15 | 3 | AGI1 BFI0 BFI2 BHK1 CFJ2 CHL0 CHL1 DEJ1 DGL2 EDJ0 EGM1 KAM0 KAM2 |
| 15 | 4 | AGI1 BFI0 BFI2 BHK1 CGJ0 CHL1 DEJ1 DEJ2 DFL0 EGM1 HCL2 KAM0 KAM2 |
| 15 | 5 | AIK1 ANP0 ANP2 BHK2 BIL1 CHM0 CJO1 CJO2 DFK0 DGL2 EFM1 EFM2 EIO0 GDL0 GHP1 JBN1 |
| 9 | $t=2$ | AHK0 AHK2 AIL1 BHL0 CEI0 DDJ0 DFL2 EGM0 EGM1 FBI2 FCJ1 GCK1 JBM2 |
| 9 | $t=4$ | ACD0 ACD2 BAC0 BBD1 |

Here are details for verifying the finite arithmetic certificate in this table. For the infinite rows with $c=0,1,\dots,5$ respectively put $t=t_0+6u$ with $u\ge0$ and
$$
 t_0=(6,7,8,3,10,5)\text{ for }9,\qquad
 t_0=(6,7,2,3,4,5)\text{ for }15.
$$
For a singleton just take $t$ constant. Represent every quantity by the two integer coefficients of its affine expression in $u$. The following is pseudocode for direct substitution. The comparison $a\le b$ checks nonnegativity of both coefficients of $b-a$, and $a<b$ checks $a+1\le b$. An equality checks both coefficients. In the key check every distance has slope divisible by three, so reducing the constant term suffices.

```
D = the extra list above
for j in J (once per distinct index):
    l = j + t + e
    if l <= 2t fails: l = l - 2t - 1
    check 0 <= l <= 2t
    m = 3t - j - l
    x,y = entries for the given type
    append x,y,x+y to D
sort D by constant term
check t < D[0] < ... < D[last] <= N
initialize all counts to zero
for word in row:
    read x,y,z from D and i from last digit
    check z >= U
    if x+y == z: p = i
    else: check x+y+z == v and set p = i+x+y
    increment counts at (x,i), (y,(i+x) mod 3), (z,p mod 3)
check each count on D times {0,1,2} is one
```

For example, at $r=9,c=3$ the list is $((3t+3)/2,4t+1,(11t+5)/2,7t+4)$. The first two sum to the third, the first and third sum to the fourth, and the second plus twice the fourth is $v$. Their residues are $0,1,1,1$. Thus ABC0 and ABC1 use colors 0 and 1 of A, B and C. ACD2 uses the remaining colors of A and C and color 2 of D. BDD2 uses the last B and colors 0 and 1 of D.

The check yields the following counts, in order of $c$, with every key of multiplicity one. A folded row is one with $x+y+z=v$.

| Case | Distances | Folded rows | Keys |
|---|---|---|---|
| 9 | 7, 4, 16, 4, 7, 13 | 0, 1, 0, 1, 0, 1 | 21, 12, 48, 12, 21, 39 |
| 15 | 13, 13, 16, 13, 13, 16 | 0, 0, 0, 0, 0, 0 | 39, 39, 48, 39, 39, 48 |
| 9 at $t=2,4$ | 13, 4 | 0, 0 | 39, 12 |

The checks are implemented in [certify.py](certify.py), using [formulas.py](formulas.py). For interval identities a run $a,a+d,\ldots,a+(L-1)d$ with $d=1$ or 2 contributes $+1$ at $a$ and $-1$ at $a+Ld$. This is the difference of the multiplicity function and its translate by $d$, which determines the function by prefix summation within each residue. Formal cancellation of affine endpoints remains valid at every specialization. This also verifies the endpoint and ordinary row computations independently of any parameter cutoff.

By (1) the colored rows fill all missing keys exactly once. All pairs are therefore covered, and all windows of length $U$ are block-free. This completes the lower bound in every case, and Section 1 proves optimality. $\square$

## Appendix. Ordinary position pairs

Here are the ordinary endpoint formulas and their verification from the [base appendix](base/proof.md#appendix-explicit-position-pairs). For $s=1,2,3$ use, respectively,
$$
 ((1,2)),\qquad ((1,2),(3,5)),\qquad ((2,3),(1,4),(5,7)).
$$
Write $s=4a+b$, $0\le b\le3$, $a\ge1$. A run $(x,y,L)$
gives the pairs $(x+j,y-j)$ for $0\le j<L$, allowing empty runs.
Add two single pairs as shown, then index every pair by its difference.

| $b$ | Four runs | Two single pairs |
|---|---|---|
| 0 | $(a+1,3a-1,a-1)$, $(5a+1,7a-2,a-1)$, $(2,4a-1,a-1)$, $(4a,8a,a+1)$ | $(1,2a),(3a,7a-1)$ |
| 1 | $(a+2,3a,a-1)$, $(5a+3,7a+2,a)$, $(1,4a,a)$, $(4a+2,8a+2,a)$ | $(a+1,5a+2),(2a+1,4a+1)$ |
| 2 | $(a+3,3a+2,a)$, $(5a+4,7a+4,a)$, $(1,4a+3,a+1)$, $(4a+4,8a+3,a-1)$ | $(a+2,5a+3),(6a+4,8a+5)$ |
| 3 | $(a+2,3a+3,a+1)$, $(5a+5,7a+5,a)$, $(1,4a+3,a)$, $(4a+4,8a+5,a)$ | $(a+1,5a+4),(6a+5,8a+7)$ |

To verify the positions, the two intervals of a run are
$[x,x+L-1]$ and $[y-L+1,y]$. Number the runs 1 through 4
and denote their intervals by $P_i,Q_i$. In every row the order
of these intervals, ignoring the single pairs, is
$P_3,P_1,Q_1,Q_3,P_4,P_2,Q_2,Q_4$.
Substitution gives the following missing positions in $[1,2s+h]$,
where $h=0$ for $b=0,1$ and $h=1$ otherwise. For differences each
run gives $[y-x-2L+2,y-x]$ in steps of two. The right column
lists the missing differences in $[1,s]$. Equivalently, in the four
runs combine the two odd progressions and the two even ones.

| $b$ | Positions outside runs | Differences outside runs |
|---|---|---|
| 0 | $1,2a,3a,7a-1$ | $2a-1,4a-1$ |
| 1 | $a+1,2a+1,4a+1,5a+2$ | $2a,4a+1$ |
| 2 | $a+2,5a+3,6a+4,8a+4,8a+5$ | $2a+1,4a+1$ |
| 3 | $a+1,5a+4,6a+5,8a+6,8a+7$ | $2a+2,4a+3$ |

The single pairs fill exactly these differences and all listed positions
except $2s$ in the hooked cases. The four runs have $s-2$ pairs
altogether, which also rules out repetition.
