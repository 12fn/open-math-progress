# Width descents on 321-avoiding permutations

**Hand result.** The ordinary generating function is algebraic, and not rational, for every fixed width $`k`$ when $`q`$ is an indeterminate. Width two has the radical formula

```math
F_2(z,q)=\frac{2}{\sqrt{1-4z-4(q-1)z^2}+\sqrt{1+4(q-1)z^2}}.
```

Each square root has constant term one. The proof uses a recursion with a height and $`k`$ bits (Section 2). Section 4 gives width three with just one unknown four-by-four matrix and rational operations. Nothing here is checked in Lean and no human expert has reviewed it.

## 1. Source and conventions (citation)

Robert Davis, [*Width-k Generalizations of Classical Permutation Statistics*](https://cs.uwaterloo.ca/journals/JIS/VOL20/Davis/davis6.pdf#page=10), Journal of Integer Sequences 20 (2017), Article 17.6.3, **Question 15, p. 10** asks

> Is there a closed formula or simple recursion for $`F_n^{\mathrm{des}_k}(321;q)`$ (equivalently, for $`F_n^{\mathrm{des}_k}(123;q)`$)?

Following pp. 2 and 7, define

```math
f_{n,k}(q)=\sum_{\sigma\in\mathrm{Av}_n(321)}
q^{\#\{i:1\le i\le n-k,\ \sigma_i>\sigma_{i+k}\}},\qquad
F_k(z,q)=\sum_{n\ge0}f_{n,k}(q)z^n.
```

A decreasing triple in **any** three positions is forbidden. Only comparisons at **exactly** distance $`k`$ score. Davis takes $`1\le k<n`$. For the series use the empty permutation once and no scored pairs when $`n\le k`$. Complementing all values reverses every tested comparison and interchanges the two avoided patterns. Thus the 123 row is $`q^{\max(n-k,0)}f_{n,k}(q^{-1})`$, as in Davis's Proposition 12 and Section 3.1, p. 8, with the extension just specified.

**What is answered.** For each fixed width this gives an explicit recursion on polynomials refined by a height and $`k`$ bits, and an algebraic generating function. For width two there is a closed form. We do not give a closed formula for general $`k`$ or a recursion in the $`F_n`$ alone.

**An earlier recursion.** Andrew Baxter, [*Refining enumeration schemes to count according to permutation statistics*](https://arxiv.org/abs/1401.0337) (2014), Theorems 7, 11 and 15, already contains a finite recursion for every fixed $`k`$. A width-$`k`$ descent is a consecutive block of length $`k+1`$ whose first entry exceeds its last, so the statistic is a sum of counts of consecutive patterns, which Baxter's schemes track on 123-avoiders. Baxter does not single out this statistic. The recursion in Section 2 is therefore not the earliest one. It needs only one height and $`k`$ bits, and it is the form from which Section 3 derives the algebraic system.

## 2. A recursion by prepending one step (hand proof)

After $`i`$ entries let $`h=M-i`$, where $`M`$ is the greatest value seen, initially zero. This is the number of unused values below $`M`$ when the prefix is nonempty. Davis observes on p. 10 that the nonrecords must be increasing. More precisely, a nonrecord must be the smallest unused value. Otherwise the earlier maximum, this entry and a later smaller value make a 321. Conversely the middle of every 321 violates this rule.

Encode each record by 0 and each nonrecord by 1. The paths start and end at zero and have steps

```math
0:\ h\longrightarrow j\quad(j\ge h),\qquad
1:\ h\longrightarrow h-1\quad(h>0).
```

These nonnegative paths of length $`n`$ are in bijection with the avoiders. In the forward direction a new record increases $`M`$ by at least one. In reverse, on reaching height $`j`$ at time $`i`$ by a record step, write $`i+j`$. This exceeds the previous maximum and is at most $`n`$ since the remaining steps can lower the height by at most $`n-i`$. On a down step write the smallest unused value, which is below the maximum by positivity of the old height. These rules maintain the height invariant, use distinct entries and invert the encoding.

**Local test.** For a record ending at height $`j`$, let $`b=b_1\cdots b_k`$ be the next $`k`$ bits, padded on the right by zeros as necessary. Write $`|b|`$ for the number of ones. That record starts a scored pair exactly when

```math
b_k=1\quad\text{and}\quad |b|\le j.
```

Indeed the next $`j`$ nonrecords consume the $`j`$ unused smaller values in order. New records consume none of them. A nonrecord cannot start a descent and a record cannot end one. The test includes the right endpoint in the count. Padding cannot create a descent.

**Algorithm.** Store polynomials $`A_m(h,b)`$ for length-$`m`$ suffixes starting at height $`h`$ and ending at zero, grouped by padded initial bits. Initially only $`A_0(0,0^k)=1`$ is nonzero. From each $`a=A_m(j,b)`$, put $`t=b_1\cdots b_{k-1}`$ and add to a fresh zero layer

```math
\begin{aligned}
 A_{m+1}(j+1,1t)&\mathrel{+}=a,\\
 A_{m+1}(h,0t)&\mathrel{+}=q^{[b_k=1,\ |b|\le j]}a
                      &&(0\le h\le j).
\end{aligned}
```

The answer is $`\sum_b A_n(0,b)`$. Deleting the first step uniquely reverses either update. All scores belonging to the old suffix remain unchanged, so induction proves the recursion. Group the second updates first by $`j,t`$ and sum downwards in $`j`$. Since $`0\le j\le m`$, this costs $`O(2^k n^2)`$ polynomial additions or shifts and $`O(2^k n)`$ stored polynomials. The same test with each shorter prefix gives the simultaneous width weights of Davis's Definition 11 up to any fixed width.

## 3. Finite algebraic system (hand proof)

Here is a derivation that keeps the lower boundary explicit. Work over $`\mathbb Q(q)[[z]]`$. Let $`s=2^{k-1}`$, order binary words lexicographically, and use columns. Let $`v_h`$ collect the generating series of the preceding suffixes by their $`k`$ bits, so $`[z^m](v_h)_b=A_m(h,b)`$. Write $`v_h=(a_h;d_h)`$ in two halves, first bit 0 or 1. Let $`J,R_j`$ be $`s\times 2s`$ matrices defined on unit vectors by

```math
J e_b=e_{b_1\cdots b_{k-1}},\qquad
R_j e_b=q^{[b_k=1,\ |b|\le j]}J e_b.
```

Write $`R`$ for $`R_k`$. For $`j\ge k-1`$ one can use $`R`$ on $`v_j`$. The only possible discrepancy at $`j=k-1`$ is $`1^k`$, which would take the path below zero. The recursion gives

```math
d_0=0,\quad d_h=zJv_{h-1}\ (h>0),\qquad
a_h=[h=0]e+z\sum_{j\ge h}R_jv_j,
```

where $`e`$ is the first unit vector of dimension $`s`$. The sums are coefficientwise finite since $`v_j=O(z^j)`$.

Set $`H=\max(1,k-1)`$. For $`h\ge H`$ take a common matrix $`B_h=B`$ and use $`R`$ in place of $`R_h`$. Define $`E_h=\binom{B_h}{I}`$ and solve

```math
B_h=z(R_h+B_{h+1}J)E_h\qquad(h\ge1).
\qquad\text{(1)}
```

At the top this is a single quadratic matrix equation with unique zero-constant solution, since the right side has a factor $`z`$. For lower heights it is linear in $`B_h`$ with invertible constant coefficient. Now put $`J_0`$ equal to the first $`s`$ columns of $`J`$. Then

```math
F_k(z,q)=\mathbf1^\top[I-z(I+B_1)J_0]^{-1}e.
\qquad\text{(2)}
```

To verify the construction, set $`a_0=[I-z(I+B_1)J_0]^{-1}e`$, $`d_0=0`$, and recursively set $`d_h=zJv_{h-1},\ a_h=B_hd_h`$ for positive heights. These columns vanish to order at least $`h`$. Equation (1) gives $`a_h=zR_hv_h+a_{h+1}`$ using the chosen top convention. At zero the equation is $`a_0=e+zJv_0+a_1`$. Telescoping recovers the suffix equations with the top convention. Those equations determine each degree from the preceding degree, and the actual path columns also satisfy them. Hence the constructed columns are the path columns. This avoids assuming that an arbitrary artificial boundary word is realizable.

For algebraicity, move the right side of the top equation to the left. The Jacobian in the entries of $`B`$ is the identity at $`z=0`$, so its determinant is nonzero at our series solution. For completeness, if the field generated by these entries over $`\mathbb Q(q,z)`$ had positive transcendence degree, differentiate with respect to one member of a transcendence basis, fixing the others and the base field. This derivation extends through the finite algebraic extension by differentiating minimal polynomials, whose derivatives at their roots are nonzero in characteristic zero. Differentiating the system then forces every entry's derivative to vanish by invertibility, contradicting derivative one on the chosen basis element. Thus all entries are algebraic. The remaining steps are rational operations.

The same algebraicity proof works for the joint distribution of all widths through $`k`$. In $`R_j`$ replace the scalar weight by $`\prod_{i=1}^k q_i^{[b_i=1,\ |b_1\cdots b_i|\le j]}`$. The same top convention holds because the only length at most $`k`$ with more than $`k-1`$ ones requires $`k`$ successive down steps. At height zero the weight remains one.

No $`F_k`$ is rational over $`\mathbb Q(q,z)`$. At $`q=1`$ the Catalan series (Davis, p. 7) has a square-root singularity. A rational representation in coprime polynomials would specialize to a rational series, since a denominator divisible by $`q-1`$ would force the numerator to be divisible too.

The statement concerns an indeterminate $`q`$. Particular values can be rational: $`F_1(z,0)=1/(1-z)`$. For width two no complex value of $`q`$ gives a rational series, since the two radicands are squares only at $`q=0`$ and $`q=1`$ respectively, and for other $`q`$ they are squarefree with different roots. We do not decide which special values are rational for $`k\ge3`$, apart from $`q=1`$.

**Width one.** For $`k=1`$, (1) and (2) give $`F_1=1+z(1+(q-1)z)F_1^2`$, so

```math
F_1(z,q)=\frac{2}{1+\sqrt{1-4z-4(q-1)z^2}}.
```

This is the known law of ordinary descents on 321-avoiders. Davis refers to OEIS [A166073](https://oeis.org/A166073) for it. That triangle lists descents on 123-avoiders, and the 321 row is its reversal over the degrees $`0`$ to $`n-1`$. The 321 rows are [A091156](https://oeis.org/A091156).

## 4. Width three (hand proof)

For a direct formula define

```math
P(a,b)=\begin{pmatrix}1&a&0&0\\0&0&1&b\\0&0&0&0\\0&0&0&0\end{pmatrix},
\qquad Q(a,b)=\begin{pmatrix}0&0&0&0\\0&0&0&0\\1&a&0&0\\0&0&1&b\end{pmatrix}.
```

Abbreviate $`P=P(1,1), Q=Q(1,1)`$. Take the unique $`B(0)=0`$ solving

```math
B=z\{P(q,q)B+Q(q,q)+B(PB+Q)\}.
```

Then the generating function is

```math
L=z[I-z(P(q,1)+BP)]^{-1}(I+B)Q,\qquad
F_3=\mathbf1^\top[I-z(I+L)P]^{-1}e.
```

Indeed $`J=[P\ Q]`$ and $`R=[P(q,q)\ Q(q,q)]`$. At height one only $`001`$ scores, giving $`R_1=[P(q,1)\ Q]`$. Substitution into (1) gives $`L=B_1`$, and (2) finishes. The coefficients through degree five are $`1,1,2,5,10+4q,22+16q+4q^2`$.

## 5. Width two (hand proof)

Here $`H=1`$. Write $`E=\binom B I`$, $`C=zJE`$, and $`b_i`$ for the sum of column $`i`$ of $`B`$. Then

```math
C=z\begin{pmatrix}b_1&b_2\\1&1\end{pmatrix},\qquad
F_2=\frac{1}{1-z(1+b_1)}=\frac{1}{1-\mathrm{tr}\,C}.
```

The first fraction for the series follows by summing $`a_0=e+z(I+B)J_0a_0`$, since $`J_0a_0=e\,\mathbf1^\top a_0`$.

To evaluate the trace, let $`U=\binom R0`$, $`D=\binom0J`$ (zero blocks have two rows), and $`T=zEJ`$. Then $`TE=EC`$ and (1) says $`B=zRE+BC`$. These identities give $`T=zD+zUT+T^2-zDT`$ by comparing top and bottom rows. Thus for

```math
K(t)=t(1-t)I-ztU-z(1-t)D
```

we have $`K(t)=[(1-t)I-T-zU+zD](tI-T)`$. Since $`\det(tI-T)=t^2\det(tI-C)`$ by the rectangular determinant identity (eliminate either diagonal block in the block matrix with diagonal blocks $`tI_4,I_2`$ and off-diagonal blocks $`zE,J`$), the quadratic characteristic polynomial of $`C`$ divides $`\det K(t)`$. To see the latter determinant explicitly, write $`w=t(1-t),\ x=zt,\ y=z(1-t)`$. Expansion gives

```math
\begin{aligned}
\det\begin{pmatrix}
 w-x&-qx&0&0\\
 0&w&-x&-qx\\
 -y&-y&w&0\\
 0&0&-y&w-y
\end{pmatrix}
&=w^2\big(w-z-(q-1)z^2\big)\big(w+(q-1)z^2\big).
\end{aligned}
```

Cancel $`t^2`$ from the divisibility. The roots of the remaining factors are series with constant term zero or one. Since $`C(0)=0`$, both roots of its characteristic polynomial have constant term zero. Over the generic field these must be the two small roots of $`w=z+(q-1)z^2`$ and $`w=(1-q)z^2`$, one each. Summing them and using the trace formula gives the radicals at the start. The identity specializes coefficientwise even at exceptional $`q`$.

At $`q=0`$ the formula becomes $`2/(1-2z+\sqrt{1-4z^2})`$, so the avoiders with no width-two descent number $`\binom{n}{\lfloor n/2\rfloor}`$. This count is known: these are the faro permutations of Baril, Burstein and Kirgizov, [arXiv:2010.06270](https://arxiv.org/abs/2010.06270).

## 6. Checks (exact computation outside Lean)

[brute.py](brute.py) scans all permutations through length eight for both forbidden triples. It compares the two distributions with [recursion.py](recursion.py), including empty ranges. [series.py](series.py) expands the matrix equations and radicals independently of path generation. It checks through degrees 16 and 12 at widths two and three respectively. Testing at $`0,\ldots,N`$ suffices through degree $`N`$ because each coefficient at degree $`n`$ has degree at most $`n`$ in $`q`$ by the recursion, (1)–(2), and the small-root equations. See [brute.out](brute.out), [series.out](series.out) and [recursion.out](recursion.out). The checks are supplementary. The proofs above need no computation.
