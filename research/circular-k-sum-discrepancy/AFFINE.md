# Fixed residue classes by exact finite checks

**Hand reduction and exact arithmetic.** What was known before is listed in the [README](README.md#the-families). This file uses the notation and lifting lemma of [PROOF.md](PROOF.md). We obtain the following additional coverage.

* For even $`n`$ and $`b\le4`$, $`D(n,k)\le B+1`$.
* For odd $`n`$, odd $`k`$, $`b\le4`$ and $`k\equiv1\pmod{2b}`$, $`D(n,k)=B`$.

For $`b=1`$ see [LOOPS.md](LOOPS.md). For the other cases reduce the pair by the lifting lemma to $`2t<n\le6t`$. At each step $`n`$ decreases by $`4t`$ and $`k`$ by $`4b`$, keeping $`tk-bn=\pm1`$. Indeed if $`n>6t`$, the new $`n'`$ exceeds $`2t`$, so $`(bn'\pm1)/t\ge2b`$, and the new length is below $`n'/2`$ since $`t>2b`$ for $`b>1`$. These inequalities also ensure the same least inverses. At the base, $`2b<k<6b`$ by coprimality and $`tk=bn\pm1`$. Both conclusions only require odd $`k`$ since even $`n`$ forces it. Thus only the following lengths need be considered.

| $`b`$ | odd base lengths coprime to $`b`$ |
|---|---|
| 2 | 5, 7, 9, 11 |
| 3 | 7, 11, 13, 17 |
| 4 | 9, 11, 13, 15, 17, 19, 21, 23 |

For each length write $`n=2km+r`$ with $`m\ge1`$, $`1\le r<2k`$ and $`br\equiv\pm1\bmod k`$. [affine.py](affine.py) actually proves bounds for all $`m`$ in each such residue, without a restriction $`n\le6t`$. The four columns after $`b`$ in [affine.out](affine.out) are $`k,r`$, the largest **doubled** discrepancy of the construction above $`2B`$, and the first index $`m_0`$ of the proof by linear functions. For even $`r`$ the excess is always at most two. For odd $`r`$ and $`k\equiv1\bmod 2b`$ it is zero. Other rows measure the limitations of this particular list.

## Why finitely many evaluations suffice

Use the rising and falling list from Anstee, Ferguson and Griggs, Theorem 13. In zero-based coordinates put $`a=\lfloor n/k\rfloor`$. List $`0,3,\ldots,3a-3`$, then $`3a,3a+2,\ldots`$ below $`n`$, then all unused labels in descending order. Write $`P`$ for this list. Use the permutation $`1+P_{it\bmod n}`$. The doubled deviations as the starting index varies are

```math
 S_i=2\sum_{j=0}^{k-1} P_{(i+jt)\bmod n}-k(n-1),\qquad 0\le i<n .
```

This choice of sign of the step is immaterial by reversal. Here $`t=2bm+(br+\epsilon)/k`$ with the unique sign making the expression integral.

On the four intervals starting at $`0,a,\lceil(n-a)/2\rceil,n-2a`$ and ending at the next boundary or $`n`$, the entries at position $`x`$ are respectively

```math
 3x,\quad 2x+a,\quad 3a+1+2(n-2a-1-x),\quad
 1+\lfloor 3(n-1-x)/2\rfloor .
```

These follow by listing the skipped odd offsets above $`3a`$ and then the nonmultiples of three below it. For fixed parity of $`x`$ each expression is affine in $`x,m`$.

Cut the possible starts at every $`z+un-jt`$ for these four boundaries $`z`$, $`0\le j<k`$ and $`0\le u\le k`$. These include 0 and $`n`$ and cover all changes of formula or of period in the relevant domain because $`0\le i+jt<kn`$. The cuts are integer affine functions of $`m`$ with **even** slopes, since $`k`$ is odd and the four boundary slopes are $`0,2,k-1,2k-4`$. The program sorts distinct functions by value and then slope at $`m_0`$. It requires each consecutive gap to have nonnegative slope, and every growing gap to be at least three there. Both conditions persist, so the order and the subset within $`[0,n]`$ are fixed. Constant gaps between distinct parallel functions are positive.

On each half-open interval between consecutive cuts, for each parity of the start, $`S_i`$ is affine in $`i,m`$. A parity either stays absent or has a first and last index affine in $`m`$ with even slopes. Indeed both boundaries have fixed parity, and a growing interval already includes both parities. At fixed $`m`$ the absolute value is maximized at one of those two indices. The program checks equality of the **signed** endpoint lists at $`m_0`$ and $`m_0+1`$. Thus every endpoint function has slope zero and the bound holds forever. It also evaluates every window at every smaller positive $`m`$. This proves the asserted bounds for all sizes using integer operations.

In particular the two-sided rounded conjecture holds for all coprime pairs at lengths 5 and 9. For 5 the only $`b`$ are 1 and 2, and for 9 they are 1, 2 and 4. Length 8 follows for odd sizes by Corollary 12 and the folded family.

**What this means for length 5.** Stefanović (2010), p. 31, gives a formula for $`D(n,5)`$ that fits all values found up to $`n=37`$. For $`n`$ prime to 5 it equals $`B`$. We prove it for all odd such $`n`$ and for even $`n\equiv\pm1\pmod5`$. For even $`n\equiv\pm2\pmod5`$ the formula says $`3/2`$, and we prove only that the value is $`3/2`$ or $`5/2`$. By Section 5 of PROOF.md it is $`3/2`$ up to $`n=38`$.

The authors' lower bound and their permutation are doing much of the work here. The finite proof replaces the general upper estimate for these cases.
