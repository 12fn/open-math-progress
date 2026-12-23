# Which Hurwitz determinants decide stability of an odd ring?

> **Status.** AI-generated, no human check. *Propositions A and C and Lemma B* were found by the first AI referee of [proof.md](proof.md). The supervising AI session redid their proofs. A second AI referee redid them again and recomputed all signs with its own program. This was a second AI session of the same model family, on our other machine. It found no wrong step and asked for clearer wording, which is now in the text. *Proposition D* was found by that second referee. The supervising session checked its indices by hand, and the session that built this page checked proof and signs. A further AI referee then redid the proof and tested it with its own exact program in 1114 cases, $`n=3,5,7,9,11`$. That referee also gave the direct proof that $`M\ge0`$. No search for prior work was made for any statement on this page. Lean checks only the two examples for seven genes in Proposition C, see [lean/faithfulness.md](lean/faithfulness.md).

The setting and notation are those of [proof.md](proof.md): $`P=Q+K`$, $`N=2n`$, $`n`$ odd, positive rates.

**Definition.** "A set $`S`$ of indices decides" means: for all positive rates and all $`K>0`$, the ring is stable if and only if $`D_i>0`$ for all $`i`$ in $`S`$. Other sign rules do not help: a stable ring has all $`D_i>0`$, so a rule that uses only the signs of the $`D_i`$, $`i`$ in $`S`$, can be right only if "all positive" means stable and everything else means unstable.

By the realisation remark in section 5 of proof.md, each pair (rates, $`K`$) comes from some system (2), so examples may be given as polynomials.

**Known part.** $`S=\{n+2,n+4,\ldots,2n-1\}`$ decides: $`D_1,\ldots,D_{n+1}>0`$ always (Theorem 8 of Tyler, Shiu and Walton), the coefficients are positive, and the Liénard–Chipart criterion needs only the odd determinants. That is $`(n-1)/2`$ determinants. Proposition D gives a proof that does not use their theorem.

## One determinant is never enough

**Proposition A.** Let $`n\ge3`$ be odd. For every rate vector there is $`\varepsilon>0`$, depending on the rates, such that for $`R_1<K<R_1+\varepsilon`$ all of $`D_1,\ldots,D_{2n-2}`$ are positive although the ring is unstable. Hence every deciding set contains $`2n-1`$ or $`2n`$. For $`n\ge5`$ no single determinant decides, nor does the pair $`\{2n-1,2n\}`$. For $`n\ge5`$ this is true for each fixed rate vector: no single determinant decides, even if the rates are known and only $`K`$ varies.

*Proof.* At $`K=R_1`$, $`P=(z^2+w_1^2)G`$ with $`G`$ monic of degree $`N-2`$. By Proposition 2 of proof.md the pair $`\pm iw_1`$ is simple and all other roots, the roots of $`G`$, are on the left; so $`D_1(G),\ldots,D_{N-2}(G)>0`$ by Routh–Hurwitz. The coefficients satisfy $`c_m=g_m+w_1^2g_{m-2}`$, so row $`i`$ of the Hurwitz matrix of $`P`$ is row $`i`$ of that of $`G`$ plus $`w_1^2`$ times row $`i-1`$ (row 0 is zero). So $`D_i(P)=D_i(G)`$ for every $`i`$, which is positive for $`i\le N-2`$ and zero for $`i=N-1`$. The positive signs persist for $`K`$ slightly above $`R_1`$, where two roots are on the right. Finally $`D_{2n}=P(0)D_{2n-1}`$ has the sign of $`D_{2n-1}`$, and $`D_{2n-1}>0`$ fails to decide for $`n\ge5`$ by the Theorem of proof.md. ∎

## The last three odd determinants are all needed

**Lemma B (adding a fast species).** Let $`N\ge1`$ be any integer, let $`Q`$ be a product of $`N`$ factors $`z+a_j`$ with $`a_j>0`$, let $`K>0`$, and let $`P=Q+K`$ have all $`D_1,\ldots,D_N`$ nonzero, with sign word $`s`$. For all $`b`$ larger than a bound that depends on $`P`$, $`\widetilde P=(z+b)Q+bK`$, which has the extra rate $`b`$, has the sign word "+" followed by $`s`$.

*Proof.* Let $`\tilde c_m`$ and $`\widetilde D_m`$ belong to $`\widetilde P`$. Then $`\tilde c_0=1`$ and $`\tilde c_m=b\,c_{m-1}+O(1)`$ for $`1\le m\le N+1`$. So the $`m\times m`$ Hurwitz matrix of $`\widetilde P`$ is $`b\,[c_{2i-j-1}]+O(1)`$. The first row of $`[c_{2i-j-1}]`$ is $`(1,0,\ldots,0)`$, and deleting the first row and column leaves the Hurwitz matrix of $`P`$ of size $`m-1`$. Hence $`\widetilde D_m=b^mD_{m-1}+O(b^{m-1})`$, with $`D_0=1`$. ∎

**Proposition C.** For every odd $`n\ge7`$ there are rings with

* (a) $`D_{2n-1}>0`$ and $`D_{2n-3}>0`$, yet unstable; the only odd determinant that is not positive is $`D_{2n-5}`$;
* (b) the only odd determinant that is not positive is $`D_{2n-3}`$ (so the ring is unstable).

So, with Proposition A, none of $`2n-1`$, $`2n-3`$, $`2n-5`$ can be dropped from $`\{n+2,n+4,\ldots,2n-1\}`$: without that one member the set no longer decides. For $`n=7`$ the set is $`\{9,11,13\}`$, and no member can be dropped.

*Proof.* Let $`n=7`$, $`a(p)=2/(1+p^h)`$, all other constants 1. All concentrations are 1 and $`P=(z+1)^{14}+(h/2)^7`$.

(a) $`h=10`$, $`K=78125`$: the signs of $`D_1,\ldots,D_{14}`$ are `++++++++--++++`. Here

```math
\begin{aligned}
D_9&=-286190302684316665643008,\\
D_{11}&=199113492824823702645909642989568,\\
D_{13}&=223805833174194630039638470686066328248448.
\end{aligned}
```

(b) $`h=4`$, $`K=128`$: the signs are `++++++++++--++`, with

```math
\begin{aligned}
D_9&=921808593498826342400,\\
D_{11}&=-483448834974095955575439360,\\
D_{13}&=24338193348661399109112149573632.
\end{aligned}
```

For larger odd $`n`$ apply Lemma B $`2(n-7)`$ times, each new rate chosen after the ones before it. The result has degree $`2n`$, positive rates and $`K>0`$, so it belongs to a ring of $`n`$ genes (only the last polynomial has to). A determinant that is negative makes it unstable. The sign word gains $`2(n-7)`$ plus signs in front, so positions counted from the end keep their signs. ∎

**Five genes.** For $`n=5`$ the set is $`\{7,9\}`$. 9 cannot be dropped by Proposition A, and 7 cannot be dropped by the Theorem of proof.md.

## A second set, with even indices

**Proposition D** (found by the second referee). Let $`n\ge3`$ be odd.

1. $`D_1,\ldots,D_n`$ do not depend on $`K`$, and $`D_{n+1}(K)\ge D_{n+1}(0)`$. So $`D_1,\ldots,D_{n+1}>0`$ for all positive rates and all $`K\ge0`$.
2. $`\{n+2,n+4,\ldots,2n-1\}`$ decides, and so does $`\{n+3,n+5,\ldots,2n\}`$. Both have $`(n-1)/2`$ members.
3. For $`n\ge7`$ none of $`2n`$, $`2n-2`$, $`2n-4`$ can be dropped from the second set. For $`n=5`$ it is $`\{8,10\}`$, and neither member can be dropped.

*Proof.* 1. $`K`$ occurs only in the last coefficient $`c_{2n}`$. The matrix entry at $`(i,j)`$ is $`c_{2i-j}`$, so $`c_{2n}`$ stands where $`j=2i-2n`$. For $`i\le n`$ there is no such column, and for $`i=n+1`$ it is $`j=2`$. So $`D_1,\ldots,D_n`$ do not contain $`K`$, and $`D_{n+1}`$ contains it once, at place $`(n+1,2)`$. Expanding along the last row,

```math
D_{n+1}(K)=D_{n+1}(0)+(-1)^{n+3}K\,M,
```

where $`M`$ is the minor of the Hurwitz matrix of $`Q`$ with rows $`1,\ldots,n`$ and columns $`1,3,4,\ldots,n+1`$. All roots of $`Q`$ are negative. The Hurwitz matrix of a real polynomial with positive leading coefficient and all roots on the left is totally nonnegative (Asner 1970), so $`M\ge0`$. For real negative roots this can be seen directly. Let $`H(Q)=(c_{2i-j})`$ with rows $`1,\ldots,n`$ and columns $`1,\ldots,2n`$. Multiplying a polynomial by $`z+a`$ changes $`c_m`$ to $`c_m+a\,c_{m-1}`$, that is, it adds $`a`$ times column $`j+1`$ to column $`j`$ (column $`2n+1`$ is zero in these rows). So $`H(Q)=E\,B(a_1)\cdots B(a_{2n})`$. Here $`E`$ has the entry 1 at the places $`(i,2i)`$ and 0 elsewhere, and $`B(a)`$ has 1 on the diagonal, $`a`$ directly below it and 0 elsewhere. All minors of $`E`$ and of $`B(a)`$ are $`\ge0`$, so by the Cauchy–Binet formula all minors of $`H(Q)`$ are $`\ge0`$. As $`n`$ is odd, $`D_{n+1}(K)\ge D_{n+1}(0)`$. At $`K=0`$ all determinants are positive by Routh–Hurwitz.

2. All coefficients of $`P`$ are positive. Then, by Liénard and Chipart, all roots are on the left if and only if the determinants with odd index are positive, and also if and only if those with even index are positive. By part 1 those with index at most $`n+1`$ are always positive. Since $`n+1`$ is even, the remaining odd indices are $`n+2,\ldots,2n-1`$ and the remaining even ones $`n+3,\ldots,2n`$.

3. Without $`2n`$: Proposition A. Without $`2n-2`$: in example (b) the last four signs are `--++`, so $`D_{2n-2}`$ is the only negative determinant with even index. Without $`2n-4`$: in example (a) the last six signs are `--++++`, so $`D_{2n-4}`$ is the only one. For $`n=5`$ and without 8, only $`D_{10}`$ is left, which does not decide by Proposition A. ∎

## Checked by computer

With exact signs, and asserted by the programs:

* Both examples for $`n=7`$, by [second_check.py](checks/second_check.py) and [ext4.py](audit/ext4.py). Lean checks the signs of $`D_9`$, $`D_{11}`$, $`D_{13}`$ and an unstable root for both polynomials.
* Both examples carried on by Lemma B with powers of ten as fast rates, four unstable roots each time: to $`n=9`$ by both programs, to $`n=11`$ and $`13`$ by ext4.py.
* Proposition A for random rates at $`n=3,5,7,9`$: four rate vectors each in second_check.py, one each in ext4.py.
* Proposition D, by second_check.py: 92 cases with $`n=3,5,7,9`$. Part 1 is tested in 90 of them.

The step in Proposition A (one simple pair on the axis and all other roots on the left give $`D_1,\ldots,D_{N-2}>0`$ and $`D_{N-1}=0`$) is the standard Hopf criterion that the source quotes from Yang (2002).

**Open here:** see [CONJECTURES.md](CONJECTURES.md).

## Reference

* B. A. Asner, Jr., *On the total nonnegativity of the Hurwitz matrix*, SIAM J. Appl. Math. 18(2) (1970), 407–414, [doi:10.1137/0118035](https://doi.org/10.1137/0118035). We did not open it, and the proof above does not need it. In the 20 rate vectors tested, $`M\ge0`$.
