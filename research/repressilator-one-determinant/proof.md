# No single Hurwitz determinant decides stability of a repressilator ring with an odd number n ≥ 5 of genes

> **Status.** Written by an AI agent (Claude). One fresh AI referee (Claude) read it line by line, found no error and asked for ten corrections of wording and scope. All ten are applied. A second AI session of the same model family, on our other machine, then redid the proofs and tested them with its own programs. It found nothing to correct. The formulas were typeset again when this page was built. No human has read this proof.

This file treats the determinant $`D_{2n-1}`$ of the conjecture. The statement for every other single determinant is Proposition A of [extension.md](extension.md), which has a status of its own.

## 1. Setting

System (2) of Tyler, Shiu and Walton [TSW] has, for each gene $`i`$ (indices modulo $`n`$), an mRNA $`r_i`$ and a protein $`p_i`$:

```math
r_i'=a_i(p_{i-1})-d_{r,i}(r_i),\qquad p_i'=k_i(r_i)-d_{p,i}(p_i).
```

Here $`a_i(\cdot)`$ is $`C^1`$, nonnegative, strictly decreasing, with $`a_i(0)>0`$. The functions $`d`$ and $`k`$ are $`C^1`$, vanish at 0 and are strictly increasing. For $`n`$ odd there is a unique steady state $`E_C`$, provided their condition (A6) holds; it holds automatically when degradation is linear. "Stable" means, as in [TSW], that every eigenvalue of the Jacobian at $`E_C`$ has negative real part.

Let $`a_1,\ldots,a_{2n}`$ be the $`2n`$ degradation rates at $`E_C`$ (the derivatives of the $`d`$'s). These are numbers; a function is always written $`a_i(p)`$. We assume that they are positive, as [TSW] do; strict monotonicity alone would allow a zero derivative. Let $`K\ge0`$ be the *absolute value* of the product of all the derivatives $`a_i'`$ and $`k_i'`$ there. ([TSW] write $`K`$ for the signed product, which is negative for odd $`n`$.) If $`K=0`$ all eigenvalues are negative and the test is right, so let $`K>0`$. By their Theorem 8 computation the characteristic polynomial is

```math
P(z)=Q(z)+K,\qquad Q(z)=(z+a_1)\cdots(z+a_{2n}).
```

$`D_i`$ is its $`i`$-th Hurwitz determinant, with matrix entries $`h_{ij}=c_{2i-j}`$, where $`c_m`$ is the coefficient of $`z^{2n-m}`$.

**Conjecture 1 of [TSW].** "For n odd, system (2) is stable at E<sub>C</sub> if and only if D<sub>2n−1</sub> > 0."

For $`n=3`$ this is their Corollary 9. "Only if" is true for every odd $`n`$, by Routh–Hurwitz. We show that "if" fails for every odd $`n\ge5`$.

## 2. An example with five genes, by hand

Take $`n=5`$, $`a_i(p)=2/(1+p^6)`$, and $`k_i(r)=r`$, $`d(r)=r`$, $`d(p)=p`$ for all $`i`$. The Hill coefficient is 6, there is no leak, and all other constants are 1.

* **Steady state:** all $`r_i=p_i=1`$, because $`2/(1+1)=1`$.
* **Slope:** $`a'(p)=-12p^5/(1+p^6)^2`$, so $`a'(1)=-3`$ and $`K=3^5=243`$. Hence $`P(z)=(z+1)^{10}+243`$.
* **Unstable:** $`z=-1+\sqrt3\,e^{i\pi/10}`$ is a root, since $`(z+1)^{10}=3^5e^{i\pi}=-243`$. Its real part is $`\sqrt3\cos18^\circ-1=0.647\ldots>0`$. (The root with angle $`3\pi/10`$ has real part $`0.018\ldots`$, so with conjugates there are four roots on the right.)
* **$`D_9>0`$:** formula (3) below gives

```math
\begin{aligned}
D_9&=10^5\,(K^2-204.8K+335.54432)(K^2+125952K+1048576)\\
&=10^5\cdot9618.14432\cdot31713961=30502945385685152>0.
\end{aligned}
```

The determinants $`D_1,\ldots,D_{10}`$ are 10, 330, 21120, 1812096, 154632192, 14454485760, −3566730365440, −523269821209520, 30502945385685152, 7442718674107177088. The failure of stability shows up in $`D_7`$ and $`D_8`$, not in $`D_9`$.

This is also system (1) of [TSW], due to Müller et al., with $`\alpha=2`$, $`\beta=1`$, $`h=6`$ and no leak ($`\delta=0`$). Corollary 1 gives an example with positive leak ($`n=5`$: $`\delta=1/149`$), so the conjecture fails there too.

## 3. A formula for the last but one determinant

Let $`\theta(w)=\sum_j\arctan(w/a_j)`$ for $`w\ge0`$. It increases strictly from 0 towards $`n\pi`$. For $`l=1,\ldots,n-1`$ let $`w_l`$ be the unique solution of $`\theta(w_l)=l\pi`$, and put

```math
R_l=\lvert Q(iw_l)\rvert=\prod_j\sqrt{a_j^2+w_l^2}.
```

Then $`0<w_1<\cdots<w_{n-1}`$, so $`R_1<R_2<\cdots<R_{n-1}`$. Let $`\sigma=a_1+\cdots+a_{2n}`$.

**Proposition 1.** Let $`P=Q+K`$. For $`n`$ odd or even and all $`K\ge0`$ (for even $`n`$ the ring itself has $`P=Q-K`$, so only odd $`n`$ concerns us here),

```math
D_{2n-1}=\sigma^n\prod_{l=1}^{n-1}\bigl(R_l+(-1)^lK\bigr).\qquad\text{(1)}
```

*Proof.* Put $`N=2n`$ and let $`z_1,\ldots,z_N`$ be the roots of $`P`$. Orlando's formula says $`D_{N-1}=\pm S`$ with $`S=\prod_{i<k}(z_i+z_k)`$.

Since $`Q(iw)=\lvert Q(iw)\rvert e^{i\theta(w)}`$, the number $`Q(iw)`$, $`w>0`$, is real exactly when $`w`$ is one of $`w_1,\ldots,w_{n-1}`$, and $`Q(iw_l)=(-1)^lR_l`$. So the odd part of $`Q`$ vanishes at 0 and at the $`2n-2`$ points $`\pm iw_l`$. It has degree $`2n-1`$ and leading coefficient $`\sigma`$, so

```math
Q(-z)-Q(z)=-2\sigma z\prod_l(z^2+w_l^2).\qquad\text{(2)}
```

Multiply $`z_i+z_k`$ over all ordered pairs $`(i,k)`$, including $`i=k`$. Grouping the pairs gives $`S^2\prod_i2z_i`$. Taking the product over $`k`$ first gives $`\prod_iP(-z_i)`$, because $`N`$ is even. As $`P(z_i)=0`$, $`P(-z_i)=P(-z_i)-P(z_i)=Q(-z_i)-Q(z_i)`$. So by (2)

```math
S^2\,2^N\prod_iz_i=2^N\sigma^N\prod_iz_i\cdot\prod_l\prod_i(z_i^2+w_l^2).
```

Now $`\prod_iz_i=P(0)>0`$, and $`\prod_i(z_i^2+w_l^2)=P(iw_l)P(-iw_l)=((-1)^lR_l+K)^2`$. Therefore

```math
D_{N-1}^2=\sigma^{2n}\prod_l\bigl(R_l+(-1)^lK\bigr)^2.
```

Both $`D_{N-1}`$ and the right side $`F`$ of (1) are polynomials in $`K`$ with equal squares, so $`D_{N-1}=F`$ or $`D_{N-1}=-F`$ identically. At $`K=0`$ all roots $`-a_j`$ are negative, so $`D_{N-1}>0`$ by Routh–Hurwitz, and $`F>0`$. Hence $`D_{N-1}=F`$. ∎

**Remark (a shorter way, from the second referee).** Put $`u=z^2`$ and write $`P=E(u)+K+zO(u)`$. Up to the order of rows, the Hurwitz matrix of size $`2n-1`$ is the Sylvester matrix of $`O`$ and $`E+K`$. So $`D_{2n-1}`$ is, up to a sign that does not depend on $`K`$, their resultant $`\sigma^n\prod_l(E(-w_l^2)+K)`$, and $`E(-w_l^2)=Q(iw_l)=(-1)^lR_l`$.

**Unit rates.** If all $`a_j=1`$ then $`\theta(w)=2n\arctan w`$, so $`w_l=\tan(l\pi/2n)`$, $`R_l=\sec^{2n}(l\pi/2n)`$, $`\sigma=2n`$.

**The case n = 5.** Here $`\sec^2`$ of 18° and 54° are $`2\mp2/\sqrt5`$ (sum 4, product $`16/5`$) and $`\sec^2`$ of 36° and 72° are $`6\mp2\sqrt5`$ (sum 12, product 16). With $`s_m=e_1s_{m-1}-e_2s_{m-2}`$, the sums of fifth powers are $`1024/5=204.8`$ and $`125952`$. The products are $`(16/5)^5=335.54432`$ and $`16^5=1048576`$. So (1) becomes

```math
D_9=10^5\,(K^2-204.8K+335.54432)(K^2+125952K+1048576).\qquad\text{(3)}
```

## 4. The number of unstable eigenvalues

**Proposition 2.** Let $`n`$ be odd. For $`K>0`$ the number of roots of $`P`$ with positive real part is twice the number of odd $`l\le n-2`$ with $`R_l<K`$. There are roots on the imaginary axis only when $`K=R_l`$ for an odd $`l`$, and then exactly one pair, $`\pm iw_l`$, both simple.

*Proof.* $`P(0)>0`$, so 0 is never a root. For $`w>0`$, $`P(iw)=0`$ means $`Q(iw)=-K<0`$, that is, $`w=w_l`$ with $`l`$ odd and $`K=R_l`$. The $`R_l`$ are distinct, so there is one pair at a time. For a root $`z=iw`$ of this kind,

```math
P'(z)=Q(z)\sum_j\frac1{z+a_j}=-KT,\qquad T=\sum_j\frac1{a_j+iw},\qquad\mathrm{Re}\,T=\sum_j\frac{a_j}{a_j^2+w^2}>0.
```

So the root is simple, and as $`K`$ grows it moves with velocity $`dz/dK=-1/P'(z)=1/(KT)`$, whose real part is positive. At $`K=0`$ all roots are on the left. Roots move continuously and can change side only on the imaginary axis, so the count goes up by exactly 2 at each $`R_l`$, $`l`$ odd, and never changes otherwise. ∎

This proposition is not new in substance; see section 7.

## 5. Exactly when the test is wrong

**Theorem.** Let $`n`$ be odd, and let the $`2n`$ rates be any positive numbers. Put $`R_l=\infty`$ for $`l\ge n`$. The statements "$`E_C`$ is stable" and "$`D_{2n-1}>0`$" disagree exactly when

```math
K\text{ lies in one of the open intervals }(R_{4j-1},R_{4j+1}),\qquad j=1,\ldots,\Bigl\lfloor\frac{n-1}4\Bigr\rfloor.
```

There $`D_{2n-1}>0`$ but $`E_C`$ is unstable, with $`4j`$ unstable eigenvalues. In particular:

* $`n=3`$: never. $`n=5`$: exactly for $`K>R_3`$. $`n=7`$: exactly for $`R_3<K<R_5`$.
* For every odd $`n\ge5`$ and every choice of the rates there is such a $`K`$.
* The set of bad $`K`$ is unbounded if $`n\equiv1`$ modulo 4 (and $`n\ge5`$) and bounded if $`n\equiv3`$ modulo 4.
* With unit rates the intervals are $`\bigl(\sec^{2n}((4j-1)\pi/2n),\ \sec^{2n}((4j+1)\pi/2n)\bigr)`$, the right end being infinity when $`4j+1=n`$.
* At every finite endpoint $`D_{2n-1}=0`$ and $`P`$ has a pair of imaginary roots, so the endpoints are not in the bad set. (At $`K=R_1`$, too, $`D_{2n-1}=0`$ and not every eigenvalue has negative real part.)

*Proof.* Let $`m`$ be the number of odd $`l\le n-2`$ with $`R_l<K`$. In (1) the factors with $`l`$ even are positive, and those with $`l`$ odd are positive, zero or negative as $`K`$ is less than, equal to or greater than $`R_l`$. If $`K=R_l`$ for an odd $`l`$, then $`D_{2n-1}=0`$ and $`P`$ has imaginary roots: both statements are false, and they agree. Otherwise $`D_{2n-1}`$ has the sign $`(-1)^m`$, and by Proposition 2 $`P`$ has $`2m`$ roots on the right and none on the axis. $`E_C`$ is stable if and only if $`m=0`$. So the two statements disagree if and only if $`m`$ is even and $`m\ge2`$. The odd $`l`$ are $`1,3,5,\ldots`$, so $`m=2j`$ means $`R_{4j-1}<K<R_{4j+1}`$. This needs $`4j-1\le n-2`$, i.e. $`j\le(n-1)/4`$ because $`n`$ is odd. ∎

**Every K occurs in system (2) with an integer Hill coefficient.** Given linear degradation rates $`x_i`$ (mRNA) and $`y_i`$ (protein), let $`k_i(r)=y_ir`$ and $`a_i(p)=A_i/(1+p^h)+(x_i-A_i/2)`$ with $`0<A_i\le2x_i`$. Then all concentrations equal 1 at $`E_C`$ and $`K=\prod_iy_iA_ih/4`$. This takes every value in $`\bigl(0,(h/2)^n\prod_ix_iy_i\bigr]`$, so a large enough integer $`h`$ reaches any given $`K`$.

## 6. Explicit parameters for every odd n ≥ 5

**Corollary 1.** Let $`n\ge5`$ be odd. In system (1) of [TSW] (which is system (2) with $`a_i(p)=\alpha[(1-\delta)/(1+p^h)+\delta]`$, $`k_i(r)=\beta r`$, $`d(r)=r`$, $`d(p)=\beta p`$) take

```math
\beta=1,\qquad h=6,\qquad\alpha=\frac{4n^2+49}{3n^2},\qquad\delta=\frac{2n^2-49}{4n^2+49}.
```

Then $`0<\delta<1`$, the steady state is $`r_i=p_i=1`$ for all $`i`$, $`K=(1+49/n^2)^n`$, $`D_{2n-1}>0`$, and four eigenvalues have positive real part.

*Proof.* $`0<\delta<1`$ since $`2n^2\ge50`$. We have

```math
\frac{\alpha(1+\delta)}2=\frac{4n^2+49}{3n^2}\cdot\frac{3n^2}{4n^2+49}=1,
```

so the all-ones state is steady. The slope of $`a_i`$ at 1 is

```math
-\alpha(1-\delta)\cdot\frac64=-\frac{2n^2+98}{3n^2}\cdot\frac32=-\Bigl(1+\frac{49}{n^2}\Bigr).
```

By the Theorem with $`j=1`$ and unit rates we need $`\sec^2(3\pi/2n)<1+49/n^2`$, and also $`1+49/n^2<\sec^2(5\pi/2n)`$ if $`n\ge7`$. Equivalently

```math
\tan\frac{3\pi}{2n}<\frac7n,\qquad\text{and}\qquad\frac7n<\tan\frac{5\pi}{2n}\ \text{ if }n\ge7.
```

*Second inequality:* $`\tan(5\pi/2n)>5\pi/2n>7.8/n`$.

*First inequality:* put $`x=3\pi/2n`$, which is at most $`3\pi/10=54^\circ`$. The tangent is convex on $`[0,54^\circ]`$ and is 0 at 0, so $`\tan x\le x\tan(54^\circ)/(3\pi/10)=(5/n)\tan54^\circ`$. Finally $`\tan^254^\circ=1+2/\sqrt5<1.96=(7/5)^2`$, because $`\sqrt5>25/12`$ (as $`5>625/144`$). So $`\tan x<7/n`$. ∎

For $`n=5`$ the values are $`\alpha=149/75`$, $`\delta=1/149`$, $`K=(74/25)^5`$; for $`n=7`$ they are $`\alpha=5/3`$, $`\delta=1/5`$, $`K=128`$.

**Corollary 2 (a sufficient condition for the test to be right).** Let $`n\ge5`$ be odd and $`L=K/(a_1\cdots a_{2n})`$. If $`L\le\sec^{2n}(3\pi/2n)`$, the test is right, whatever the rates. The constant is best possible for each such $`n`$.

Consequently, with $`n=5`$, linear degradation and translation and Hill-type $`a_i`$ (with or without leak), the test is never wrong for Hill coefficients $`h\le2`$ at all genes. It can be wrong for $`h=3`$: $`a(p)=260/(1+p^3)`$, other constants 1, steady state $`r=p=4`$.

*Proof.* With $`\varphi_j=\arctan(w_3/a_j)`$ in $`(0,\pi/2)`$ we have $`\sum\varphi_j=3\pi`$ and $`R_3/\prod a_j=\prod\sec\varphi_j`$. Since $`\log\sec`$ is convex on $`(0,\pi/2)`$, Jensen's inequality gives $`R_3/\prod a_j\ge\sec^{2n}(3\pi/2n)`$, with equality for equal rates. Now use the Theorem: a wrong answer needs $`K>R_3`$. With equal rates, $`K`$ just above $`R_3`$ gives wrong answers.

For the second part write $`a_i(q)=A/(1+q^h)+\text{leak}`$. At the steady state

```math
\lvert q\,a_i'(q)\rvert=h\,\frac{q^h}{1+q^h}\cdot\frac A{1+q^h}<h\,a_i(q)=h\,x_ir_i,
```

and $`k_ir_i=y_ip_i`$. Multiplying over the ring, all concentrations cancel and $`L<h^n`$. For $`n=5`$ and $`h\le2`$, $`L<2^5<(2+2/\sqrt5)^5=\sec^{10}(54^\circ)`$.

For $`h=3`$ and $`p=4`$: $`260/65=4`$ is steady, and the slope is $`-3\cdot64/65=-192/65=-2.9538\ldots`$, whose size exceeds $`2+2/\sqrt5=2.8944\ldots`$. ∎

**Remark (the first referee's example).** For $`n=7`$ the test already fails at Hill coefficient 2: $`a(p)=30/(1+p^2)`$, all other constants 1, steady state $`r=p=3`$. The slope is $`-9/5`$. The exact signs of $`D_1,\ldots,D_{14}`$ are `++++++++++--++`, and four roots are unstable.

## 7. The correct test, and credits

**The correct test** (Page and Perez-Carrasco 2018 [PP]): $`E_C`$ is stable if and only if $`K<R_1`$, the *smallest* $`K`$ at which an eigenvalue pair reaches the imaginary axis. For equal rates this is the classical secant condition $`L<\sec^{2n}(\pi/2n)`$ (Tyson and Othmer; Thron 1991).

* [TSW] stated the conjecture, proved $`n=3`$ and the "only if" direction (Theorem 8), and said that $`E_C`$ might be unstable while $`D_{2n-1}>0`$ (quoted in the [README](README.md)).
* [PP] treat rings of $`N`$ species with arbitrary degradation rates and an odd number of repressions; here $`N=2n`$. They derive the equations $`\theta=\pi`$ and $`R_1`$, prove by the same phase-minimisation that equal rates minimise the first threshold, count the crossing pairs, and state that every crossing goes from left to right, so stability never returns. Proposition 2 is a self-contained proof of their count in our notation. (We read the article, not its electronic supplement.)
* For system (1), [TSW] quote a stability criterion of Müller et al. 2006, their inequality (23). It is the condition $`K<R_1`$ in another form; the short calculation is below.
* Strelkowa and Barahona 2011 describe the cascade of Hopf bifurcations in rings of identical genes.
* The relation between $`D_{2n-1}`$ and sums of roots is Orlando's formula. Kinkhabwala 2015 warns in general that its vanishing does not count unstable roots.
* What we add: the conjecture is false for every odd $`n\ge5`$; the exact set of $`K`$ where it is wrong, for all rates; formula (1); the explicit parameters. Formula (1) follows quickly from Orlando's formula and may have been written down before; we have not searched for it thoroughly.

Why it fails, in one sentence: the sign of $`D_{2n-1}`$ records only whether the number of eigenvalue pairs on the right is even or odd.

**Müller et al.'s criterion and $`R_1`$** (added when this page was built; an AI referee redid the calculation but did not compare it with the paper). For system (1) and odd $`n`$ the rates are 1 and $`\beta`$, $`n`$ times each, and $`K=(\beta S)^n`$ with $`S=-\alpha f'(E_C)>0`$. The phase condition $`\theta(w)=\pi`$ says that $`(1+iw)(\beta+iw)`$ has argument $`\pi/n`$, and $`K=R_1`$ says that its absolute value is $`\beta S`$. So $`\beta-w^2=\beta S\cos(\pi/n)`$ and $`(1+\beta)w=\beta S\sin(\pi/n)`$. Eliminating $`w`$ gives

```math
\frac{\beta}{(1+\beta)^2}=\frac{1-S\cos(\pi/n)}{S^2\sin^2(\pi/n)}.
```

This is inequality (23) of [TSW] with "=" in place of "<". The right side decreases in $`S`$ as long as it is positive, so "<" holds exactly for $`K<R_1`$.

## References

* [TSW] J. Tyler, A. Shiu, J. Walton, *Revisiting a synthetic intracellular regulatory network that exhibits oscillations*, J. Math. Biol. 78 (2019), 2341–2368, [doi:10.1007/s00285-019-01346-3](https://doi.org/10.1007/s00285-019-01346-3), [arXiv:1808.00595v2](https://arxiv.org/abs/1808.00595v2).
* [PP] K. M. Page, R. Perez-Carrasco, *Degradation rate uniformity determines success of oscillations in repressive feedback regulatory networks*, J. R. Soc. Interface 15 (2018), 20180157, [doi:10.1098/rsif.2018.0157](https://doi.org/10.1098/rsif.2018.0157).
* S. Müller, J. Hofbauer, L. Endler, C. Flamm, S. Widder, P. Schuster, *A generalized model of the repressilator*, J. Math. Biol. 53 (2006), 905–937, [doi:10.1007/s00285-006-0035-9](https://doi.org/10.1007/s00285-006-0035-9).
* N. Strelkowa, M. Barahona, *Transient dynamics around unstable periodic orbits in the generalized repressilator model*, Chaos 21 (2011), 023104, [doi:10.1063/1.3574387](https://doi.org/10.1063/1.3574387), [arXiv:1012.3938](https://arxiv.org/abs/1012.3938).
* J. J. Tyson, H. G. Othmer, *The dynamics of feedback control circuits in biochemical pathways*, Progress in Theoretical Biology (1978), 1–62, [doi:10.1016/b978-0-12-543105-7.50008-7](https://doi.org/10.1016/b978-0-12-543105-7.50008-7).
* C. D. Thron, *The secant condition for instability in biochemical feedback control*, parts I and II, Bull. Math. Biol. 53 (1991), 383–401 and 403–424, [doi:10.1007/bf02460724](https://doi.org/10.1007/bf02460724) and [doi:10.1007/bf02460725](https://doi.org/10.1007/bf02460725).
* A. Kinkhabwala, *Implications of network topology on stability*, PLoS ONE 10(3) (2015), e0122150, [doi:10.1371/journal.pone.0122150](https://doi.org/10.1371/journal.pone.0122150).
* L. Orlando, *Sul problema di Hurwitz relativo alle parti reali delle radici di un' equazione algebrica*, Math. Ann. 71 (1911), 233–245, [doi:10.1007/BF01456650](https://doi.org/10.1007/BF01456650).
