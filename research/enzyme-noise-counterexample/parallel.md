# Two substitutions in published first-passage equations

**The four-state model, its transform and the method of finding its moments are prior work.** See [Kou, Cherayil, Min, English and Xie (2005), pp. 19072–73, Eqs. 15–23 and condition (b)](https://math.pku.edu.cn/teachers/litj/notes/stoch_topics2015/JPCB_Kou_SingleMoleculeMM.pdf#page=5) and [Kumar, Maity and Dua (2015), Eqs. 6 and A1](https://arxiv.org/pdf/1501.06144#page=22). Here we substitute rates and compare the resulting marginal laws with Eq. 23 of the 2014 review.

In both cases let the two free states switch at rate $`1/2`$ each way and bind at rates $`3x/2,x/2`$. There is no dissociation and no switching between complexes. Let the two complexes release product at rates $`1,c`$. Write $`p`$ for the starting probability of $`E_1`$. In state order $`E_1,E_2,ES_1,ES_2`$, the negative transient generator and start row are

```math
 M=\begin{pmatrix}
 (1+3x)/2&-1/2&-3x/2&0\\
 -1/2&(1+x)/2&0&-x/2\\
 0&0&1&0\\
 0&0&0&c
 \end{pmatrix},\qquad \rho=(p,1-p,0,0).
```

As in [§3 of the proof](proof.md#3-independent-generator-calculation), the raw moments are $`\rho M^{-1}\mathbf1`$ and $`2\rho M^{-2}\mathbf1`$. In each case we get $`\mathbb ET=1+1/x`$. Both examples lie outside the common-rate criterion.

## Kou and coauthors

Take $`c=1`$. Eq. 21 gives a starting weight ratio of $`3:1`$ in the fast return limit. Indeed with no dissociation or bound switching the ratio reduces to the ratio of binding rates. Put $`p=3/4`$. For an explicit calculation let $`D`$ be the upper left block of $`M`$. The time to bind has first moment $`p_*D^{-1}\mathbf1=1/x`$ and second moment

```math
 2p_*D^{-2}\mathbf1=\frac{2}{x^2}+\frac{2}{x(3x+4)},
 \qquad p_*=(3/4,1/4).
```

These follow by multiplying out $`D^{-1}=2\left(\begin{smallmatrix}1+x&1\\1&1+3x\end{smallmatrix}\right)/(x(3x+4))`$. An independent exponential of rate one completes the cycle. Thus

```math
 F(x)=1+x^2+\frac{2x}{3x+4}.
```

The extra numerator is nonzero at $`-4/3`$. Return to the same conformer in the fast return limit can leave successive turnovers dependent. Drawing the initial state afresh with the same weights would preserve this one-interval law and make cycles independent. This is an additional reset assumption. The quasi-static curves in Fig. 6 use another limit.

## Kumar, Maity and Dua

Set $`p=1`$ and $`c=1/2`$. In the paper's notation this means

```math
 \alpha=1/2,\quad \beta=k_{-11}=k_{-12}=0,\qquad
 k_{11}=3/2,\quad k_{12}=1/2,\quad k_{21}=1,\quad k_{22}=1/2 .
```

This uses a boundary submodel, with no dissociation and no bound switching. The transient dynamics and initial condition are from the paper. For repeated turnovers here we explicitly reset to $`E_1`$ at every product, irrespective of the producing branch. This imposes no change on the first-passage problem. We make no assertion that the authors' post-product dynamics realize this reset or that they identified the following cancellation.

### Calculation

Free states $`E_1,E_2`$ switch symmetrically at rate $`1/2`$. Captures into $`ES_1,ES_2`$ have rates $`3x/2,x/2`$ respectively. Product rates are $`1,1/2`$. The capture hazard is at least $`x/2`$, so survival to time $`t`$ without capture is at most $`e^{-xt/2}`$ (use a common clock at rate $`x/2`$ plus extra capture in $`E_1`$). All remaining bound times are exponential. Hence both moments are finite and there is exactly one capture per product.

In order $`E_1,E_2,ES_1,ES_2`$, **twice** the negative transient generator is
```math
 D=\begin{pmatrix}
 1+3x&-1&-3x&0\\
 -1&1+x&0&-x\\
 0&0&2&0\\
 0&0&0&1
 \end{pmatrix}.
```
Its free block has determinant $`x(3x+4)>0`$. By the first-step derivation in §3 of the main proof, $`Dm=2\mathbf1`$ and $`Du=4m`$. With $`h=3x+4`$, direct substitution gives the unique solutions
```math
 m=(1+1/x,\ 2+1/x,\ 1,\ 2)^t,
```
```math
 u=\left(2+\frac2x+\frac2{x^2}+\frac{4x+2}{xh},\
 8+\frac5x+\frac2{x^2}-\frac{9x+2}{xh},\ 2,\ 8\right)^t.
```
For example the two free first-moment rows reduce to $`-1+3=2`$ and $`1+1=2`$. The faster capture in the first state exactly offsets the switching term. The free second-moment rows result from multiplying $`(4m_1+6x,4m_2+8x)^t`$ by the inverse free block
$`\left(\begin{smallmatrix}1+x&1\\1&1+3x\end{smallmatrix}\right)/(xh)`$.

Starting at $`E_1`$ gives $`K_M=k_{\rm cat}=1`$, yet
```math
 (1+x)^2r=x^2(u_1-m_1^2)
 = 1+x^2+\frac{4x^2+2x}{3x+4}.
```
If this equalled a quadratic for all positive $`x`$, multiplication by $`3x+4`$ would give a polynomial identity, since a nonzero polynomial has only finitely many roots. Evaluating the identity at $`-4/3`$ would give $`40/9=0`$. Thus even the four-state transient scheme permits a nonquadratic numerator. The negative argument tests polynomial divisibility only.

These cancellations follow from the published systems. We found no explicit test against Eq. 23 there. The certificate for the second calculation stores $`xm`$, $`x^2hu`$, the numerator of the scaled curve over $`h`$, and the exact remainder. [An independent check](checks/independent.py) differentiates the product flux transform for both cases.
