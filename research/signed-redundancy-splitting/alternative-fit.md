# Two sources under the alternative fit

> **Checking status** — written by an AI referee, then checked by one more AI session and by another on a second machine. No human review. This extension has no Lean proof.

Under [Ince's equation (32), Definition 4.3](https://arxiv.org/pdf/1602.05063v3#page=16), **the positive lattice is monotone for two sources on finite alphabets**. The misinformation lattice still fails. We use the [same four sign tests](proof.md#1-statement-and-conventions) throughout.

Write $`P`$ for the observed distribution and $`q`$ for the fitted one. Either fit preserves the $`SA`$ and $`SB`$ marginals. The common term uses $`q`$. The joint observation at the top of the lattice uses $`P`$. We allow zero entries. Discard symbols of marginal probability zero and omit zero-weight terms in expectations.

## The two upper edges hold under either fit

Set $`f(0)=0`$ and $`f(r)=r\max(\log_2 r,0)`$ for $`r>0`$. This is convex on $`[0,\infty)`$ as the maximum of zero and the convex function $`r\log_2 r`$ with its continuous extension. Weighting the positive information by the joint probability gives

```math
 B_+=\sum_{s,b}P(s)P(b)f\left(\frac{P(s\mid b)}{P(s)}\right).
```

For fixed $`s,b`$ the argument is the average of $`P(s\mid a,b)/P(s)`$ with weights $`P(a\mid b)`$. Jensen's inequality gives

```math
 B_+\le \sum_{s,a,b} P(s)P(a,b) f\left(\frac{P(s\mid a,b)}{P(s)}\right)=(AB)_+.
```

Exchange $`A`$ and $`B`$ for the other edge. These inequalities use only the observed law. The corresponding function for negative magnitudes equals $`-r\log_2 r`$ on $`(0,1)`$ and is strictly concave there.

## Both lower edges hold under (32)

Equation (32) leaves the source pair unconstrained. The unique maximum is

```math
 q(s,a,b)=P(s)P(a\mid s)P(b\mid s).
```

Indeed $`H(S)`$, $`H(A\mid S)`$ and $`H(B\mid S)`$ are fixed. Their sum exceeds joint entropy by the conditional mutual information, which is nonnegative and vanishes exactly at conditional independence. This also gives uniqueness with zeros.

On every positive fitted cell the ratio in the common change reduces to

```math
 C=\frac{XY}{J}
 =\frac{q(a\mid s)q(b\mid s)q(a,b)}
        {q(a)q(b)q(a,b\mid s)}
 =\frac{q(b\mid a)}{q(b)} .
```

It depends only on the two sources. Keeping every positive $`c=\log_2 C`$ can only increase the sum. Now $`q(b\mid a)=\sum_s q(s\mid a)q(b\mid s)`$. A second application of Jensen gives

```math
\begin{aligned}
 R_+ &\le \sum_{a,b}q(a)q(b)f\left(\frac{q(b\mid a)}{q(b)}\right)\\
     &\le \sum_{a,b,s}q(a)q(b)q(s\mid a) f\left(\frac{q(b\mid s)}{q(b)}\right)\\
     &=\sum_{s,b}q(s)q(b)f\left(\frac{q(s\mid b)}{q(s)}\right)=B_+ .
\end{aligned}
```

Symmetry gives $`R_+\le A_+`$. This accounts for all four edges.

## Misinformation under (32)

**Binary target.** In fact $`R_-=0`$ for any two source alphabets. Fix a cell with $`p=q(s)\in(0,1)`$. The ratios for the other target value at the same $`a,b`$ are $`(1-pX)/(1-p)`$ and $`(1-pY)/(1-p)`$. Averaging the product of the ratios over the two target values gives

```math
 C=pXY+\frac{(1-pX)(1-pY)}{1-p}
   =1+\frac{p}{1-p}(1-X)(1-Y).
```

If $`X,Y<1`$ then $`C>1`$, so the four negative tests cannot all pass. A constant target gives zero directly. Upper edges can still fail, as in [Table 7](proof.md#an-earlier-example-and-a-different-edge), where $`A=S`$ forces the same fit under (32).

**Three target values.** Take $`S=0,1,2`$ with probabilities $`(1,1,2)/4`$. Given $`S`$, draw independent bits with success probabilities

```math
 P(A=1\mid s)=(1/2,0,3/4),\qquad P(B=1\mid s)=(1,0,9/20).
```

Here $`P=q`$. For $`B`$ the only strictly negative event on support is $`(s,b)=(2,1)`$, of mass $`9/40`$ and ratio $`18/19`$. There $`A=1`$ has $`X>1`$. The remaining cell $`(2,0,1)`$ has mass $`9/160`$, $`X=1/2`$, $`C=29/38`$ and $`J=18/29`$. Thus

```math
 R_-=\frac9{160}\log_2\frac{38}{29}
 >\frac9{40}\log_2\frac{19}{18}=B_-,
 \qquad \frac{38}{29}>\left(\frac{19}{18}\right)^4.
```

**Full support.** Replace the two vectors by $`(1000,2,1500)/2000`$ and $`(1999,1,980)/2000`$. The accepted negative cells are $`(0,1,0)`$ and $`(2,0,1)`$. The exact comparison is

```math
\begin{aligned}
 2^{16000R_-}&=\frac{673670}{510833}\left(\frac{219890}{165611}\right)^{980},\\
 2^{16000B_-}&=1010^2\,990^2\left(\frac{99}{98}\right)^{3920}.
\end{aligned}
```

The first product is larger, giving about 0.02508 versus 0.00608 bits. [The independent check](checks/alternative.py) reconstructs both examples, compares rational powers and tests the positive inequalities on small tables. Its sign decisions are exact. The numerical tests of Jensen's inequalities only illustrate the proof.
