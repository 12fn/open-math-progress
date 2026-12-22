# Two coefficient extractions for overcolored partition tuples

## Theorem

Both clauses of [Thejitha and Fathima, arXiv:2609.03926v4, Conjecture 7.1, p. 29](https://arxiv.org/pdf/2609.03926v4#page=29) hold. More precisely, for every integer $n\ge 0$ the following coefficients are zero modulo $5$.

| $(r,s,k)$ | Indices of $\bar b^k_{r,s}$ |
|---|---|
| $(5,2,2),(4,4,5),(1,2,2),(3,1,6),(4,1,5)$ | $25n+10,\ 25n+15$ |
| $(5,3,2),(4,5,5),(1,3,2),(4,1,9)$ | $25n+20,\ 25n+5$ |

In each row the first index is conjectured. The second follows from the same argument. The [verbatim statement](README.md) fixes the order of the cases.

The proof computes $U_5$ on nine series, then uses a differential equation to restrict the support of each output. The main reason the calculation is small is that the two theta series involved satisfy an algebraic relation in characteristic five. We derive both that relation and the requisite differentiation rules from a single duplication formula.

## 1. The generating function and extraction criterion

Write $f_d=\prod_{j\ge1}(1-q^{dj})$. By [equation (1.2), p. 3](https://arxiv.org/pdf/2609.03926v4#page=3),

$$
B=\sum_{i\ge0}\bar b^k_{r,s}(i)q^i
=\frac{f_2^{3sk} f_4^{rk}}{f_1^{2sk} f_2^{2rk} f_4^{sk}}.
\qquad\text{(1)}
$$

Indeed, one color in one component contributes $(1+q^j)/(1-q^j)$ for size $j$, since each positive multiplicity has two choices for the first occurrence. The product for all sizes is $f_2/f_1^2$ and for the even sizes it is $f_4/f_2^2$. Taking $sk$ copies for odd sizes and $rk$ for even sizes gives (1).

Reduce coefficients into $R=\mathbb F_5[[q]]$ from here on. Denote $h(q^2)$ by $Eh$, and let $D=q\,d/dq$. Define

$$
a=\sum_{i\in\mathbb Z}(-1)^i q^{i^2}=\frac{f_1^2}{f_2},
\qquad u=\frac{Ea}{a}.
$$

A finite proof of the product identity is in the appendix. Both series are units. Substituting $Ea=f_2^2/f_4$ into (1) gives

$$
 B=a^{-sk}(Ea)^{(s-r)k}=a^{-rk}u^{(s-r)k}.\qquad\text{(2)}
$$

For $H=\sum h_iq^i$ let $U_5 H=\sum h_{5i}q^i$. Frobenius gives $H^5=H(q^5)$, by applying the binomial theorem to each finite truncation. Since $1-i^4$ in $\mathbb F_5$ is the indicator of $5\mid i$,

$$
 H-D^4H=(U_5H)^5.
$$

Consequently, if $F,G\in R$ and $c=1$ or $-1$ satisfy

$$
 F-D^4F=G^5,\qquad D^3G=cDG,\qquad\text{(3)}
$$

then $G=U_5 F$ by comparison at every exponent $5i$. Moreover $(FV^{25},GV^5)$ also satisfies (3) for any $V\in R$, because $D$ kills fifth powers. For the resulting input $H=FV^{25}$, the coefficient $[q^{5i}]H=[q^i](GV^5)$ is annihilated by $i^3-ci$. For $c=1$ this factor is nonzero at $i\equiv 2,3\pmod5$, and for $c=-1$ at $i\equiv 4,1\pmod5$. These are exactly the two pairs of indices in the theorem after multiplication by $5$.

## 2. A duplication formula

Put $C=\sum_{i\in\mathbb Z}q^{i^2}$. We have

$$
 aC=(Ea)^2,\qquad a^2+C^2=2(EC)^2.
$$

In $aC$ the terms with $i+j$ odd cancel under interchange of $i,j$. In $a^2+C^2$ their combined weight is zero. On the remaining lattice use $(i,j)=(x+y,x-y)$, a bijection from $\mathbb Z^2$ onto $i+j$ even. The norm is $2(x^2+y^2)$ and the respective weights are $(-1)^{x+y}$ and $2$. This proves both formulas coefficientwise.

Thus $C=au^2$, and substitution in the second formula gives

$$
 Ea=au,\qquad 2u^2 E(u^4)=1+u^4.\qquad\text{(4)}
$$

Also $a=1-2q+O(q^2)$ and $u=1+2q+O(q^2)$.

## 3. The invariant and the derivative

Let $z=u^8$ and $P(Z)=1-Z+Z^2$. We claim

$$
 a^8P(z)=1.\qquad\text{(5)}
$$

Indeed, put $x=u^4$ and $v=E(u^4)$. By (4) and reduction modulo $5$,

$$
 u^8P(v^2)
 =x^2-4x(1+x)^2+(1+x)^4
 =1-x^2+x^4=P(z).
$$

Multiplying by $a^8$ shows that $a^8P(z)$ is fixed by $E$. A nonconstant series cannot be fixed, since substituting $q^2$ doubles the first positive exponent. The constant term is $1$.

For $L=(Du)/u$ we have

$$
 4(1+x) EL=(x-1)L.\qquad\text{(6)}
$$

To see this, logarithmically differentiate the second identity in (4), using $DE=2ED$. This gives $2L+8EL=4xL/(1+x)$. The series $M=2a^4(z-1)$ satisfies (6) as well. In fact $4xE(z)=(1+x)^2$, so that
$$
 EM=2a^4x(E(z)-1)=2a^4(x-1)^2/4.
$$
Both $L$ and $M$ have coefficient $2$ at $q$. If $L-M$ were nonzero of order $h$, equation (6) would give $2h=h+1$, since $1+x$ is a unit and $x-1$ has linear coefficient $8\ne0$ and zero constant term. This forces $h=1$, a contradiction. Thus $L=M$.

Finally $Dz=8zL=a^4z(z-1)$ in characteristic five. Differentiating (5) yields $8Da/a=a^8(1-2z)Dz$. Since $8^{-1}=2$ in $\mathbb F_5$, we obtain

$$
 \boxed{\begin{aligned}
 Da &=2a^{13}(z-1)z(1-2z),\\
 Du &=2a^{12}u(z-1)P(z).
 \end{aligned}}\qquad\text{(7)}
$$

The second equality uses (5) to multiply $uM$ by $a^8P(z)=1$. This common increment of 12 in the exponent of $a$ simplifies the finite calculation.

## 4. Nine certificates

Use
$$
 F=a^m u^b,\qquad G=a^t u^d g(z),\qquad g(Z)=\alpha+\beta Z.
$$

The table supplies all data. The two shift columns satisfy $m+rk=25j$ and $b+rk=sk+25\ell$, so (2) is $B=FV^{25}$ with $V=(a^j u^\ell)^{-1}$.

| Row | $(r,s,k)$ | $c$ | $m$ | $b$ | $j$ | $\ell$ | $t$ | $d$ | $g(Z)$ |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
|1|$(5,2,2)$|1|15|19|1|1|11|7|$4+2Z$|
|2|$(4,4,5)$|1|5|0|1|0|1|0|$1$|
|3|$(1,2,2)$|1|23|2|1|0|11|2|$4+2Z$|
|4|$(3,1,6)$|1|7|13|1|1|11|17|$1$|
|5|$(4,1,5)$|1|5|10|1|1|1|2|$1$|
|6|$(5,3,2)$|$-1$|15|21|1|1|11|9|$2+4Z$|
|7|$(4,5,5)$|$-1$|5|5|1|0|1|1|$1$|
|8|$(1,3,2)$|$-1$|23|4|1|0|11|4|$2+4Z$|
|9|$(4,1,9)$|$-1$|14|23|2|2|6|11|$1$|

Here is a reproducible finite calculation proving (3). In $\mathbb F_5[Z]$ define

$$
 T_{i,h}(p)=2(Z-1)\left(iZ(1-2Z)p+P(Z)(hp+8Zp')\right).
$$

By (7) and the product rule,
$$
 D(a^i u^h p(z))=a^{i+12} u^h (T_{i,h}p)(z).
$$

Start $p_0=1,\ g_0=g$ and put
$$
 p_{i+1}=T_{m+12i,b}(p_i),\qquad
 g_{i+1}=T_{t+12i,d}(g_i).
$$

The following two polynomial equalities hold in each row, where
$v=(m+48-5t)/8$ and $w=(5d-b)/8$ are nonnegative integers.

$$
 P^6-p_4=P^v Z^w g^5,\qquad
 g_3=cP^3g_1.\qquad\text{(8)}
$$

The pairs $(v,w)$ in row order are
$(1,2),(6,0),(2,1),(0,9),(6,0),(1,3),(6,0),(2,2),(4,4)$.

```text
for each table row:
    check m + r*k = 25*j and b + r*k = s*k + 25*ell
    check 8*v = m + 48 - 5*t and 8*w = 5*d - b
    step(i,h,p):
        total = 0
        for each coefficient p[e] of p:
            total += p[e] Z^e (i Z (1-2Z) + (h+8e) P)
        return 2 (Z-1) total
    p = 1
    for i = 0,1,2,3:
        p = step(m+12i,b,p)
    y = step(t,d,g)
    check P^6 - p - P^v Z^w g^5 = 0
    check step(t+24,d,step(t+12,d,y)) - c P^3 y = 0
```

All coefficients of both differences reduce to zero. The degree bounds are 12 and 10, respectively, by the increment of at most 3 per step and the displayed data (constant $g$ has degree 0). [paper_check.py](paper_check.py) performs this calculation by integer convolution with final reduction. [check.py](check.py) separately verifies (3) directly in the two indeterminates $a,u$ using (7). It replaces $a^8u^{16}$ by $1-a^8+a^8u^8$ until the remainders are zero. Each replacement is valid by (5) and decreases the $u$ exponent. All data are in [rows.csv](certificates/rows.csv). [Extract.lean](lean/Extract.lean) also proves (3) directly for the power series.

To see why (8) suffices, multiply its first equality, evaluated at $z$, by $a^{m+48}u^b$. By (5), $a^{48}P(z)^6=1$, $a^{m+48}P(z)^v=a^{5t}$ and $u^bz^w=u^{5d}$. This yields $F-D^4 F=G^5$. Multiplying the second by $a^{t+36}u^d$ gives $D^3G=cDG$ by $a^{24}P(z)^3=1$.

Applying Section 1 with the specified $V$ proves every asserted progression for every $n\ge0$. $\square$

## Appendix. A finite proof of the signed theta product

This supplies the product identity used in (2) without any external $q$-series results. Set $W_N=\prod_{i=1}^N(1-q^i)$, $W_0=1$, and define
$$
 T(N,k)=(-1)^k q^{k^2}\frac{W_N^2}{W_{N-k}W_{N+k}}
 \quad(0\le k\le N),
 \qquad T(N,k)=0\quad(k>N).
$$
Here $T(N,k)$ denotes a summand, separate from the polynomial operator above. Write $H_N=2\sum_{k=0}^N T(N,k)-1$.

For $N\ge1$ and $0\le k\le N$, cancellation of factors gives
$$
 \begin{aligned}
 (1-q^N)^2 T(N-1,k)
   &=(1-q^{N-k})(1-q^{N+k})T(N,k),\\
 (1-q^{N+k+1})T(N,k+1)
   &=-q^{2k+1}(1-q^{N-k})T(N,k).
 \end{aligned}
$$
At $k=N$ both sides of each equality vanish. Define $J_k=(q^{N-k}-q^{2N})T(N,k)$ for $k\le N$ and $J_{N+1}=0$. The second equality gives $J_{k+1}=-(q^{N+k}-q^{2N})T(N,k)$, including the endpoint. Thus the first equality implies
$$
 (1-q^{2N})T(N,k)-(1-q^N)^2 T(N-1,k)=J_k-J_{k+1}.
$$

Sum over $k=0,\ldots,N$. The right side is $q^N-q^{2N}$, since $T(N,0)=1$. Doubling and accounting for the $-1$ in each $H$ yields
$$
 (1-q^{2N})H_N=(1-q^N)^2 H_{N-1}.
$$
As $H_0=1$, induction gives $H_N E(W_N)=W_N^2$.

For any $n\ge0$ and $N\ge 2n$, terms with $k>n$ do not contribute through degree $n$. For $k\le n$, the three products $W_N,W_{N-k},W_{N+k}$ all agree with $f_1$ through that degree, so the ratio in $T(N,k)$ agrees with 1. All inversions here are of units. Therefore $H_N$ agrees with $a$ through degree $n$, and passing coefficientwise to the limit gives $a f_2=f_1^2$, as required.

