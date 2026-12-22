# Independent-set entropy on the ordinary gasket in large dimension

## Statement

Let $N=d+1$, $d\ge2$, and let $z_N=z_{SG_d}$ be the limit of the natural logarithm of the number of independent vertex sets divided by the number of vertices, as the stage goes to infinity at fixed $d$. The ordinary gasket has layer parameter $b=2$, and every independent set has weight one. Write $F_N$ for the right side of [Chang, Chen and Yan, Filomat 27 (2013), p. 37, (47)](https://www.pmf.ni.ac.rs/filomat-content/2013/27-1/F27-1-4.pdf#page=15).

**Theorem.** The limit defining $z_N$ exists. As the integer $N$ tends to infinity,
```math
z_N=\frac{\log N-1}{N}+\frac{2}{N^{3/2}}
+\frac{1/2-\log 2}{N^2}-\frac5{12N^{5/2}}
+\frac{17}{24N^3}-\frac{803}{960N^{7/2}}+O(N^{-4}).
\qquad\text{(1)}
```
In particular $z_N/F_N\to1$ and
```math
N^3(z_N-F_N)=\frac{17}{48}-\frac{803}{960\sqrt N}+O(N^{-1}).
```
Thus the ordinary meaning of $\sim$ in Conjecture 7.1 holds. Reading the display as an expansion with error $o(N^{-3})$ gives a false statement.

The proof needs no conjectured bounds from that paper. The key estimate is a comparison between two one-block expectations. A free parameter in that comparison allows the two bounds to agree to higher order.

## 1. Gluing and the limit

Use the construction of [§2 of the paper](https://www.pmf.ni.ac.rs/filomat-content/2013/27-1/F27-1-4.pdf#page=2). Stage zero is $K_N$ with labels $1,\ldots,N$ on its corners. In forming stage $s+1$, identify corner $j$ of copy $i$ with corner $i$ of copy $j$ for each $`i<j`$, retaining corner $i$ of copy $i$ as outer corner $i$. These are precisely the contacts of the half-size simplices at the vertices of a simplex. In barycentric coordinates copy $i$ has coordinate $i$ at least $1/2$, so two such copies intersect just at the common midpoint and three cannot intersect. There are no added edges.

Consequently $V_0=N$, $V_{s+1}=NV_s-\binom N2$, hence $V_s=(N^{s+1}+N)/2$. For the count $M_s$ of all independent sets we have $1\le M_{s+1}\le M_s^N$, since the restrictions determine the set. Thus $N^{-s}\log M_s$ decreases weakly to a finite nonnegative limit. As $V_s/N^s\to N/2$, the required limit exists.

At stage one the $N$ copies of $K_N$ contain one outer corner each and a vertex for each pair of copies. Once a **specified** set of $k$ outer corners is occupied and the rest empty, the selected pair vertices form a matching of the complete graph on the remaining $N-k$ labels, and every such matching works. Its count is $I_{N-k}$, where $I_m$ counts involutions, pairing the transposed labels and fixing the rest. In particular
```math
I_0=I_1=1,\qquad I_m=I_{m-1}+(m-1)I_{m-2}\quad(m\ge2)
\qquad\text{(2)}
```
by considering the partner of a specified label.

For $s\ge1$, a stage-$`s`$ graph consists of $N^{s-1}$ stage-one blocks. Block corners are identified in disjoint pairs between distinct blocks except for the $N$ outer corners. This follows inductively since only as yet unpaired corners are used at the next gluing. Take **two** stage-$`s`$ copies, identifying corresponding outer corners. There are now $B=2N^{s-1}$ blocks, each with $N$ distinct junctions, each junction belonging to exactly two distinct blocks. Denote the new count by $Z_s$. If $H_s$ counts the original sets avoiding all outer corners,
```math
2^{-N}M_s\le H_s,\qquad H_s^2\le Z_s\le M_s^2.
```
Indeed, deleting outer vertices has fibers of size at most $2^N$, and compatible restrictions on the two copies are in bijection with the new sets. Since $2V_s/B\to N^2/2$, this yields
```math
\lim_{s\to\infty}\frac{2\log Z_s}{B}=N^2 z_N .
\qquad\text{(3)}
```

## 2. One-block comparison

Choose any $r>0$ and set
```math
p=\frac{r^2}{1+r^2},\qquad
g(k)=\frac{I_{N-k}}{I_N r^k},\qquad h(k)=\log g(k).
```
Give each junction an independent Bernoulli bit of parameter $p$, and let $D_b$ count the ones on block $b$. Its marginal law is $D\sim\mathrm{Bin}(N,p)$. Summing first over interiors gives
```math
Z_s=I_N^B(1+r^2)^{BN/2}\ \mathbb E\prod_b g(D_b),
```
because each selected junction contributes two factors $r$.

For nonnegative functions $f_b$ of the bits at the respective blocks,
```math
\mathbb E\prod_b f_b\le\prod_b (\mathbb E f_b^2)^{1/2}.
```
To see this, fix all but one bit and apply Cauchy–Schwarz in that bit to its two incident functions. Replace each by its root mean square in that bit, leaving the other functions unchanged. Iterating eliminates all bits. Squaring each replacement cancels its square root, so the final factors are exactly the stated norms. For the lower bound apply concavity of log to the positive product. Taking logs, dividing by $B/2$ and using (3) proves
```math
2\mathbb E h(D)
\ \le\ N^2z_N-2\log I_N-N\log(1+r^2)
\ \le\ \log\mathbb E e^{2h(D)}.
\qquad\text{(4)}
```
In particular the comparison is uniform in stage, and we need only the marginal law even though the block counts are dependent.

## 3. The single involution asymptotic

The local coefficients also appear in [Ekhad, Kauers and Zeilberger, p. 1](https://arxiv.org/pdf/2410.16334#page=1) before taking the logarithm. We derive the needed estimate here. With $u=m^{-1/2}$,
```math
\log I_m=\frac m2(\log m-1)+\sqrt m-\frac14-\frac12\log 2
+a u+b u^2+c u^3+O(u^4),
\quad
(a,b,c)=\left(\frac7{24},-\frac7{48},\frac{37}{1920}\right).
\qquad\text{(5)}
```
Integration by parts gives (2) with the same initial values for
$`(2\pi)^{-1/2}\int_{\mathbb R}x^m e^{-(x-1)^2/2}\,dx`$.
On $x>0$ put $x=\sqrt m+y$ and factor out
$A=m^{m/2}e^{-m/2+\sqrt m-1/2}$.
The remaining exponent is
```math
m(\log(1+uy)-uy)-y^2/2+y\ \le\ -y^2/2+y.
```
The absolute integral on $`x<0`$ has the same bound after reflection with $y$ in the linear term replaced by $-y$ and the extra factor $e^{-2\sqrt m}$. Thus after division by $A$ the negative half is exponentially small, as is the positive tail $|y|>u^{-1/6}$ up to a bound $O(e^{-c_0 u^{-1/3}})$ for some $c_0>0$, by Gaussian decay.

On the remaining interval Taylor expansion gives
```math
-y^2+y+u y^3/3-u^2 y^4/4+u^3 y^5/5+O(u^4|y|^6).
```
Indeed $|uy|\le1/2$ eventually, so the log series remainder is bounded by a geometric tail. The correction to $-y^2+y$ is uniformly $O(u|y|^3)=O(u^{1/2})$ there. Expanding its exponential through cubic order and collecting powers of $u$ leaves error at most $C u^4(1+|y|^{12})$ by Taylor's remainder and $u|y|\le1/2$. This is integrable against $e^{-y^2+y}$ with total error $O(u^4)$, and extending all polynomial integrals to the full line costs less than any power of $u$.

Completing the square gives $e^{-y^2+y}=e^{1/4}e^{-(y-1/2)^2}$. Write $`M_j^*`$ for the moments of this normalized Gaussian of mean $1/2$ and variance $1/2$. Integration by parts gives $`M_0^*=1`$, $`M_1^*=1/2`$, $`2M_{j+1}^*=M_j^*+jM_{j-1}^*`$. Consequently
```math
\frac{I_m}{Ae^{1/4}/\sqrt2}=1+A_1u+A_2u^2+A_3u^3+O(u^4),
```
```math
\begin{aligned}
A_1&=M_3^*/3=7/24,\\
A_2&=M_6^*/18-M_4^*/4=-119/1152,\\
A_3&=M_5^*/5-M_7^*/12+M_9^*/162=-7933/414720 .
\end{aligned}
```
Taking the log gives $(a,b,c)=(A_1,A_2-A_1^2/2,A_3-A_1 A_2+A_1^3/3)$, proving (5).

## 4. Matching the expectation bounds with a uniform error

Put $t=N^{-1/2}$ and choose $r=t e^{-t/2}$. The exponential factor cancels the leading change of $\sqrt N$ in (5). Uniformly for $0\le k\le K=\lfloor\log N\rfloor$,
```math
h(k)=\frac{k^2}4t^2+\left(\frac{7k}{48}-\frac{k^2}{8}\right)t^3
+O((1+k)^3t^4).
\qquad\text{(6)}
```
In detail, the change from $N$ to $N-k$ in $x(\log x-1)/2$ is
$-k\log N/2+k^2t^2/4+O(k^3t^4)$ by Taylor's formula on $[N/2,N]$. The change in the square root is $-kt/2-k^2t^3/8+O(k^3t^5)$, and that in $a/\sqrt x$ is $ak t^3/2+O(k^2t^5)$. The next two terms change by $O(kt^4)$ by the mean value theorem. Both remainders in (5) are $O(t^4)$ here. Subtracting $k\log r$ gives (6).

Here are bounds allowing (6) to be used inside both expectations. For $m\ge1$ let $R_m=I_m/I_{m-1}$. Then
```math
\sqrt m\le R_m\le1+\sqrt m.
```
Indeed $R_1=1$, and $R_{m+1}=1+m/R_m$ gives the upper bound $1+\sqrt m$ at the next step, and the lower bound
$1+m/(1+\sqrt m)=\sqrt m+1/(1+\sqrt m)\ge\sqrt{m+1}$ by rationalizing the difference of square roots. Thus with $(N)_k=N(N-1)\cdots(N-k+1)$,
```math
(I_N/I_{N-k})^2\ge (N)_k .
```
For $0\le k\le N$ and $P_k=\Pr(D=k)$, we obtain
```math
P_k\le\frac1{k!},\qquad
P_k e^{2h(k)}
= \frac{\binom Nk}{(1+r^2)^N}\left(\frac{I_{N-k}}{I_N}\right)^2
\le\frac1{k!}.
\qquad\text{(7)}
```
The first inequality uses $Nr^2\le1$. Also $|h(k)|\le Ck(1+\log N)$ from the ratio bounds and the value of $r$. For any fixed nonnegative integer $j$ the tail $\sum_{k>K}(1+k)^j/k!$ is smaller than every fixed inverse power of $N$. The ratio of successive terms is eventually at most $1/2$, and $(K+1)!\ge ((K+1)/2)^{(K+1)/2}$ for large $K$ by keeping the largest factors. This handles the extra logarithm as well.

On $k\le K$, (6) implies $|h(k)|\le C(1+k)^2 t^2=o(1)$ uniformly. Hence $e^{2h(k)}=1+2h(k)+O((1+k)^4t^4)$ there. After summation the error is $O(t^4)$ by (7), and the omitted tails of all terms are negligible by the preceding bounds. We have $\mathbb E h(D)=O(t^2)$, so
```math
\log\mathbb E e^{2h(D)}=2\mathbb E h(D)+O(t^4).
\qquad\text{(8)}
```
This is where correlations are controlled. In particular no unproved independence of distinct blocks or interchange of the two limits is needed.

By summing indicators and pairs of distinct indicators,
```math
\mu=\mathbb E D=Np=\frac{e^{-t}}{1+t^2e^{-t}}=1-t+O(t^2),\qquad
\mathbb E D^2=\mu+(1-t^2)\mu^2=2-3t+O(t^2).
```
Inserting these moments into (6), with (7) justifying the summed error, yields
```math
2\mathbb E h(D)
=\tfrac12 t^2(2-3t)+t^3(7/24-2/4)+O(t^4)
=t^2-\tfrac{41}{24}t^3+O(t^4).
```
Finally
```math
N\log(1+r^2)=e^{-t}-\tfrac12t^2e^{-2t}+O(t^4)
=1-t+\tfrac56 t^3+O(t^4).
```
It follows from (4) and (8) that
```math
N^2 z_N=2\log I_N+1-t+t^2-\tfrac78t^3+O(t^4).
\qquad\text{(9)}
```
Using (5), the coefficients after $N(\log N-1)+2\sqrt N$ in this scaled entropy are
```math
\tfrac12-\log 2,\qquad 2a-1=-\tfrac5{12},\qquad
2b+1=\tfrac{17}{24},\qquad 2c-\tfrac78=-\tfrac{803}{960}.
```
This proves (1). The residual follows by subtraction, and the ratio follows since $F_N\sim (\log N)/N$.

## 5. Independent coefficient check

The following details explain the second computation in [check.py](check.py). The proof above stands on its own.

For consistency checks the expansion in (5) can be continued to degree five in $u$ with error $O(u^6)$. Here is the justification needed for using the recurrence at that precision. On the same central interval retain the log terms
$\sum_{j=1}^5(-1)^{j+1}u^j y^{j+2}/(j+2)$, with remainder $O(u^6|y|^8)$. Expand the exponential through degree five in its argument with remainder $O(u^6|y|^{18})$. Discarded products of degree at least six in $u$ are bounded there by $Cu^6(1+|y|^{18})$ since $|uy|\le1/2$ and each product has at most five factors. Integration and taking the log therefore supply two further constant coefficients with the stated error. Their differences under a fixed shift are $O(t^6)$.

For fixed $k$, write $L_k=\log(I_{N-k}/I_N)+(k/2)\log N$. Let $q=(a,b,c)$. Modulo $t^6$, $L_k$ equals
```math
\sum_{j=1}^2 \frac{k^{j+1}t^{2j}}{2j(j+1)}
+\frac{\sqrt{1-kt^2}-1}{t}
+\sum_{j=1}^3 q_j t^j\left((1-kt^2)^{-j/2}-1\right).
```
The first sum follows by integrating $-\frac12\log(1-xt^2)$ from $0$ to $k$. In the recurrence
```math
t e^{L_1}+(1-t^2)e^{L_2}-1=0,
```
the coefficient of $t^{j+2}$ depends on $q_j$ with slope $j$ and otherwise only on earlier entries, since the leading $q_j$ term of $L_k$ is $jk q_j t^{j+2}/2$. Solving those three equations checks the nonconstant log coefficients independently of the integral evaluation. The leading constant comes from the Gaussian normalization in §3.

For a second route to the junction terms, the full upper correction to $2\log I_N$ in (4) is
```math
\log\sum_{k=0}^N\binom Nk(I_{N-k}/I_N)^2
=\log\sum_{k=0}^N\frac1{k!}\prod_{j=0}^{k-1}(1-jt^2)\exp(2L_k).
```
The summands are at most $1/k!$ by the ratio inequality. For $k\le K$ the log of the product before the exponential is $-k(k-1)t^2/2+O((1+k)^3t^4)$ by summing the log series. Using (6) and $L_k=h(k)-kt/2$, the factor multiplying $1/k!$ has coefficients of degree at most three in $k$ through $t^3$, with remainder $O((1+k)^4t^4)$ by Taylor's theorem. Thus each polynomial can be summed on the whole half-line with the required overall error. After division by $e$, summation of a polynomial $P$ of degree at most three gives $\sum_{j=0}^3\Delta^jP(0)/j!$ by the Newton expansion in falling factorials and $\sum_{k\ge j}(k)_j/k!=e$. This needs only values at $0,1,2,3$. Taking the log and restoring $\log e$ gives the correction in (9) independently of the lower expectation arithmetic. The two-sided estimate in §4 is essential to identify the true entropy.

## 6. Alternative uniform estimate used in Lean

For the requested coefficient it suffices to retain (5) through $b$ with $O(m^{-3/2})$ error, valid for all $m\ge1$ by increasing the constant. We detail the alternative route to clarify the scope of the [formal check](lean/faithfulness.md).

Write $t_m=m^{-1/2}$. Taking the difference of that formula at $m$ and $m-1$ for $m\ge2$ gives
```math
2\log R_m=\log m+t_m-t_m^2/2+O(t_m^3).
```
Indeed the difference of $x(\log x-1)$ is $\log m-1/(2m)+O(m^{-2})$ by Taylor's theorem on $[m-1,m]$, the difference of $2\sqrt x$ is $t_m+O(t_m^3)$, and each inverse power changes by $O(t_m^3)$ or less. Enlarge the constant to include $m=1$.

Put $X_k=2h(k)$, $Y_k=k^2 t^2/2$, where $t=t_N$. For $`0\le j<N`$ set $m=N-j$. Then
```math
(X_{j+1}-Y_{j+1})-(X_j-Y_j)
=\log N+t-2\log R_m-(j+1/2)t^2.
```
We have $N/m\le j+1$ and $t_m\le(j+1)t$. Moreover
```math
0\le\log N-\log m-j/N\le j^2/(Nm)
```
by summing the log series or integrating $1/x-1/N$ on $[m,N]$. Also
$t_m^2-t^2=j/(Nm)\le j(j+1)t^4$ and $t_m-t\le j(j+1)t^3$ by division by $t_m+t$. Substituting these bounds gives an absolute increment at most $C(j+1)^3t^3\le C8^j t^3$, since $j+1\le2^j$ by induction. Since $X_0=Y_0=0$, so summing the increments gives
```math
|X_k-Y_k|\le C'8^k t^3,\qquad X_k^2\le C''64^k t^4
```
for every $k\le N$, using $k^2\le8^k$ and $t\le1$.

For every real $x$,
$0\le e^x-1-x\le (1+e^x)x^2$ by the integral Taylor remainder $`x^2\int_0^1(1-v)e^{vx}\,dv`$. By (7), summation of the last two errors uses only $\sum 64^k/k!=e^{64}$. In particular
```math
\mathbb E X_D=\mathbb E Y_D+O(t^3),\qquad
\log\mathbb E e^{X_D}\le \mathbb E(e^{X_D}-1)\le\mathbb E Y_D+O(t^3).
```
As $\mathbb E D^2\to2$, (4) gives the junction correction $t^2+o(t^2)$. The odds term is $1-t+O(t^3)$. Together with the scalar formula these imply $N^3(z_N-F_N)\to17/48$ just as in §4. This argument uses no fitted values or graph-specific higher moments.

## 7. Finite enclosure independent of the series calculation

At $N=4096$, take the rational $r=127/8192$ in (4). Here $Nr^2\le1$. The same factorial bounds hold, and $h(k)\ge-\log I_N$ since $r\le1$ and $I_{N-k}\ge1$. For $K=30$ we have $\sum_{k>K}1/k!\le T=2/(K+1)!$ by geometric comparison. Consequently, for $L=N^2z_N-2\log I_N$,
```math
N\log(1+r^2)+2\sum_{k=0}^K P_k h(k)-2T\log I_N
\le L\le
\log\left(T+\sum_{k=0}^K\binom Nk\frac{I_{N-k}^2}{I_N^2}\right).
```
The right inequality uses the cancellation in §5. In [verify_interval.py](verify_interval.py), each $I_m$ is computed by summing $m!/(2^j j!(m-2j)!)$ over $0\le2j\le m$. This counts $j$ disjoint transpositions by ordering their elements and dividing by the permutations of pairs and their internal swaps.

For clarity, the logarithm enclosures in that checker are justified here. Use the reciprocal for arguments below one. For $x\ge1$, write $x=2^\ell a/b$ with integers $b\le a\le2b$, $\ell\ge0$. Put $y=(a-b)/(a+b)\in[0,1/3]$, so that
$\log(a/b)=2\sum_{j\ge0} y^{2j+1}/(2j+1)$ by integrating the geometric series. Bound $\log 2$ by the same method. The scale is $S=2^{128}$, and the first 32 terms use $v=\lfloor Sy\rfloor/S$. Replacing $y$ by $v$ costs at most $3/S$ since $2/(1-y^2)\le3$. The omitted tail at $v$ is at most $3/3^{65}$. Start with $w_0=Sv$ and set $w_{j+1}=\lfloor w_j v^2\rfloor$. Inductively $`0\le Sv^{2j+1}-w_j<2`$ since $v^2\le1/9$. Each $\lfloor2w_j/(2j+1)\rfloor$ thus underestimates the scaled term by less than five. The upper endpoint adds these three error allowances with upward rounding. All remaining operations are integer or exact rational operations, with the appropriate endpoints swapped on subtraction.

The checker verifies outward rounding of the two resulting rational endpoints for $N L+2N\log I_N-N^3F_N$. It gives
```math
\boxed{\qquad \frac{340937}{10^6}<N^3(z_N-F_N)<\frac{341355}{10^6}
\quad(N=4096).\qquad}
```
This finite check uses (4) and the elementary recurrence bounds. The proof of (1) is independent of it.

## 8. Relation to the published stage-one expression

The lower expression in (44) of the published paper is
```math
B_N=\frac{2\log I_N}{N^2}+\frac{\log(1+r_0^2)}N,\qquad r_0=I_{N-1}/I_N .
```
No assumption on its validity as a lower bound is necessary. In our notation $r_0=r\exp h(1)$, and by (6), $2h(1)=t^2/2+O(t^3)$. In particular
```math
N\log\frac{1+r_0^2}{1+r^2}
=N\log(1+p(e^{2h(1)}-1))=t^2/2+O(t^3)
```
since $Np=1+O(t)$. Equations (4), (6)–(9) therefore give
```math
\lim_{N\to\infty}N^3(z_N-B_N)=\tfrac12,\qquad
\lim_{N\to\infty}N^3(B_N-F_N)=-\tfrac7{48}.
```
The $N^{-3}$ coefficient of $B_N$ is $5/24$. This also follows by using $r_0=t e^{L_1}$ in the expansion in §5.
