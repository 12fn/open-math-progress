# Adversarial audit of Gaiser's Open Question 6.4

**Verdict — SOUND.** I found no error in the claimed thresholds, the proof for unbounded parameters, or the finite cases. The indexing discrepancy is real. The literal p. 12 variant has **no threshold for the displayed polynomial**. Its Schur number still exists.

I audited the files identified in [inputs.sha256](inputs.sha256) on 2026-12-19. All references to local line numbers below use that snapshot. I checked the mathematics and the stated verification claims. I did not assess priority.

## What the question asks

I read [Gaiser, arXiv:2608.08789v1](https://arxiv.org/pdf/2608.08789v1) and checked the rendered notation, including pp. 2 and 12. The PDF I read has SHA-256 `251a741ff5bdc3a9ac2d861e22e3c5a4127aabd2a25eb62e9622ef7874dd1a8b`.

* [Page 1](https://arxiv.org/pdf/2608.08789v1#page=1) takes positive integers and arbitrary maps from $[n]$ to $[r]$. Empty colour classes are allowed. Equation (1) is $x_1+\cdots+x_k=x_{k+1}$, with repetition allowed on the left.
* [Page 2](https://arxiv.org/pdf/2608.08789v1#page=2) defines $c(\mathcal S)$ on the **whole solution**. The least forcing $n$ for $c(\mathcal S)=\ell+1$ is first written $S_r(k,\ell)$ and then $S_r(k;\ell)$. The comma and semicolon serve the same function here. The domain is $k\ge2$, $1\le\ell\le k$. The diagonal is $S_r^*(k)$, with pairwise distinct summands. [Lemma 2.1](https://arxiv.org/pdf/2608.08789v1#page=3) confirms the positive multiplicity interpretation.
* [Page 12](https://arxiv.org/pdf/2608.08789v1#page=12) asks, for each fixed $\ell\ge3$, for the smallest $K\in\mathbb N$ with $S_2(k;\ell)=P_\ell(k)$ for every $k\ge K$, then asks about $S_2(k;\tilde\ell)$. Here
  $$
  P_\ell(k)=k^2+\left[\frac{(\ell+1)(\ell-2)}2+2\right]k+\ell(\ell-2).
  $$
  The final question is about the same polynomial, as indicated by the preceding reference to Theorem 1.1 and Corollary 6.3. The quotation in `proof.md` 5–9 is faithful.

Since $k\ge2$, the sum exceeds each positive summand. If $d$ counts different summand values then $c(\mathcal S)=d+1$. My readings are therefore

| Version | Whole solution | Summands | Result for $P_\ell$ |
|---|---|---|---|
| Exact | $c=\ell+1$ | $d=\ell$ | First threshold $K(\ell)$ |
| Introductory relaxation, consistent with Corollary 6.3 | $c\ge\ell+1$ | $d\ge\ell$ | Same $K(\ell)$ |
| Literal p. 12 definition | $c\ge\ell$ | $d\ge\ell-1$ | No eventual equality |

The [introduction](https://arxiv.org/pdf/2608.08789v1#page=2) explicitly gives the middle inequality. The [paragraph after Question 6.2](https://arxiv.org/pdf/2608.08789v1#page=12) explicitly gives the last one. Its subsequent identification of the tilde diagonal with $S_r^*(k)$ fails under the printed definition. For example, at $k=\ell=3$ my two-colour minima are 15 and 24 respectively. At $\ell=2$ the printed condition permits every solution, also contradicting the corollary. The assertion at $\tilde 1$ alone would not distinguish the readings.

### Findings and severity

| Location | Severity | Finding |
|---|---|---|
| Gaiser p. 12, definition through Corollary 6.3 | Major for interpreting the source | The missing unit changes the problem. The submission explicitly distinguishes both versions and resolves each. |
| Gaiser p. 5, opening of section 4 | Minor source typo | [The printed chain](https://arxiv.org/pdf/2608.08789v1#page=5) equates $S_2(2;2)$ and the bare $S_2(2)$ at 9. My independent counts are 9 and 5 respectively. The starred notation would give 9. The submitted argument uses $k\ge3$ here. |
| `proof.md` 18, 27, 177 and `lean/Closed.lean` 83–92 | Domain clarification | I accept $K\ge\ell$ because the requested equality must be defined starting at $k=K$. For $\ell=3,4$ there is **no admissible predecessor**. If one instead restricted the universal quantifier to admissible $k$ while allowing smaller $K$, the least positive label in those two cases would be 1. |
| `proof.md` 72 | Minor exposition | Consecutiveness of the block and concentration of the extras at one entry describe the stages between slides. During a slide the support can have a gap and the extras can be split. The stated moves preserve the needed invariant of $p$ support values. |
| `README.md` 47–49 and `lean/faithfulness.md` | Scope only | Lean proves failed forcing at the target below threshold. Existence there uses the separate written argument. This distinction is correctly disclosed. |

There is no blocking or substantive defect in the submitted solution.

## Independent minima

[exact.py](exact.py) takes $k$ and the permitted support sizes derived from $c$. It reads no submission code or certificates and uses no proposed bound in the minimum search. It doubles the interval size, then bisects using monotonicity under restriction. Equal sets of permitted sizes share a cached calculation.

For each colour, entry $(d,t)$ is a bitset of sums with $d$ different values and $t$ copies beyond the first occurrences. A newly coloured $x$ can be omitted or used $i\ge1$ times. Its new contribution to $(d,t)$ shifts the old $(d-1,t-i+1)$ by $ix$. Descending $d$ prevents processing $x$ twice. Truncating sums above $n$ is safe by positivity. No acceptable tuple can use more extras than $k-\min d$. Every attainable sum of an allowed type must take the opposite colour in an avoider. After propagation I split both ways on the first free integer, fixing 1 red by symmetry. Thus failure exhausts the possibilities. I separately validate each successful word of length one less than the minimum.

The 31 pairs below give 93 results. Each sequence runs in increasing $k$. Exact and introductory relaxed minima coincided on this grid. The theorem does not assert their equality at all exceptional pairs.

| $\ell$ | $K$ | $k$ | Exact and introductory relaxed | Literal p. 12 |
|---|---|---|---|---|
| 3 | 3 | 3–9 | 24, 35, 48, 63, 80, 99, 120 | 15, 24, 35, 48, 63, 80, 99 |
| 4 | 4 | 4–9 | 52, 68, 86, 106, 128, 152 | 35, 48, 63, 80, 99, 120 |
| 5 | 6 | 5–9 | 101, 117, 141, 167, 195 | 68, 86, 106, 128, 152 |
| 6 | 7 | 6–9 | 166, 185, 216, 249 | 117, 141, 167, 195 |
| 7 | 8 | 7–9 | 253, 275, 314 | 185, 216, 249 |
| 8 | 9 | 8–10 | 365, 390, 438 | 275, 314, 355 |
| 9 | 10 | 9–11 | 505, 533, 591 | 390, 438, 488 |

Every tested $k\ge K$ gave $P_\ell(k)$ in the first two versions. At $k=K-1$ for $\ell=5,\ldots,9$ the targets were $95,156,238,344,477$, with excesses $6,10,15,21,28$. The literal values here equal $P_{\ell-1}(k)$. [grid.csv](grid.csv) contains the words and counts of binary splits at each minimum. [recheck.log](recheck.log) gives the comparisons row by row. [Small brute force](small.log) checked 208 decision problems through $n=16$ by enumerating tuples up to permutation and colourings up to complement.

As a second check, [hyperedges.py](hyperedges.py) explicitly enumerates nondecreasing $k$-tuples up to each proposed minimum and forms a set of vertices including the sum. Each admissible set must meet both colours in an avoider. Two implementations of Boolean clause simplification, one using sets and one using bit vectors, confirmed feasibility one below and infeasibility at each of the 18 grid results with $k\le5$. They also checked the two $k=2$ cases. The largest instance, $(\ell,k,n)=(5,5,101)$, has 506,967 different edges. See [hyperedges.log](hyperedges.log). The slower set implementation is available with `--plain`.

## Line audit of the proof

The references in this section are to [proof.md](../proof.md). I checked the written argument independently of the Lean results.

### Threshold and necessity, lines 11–50

**11–34.** With $C_t=\binom t2$, $C=C_\ell$, $m=k-\ell$, $A=k+C$, $D=A-\ell$, expansion gives
$$
N=kA+C+D=k^2+(C+1)k+\ell(\ell-2)=P_\ell(k).
$$
For $1\le s<\ell$, put $j=\ell-s$, $X_s=A+ks$, $Y_s=jX_s+C_{s+1}+m+C_j$. Using $C_{s+1}+C_j=C-sj+s$ gives
$$
 Y_s-N=-(m+s)A+(k-1)sj+s-C=b_s-m(a_s+m),
\quad a_s=\ell+C-s(\ell-1-s),\quad b_s=sC_{\ell-1}-(\ell-1)s^2-C.
$$
This is the stated $F_s$, including the constant $-C$. Since $s(\ell-1-s)\le(\ell-1)^2/4<\ell+C$, the change at the next integer $m$ is $-a_s-2m-1<0$. Each test therefore cuts out an infinite final interval. Their intersection, including the diagonal restriction, begins at
$$
 K(\ell)=\ell+\max\left\{\mathbf 1_{\ell\ge5},
 \max_{1\le s<\ell}
 \left\lceil\frac{\sqrt{a_s^2+4\max(b_s,0)}-a_s}{2}\right\rceil\right\}.
$$
For $b_s\le0$ the test is automatic. For $b_s>0$, taking an integer square root before subtracting $a_s$ and dividing down by 2 gives the floor of the real root. The final strict test in `threshold.py` 16–19 adds one precisely if the floor fails. Equality passes. For $\ell=3,4$ the maxima of $b_s$ are $-4,-6$.

**38.** The finite van der Waerden argument works for any admissible pair. With $M=(A+1)^{\ell-1}$, the progression has $kM+1$ terms. Each of the $\ell-1$ dilates lies below $Md$ since $A(A+1)^{\ell-2}<M$, hence inside the original interval. An all-blue dilate includes its own required sum. The chosen reds are distinct, and $a+Md$ exceeds all of them. There are $\ell-1+m=k-1$ terms before adjoining it. The resulting index $M+q$ is at most $kM$. This establishes existence even where the target fails. The paper also gives existence in [Theorem 2.4](https://arxiv.org/pdf/2608.08789v1#page=3).

**40–42.** The distinct terms cost at least $0+1+\cdots+(\ell-1)$ above the common lower bound and the same deficit below a common upper bound. Removing any term leaves at least $\ell-1$ values. On $[N-1]$ the blue interval is $[A,kA+C-1]$. All-low red sums in range lie there. Blue sums start at $kA+C$, and red sums using the upper red block start at least at $kA+C+(k-1)+C_{\ell-1}=N$. This matches [Gaiser's section 3](https://arxiv.org/pdf/2608.08789v1#page=4) with Gaiser's $T=A-1$ and $T'=N$. The estimates apply to **at least** $\ell$ distinct summands.

**44–48.** When $Y_s>N$, the colouring with blue $[s]\cup[X_s,N]$ works. The smallest red sum is bounded below by $k(s+1)+C=X_s$. Even if more than $\ell$ blue values occur, selecting $\ell$ distinct ones costs at least the sum of the first $s$ and the $j$ smallest high values. Each remaining term costs at least 1. This gives $Y_s$, ruling out all in-range blue sums.

**50.** At $k=\ell\ge5$, the modified blue set is $\{1\}\cup[X_1,Y_1-1]$. I obtain
$$
N-Y_1=2\ell-2<C=D,\qquad
Y_1-\{\ell(X_1-1)-C\}=(\ell-1)(\ell-4)/2>0 .
$$
The all-low red sums start at $X_1$ and end strictly below $Y_1$. A high red term costs at least $Y_1$ and the others at least $D$. Every blue sum costs at least $Y_1$. This construction does **not** require $Y_1>N$. For example at $\ell=12$ the largest $F_s(0)$ is zero, yet the diagonal still fails.

**Consequence for $K-1$.** If $K>\ell$, set $m'=K-1-\ell$. If the diagonal condition fails, line 50 applies. Otherwise minimality of the integer maximum means some $b_s>m'(a_s+m')$, so the corresponding $Y_s>N$ and lines 44–48 apply. The same dichotomy covers every earlier admissible $k$. Avoidance on $[N]$ and existence imply strict excess. When $K=\ell$ minimality follows from the domain.

### Periods and dense sums, lines 52–76

**54–56.** A step uses $k-1$ terms of one colour on $\ell-1$ values. Adding a larger input to a step gives exactly $k$ terms with exactly $\ell$ values. Avoidance flips the colour when the starting colour agrees with the step. For either starting colour, use its step first and the other second. Both intermediate points are above the supports and below the final point. This proves the two periods $P=d+e$ and $P+q$. Comparing $x$ and $x+q$ to $x+P+q$ works through $x=N-P-q$ inclusive.

**58–60.** If $N\ge u+2d+e$, then $N-P\ge u+d$. The adjacent comparisons make $[u,u+d]$ constant, including its right endpoint. If red, use $d$ on the endpoints. If blue, both endpoints translated by $e$ are red and still in range, also at distance $d$. The translation is essential and is present.

**62–64.** Failure of (2) gives $N-P\ge u+\max(d,e)+1$. Comparisons at distance 2 give each parity constant through $N-P$. If $u$ or $u+1$ is blue its translate by even $e$ is in that same class, a contradiction. Otherwise the interval is red and contains $u+d$. The extra 1 accommodates the second starting point.

**66–72.** Write $p=\ell-2\ge2$ and let the available values be $v_i$ in increasing order. There are enough values by the size hypothesis. To slide a block of length $p$, work inside $v_i,\ldots,v_{i+p}$. Initially omit $v_{i+p}$. Move the omitted index left one place at a time until $v_{i+1}$ is omitted. Now transfer the extra copies individually from $v_i$ to $v_{i+2}$, replace the base $v_i$ by $v_{i+1}$, and transfer the extras back to $v_{i+1}$. This works also for $p=2$ and with zero extras. For the final block move the extras along it to the largest entry. Every configuration has exactly $p$ different values. Each sum change has magnitude at most $h+2$ because the largest index jump is two and there are at most $h$ holes.

**74–76.** For $r=h+p$, each sum $t$ from $2r+3$ to $2M-2r-1$ has at least $r+1$ disjoint unordered pairs of distinct entries. Up to $M+1$ the count is $\lfloor(t-1)/2\rfloor$. Reflection $x\mapsto M+1-x$ handles the rest. At most $r$ pairs meet the forbidden set. The span $2M-4r-4\ge h+1$ permits jumps of $h+2$ with no missing integer. Connected coverage does not require monotonicity. The first left endpoint is at most $(p+m)(h+1)+C_p+2r+3=k(h+1)+C$, and the reflected bound gives the last right endpoint at least $k(M-h)-C$. Translation adds $ka$ to each total. [stress.py](stress.py) also covered 29,368 such intervals with $\ell=4,\ldots,7$, $0\le h,m\le3$ and both the first allowed $M$ and its successor.

### Upper bound for arbitrary parameters, lines 78–128

**80–91.** Take any passing pair with $m\ge1$ and either $\ell\ge7$ or $m\ge4$. Supposing an exact avoider, the first prefix attaining $\ell$ in some colour ends at $r_\ell=\ell+s\le2\ell-1$. The last element is red after relabelling. Therefore the first $s$ blues all lie strictly below $r_\ell$. Put $X=\sum_{i=1}^\ell r_i+mr_1$. The step $d_0=X-r_\ell$ has $\ell-1$ values. If $r_1,r_2$ are consecutive, $r_2$ remains in that support since $\ell\ge3$ and one extra $r_1$ can be changed. Otherwise either member of an adjacent pair away from $r_1$ can be omitted, yielding sums differing by 1. In either case $d\le X-1$. Write $b_i$ for the blues in order, $T=b_\ell$, $e=\sum_{i<\ell} b_i+mb_1$, and $Y=T+e$ whenever defined. For (3), the $\ell$th blue must exist. This is ensured before each use below. Taking $u=b_{\ell-1}+1$ places every step support strictly below $u$ when $b_{\ell-1}>r_\ell$. Then $N<u+2d+e\le T+2d+e=Y+2d$.

**93–99, pure prefix.** Here $A>2\ell$ because $C\ge\ell$ and $m\ge1$. The red sums using one varying extra force $[A,A+\ell-1]$ blue, guaranteeing $T$. If $b_1\le2\ell$, that distinct value and the first $\ell-1$ forced blues bound the minimal blue sum $Y$ from above. The difference between $N-2D$ and that upper bound is
$$
(m+1)(A-2\ell)-C_{\ell-1}-m .
$$
It equals $C-\ell$ at $m=1$ and increases, contradicting the strict (3) with $d=D$. Otherwise $[2\ell]$ is red. The available offsets in the next red sums are $[0,\ell]+[0,\ell-2]=[0,2\ell-2]$. These sums fit since $A+2\ell-2\le kA$. The two specified sets of blue offsets each have size $\ell$, with sums $C$ and $2C$ respectively, including the case $\ell=3$ where the even tail is empty. The extras add 0 or $m$. Thus $kA+C$ and $kA+2C+m=N$ are red, contradicting the red step $D$.

**101–109, mixed prefix with $j=1$.** Put $H=X_s-1$ and $B=s\ell+C_s+m\ell$. Generally $r_i\le i+s$ implies $X\le X_s$. Candidate sums fit because $A+k(\ell-1)+\ell-1=k\ell+C+\ell-1\le N$. For $s=\ell-1$ the blue step exists already. Taking the largest possible $s$ values below $\ell+s$ and using $b_1\le\ell$ gives $e\le B$, and $H-B=2\ell-2$. An adjacent pair permits (1). Without one, $\ell$ reds packed into $2\ell-1$ places must be the odds. Omitting 5 or 3 gives steps differing by 2 even at $\ell=3$. Every blue in the prefix is even, so (2) applies. Since $d,e\le H$ and $e\le B$, both alternatives imply $N<2H+B+2\ell+1$, contrary to $Q\ge0$.

**111–115, mixed prefix with $j\ge2$.** There is a red adjacency by packing. For each $0\le i<j$ take the low candidate if blue, otherwise the forced high candidate $X+i$. The $i=0$ candidate is high. The two ranges are disjoint since $r_\ell+j-1=2\ell-1<X$. All choices are above the original $s$ blues, so $T$ exists and $b_{\ell-1}>r_\ell$. Minimizing over blue values yields the first inequality of (4). For the second, with $a=\sum_{i\le s}(b_i-i)$, subtract the candidate bound from $Y_s$. The difference is
$$
 (j-1)a+m\{j(s+1-r_1)-(b_1-1)\}.
$$
Here $r_1\le s+1$. If $b_1>1$, then $r_1=1$, $b_1\le\ell$, and $js-(\ell-1)=(j-1)(s-1)\ge0$. Thus the difference is nonnegative in both cases. This verifies the potentially costly effect of repeating the first blue. [stress.log](stress.log) records 296,350 direct prefix tests of this bound.

**117–128.** For $\ell=3$ one has $s=1$, $k\ge7$ and $N-2H-Y_1=(k-6)(k+1)\ge0$, impossible by (3) and $d\le H$. Otherwise the strict inequality in (3) gives the integer bound $Y\ge L=N-2H+1$. The initial blues including repeats cost at most $B$, and the last $j$ distinct blues at most $jT-C_j$. Hence $jT\ge V=L-B+C_j$. There are exactly $j-1$ blues in $[r_\ell+1,T-1]$. With $h=j-1$ and $M=T-1-r_\ell$ the translated dense lemma runs from $k(r_\ell+h+1)+C=2k\ell+C$ to $k(r_\ell+M-h)-C=k(T-j)-C$. The three arithmetic bounds put $Y$ in this interval. The red representation and the original blue representation have the **same** sum $Y\le Y_s\le N$. Either colour at $Y$ gives a hit.

### Arithmetic, finite cases and conclusion, lines 130–189

**132–142.** For $j=1$, $Q\ge0$ is exactly the needed contradiction. Otherwise substituting $T\ge V/j$ into the width condition and multiplying by $j$ gives $Q_1$. The lower endpoint requires $Q_2$. The upper endpoint reduces to $(k-j)T\ge kj+C-C_j+B$. Since $k-j=s+m>0$, $Q_3\ge0$ suffices. The doubled expressions have total degree at most four. For $\ell\ge7$, $j\ge2$, one may choose $s_0=\min(s,5)$, $j_0=7-s_0$. For $j=1$ use $(6,1,1)$. For $m\ge4$ and smaller $\ell$ use $(2,1,4)$ at $j=1$, $(2,2,4)$ at $j=2$ and $(1,3,4)$ at $j\ge3$, after the separate $\ell=3,j=2$ case. This covers the infinite domain by nonnegative shifts.

**144–162.** [algebra.py](algebra.py) constructs univariate polynomials over the rationals using $x=T$, $y=T^5$, $z=T^{25}$ as formal substitutions. Exponents are unambiguous base-5 digits because each original degree is at most four. I compared every term to `cert/polynomials.json` and read the displayed triples directly from the proof. All 27 expansions and 542 nonzero terms matched, with 23 required nonnegative expansions and four base expansions. The only negative parts at the base origins were $-26-9x-13y$, $-22-15x$, $-20-4x-2y$, $-20-5x$. Shifting those terms can only affect the three tabulated positions. The rest keep nonnegative coefficients by the binomial theorem. [algebra.log](algebra.log) includes all triples. This also checks tight positive constants, including 2 and 4 at $(1,6,1)$. The submitted `poly.py` 23–37 doubles the quantities consistently. The independent interpolation in `check.py` 38–96 is valid over the rationals by the root bound in each variable. The grid there establishes polynomial identities. Coefficient signs then establish positivity on the full shifted domains.

**164–175.** The cases left by the large-parameter proof have $\ell\le6$, $m\le3$, omitting $m=0$ at $\ell=5,6$. This is exactly the list of 14, all covered by the independent minimum search. I read `check.py` 12–36 and 115–120. It checks positive assigned operands, arity, support, in-range target, the correct colour for a conflict, freshness for a forced target and both branches of each fresh split. Swapping colours makes 1 colour 0. A forced child is needed only for the opposite colour of the sum. These rules are sound by induction.

I also used [recheck.py](recheck.py) to derive sufficient assignments **backwards** from each tree. A leaf needs all its vertices in its indicated colour. At a force, discharge the opposite-colour requirement for the sum and require the operands in the stated colour. At a split, discharge the corresponding assumption in each child. All remaining requirements must merge consistently. Every root reduced to just $\{1\mapsto0\}$. The totals were 2,022 splits, 9,759 forces and 2,036 leaves, or 13,817 nodes. The longest path used 21 nodes. [Per-case counts](recheck.log) include the independent $N$ values. This validation does not depend on the success or completeness of `search.py`.

**177.** For each $k\ge K$, all tests pass by the strict decrease proved above. Such a pair is covered by either the general proof or the 14 finite cases, including the two small diagonals. Forcing at $N$ for exact solutions implies forcing for relaxed solutions. The common avoider at $N-1$ gives equality in both. The necessity argument dealt with all earlier admissible $k$. There is no extrapolation from a computed range.

**179–189.** For the printed inequality, any solution with exactly $\ell-1$ summand values suffices. For $\ell\ge4$ use the proved upper bound at $\ell-1$. For $\ell=3$ I checked the two-value proof against [Gaiser pp. 5–7](https://arxiv.org/pdf/2608.08789v1#page=5). With 1 red and $k\ge3$, both multiplicities in each bracket are positive. With 2 red, the two inconsistent colours occur at $k^2+2k$, using $[2,2k+1]=[3,k+2]=4k-1$ if 3 is blue. With 2 and 3 blue, $[1,2k]_2=[2,3k]=5k-2$ forces $2k$ blue, giving the conflict at $4k-2$. With 2 blue and 3 red, $[2,4k-1]=[3,3k]=6k-3$. The operands are distinct within each pair, and $k^2+2k-(6k-3)=(k-1)(k-3)\ge0$. This proves the remaining upper bound. In all cases the eventual upper bound is strictly smaller by
$$
P_\ell(k)-P_{\ell-1}(k)=(\ell-1)k+2\ell-3>0.
$$
Thus no fixed starting index yields the requested equality under the printed condition.

## Boundary tests beyond the exact grid

[boundaries.py](boundaries.py) computes the endpoints from arithmetic series. For fixed $k$ the second difference of $Y_s$ in $s$ is $-2(k-1)$, so a search comparing neighbouring values finds the maximum. The program locates the first passing $k$ by bisection and also scans **every** $s$ at both sides of the boundary when admissible. This uses no square-root routine. I compared the results with `cert/starts.txt` through 100 and with the output of `threshold.py` through 2048. Both matched, including the initial ranges in `README.md` 32–38.

For $\ell\le100$, I checked the block extrema for **all 799** admissible pairs before threshold. I additionally ran a direct sumset check for $K-1$ at $\ell=5,6,7,8,9,12,13,18,19,24$, counting all allowed supports. See [boundaries.csv](boundaries.csv) and [boundaries.log](boundaries.log). These large-parameter checks verify specific avoiding words and threshold arithmetic. I reserve the exhaustive minimum claims for the small grid.

| $\ell$ | $K$ | $\max_s F_s$ at $K-1$ | $\max_s F_s$ at $K$ |
|---|---|---|---|
| 12 | 13 | 0 | −55 |
| 18 | 19 | 119 | −1 |
| 19 | 21 | 18 | −110 |
| 24 | 27 | 14 | −189 |
| 79 | 92 | 1953 | 0 |
| 100 | 118 | 919 | −2178 |

For example, $(\ell,k)=(19,20)$ gives $N=4163$. Take blue $[1,4]\cup[271,4163]$ and the rest red. Red sums start at 271 and blue sums at 4181. At $(24,26)$ take blue $[1,6]\cup[458,8406]$. Red sums start at 458 and blue sums at 8420. At $(79,92)$, $s=22$ gives equality $Y_s=N$, a check on the strict obstruction and integer rounding.

## Lean and reproducibility

I compiled all 29 **submitted** `.lean` files in a fresh copy, using Lean 4.33.1 and the locally installed package libraries. No case files were regenerated for this replay. [lean.log](lean.log) records the build, actual definitions and theorem types. The largest observed compiler RSS in that run was 2,951,596 KiB. I also compiled a separate [finite-interval check](Bridge.lean) against freshly built modules, with [bridge.log](bridge.log) recording its result.

* `Basic.lean` 7–22 encodes a positive list of length $k$, its sum at most $n$, and equal colours including the sum. `false` means exactly $\ell$ distinct list entries, `true` means at least $\ell$. Every colouring of $[n]$ extends to the naturals. Every entry in a hit lies in $[n]$. `Threshold.lean` 135–146 combines forcing with failure at every smaller natural, including 0, which cannot be a solution size.
* My `Bridge.lean` 7–94 defines the paper predicate on the finite subtype $1\le x\le n$, puts the right side explicitly into the support, and requires a positive minimum. It proves equivalence for $k\ge2$, including the strict inequality between every summand and its sum. Lines 98–119 derive `Referee.first` for total count $\ell+1$ and `Referee.printed` for total count at least $\ell$. These results use the submission for the threshold mathematics. The interface equivalence is a separate check of what that mathematics proves.
* `Lower.lean` 127–221 establishes the common avoider and both obstructions. `Tools.lean` 23–90 proves the two period bounds. `Dense.lean` 7–69 and 87–295 implement the pair and sliding arguments with finite sets. `Arith.lean` 22–103 and `More.lean` prove the inequalities symbolically. The Lean proof does not rely on the Python expansions.
* `Prefix.lean`, `Steps.lean`, `Pure.lean` and `Mixed.lean` implement the prefix split and constructions. In particular `yPeriod` can start the comparisons at the largest chosen blue by omitting it from the blue step. The repeated blue may be a chosen $z\le\ell$ with $z=1$ when 1 is blue. The bound in `mixedBound` works because $z=1$ or the first red is 1. These modest differences from the prose are valid.
* `Checker.lean` 8–77 uses `Good` to assert positivity and the indicated colour for every set bit. The verifier permits redundant splits and does not bound every fork by $n$. This is safe since it follows the actual total colouring, and every successful hit has sum at most $n$. A force either gives a hit immediately or extends `Good`. XOR with the colour of 1 justifies the initial masks 2 and 0. The 14 `Case*.lean` files apply `certified` via `decide +kernel`. `Negative.lean` proves rejection of one damaged tree.
* `Threshold.lean` 20–72 proves `criterion` for every admissible pair, including the entire finite case split. Lines 74–152 prove persistence, existence of a first passing index, `answer` and `firstThreshold`. `Closed.lean` 7–81 treats truncated natural subtraction correctly. In particular `rhs` is $\max(0,b_s)$, `lin` is positive in the required range, and `rootLE` proves the exact quadratic test. `gaiser` 83–92 proves `IsLeast` for the displayed polynomial with no hypothesis on the colour variant. `Literal.lean` 23–110 proves the two-value upper bound and `literal`. Its `formula` 112–121 identifies $N$ with the printed polynomial.
* The final theorems and my two corollaries report only `propext`, `Classical.choice` and `Quot.sound`. The formal conclusion below threshold is failure of forcing at $N$, hence at every smaller size by monotonicity. The existence argument at line 38 supplies the additional fact needed to speak of a larger finite minimum there. No exact exceptional minima are claimed by the formalization.

In a separate copy [reproduce.sh](reproduce.sh) ran the submitted checker, mutation tests and generators. The regenerated 14 trees, polynomial data and threshold table matched every digest. Regenerating `Case*.lean` and `Negative.lean` gave byte-identical files. See [reproduced.log](reproduced.log).

### Repeating the checks

From `audit-astra/`, the commands below use Python 3.12 with the standard library. Run without `-O` for the audit scripts. The wrappers use temporary directories here and the local Lean installation. `FC` and `LEAN_BIN` can override the paths in `lean-replay.sh`.

```sh
(cd .. && sha256sum --check audit-astra/inputs.sha256)
python3 -B exact.py test
python3 -B exact.py > fresh.csv
cmp fresh.csv grid.csv
python3 -B hyperedges.py
python3 -B recheck.py
python3 -B boundaries.py > fresh-boundaries.csv
cmp fresh-boundaries.csv boundaries.csv
python3 -B algebra.py
python3 -B stress.py
bash reproduce.sh
bash lean-replay.sh
```

