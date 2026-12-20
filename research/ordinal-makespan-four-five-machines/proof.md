# The exact deterministic ordinal makespan ratios for four and five machines

## 1. Theorem and model

On \(m\) identical machines choose a single assignment \(a:\mathbb N_{>0}\to\{1,\ldots,m\}\). Rank 1 is the largest. For every finite list \(p_1\ge\cdots\ge p_n\ge0\), the cost is the maximum, over machines, of the sum of their assigned sizes. Write \(\mathrm{OPT}(p)\) for the minimum cost over all assignments knowing \(p\). Let \(R_m\) be the infimum of the factors \(R\) for which some \(a\) has cost at most \(R\,\mathrm{OPT}(p)\) for all such lists. There is no cardinality restriction.

**Theorem.** Both infima are attained and
\[
                    R_4=\frac{49}{34},\qquad R_5=\frac{73}{50}.
\]
The lower bounds already hold if the algorithm is told there are exactly 60,000 jobs. They hold for every greater announced length too, by zero padding. We make no claim that this horizon is minimal.

**Idea.** An upper bound uses a budget of picks for each machine in each prefix. A line bounding the number of picks beyond a few exceptional ranks charges a fixed fraction of the total volume plus a short expression in the exceptional job sizes. Offline packability bounds that expression more tightly than total volume alone. For the converse, filling residual space with small jobs converts global constraints on pick counts into restrictions at much earlier ranks. On four machines two forced prefixes admit a common tight packing. On five machines the residual space after 27 jobs controls the counts at rank 106.

This uses the ordinal model of [Liu, Sidney and van Vliet](https://repub.eur.nl/pub/71567/1-s2.0-0167637795000585-main.pdf) and the one-solution part of [Epstein, §§1 and 5](https://arxiv.org/pdf/2210.07639). The use of pick fractions has precedent in both papers, particularly Epstein's Theorem 11. See also the prefix covering constraints and rank-11 obstruction of [Feige and Huang, §3.4](https://arxiv.org/pdf/2211.13951). Their chore-share bound uses a different benchmark.

## 2. Upper bounds

Normalize a nonzero input by \(\mathrm{OPT}\), so it packs in \(m\) unit bins. The zero input is immediate. Append zeros forever and put \(V=\sum_j p_j\le m\). Write \(C_i(k)\) for the number of assignments to machine \(i\) in ranks 1 through \(k\), and \(L_i\) for its load. Then
\[
 L_i=\sum_{k\ge1} C_i(k)(p_k-p_{k+1}).
 \tag{1}
\]
Each assigned job contributes its size by telescoping. In any pointwise upper bound on \(C_i(k)\) we can therefore replace \(k\) by \(V\) and \(I_t(k)={\bf1}_{k\ge t}\) by \(p_t\), coefficient by coefficient, even for signed coefficients. All differences are nonnegative.

For the last machine we use \(p_m+p_{m+1}\le1\). If two of the first \(m\) share a bin then \(2p_m\le1\). Otherwise the next job shares a bin with one of them.

### 2.1 A schedule from integer caps

Put \(D_t=(k-t)_+\). The caps \(B_i(k)\) are the following functions of \(k\), with \(I_t=I_t(k)\). Fractions inside floors use the indicated nonnegative integer arguments.

| \(m\) | \(i\) | \(B_i(k)\) |
|---|---|---|
|4|1| \(I_1+\lfloor5D_1/34\rfloor\) |
|4|2| \(I_2+I_7+I_{11}+\lfloor7D_{11}/34\rfloor\) |
|4|3| \(\lfloor49k/136\rfloor\) |
|4|4| \(I_4+I_5+\lfloor5D_5/17\rfloor\) |
|5|1| \(I_1+I_{10}+I_{19}+I_{27}+\lfloor D_{27}/10\rfloor\) |
|5|2| \(I_2+\lfloor23D_2/150\rfloor\) |
|5|3| \(I_3+\lfloor23D_3/100\rfloor\) |
|5|4| \(\lfloor73k/250\rfloor\) |
|5|5| \(I_5+I_6+\lfloor23D_6/100\rfloor\) |

Each cap is nondecreasing and starts at zero. We verify \(\sum_i B_i(k)\ge k\) below. Given this, at step \(k\) assign the job to the first \(i\) with \(C_i(k-1)<B_i(k)\). Such a machine exists since the previous total was \(k-1\). Monotonicity preserves all the other caps. This is an infinite deterministic algorithm using only ranks.

**Cover verification.** For \(k\ge k_0\) the caps are \(\lfloor(a_i k+b_i)/D\rfloor\), with the following integer data.

| \(m\) | \(k_0\) | \(D\) | \(a\) | \(b\) |
|---|---|---|---|---|
| 4 |11|136| (20,28,49,40) | (116,100,0,72) |
| 5 |27|1500| (150,230,345,438,345) | (1950,1040,465,0,930) |

Increasing \(k\) by \(D\) increases the cap sum by \(\sum_i a_i\ge D\). Thus the finite check is simply to compute the displayed caps and check their sum for \(1\le k<k_0+D\). The certificate word for each \(m\) gives assignments respecting every cap through that range. The standalone checker compares cumulative counts with the scaled inequalities, using the initial word for the exceptional ranks. It checks a representative of every residue after the last exception. The certificate word need not repeat.

Independently, Lean checks the original floor formulas for \(0\le k\le252\) and \(0\le k\le389\), respectively. Beyond these ranges, each floor costs at most \((D-1)/D\) in rounding. The excess over \(k\) is therefore at least \((k-252)/136\) for four and \((8k-3110)/1500\) for five. This proves coverage for every rank. The finite loops and their independent verification are specified in RESULT.md.

### 2.2 Four machines

The cap table and (1) give
\[
\begin{aligned}
34 L_1 &\le 5V+29p_1,\\
34 L_2 &\le 7V+20p_2-p_7+6p_{11},\\
136 L_3 &\le 49V,\\
17 L_4 &\le 5V-3p_4+12p_5 .
\end{aligned}
\]
For example, for machine 2 the pointwise right side is \(7k+20I_2-I_7+6I_{11}\). At \(2,7,11\) it equals \(34,68,102\), respectively. Between these ranks the cap is constant, and after 11 the floor is bounded by its argument. The other lines follow by the same substitution at the cap breakpoints.

**Packing inequality.** We have \(4p_2+p_{11}\le21/5\). Otherwise \(p_{11}>1/5\) by \(p_2\le1\), and \(p_2+p_{11}>1\) since \(3p_2\le3\). The first two jobs would occupy distinct bins each alone among the first eleven. The other two bins can each take at most four of the nine remaining jobs. This is impossible.

Thus the correction for machine 2 is at most \(20p_2+5p_{11}\le21\). For machine 4 it is at most \(9p_5\le9/2\). Using \(p_1\le1\) and \(V\le4\) proves all four bounds \(L_i\le49/34\).

### 2.3 Five machines

Put \(a=p_1,\ x=p_{10},\ y=p_{19},\ z=p_{27}\). The cap table gives
\[
\begin{aligned}
10 L_1 &\le V+9a+x+y+2z,\\
150 L_2 &\le23V+104p_2,\\
100 L_3 &\le23V+31p_3,\\
250 L_4 &\le73V,\\
100 L_5 &\le23V-15p_5+77p_6.
\end{aligned}
\]
For machine 1 the expression \(k+9I_1+I_{10}+I_{19}+2I_{27}\) takes values \(10,20,30,40\) at the four jumps, then grows with slope one. For machine 5 the expression \(23k-15I_5+77I_6\) takes values 100 and 200 at ranks 5 and 6. As before these comparisons also bound the intervals before and between jumps. The last correction is at most \(62p_6\le31\). Since \(V\le5\), machines 2 through 5 satisfy the theorem.

**Packing inequality.** We claim
\[
                   9a+x+y+2z\le48/5. \tag{2}
\]
Suppose otherwise. From \(a+9x+9y+8z\le V\le5\) and nine times the strict reverse of (2), we get \(80a+10z>407/5\). Thus \(z>7/50\) and \(a+z>1\) using \(a\le1\). The first job is alone among the first 27 in its bin. Each other bin takes at most seven of jobs 2 through 27. The four counts sum to 26, so their sorted values are either \(7,7,7,5\) or \(7,7,6,6\). In particular \(7z\le1\).

Among the 18 jobs of ranks 2 through 19, at least three must occur together in some seven-job bin. Otherwise at most \(3\cdot2+5\) or \(2\cdot2+2\cdot6\) could occur. Thus \(3y+4z\le1\). Since \(x+y+2z>3/5\), it follows that
\[
 x+6z>3/5+4z-y\ \ge\ 4/15+(16/3)z>1.
\]
No seven-job bin can contain any of jobs 2 through 10. Those nine jobs cannot fit in the single five-job bin of the first case. In the second case a six-job bin contains at least five of them, so \(5x+z\le1\). Combining these inequalities yields
\[
 x+y+2z \le (1-z)/5+(1-4z)/3+2z
          = 8/15+7z/15\le3/5,
\]
a contradiction. This proves (2), and \(10L_1\le5+48/5=73/5\) completes the upper bound.

## 3. Lower bounds from finite packings

Take \(N=60000\). In each case suppose one word of length \(N\) does **strictly better** than the claimed factor \(R\) on every nonzero test below, padding each with zeros. Each test packs into \(m\) unit bins, so on every machine its load must be strictly less than \(R\). The counts \(C_i(k)\), including \(T_i=C_i(N)\), are common to all tests.

### 3.1 Common constraints

On \(m\) units, no machine can get two. Label the machine of rank \(i\) by \(i\) for \(1\le i\le m\). On \(m-1\) units followed by two halves, none of machines 1 through \(m-1\) can get a half, as \(R<3/2\). Thus \(C_m(m+1)\ge2\). For \(m=5\) also test ten halves. Each machine gets at most two of the first ten, hence exactly two.

For \(1\le i\le m-2\), use \(i\) units followed by \(N-i\) jobs of size \((m-i)/N\). Each of the remaining \(m-i\) bins has space for \(N/(m-i)\) jobs. For machine \(m-1\), use \(N\) jobs of size \(m/N\). For machine \(m\), use \(m+1\) halves followed by \(N-m-1\) jobs of size \((m-1)/(2N)\). Put two halves together and one in every other bin, leaving \(N/(m-1)\) slots in each of the latter bins. All these divisions of \(N\) are integral. Consequently
\[
 1+(T_i-1)(m-i)/N<R,\qquad
 mT_{m-1}/N<R,\qquad
 1+(T_m-2)(m-1)/(2N)<R ,
\]
respectively. Rounding down subject to strict inequality gives the upper bounds below. Subtracting the other upper bounds from \(N\) gives at least the indicated convenient lower bounds \(G_i\).

| \(m\) | \(R\) | upper bounds on \(T_i\) | \(G_i\le T_i\) |
|---|---|---|---|
|4| \(49/34\) | (8824,13236,21617,17649) | (7400,11900,20200,16300) |
|5| \(73/50\) | (6900,9200,13800,17519,13801) | (5600,7900,12500,16250,12500) |

### 3.2 How to read the prefix tests

Each row specifies a machine \(i\), a prefix length \(k\), a head type and integers \(q,r\). There are three heads. The last column gives the minimum number \(h\) of head jobs on the tested machine and the load \(A\) of those \(h\) jobs.

| head | jobs | slots available for jobs of size \(1/q\) after the head | \((h,A)\) |
|---|---|---|---|
| \(U_j\) | \(j\) units, tested on \(i=j\) | \((m-j)q\) | \((1,1)\) |
| \(F\) | empty | \(mq\) | \((0,0)\) |
| \(H\) | \(m+1\) halves, tested on \(i=m\) | \((m-1)q/2\) | \((2,1)\) |

Fill through rank \(k\) with jobs of size \(1/q\). The number of slots left equals \(r\). The \(H\) rows have even \(q\) and use the half packing above. Append \(N-k\) jobs of size \(r/(qN)\). For \(r>0\), \(r\) divides \(N\) and each free slot can hold \(N/r\) of them. For \(r=0\) the suffix is zero. This verifies order and packability.

For a proposed count \(u\le C_i(k)\), a lower bound on the machine load is
\[
              A+\frac{u-h}{q}+\frac{r(G_i-u)}{qN}.                 \tag{3}
\]
Indeed extra head jobs can only raise the load, and the expression is nondecreasing in both the prefix count and the total count. Each cap \(b\) in the tables follows by substituting \(u=b+1\), which gives at least \(R\). Equivalently check the single integer comparison
\[
 Q\left[qNA+N(b+1-h)+r(G_i-b-1)\right]\ge PqN,\qquad R=P/Q.
\]
The exact block vectors in the certificates give the same packings, up to interchangeable offline bins and unused slots. Lean checks the individual cap deductions as well as their combination.

### 3.3 Four machines

| \(k\) | \(i\) | head | \(q\) | \(r\) | \(C_i(k)\le b\) |
|---|---|---|---|---|---|
|11|1| \(U_1\) |4|2|2|
|11|3| \(F\) |3|1|3|
|11|4| \(H\) |4|0|3|
|35|3| \(F\) |9|1|12|
|35|4| \(H\) |20|0|10|
|69|3| \(F\) |18|3|24|
|69|4| \(H\) |44|2|20|

The first three rows force \(C_2(11)\ge3\) since the counts sum to 11. In particular the eleven thirds test includes a small suffix. Four thirds alone would give only \(4/3\). The suffix raises the lower estimate to \(4/3+(20200-4)/(3N)>49/34\).

For \(k=35,69\), use two units, nine fifths and \(k-11\) jobs of size \(1/[5(k-11)]\). Place the units separately and split the fifths five and four. The small jobs fill the last fifth of a bin. Machine 2 has at least one of the units and three picks by rank 11, so
\[
 \frac75+\frac{C_2(k)-3}{5(k-11)} < \frac{49}{34}.
\]
Thus \(C_2(35)\le7\) and \(C_2(69)\le14\). By the table and conservation,
\[
 C_1(35)\ge35-7-12-10=6,\qquad
 C_1(69)\ge69-14-24-20=11.
\]

Now test both prefixes **on the same instance**. Use one unit, 34 jobs of size \(2/34\), then 34 jobs of size \(1/34\). After the unit, give the other three bins respectively \((12,10),(11,12),(11,12)\) jobs of the two sizes. All bins are full. Machine 1 has load
\[
 1+\frac{C_1(35)-1}{34}+\frac{C_1(69)-1}{34}\ge \frac{49}{34},
\]
a contradiction.

### 3.4 Five machines

Use the first four rows now and the last four after the refinement below.

| \(k\) | \(i\) | head | \(q\) | \(r\) | \(C_i(k)\le b\) |
|---|---|---|---|---|---|
|27|2| \(U_2\) |9|2|4|
|27|3| \(U_3\) |12|0|6|
|27|4| \(F\) |6|3|7|
|27|5| \(H\) |12|3|6|
|106|2| \(U_2\) |35|1|16|
|106|3| \(U_3\) |52|1|24|
|106|4| \(F\) |22|4|30|
|106|5| \(H\) |50|0|24|

We have \(C_1(27)\ge27-4-6-7-6=4\) and already \(C_1(10)=2\). Consider the following 27-job prefix
\[
        1,\qquad 9\text{ jobs of size }6/35,\qquad
        17\text{ jobs of size }5/35 .
\]
Use one bin for the unit and the four pairs of counts \((5,1),(4,2),(0,7),(0,7)\) for the two sizes. The only residual space is \(1/35\) in the bin with \((4,2)\). Machine 1 has at least one unit, one more job through rank 10 and two further picks needed to reach four by 27. In particular it has load at least \(51/35\) on the prefix.

Append \(N-27\) jobs of size \(1/(35N)\). Since replacing a suffix pick by a prefix pick can only increase load, we have
\[
         \frac{51}{35}+\frac{T_1-4}{35N}<\frac{73}{50}.
\]
Hence \(T_1\le6003\). Conservation now gives \(T_4\ge60000-6003-9200-13800-13801\ge17100\). **Use \(G_4=17100\) for rank 106.** In particular the fourth-machine estimate at 31 picks is \((31+4(17100-31)/N)/22>73/50\). Applying the last four rows forces
\[
                     C_1(106)\ge106-16-24-30-24=12.
\]
Finally take the same 27-job prefix and fill the residual space with 79 jobs of size \(1/(35\cdot79)\). Machine 1 has load at least
\[
      \frac{51}{35}+\frac{12-4}{35\cdot79}
           =\frac{4037}{2765}
           =\frac{73}{50}+\frac{1}{27650},
\]
again impossible.

All comparisons used one common word for inputs padded to the same length. Thus no word avoids the lower bound at length \(N\), regardless of any knowledge of that length. Extending the zero suffix gives the assertion for larger lengths. If one requires strictly positive, distinct job sizes, each padded list is a limit of such lists (add \(\epsilon(N+1-j)\) at rank \(j\) at length \(N\)). Each fixed word's cost is continuous, as is the minimum of the finitely many offline costs. The nonzero examples hence yield the same worst-case supremum. This last continuity observation is a paper corollary.
