# Adversarial audit of the plane locating bounds

**Verdict — SOUND**

I found no fatal error or missing mathematical step in the stated results. I accept the field-plane upper bounds, all 31 intervals, the five equalities, both general-plane estimates, and the answer $c=2$ to Blázsik–Nagy Problem 4.2. Sections 2–4 below give my checks of the infinite arguments, including a sufficient numerical threshold derived independently.

For quick reference, put $n=q^2+q+1$, $L=\log_2 n$ and $G_q=G(\mathrm{PG}(2,q))$.

| Accepted conclusion | Decisive check |
|---|---|
| $\chi_L(G_q)\le\chi_{NL}(G_q)\le q$ for prime powers $q\ge7$, improved to $\lfloor(q+1)/2\rfloor$ for $q\ge23$ | Direct witnesses up to 79, one pencil per side from 76, paired pencils from 81 |
| Both minima at $q=2,3,4,5,7$ are respectively $5,5,6,6,7$ | Locating exclusions and proper NL witnesses, including an independent coupled count at 4 and 7 |
| $n\le2^{k-2}+64kq$ for every locating $k$-colouring | Fourth moment for many large colours, joint miss estimate for two large colours per side |
| $L+2-O((\log q)/q)\le\chi_L\le\chi_{NL}\le\lceil L\rceil+4\lceil\sqrt{L/2}\rceil+9$ for sufficiently large arbitrary planes | The preceding inequality and the conditional extension count for equal words |
| $\mathrm{pd}=(2+o(1))\log_2 q$ for arbitrary planes | Same upper bound and $n\le k2^{k-1}$ for resolving partitions |

This report refers to the files one directory above it. Line numbers are one-based. My independent tests read the submitted data without using the submitted implementations. I separately replayed the submitted verification in an isolated copy. Only the two cited papers were consulted online. I did not assess priority or the external search claims in `PRIOR.md`.

## 1. Scope, sources and issues

**[Araujo-Pardo, Cordero-Michel, González-Moreno and Hernando, arXiv:2612.25442v1](https://arxiv.org/pdf/2612.25442v1).** On [p. 2](https://arxiv.org/pdf/2612.25442v1#page=2) a colouring partitions the vertices into independent classes. NL compares **sets** of neighbour colours inside each class. Locating compares minimum distances to classes. Page 3 specifies the use of the field construction, and [p. 7](https://arxiv.org/pdf/2612.25442v1#page=7) defines $G_q$ using $(x,y), P_m,P_\infty,[m,b],L_x,L_\infty$ with $y=mx+b$. The submitted checks match these conventions, including extensions of prime fields. Theorem 6 is an NL count. Lemma 7 and the proof of Theorem 8 give the same-side and all-mixed observations. Theorem 10 gives 5 at 2 and 3. Propositions 12 and 13 give intervals at 4 and 5.

[Section 5, item 2, p. 17](https://arxiv.org/pdf/2612.25442v1#page=17) says “Improve the bounds for both parameters when $q\ge6$.” The opening of [§4.3, p. 13](https://arxiv.org/pdf/2612.25442v1#page=13) and Table 5 supply the $2q$ benchmark. The submitted upper bounds strictly improve it for both parameters throughout the requested field range, starting at 7. They do not establish the paper's Conjecture 1 on equality in every plane. The distinction between $G_q$ and an arbitrary plane of order $q$ matters, for example at 9. `README.md` 9–18, 51 makes that distinction.

**[Blázsik and Nagy, arXiv:1611.09637](https://arxiv.org/pdf/1611.09637).** Pages 1–2 define an ordered resolving partition by distinct distance vectors for every vertex, with no independence condition, in an arbitrary plane $\Pi_q$. Their Theorems 1.5 and 1.6 give leading lower and upper coefficients 2 and 4. Their paired sets on pp. 4–5 are a precedent. [Problem 4.2, p. 9](https://arxiv.org/pdf/1611.09637#page=9) asks for existence of a constant $c$ with $\mathrm{pd}(G(\Pi_q))=(c+o(1))\log_2 q$. It does not require a bounded additive error or the exact minimum at each order. See §3 below for a direct two-sided derivation.

### Issues and their effect

| Location | Severity | Reproduction or reason | Resolution |
|---|---|---|---|
| Source Theorem 16 on p. 17, discussed at `README.md` 7 | exposition, external source | The printed range is $q\le3$. At 2 its conclusion would imply $5\le4$, contradicting Theorem 10 and the exhaustive check below. | Cite the opening of §4.3 for the intended $q\ge3$ benchmark, as the directory does. The new proofs do not invoke Theorem 16. |
| `README.md` 11, `proof.md` 9, 186 | exposition | “Proposed” can suggest that the source asked for $q+1$. Item 2 gives no such target, and 2, 3, 4 are all outside its range. | Label this a separate universal test. Its three counterexamples are correct for **both** parameters. |
| `proof.md` 207 and `check.py` 18–24 | exposition | Replacing the header `7 7 1` by `7 7 0` alone triggers `bad field header`. The degree-one quotient by $X$ still gives the same prime field on the constant representatives. | Document the extra format restriction $1\le f<q$, or allow zero in degree one. Every stored header passes. |
| `rank.cpp` 30–31, 54, 68–70 and `proof.md` 195–203 | fixable, diagnostic only | Input `79 3 0 0 0` prints `gap=36028797018963968`, the infinity sentinel. No vector exists since $6321>3\cdot2$. There is no finite minimum with this value. | Print “infeasible profile” for this case. The exclusion is valid. Every submitted row has a finite attained minimum, independently recovered in `columns.log`. |

The last two observations concern inputs outside the submitted data. Neither causes acceptance of a false bound. I found no other discrepancy affecting the stated work.

## 2. Signatures and both pencil proofs

**`proof.md` 18–22.** Equal own colours fix the zero coordinate. For any other nonempty class a hit has distance 1. A miss has distance 2 if that class contains a same-side vertex, and 3 otherwise. Distinct vertices of one part have a common neighbour, and nonincident opposite vertices have a three-edge path and no shorter one. Thus the signature criterion is necessary on a common side, and across sides when all colours are mixed. NL implies locating even with pure colours. On one side the common neighbour forces intersection. At most one set per complementary pair occurs on $d\ge1$ symbols. For zero symbols a positive degree precludes any vertex. Splitting preserves properness and locating by the minimum rule, and preserves NL by mapping new colours to old. This licenses the exact-$k$ exclusions.

**Lines 24–38.** With $m=\lceil\log_2(q+1)\rceil$ and $t=4m+1$, the only low block for $q\ge76$ has $m=7$. For $m\ge8$, $2^{m-1}\ge10m+6$ starts at 128 versus 86 and persists by doubling. The $q^2$ off-pencil lines each intersect every test line away from the apex. Two such lines coincide at at most one test point. Different rows use disjoint random variables. The expected number of bad unordered pairs is at most $q^2(q^2-1)2^{-t}<1$. Conditional expectations also factor across rows with already fixed bits. Replacing an empty row by a full one only changes a constant coordinate. The selected lines have distinct nonempty private tags, the remaining $q+1-t$ lines fit into $2^m$ codes and have room for $m$ placements each. A zero code is safe. The apex separates pencil from off-pencil and the filler cannot erase a tag. Duality uses the dual plane, requiring no self-duality. Two disjoint palettes cost $2(t+m+2)=10m+6$. The finite verification covers all smaller field orders.

**Lines 40–50.** Now $t=3m+1$, $h=\lceil\log_2(q-t)\rceil$. At $81\ldots86$ the palette has 40 slots. At $87\ldots127$ it has 42. From $m=8$ on, $2^{m-1}\ge10m+13$ gives $2(t+2h+6)\le q+1$. There are $q^2$ ordinary vertices on each side. For a fixed index, incidence between the two lists is a matching since $P_i\notin g_i$. Different axes meet only at the excluded apex and different centres share only the excluded infinity line between their pencils. An ordinary line has just one potential test point per index. An ordinary point has just one potential test line per index. The point and line readings may be dependent across sides, but each side separately reads independent coordinates. Unselected code placements lie outside all test lists on their own side.

**Lines 52–59.** For three same-side vertices and $d$ distinct reads in a coordinate, unanimity costs $2^{1-d}$. The savings $3-d$ are bounded by the number of pairs sharing that read, even when all three share it. Each pair shares at most one position over the word. This gives $2^{3-2t}$ per triple. Counting both sides gives less than $2/3$, since $2^t\ge2(q+1)^3$. Two points on one selected axis cannot share a read, since their join meets infinity at $V$. The dual assertion follows by interchanging points and lines. The two pair sums are therefore bounded by $2t\binom q2 2^{-t}<t/(2q)$ and $2h\binom q2 2^{1-t}<h/q$. They sum to at most $1/4$. The probability some test colour is used on only one side is at most $2t2^{-q}<1/12$. The strict bounds suffice. Testing whole eligible lists and fixing supplementary placements in advance avoids conditioning on who receives a colour.

**Lines 61–66.** No triple collision leaves at most two unassigned vertices per ordinary word per side. Sharing one fallback colour with nonordinary vertices is safe because only nonordinary vertices on that side see the opposite singleton. Among the nonordinary vertices, the selected pencil members have a test index and the rest have distinct supplementary words. Every same-colour opposite pair is ordinary with a test colour. At most $t<q+1$ neighbours can have test colours, so there is a side-specific neighbour colour that the other vertex cannot see. This proves NL with two singletons and four additional, side-specific colours beyond $t+2h$. The integer floor follows. The last field order below 81 is 79, since $80=2^4\cdot5$.

## 3. Shared random tests and partition dimension

**`proof.md` 68–77.** Independent uniform flags have independent uniform centres. The axes also form an independent uniform sample, although they are coupled to the centres. A union bound needs only these marginal statements. After excluding repetitions and collinear triples, two joins sharing an index meet at that centre. Three joins concurrent elsewhere must have six different indices. Exposing the first five in any fixed pairing leaves at most $q+1$ choices for the sixth in the nondegenerate event. No conditioning on success of the arc conditions is necessary. A bound for failure in either geometry is
$$
2\left[\binom t2/n+\left(\binom t3+15\binom t6\right)(q+1)/n\right].
$$
There are 15 pairings per six-set. This tends uniformly to zero for $t=O(\log q)$.

**Lines 79–83.** At most $t$ exclusions from a list of $q+1$ leave the stated size. A centre on another axis is removed as an intersection of axes, and dually for axes through other centres. All eligibility lists on the same side are disjoint. A same-index point and line could only meet at the excluded centre. Thus independent marking really is proper. The empty-list probability is at most $2t\,2^{-(q+1-t)}$. On its complement each centre sees precisely its own index because joins of two centres were removed. A noncentre loses a coordinate only through an axis containing it or a join of centres containing it. Two axes and two joins lose at most $2+2\cdot2=6$ coordinates. Each remaining read is a different independent bit. The probability of weight at most one is at most $(t+1)2^{6-t}$ per noncentre. This estimate is **unconditional** for the fixed geometry. One takes the union with the empty-list event.

**Line 84.** The only possible shared read is on the line joining the two points. At most two indices can arise there, and removing shared reads from the second word still leaves at least $t-8$ fair bits. An ineligible read is a deterministic zero and conveys no further information. Union over entire eligible lists costs at most $t\binom{q+1}{2}2^{8-t}$ on one side. No assertion of pairwise independence between collision events is needed.

**Lines 85–89, the main dependence check.** Fix any ordered prefix of $j$ distinct noncentres and expose only the bits it reads. The set of exposed positions is determined by the geometry and the prefix. For each history of positive probability with agreement, the common target word is fixed. At most $jt(q+1)$ choices for the next point lie on the previous read lines. Outside them a candidate needs at least $t-6$ independent fresh matches. Inside them it still needs at least $t-6-2j$, using the pair bound with every previous point. An incompatible deterministic coordinate gives probability zero. Summing over **candidates**, without multiplying their probabilities, gives
$$
B=2^{6-t}\left(n+ut(q+1)2^{2u}\right).
$$
More explicitly, if $Z_j$ counts agreeing ordered $j$-tuples, multiplying each conditional sum by the indicator of prefix agreement and taking expectations gives $E Z_{j+1}\le B E Z_j$. This works even when different extensions reuse bits. Since $E Z_1\le n$ and $ut(q+1)2^{2u}/n=q^{-1+o(1)}$, eventually $E Z_{u+1}\le n(2^{7-t}n)^u\le2^{L-2u^2-2u}\le 2^{-2u}$. A bucket of size $u+1$ creates an ordered tuple, so this bounds its probability of occurrence anywhere on the side.

**Lines 91–93.** The two union bounds for points and lines use dual statements of exactly the same hypotheses. Centres have distinct singleton words and do not collide with noncentres. The dual applies to the axes. The $u$ new symbols on each side can therefore be reused independently in each word bucket. These assignments preserve every test word. Marked vertices of the same side and index were separated before the assignments. A marked vertex is neither a centre nor an axis and has at most one marked neighbour per index. It must see some fresh symbol since $q+1>t$. The fresh palettes distinguish the opposite sides. In total $t+2u=\lceil L\rceil+4\lceil\sqrt{L/2}\rceil+9$.

### A numerical check of “sufficiently large”

Here is an independent sufficient threshold, with no claim of optimality. Let $r=\lfloor\log_2 q\rfloor\ge40$. Then $2r<L<2r+2$, $\sqrt r<u\le\lceil\sqrt{r+1}\rceil\le r/4$, and $t\le3r$. The geometry failure bound is at most
$$
2\left[(3r)^2/2+(3r)^3/6+(3r)^6/48\right]2^{-r}<1/8.
$$
The empty-list bound is at most $6r2^{-r}<1/100$, using $q+1-t\ge r$. The extra term relative to $n$ in $B$ is at most $(3r^2/4)2^{-r/2}<1$. Each envelope decreases from $r=40$, by the ratios of successive terms. The other three failure probabilities **combined over both sides** are bounded by
$$
   \left[(t+1)/4+t/2+2\right]4^{-u}
   \le (9/4)(u^2+1)4^{-u}<1/100
$$
for $u\ge7$. Thus $q\ge2^{40}$ suffices. `estimates.py` checks the base inequalities, ratios and sample integer roundings. The field half-bound uses the separate two-pencil proof and has no dependence on this threshold.

**Line 95.** For an unrestricted resolving partition, fix a side and an own cell. Its coordinate is always 0, even if there is a neighbour in the same cell. Each other coordinate is drawn from at most two values, because whether a same-side representative exists is fixed for that cell. Thus $n\le k2^{k-1}$. The constructed locating colouring is a resolving partition, so the optimum $k$ is $O(\log q)$. Taking logarithms now gives $k\ge L+1-\log_2 k=2\log_2 q-O(\log\log q)$. Together with the upper bound this proves the claimed answer for **every** sequence of planes with orders tending to infinity, including non-field planes. It requires neither a new lower estimate for unrestricted partitions nor any inference from the old upper coefficient 4.

## 4. Large-colour counting

**`proof.md` 97–114.** For $x$ points the first two incidence moments are $(q+1)x$ and $(q+1)x+x(x-1)=x(q+x)$. Cauchy–Schwarz on the support gives (3) for $x>0$, with $x=0$ immediate. The numerator in the miss estimate is exactly $n(q+x)-(q+1)^2x=q(n-x)$. For $x\ge32q$ this gives fewer than $n/33$ misses. The threshold is side-specific. Exchanging the sides to get $a\ge b$ does not require an automorphism of the plane. The number of nonlarge vertices on each side is at most $32kq$.

**Lines 116–119.** Write $T=2^{k-2}<n$. For $3\le a\le7$ at most $7n/33$ lines have any miss. Requiring all $a$ hits leaves $k-1-a$ free entries per large line colour, or zero possible words if its own colour is required. The ratio to $T$ is at most $2a/2^a\le3/4$.

For $a\ge8$ the tangent to $(1-2s)^4$ at zero is $1-8s$. Use $s=j/a$. Summing the nonnegative fourth power over **all** $2^{k-1}$ words omitting the own colour upper-bounds the sum on any one same-side class by injectivity. For $a$ independent symmetric signs the unnormalised fourth moment is $a+6\binom a2=3a^2-2a$. A forced missing own colour fixes one sign. Negating all signs bijects the two conditioned spaces while preserving the fourth power, so the mean is unchanged. Free bits outside the $a$ indices only repeat each value equally. Hence the fourth-power sum divided by $T$ is at most $6b/a^2\le6/a\le3/4$. Summing the linear term over even the nonlarge lines costs at most $8n/33$. This check uses no randomness assumption on the actual signature family.

**Lines 121–125.** Subtracting $8n/33<n/4$ gives $n\le T+(128/3)kq$ in the preceding cases. If $b=0$ all lines are nonlarge. If $b=1$ the large class has size at most $T$ by complement pairing. The only case left is $a=b=2$. Assume failure of (1), so $32kq<(n-T)/2$. A single large class on either side has size at most $T/2+2n/33$, counting its words with both hits plus all exceptions. Its partner has size at least
$$
 n-32kq-T/2-2n/33 > (1/2-2/33)n>n/3.
$$
This substitution uses the alleged failure and avoids assuming either class is already balanced. Every large colour now misses at most $2q$ by (3). Counting the two classes on one side together yields $n\le T+32kq+4q$, impossible. This verifies $n\le 2^{k-2}+64kq$ without a large-order restriction.

**Lines 127–131.** Under $n>5000kq$ and $T<n$, $32/5000+3/4+8/33<1$ rules out $a\ge3$. Neither side can have zero large classes. If $(a,b)=(2,1)$, the class of size at least $n-32kq$ cannot fit into $T/2+2n/33$. With one or two large classes per side each exceeds $n/3$, also in the two-class case because $1-32/5000-1/2-2/33>1/3$. For an extra specified nonlarge colour, requiring it and all large opposite colours gives $a2^{k-2-a}=T/2$ for $a=1,2$, with conflicts contributing zero. Including exceptions gives $H\le n/2+36kq<n$. Solving (3) gives $x\le qH/((q+1)^2-H)\le qH/(n-H)$, hence the claimed bound on each nonlarge class. The large classes together have at most $T+4q$ vertices. This proves (2). If $T\ge n$ both inequalities were immediate.

For the optimum, §2 gives $k=O(\log q)$ for arbitrary planes. Accordingly $\log_2(1-64kq/n)=-O((\log q)/q)$ for large $q$. The refinement contributes an error beyond $kq+4q$ of $144k^2q^2/(n-72kq)=O(\log^2 q)$, absorbed by $O(q)$. There is no circular use of the lower bound.

## 5. Small exclusions and exact orders

**`proof.md` 133–144.** When every colour is mixed, the two original families for one own colour are disjoint, and each is intersecting. Their increasing closures remain intersecting individually and so each has density at most $1/2$. The closures may overlap. The induction on increasing events gives intersection density at least $pr$ because the conditional means change in the same direction. Thus the union covers the original disjoint families with density at most $p+r-pr\le3/4$. Dividing the sum over the $k$ colours by two yields (4).

With $s$ point-only colours, each such class fits $2^{k-s-1}$ points. At most $k-s$ other classes have points and those mixed classes fit $2^{k-s-2}$ each. This gives $(k+s)2^{k-s-2}$, decreasing in $s$, and $(k+1)2^{k-3}\le3k2^{k-4}$ for $k\ge3$. The zero-symbol boundary has zero capacity. Interchanging the roles handles line-only classes. The five listed $(q,k)$ have $n=13,31,73,91,183$ versus capacities $12,30,72,72,168$.

**Lines 146–169.** Summing the consecutive-factor inequality on the support gives
$$
 j(j+1)H\ge (2j+1)(q+1)x-x(q+x)=2j(q+1)x-x(x-1).
$$
Ceilings are required. Each hit contributes one entry to an opposite signature, with no multiplicity for extra neighbours of that colour. In the all-mixed case the global upper sum takes $2n$ entries from $k$ separate copies of the $(k-1)$-symbol list. An identical subset may appear in different copies. My integer histogram minimisation uses possible multiplicities $h_d$ with $\sum d h_d=(q+1)x$, $\sum\binom d2h_d=\binom x2$, minimising $\sum h_d$ for $1\le d\le q+1$. It reproduced every entry of both printed $f$-rows, as did direct evaluation of (5). Realisability of every histogram is unnecessary.

| $q,k$ | Unique sorted minimiser on one side | Minimum | Combined upper | Minimum gap with the two sides coupled |
|---|---|---:|---:|---:|
| 4, 5 | 1,1,6,6,7 | 57 | 114 | 1 |
| 7, 6 | 1,1,9,15,15,16 | 188 | 366 | 10 |

The coupled column is an additional test. I minimised $\sum_i[f(x_i)+f(y_i)-W_{k-1}(x_i+y_i)]$ over ordered positive pairs of sizes, each size at most $2^{k-2}$, keeping both partial sums. A locating all-mixed assignment requires this sum to be nonpositive. At 4, even the weaker global argument in the directory suffices. Equality forces three large colours on each side, hence an overlap on at least one of the five labels. That label needs at least 12 different signatures, while all signatures at equality have size at least two and just $6+4+1=11$ are available.

**Lines 171–178.** Two point-only colours at 4 yield capacity 14. One pure colour of each kind yields 20. Up to duality a single point-only colour leaves caps $(8,4,4,4,4)$ on points and $(8,8,8,8)$ on lines. For the latter the own colour alone is unavailable, so the list uses four symbols. I obtain both displayed difference lists and minima 13 and $-9$. Their sum 4 contradicts the total weight comparison. No cross-side signature uniqueness was assumed in this case.

**Lines 180–184.** At 7 one pure colour yields capacity $7\cdot8=56<57$. The maxima for $j=1,2$ alone equal the full $f$-row on $1\ldots16$. Both linear inequalities hold at every entry, including 8 and 9. With at most three indices at least 9 the first gives 186. With at least four the second gives $373/2$, hence at least 187. Thus either argument beats $366$ after adding the contributions from the two sides. In particular the shorter argument needs no profile minimisation.

**Line 186.** I used the cyclic plane with blocks $i+\{0,1,3\}\pmod7$, checked an explicit isomorphism to the affine model, and retained all colour names. The 16,384 assignments of four labels to seven points extend to 719,052 proper assignments, of which 12 use two labels, 8,400 use three and 710,640 use four. Direct class minima in the Floyd–Warshall matrix resolve none of them. I also used $i+\{0,1,3,9\}\pmod{13}$ at order 3, checking isomorphism again. Of $4^{13}$ point assignments, 19,512,640 have a legal colour for every line. None extends with distinct same-side line signatures. The pruning is necessary for locating by §1, and the capacity proof independently excludes this case.

Combining these checks with NL witnesses gives the following direct test of the extra $q+1$ assertion.

| $q$ | $\chi_L=\chi_{NL}$ | $q+1$ | Outcome |
|---:|---:|---:|---|
| 2 | 5 | 3 | fails |
| 3 | 5 | 4 | fails |
| 4 | 6 | 5 | fails |
| 5 | 6 | 6 | holds |
| 7 | 7 | 8 | holds |

## 6. Weighted exclusion and independent optimisation

**`proof.md` 188–197.** Sort point sizes decreasingly and attach the decreasing weights to those symbols. Nonnegativity permits (5) to be multiplied by each weight. Distinct line signatures for any one own colour suffice. For $i<j$, the bijection on subsets omitting $i$ that replaces $j$ by $i$ when present never decreases weight. Consequently the $r$-th largest value after deleting $j$ dominates the $r$-th after deleting $i$. For $A\ge B$, $U_j(A)-U_j(B)\ge U_i(A)-U_i(B)$. Assigning the larger count to $j$ maximises the upper bound. Applying swaps yields reverse rank, including ties and zeros. Sorting anew on the other side gives two scalar inequalities whose sum is $D(x)+D(y)\le0$. It does not require a single permutation to optimise both inequalities simultaneously.

**Lines 199–203.** With $r$ ranks in the tail, the current rank is $i=k-r+1$, so $U_r$ is the correct deletion. Either the maximum is below $b$, or the next size is exactly $b$ and the remainder is still capped at $b$. At $b=0$ the first branch is impossible and the second allows zero, as required. Balancing the mass gives the minimum square sum for a fixed number of slots by transferring one unit across any gap of at least two. The affine lower expressions agree with the balanced sum at $j=\lfloor M/b\rfloor$. At $x>0$, the $q+1$ constraint forces $b\ge x$ because $2(q+1)^2-x+1\ge(q+1)(q+2)$ for $x\le n$. Thus the maximising $j$ is within the tested range or zero, which is automatic. The zero-size contribution vanishes.

**Independent test.** `columns.cpp` transposes the size diagram. For column $s$ let $h_s=\#\{i:z_i\ge s\}$. Nonincreasing heights of total area $n$ are equivalent to the sorted profiles, with zero ranks allowed. Writing $v_{i,s}$ for the $s$-th largest subset weight after deleting $k+1-i$, a column of height $h$ costs
$$
\sum_{i=1}^h \big[w_i(f(s)-f(s-1))-v_{i,s}\big].
$$
I computed these from (5) and explicit subset masks, optimised by area and preceding height, and reconstructed a minimiser for each row. I checked the original objective on each reconstructed diagram. All 23 positive gaps match `checks.log` 40–62. The smallest is 6 at 17. The nonbinary rows give 32,314 at 27 and 10,400 at 37. At 11 the stated weight list gives 13, while the monotone mutation gives $-6$. See [all minima and attaining profiles](columns.log) and [the changed weight](changed-weight.log).

## 7. What the submitted checkers actually establish

I read the executable checks, their data formats, the Lean modules and generators, and the optional search code. I also compared all 71 entries of `plane-locating.zip` against the working files. The archived files match. The two search programs do not enter the proof. I did not require a replay of the heuristic search history.

### Standalone checks

| Location | Check and review |
|---|---|
| `proof.md` 205–209, `check.py` 10–42 | The first divisor of an integer above one is prime. Stripping its powers is an exact prime-power test. Digits are constant-first. Subtraction in descending degree reduces the product modulo $X^d+f$. A high coefficient left in the buffer is never used again. Every nonzero residue must multiply to 1 with some other residue. The quotient is commutative, so this is sufficient. |
| `check.py` 44–69 | Point representatives and covectors match §7, including signs and both infinity conventions. Scaling by the inverse of the first nonzero coordinate normalises representatives. Checking both cardinalities catches duplicates. The two free coordinates in a kernel cannot both vanish. Their $q+1$ projective choices give one solution each after solving the pivot equation. Both adjacency directions are populated, with distinct degree $q+1$ checked. |
| `check.py` 71–106 | Checks exact lengths, full colour range, properness and global injectivity of own colour plus neighbour set, including opposite sides. No check of graph distances is required for this implication. Default mode checks order, coverage and the requested targets including the floor above 22. Named-file mode checks the vector under its header alone. The exact table endpoints are linked by `audit.py`. |
| `small.py` 6–49 | The 7 nonzero binary triples and dot-zero normals give the Fano incidence relation. The growing BFS list processes discovered vertices. First-use colour renaming loses no solution, backtracking restores unassigned entries, and omitting assigned neighbour colours preserves all proper branches. A repeated prefix code cannot be repaired at a completed assignment. Unused coordinates are constant. The stored zero is the number of solutions. |
| `small.py` 51–93 | Evaluates (5) with integer ceilings. Enumerates sorted sizes with repetitions, obtains all minima, and takes the global largest entries. Omitting the empty subset cannot change these top sums. At equality it pairs the smallest sizes with the largest opposite sizes. If any pairing kept all pair sums at most the limit, reversing the orders would too, by swapping concordant pairs. The unique profiles here also give the simple overlap argument. Lines 85–92 cover both pure minima. |
| `small.py` 95–117, `certificates/small.json` | Requires the exact eight keys and checks the pure-capacity tests and the five easy capacities, or the two detailed tables, or the Fano count. The stored objects contain the minima, optimisers, total maxima and relevant pure gaps. They do **not** store every printed $f$ or $f-W$ entry. Lines 65–69 test the linear inequalities with the full maximum over $j$. The assertion that $j=1,2$ suffice is covered separately by `Count.lean` and my `lower.py`. I compared the auxiliary lists to `proof.md` 159–160, 178 directly. |
| `rank.cpp` 14–55 | The square-sum comparison is with $(q+1)x+x(x-1)$ as required. Subset expansion starts with zero and preserves multiplicities. Deleting zero-based index `r` and multiplying by `w[k-1-r]` implements reverse pairing. The cap row is inclusive, the sum-zero base exists at every cap, and each destination entry is overwritten before reuse. The infinity value never has a cost added. The last entry is exactly the requested state. |
| `rank.cpp` 56–75 | Enforces ranges, nonincreasing nonnegative weights and positive final value for each nonempty row. In the allowed range $n\le6321$, cap $\le2048$, array indices are below 13 million and products such as $x(x-1)$ fit signed 32-bit arithmetic. Squaring the mass and accumulated costs use signed 64-bit arithmetic. The absolute cost of a reachable profile is at most $13\cdot10^5\cdot6321$, well below $2^{55}$. Coverage is supplied by the log comparison. |
| `mutate.py` 7–48 | Requires rejection and a diagnostic. The collision test by itself stops at the first reported error, so I separately checked the actual change, point index 0 from 4 to 3 at 7. It preserves **all** edges and creates collision groups $(57,70),(64,95),(85,109)$ in zero-based combined numbering. The other mutations create an improper edge, use $X^3+1$ over $\mathbb F_2$ with root 1, increase the stored minimum, and drop the fourth unit weight. The weight remains monotone, and the optimum really loses positivity. |
| `verify.sh` 2–10, `audit.py` 6–37 | The pipeline propagates failures, rebuilds the exact checker and refreshes the log. The comparison checks unique orders, equal upper and lower domains of size 31, valid intervals, exact values at five orders and equality to the parsed table. It rejects the changed 7 entry. This is a consistency check on a fresh log. My independent sieve and table comparison also enforce the exact set of prime powers. |

The optional `search/find.cpp` updates local colour counts and collision penalties while annealing. `search/dual.cpp` uses floating-point profile costs to propose weights. Neither success reports nor failure to find a better solution were used as an exclusion.

### Formal checks

I reviewed `lean/faithfulness.md` against the actual definitions and conclusions. The sources implement the following chain.

* `Code.lean` 21–82 chooses a collision for each hypothetical bad table. The saved exceptional position depends only on the recorded pair. All other overwritten bits can be read from the second row. Reading the overwritten positions recovers the extra word. The injection contradicts $2|X|^2<2^t$ after cancelling the positive number of tables.
* `Pencil.lean` 7–49 uses $y+b=xm$, equivalent under intercept negation to the paper's convention. The exceptional incidences, symmetry and one-meeting lemma agree with that equation. Lines 51–140 ensure tag uniqueness, the apex test, row recovery and supplementary code recovery. `Large.lean` 7–66 defines adjacency and NL, uses a filler and the two disjoint copies, and permits embedding a palette into a larger one. Lines 68–127 check rounding, cardinality, empty-row replacement, and the $10m+6$ and $q$ bounds for **fields** of size at least 76.
* `Small.lean` 8–37 proves the neighbourhood lists and vertex enumeration exhaustive. Lines 39–90 use strict increase after sorting packed natural keys. Equal signatures imply equal packed keys, which is the only direction needed. `export.py` 7–62 reindexes the intercept by additive inverse. I checked the nine `Q*.lean` modules for $2,3,4,5,7,8,9,11,13$. Prime orders use `ZMod`. For 4, 8 and 9 the field axioms and cardinality are checked on the tables. The certificate obligations use `decide +kernel`.
* `Count.lean` 12–108 derives the two moments from the abstract order-seven design, proves the two support inequalities, sums hits, and proves the 186 lower budget. `Exclusion.lean` 7–80 injects the same-side words and their complements disjointly into a powerset and forces all six labels on both sides. Lines 82–114 bound the sum of positive excesses over 2 by 138, giving $2\cdot114+138=366$. `Geometry.lean` 6–72 supplies the design via the degree and all affine and ideal join cases.
* `Exact.lean` 8–48 defines class distances by the explicit $0,1,2,3$ formula, with 4 for an unused slot. The correspondence to actual graph distances is a short external argument, verified in §2 and by BFS on all certificates. Lines 52–98 specialise the exclusion to every field of size seven and join it to the `ZMod 7` witness. Dropping unused slots and embedding fewer colours into six slots justify interpreting this as equality of both minima. `Mutation.lean` 4–9 rejects the corrupted horizontal incidence.

The [kernel replay](kernel.log) has the stated three axioms only for the printed theorems. The generated witness modules matched byte for byte. This covers neither the general weighted exclusions nor the stronger pencil and shared-flag arguments nor the arbitrary-plane lower estimate. The partial scope is accurately stated in `README.md` 73. The standalone and formal replays are distinct from the independent tests.

## 8. Independent code, coverage and reproduction

From the submitted directory run [`audit-astra/run.sh`](run.sh) for the independent suite. It uses Python 3.10+ with assertions enabled and g++ supporting C++17 and 128-bit integers. It builds in a disposable directory here, writes logs here, and uses up to four single-threaded jobs. I repeated the independent suite in a clean copy. All its logs matched byte for byte. Scanning the incidences of the larger planes took most of the runtime. No network, imported field package, SAT solver or Lean installation is required for this suite.

| Independent test | What it actually checks |
|---|---|
| [witnesses.py](witnesses.py) · [log](witnesses.log) | Sieve of prime powers through 80, header and table correspondence, all 31 vectors. For extensions, form regular multiplication matrices using the companion transformation and exhaust the field laws. Build affine blocks, verify both two-step cover properties, test properness and global signature uniqueness, then run multisource BFS for every colour. Compare every distance with the §1 formula and test all distance vectors globally. Totals are 103,850 vertices and 3,064,110 incidences. |
| [cyclic.cpp](cyclic.cpp) · [log](cyclic.log) · [lower.py](lower.py) · [log](lower.log) | Labelled searches at 2 and 3, incidence isomorphisms, moment histograms, profile and subset budgets, mixed coupled optima, all pure-count pairs and the complete lower-table comparison. |
| [columns.cpp](columns.cpp) · [log](columns.log) | All 23 weighted minima via conjugate partitions. Each line gives $q,k,\min D$ followed by a sorted minimiser. The recorded gaps are consulted only after computing the results. |
| [estimates.py](estimates.py) · [log](estimates.log) | Exact arithmetic on pencil thresholds and union bounds at every integer from 76 to one million and around power jumps through 1024 bits. Both fourth moments and the tangent inequality through $a=512$. Checks of the uniform flag envelopes and 6,027 large-order tuple estimates. |
| [planes.cpp](planes.cpp) · [coverage](coverage.log) | Constructs actual single- and paired-pencil colourings and verifies every edge and final signature. Trials cover every prime power from 76 through 1024 and ten additional models. The single construction passed on 178 graphs and the paired one on the 177 with $q\ge81$. The two passes examined 46,774,865,582 and 46,774,359,902 incidences respectively. |
| [flags.cpp](flags.cpp) · [log](flags.log) | At the trial-divided prime $1{,}099{,}511{,}627{,}791$, $u=7,t=104$. Checks the required flags in both copies of the geometry, including all 27,588,756 ordered pairs of index-disjoint chords per side. This test constructs the geometry only. |
| [marking.cpp](marking.cpp) · [log](marking.log) | Checks eligibility, random marking, word separation, bucket sizes, final properness and all signatures in 24 smaller examples. These runs retain no three collinear centres or concurrent axes and **relax** the external three-join condition and its dual. Maximum missing coordinates ranged from 14 to 21. The six-bit estimate is inapplicable in these runs. All final colourings passed direct verification. |

**Additional planes.** The pencil program generates field arithmetic using a full multiplicative orbit. For odd square orders $q=r^2$ it also tries the affine blocks $y=A_m(x)+b$, where $A_m(x)=mx$ for zero or square $m$ and $A_m(x)=mx^r$ otherwise. For these models it verifies every pair of distinct slopes has a permutation difference $A_m-A_{m'}$. Hence two lines of different finite slopes meet once, and completing the parallel classes with ideal points, verticals and the infinity line gives a plane. Indeed each pair of lines then meets once and degree counting gives the dual property. A failed Pappus configuration in each extra plane gives a concrete check against accidentally testing field planes again. For example, at 81 the triples of points numbered $(21,43,6)$, $(89,97,134)$ on two verticals give noncollinear cross intersections $(1439,6571,5394)$. Numbering uses $qx+y$ and then the ideal directions. The four logs contain these witnesses and the number of sampling attempts for each construction, with zero for an inapplicable construction. See [76–512](planes.log), [513–765](planes2.log), [766–908](planes3.log), [909–1024](planes4.log) and [coverage.py](coverage.py).

**Large flag test.** The code uses affine centres and a nonvertical axis $y=ax-b$ through each, represented by dual coordinates $(a,b)$. It checks distinct first coordinates and no three collinear in each list. On every chord it computes the intersections with all chords on disjoint index pairs. Repeated affine positions or two parallel partners would violate general position. Sorting the positions and checking parallel partners also tests concurrency at infinity. No graph of this enormous order was materialised. The uniform probability argument supplies the full theorem.

**Optional submitted-code replay.** [replay.sh](replay.sh) copies the supplied checks and inputs to a temporary subdirectory here. It reruns `verify.sh`, compares `checks.log` byte for byte, regenerates the nine Lean modules and checks the axiom log against `lean/build.log`. It uses the existing Lean 4.33.1 installation and prebuilt Mathlib in the environment described by the submission. The launcher in the temporary copy uses an 8,000,000 KiB virtual-memory limit and a 32,768 KiB Lean thread stack. With the lower memory limit alone Lean initially failed to create a thread. The smaller stack allowed the full build without changing any Lean theorem or proof. See the [standalone output](standalone.log), [kernel output](kernel.log) and [interface probes](replay.log).

**Conclusion.** The finite witnesses and both pencil arguments cover the claimed field orders. The asymptotic argument applies uniformly to projective planes regardless of coordinatisation. The formalisation covers its stated subset. The remaining mathematical arguments withstand the checks above.

