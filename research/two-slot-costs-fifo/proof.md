# The exact FIFO region for two weighted slots

For deterministic online caching with a cheap slot of cost 1 and an expensive slot of cost $`w\ge1`$, FIFO is optimal exactly on $`[1,3]`$. Moreover, the rule $`P`$ repeating **cheap, cheap, expensive, cheap, expensive** on misses has competitive ratio exactly $`1+2w/3`$ for $`w\ge3`$.

[Epstein and van Stee, §4](https://math.haifa.ac.il/lea/calcache.pdf#page=12) proposed the boundary and asked about a possible return to optimality. The FIFO formula and optimality through 2.2 are due to Epstein, Imreh and van Stee. Epstein and van Stee reached 2.97 inclusive. We use their missing-page construction and simultaneous offline comparisons. We give a self-contained verification, including the older range. See [prior work](PRIOR_WORK.md) for the connection between $`P`$ and BALANCE.

The [four-phase proof](four-phase.md) uses the same lower-bound argument with another table. It is independent of the proof that FIFO loses above 3.

## Model and qualifications

Pages come from a uniform universe of at least three names. A configuration is an ordered pair of distinct pages, cheap first. A miss replaces one page by the incoming page at the slot cost. A hit leaves the pair unchanged. Memory can be arbitrary and may change on hits. No bypass or free movement between slots is allowed. FIFO evicts the older page. Each incoming page becomes the newest, so FIFO alternates slots on misses, starting with either slot. Both FIFO and $`P`$ leave their phase unchanged on hits.

For fixed starts and weight, $`r\ge0`$ is admissible if some finite $`K`$ satisfies
```math
                    A(X)\le r\,\mathrm{OPT}(X)+K
```
for every finite request list $`X`$. Equivalently this holds against every legal offline run, since the minimum is attained by one of finitely many choices. The competitive ratio is the infimum of admissible factors, taken as infinite if none exist. A strict improvement over an attained FIFO ratio is equivalent to having some admissible factor strictly below it.

### Deferred service

For pairs $`p,q`$, put
```math
 d(p,q)=[p_0\ne q_0]+w[p_1\ne q_1].
```
This weighted Hamming distance satisfies the triangle inequality and is at most $`1+w`$. Use $`q`$ for a simulated run and $`p`$ for its follower. Traverse the whole original list, allowing the follower to omit an arbitrary subsequence of requests. At a step, first update $`q`$ to $`q'`$ at cost $`b`$. This increases the distance by at most $`b`$. On a deleted request or a follower hit, do nothing else. On a retained follower miss, move the slot corresponding to one holding the request in $`q'`$. This is legal and decreases the distance by exactly the cost $`a`$ of that follower move. Thus
```math
              a+d(p',q')\le b+d(p,q).
```
Summation gives follower cost at most simulated cost plus the initial distance. With equal starts, OPT cannot increase on deletion. With the full list, any prescribed offline start can follow any other with overhead at most $`1+w`$, independently of length. Thus we can use a different offline start even for each input, adjusting the competitive additive constant by at most $`r(1+w)`$.

The argument also covers paid extra moves in the server formulation. Simulate up to the instant of service, take the follower action then, and charge subsequent paid changes by the triangle inequality. The simulation of a deterministic online rule can be maintained online. Therefore lower bounds for lazy rules apply also to such rules, and offline extra moves cannot improve the benchmark. Empty slots can be represented by distinct dummy pages that never occur in the input when loads are charged. Free initialization of a bounded number of slots changes only a bounded initial cost. For FIFO with an initially empty queue, filling empty slots first is the same as starting with dummy pages ordered accordingly.

More explicitly, from an empty start the lower bound follows by having a full online cache follow the empty one with dummy pages, at cost at most $`1+w`$ extra. The two offline benchmarks also differ by at most $`1+w`$ by the same argument. For an upper bound one may fill both slots at the first two distinct arrivals, then start the rule on this full pair. This costs at most $`1+w`$ before the restart. The bound for the suffix holds against any offline pair at restart. If only one page appears the cost stays bounded. For FIFO the arrival order supplies the initial queue order.

For either periodic rule, delete exactly its hits on $`X`$. By induction the retained requests see identical pairs and phases and have the same online cost. The deletion inequality just proved shows it would suffice to check miss sequences. Our upper checks in fact include hits directly.

## Bounds and proof plan

Write $`F(w)=3(1+w)/4`$ and $`G(w)=1+2w/3`$. The finite certificates establish the following statements. A lower bound rules out every smaller admissible factor. An upper bound exhibits the displayed admissible factor.

| ID | Direction | Algorithm | Weights | Factor | Rows or phases | Checks |
|---|---|---|---|---|---:|---:|
| L | lower | every deterministic rule | $`[1,5/3]`$ | 2 | 6 | 32 |
| B | lower | every deterministic rule | $`[5/3,3]`$ | $`F`$ | 25 | 106 |
| C | lower | FIFO | $`[3,\infty)`$ | $`F`$ | 6 | 6 |
| A | upper | FIFO | $`[1,5/3]`$ | 2 | 2 | 320 |
| D | upper | FIFO | $`[5/3,\infty)`$ | $`F`$ | 2 | 320 |
| E | upper | $`P`$ | $`[3,\infty)`$ | $`G`$ | 5 | 800 |
| T | lower | $`P`$ | $`[3,\infty)`$ | $`G`$ | 5 | 5 |

Checks in lower rows count successor entries needing a predecessor. In upper rows they count concrete one-step comparisons. The seven arrays in [certificate.json](checks/certificate.json) occur in table order. [check.py](checks/check.py) is the standalone exact verifier. Below we specify the entire finite predicate and prove why it suffices.

## One inequality, two columns

Let $`a(w),b(w)`$ be online and comparison charges for one step, each $`0,1`$ or $`w`$. For the row's factor $`r(w)`$ put
```math
 D(w)=
 \begin{cases}
 r(w)b(w)-a(w)&\text{lower},\\
 a(w)-r(w)b(w)&\text{upper}.
 \end{cases}
```
Each certificate entry is $`[x,y,u,v]`$, with labels $`x,y`$ described below and nonnegative integer potentials $`u,v`$ in units of $`1/12`$. For every comparison used, verify
```math
 (u_{\rm old}-u_{\rm new},v_{\rm old}-v_{\rm new})
               \ \ge\ 12\,\mathcal C(D)
\qquad\text{(1)}
```
componentwise. Crucially, the **same** transition must pass both tests.

* For a bounded interval $`[l,h]`$, take $`\mathcal C(D)=(D(l),D(h))`$. Interpolate the two potential values linearly, dividing by 12, to give $`\Phi(w)`$. In L and A, $`D`$ is affine. In B it is convex since its quadratic coefficient is either zero or $`3/4`$. It lies below its endpoint chord because $`(w-l)(w-h)\le0`$.
* On $`[l,\infty)`$ take $`\mathcal C(D)=(D(l),D'(l))`$ and $`\Phi(w)=(u+(w-l)v)/12`$. In C and T the comparison never pays $`w`$, so $`D`$ is affine. In D and E it is concave. Its difference from its tangent is $`-r'(l)b'(l)(w-l)^2\le0`$.

In each case (1) implies $`D(w)\le\Phi_{\rm old}(w)-\Phi_{\rm new}(w)`$ with $`\Phi\ge0`$. For example, in E the two columns of $`12a`$ for a cheap and an expensive move are respectively $`(12,0)`$ and $`(36,12)`$. Those of $`12Gb`$ are $`(36,8)`$ and $`(108,60)`$. This tangent comparison is valid on the entire right ray. No sampling or rounding is involved.

## Lower certificates

Name the three physical pages by their current roles in the online cache, 0 cheap, 1 expensive, 2 absent. Always request 2. Initially take the two online pages and any third page. Each online decision swaps the labels of the absent page and the evicted page. For any fixed deterministic rule this specifies an actual finite input of any desired length $`n`$, and its cost is at least $`n`$.

A graph row has form $`[V,j_0,j_1]`$. Its nonempty list $`V`$ contains entries with distinct labels $`x,y\in\{0,1,2\}`$, meaning the offline cheap and expensive pages. Row and slot indices start at zero. For L and B, begin at row zero and allow both online actions in every row. For C and T the row index modulo the period gives the phase. Only the indicated action is allowed. The next index must advance the phase by one modulo that period. Begin C in row zero or one according to FIFO's first action and T in row zero. Unused indices are encoded by $`-1`$.

Here is the full local obligation. For every row and allowed online action $`i`$, $`j_i`$ must index a row. **For every entry in that successor row**, find some entry in the old row with a legal service of page 2 reaching the given successor and satisfying (1). If either old label is 2, service is a hit. Otherwise replace either label by 2 and pay its slot cost. In C and T only cheap replacements are permitted. To test the successor, exchange labels $`2`$ and $`i`$ in the resulting pair. This gives exactly the new coordinates because the online action placed the page formerly labelled 2 in slot $`i`$.

Follow the graph forward using the actual online actions. At the last row choose any entry. Apply the local obligations **backwards**, one step at a time. The intermediate labels refer to the same physical pages from either step, so this gives one legal offline path on the entire input. No consistency between choices on different inputs or at different horizons is required. Every selected move is legal for every weight in the interval. Search-time pruning therefore needs no claim about preserving minimum offline costs.

Summing gives $`r\,b_{\rm total}-A\le M`$, where $`M`$ is at most the largest initial potential. Hence from a fixed offline start,
```math
                   r\,\mathrm{OPT}\le A+M+r(1+w).
```
If $`0\le z<r`$ were admissible with constant $`K`$, substitution would give
```math
              (r-z)A\le z\bigl(M+r(1+w)\bigr)+rK.
```
This contradicts $`A\ge n`$ for unbounded $`n`$. This argument does not assume OPT tends to infinity.

For intuition, the two single-entry cycles C and T just keep the comparison's expensive page fixed. In T the offline pair of labels runs through $`(1,2),(1,0),(0,2),(0,1),(0,1)`$ and returns to the first pair. The comparator pays three cheap misses while $`P`$ pays $`3+2w`$. In C six steps cost $`3+3w`$ online and four cheap moves offline. The labels can recur without a return of every physical page to its original slot. The relabelling proof is why repetition works.

## Upper certificates

In each phase store an entry for each ordered offline pair of labels. A label is 0 or 1 for the matching online slot and 2 for any outside page. Equal inside labels are impossible. The pair $`(2,2)`$ denotes two **distinct** outside pages. There are seven possibilities.

The transition check uses actual page names. Fix online pair $`(0,1)`$, enumerate all 20 ordered distinct offline pairs from $`\{0,1,2,3,4\}`$, and try each of the five requests. Serve online according to the phase, advancing only on a miss. For each legal offline service, compare both potentials using (1), computing the labels anew by equality against the updated online pair. Per phase this gives $`20(2+3\cdot2)=160`$ comparisons, since two pages hit offline and three miss with two choices. In particular the check tries either outside page as a hit and a fresh page as a miss even when both offline labels are 2.

Any actual step mentions at most five distinct names. Inject them into the five test names, sending the online pair to $`(0,1)`$. This preserves equality, hits, legal replacements, phase, charges and both labels before and after the step. All real steps are thus covered. A different injection can be used at each step because the shared potential depends only on phase and labels. Summation against any offline run yields $`A-r\,b_{\rm total}\le M`$ with $`M`$ bounded by the maximum potential in the initial phase. Taking a minimum-cost run proves admissibility.

## Conclusion

L, B, C, A and D give the exact FIFO ratio $`\max\{2,F(w)\}`$ and its optimality through 3. E and T give the exact ratio $`G(w)`$ for the particular rule $`P`$ on $`[3,\infty)`$. Since
```math
                       F(w)-G(w)=(w-3)/12,
```
FIFO loses at every weight above 3. There is no later optimal interval. At 3 both rules are optimal with ratio 3. The losing set is $`(3,\infty)`$ and has infimum 3. The [four-phase result](four-phase.md) extends the determination of the optimum through $`18/5`$. The optimum for $`w>18/5`$ remains undetermined here.
