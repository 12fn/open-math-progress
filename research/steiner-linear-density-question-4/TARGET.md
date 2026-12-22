## 2. Determine the linear Steiner sequencing density

**Target.** For $v\equiv1,3\pmod6$, maximize $\ell$ over Steiner triple systems and **linear** orders of their points such that every block at positions $`i<j<k`$ has $k-i\ge\ell$. Call this $L(v)$. Prove existence and determine the exact value of $\lim L(v)/v$ along all admissible orders, or prove nonexistence.

**Source.** [Blackburn and Etzion, Question 4, p. 36](https://arxiv.org/pdf/2001.09103#page=36), “What is $\lim_{n\to\infty} L(n)/n$?” Their adjacent Question 5 concerns cyclic windows and is finished here.

**Foothold.** Cutting [steiner-exact-formula, theorem and starter tables](../../grinds/steiner-exact-formula/README.md) anywhere gives $\liminf L(v)/v\ge5/18$. I adapted the [pair-weight contradiction in steiner-cyclic-5-18 §1](../../grinds/steiner-cyclic-5-18/proof.md) to give the following starting bracket.

```math
5/18\le\liminf L(v)/v\le\limsup L(v)/v\le75/251\approx0.298805.
```

**Upper-bound certificate.** Split the order into 120 consecutive bins indexed from zero with sizes $vp_i/6024+O(1)$, rounding cumulative endpoints. Take $p_i=52$ for $`i\bmod36<12`$ and 49 otherwise. Every 36 consecutive bins have total weight 1800. If $\ell/v$ exceeds $1800/6024$ by a fixed positive amount, every block for large $v$ has bin indices $i\le j\le k$ with $k-i\ge36$. The [integer table](pair-weights.txt) assigns a weight $w_{ij}$ to each pair of positions according to its bins, including within-bin pairs. All 230,860 allowed bin triples have $w_{ij}+w_{ik}+w_{jk}\ge0$. Yet
```math
\sum_i p_i^2w_{ii}+2\sum_{i<j}p_ip_jw_{ij}=-103044.
```
Thus the total pair weight is $-103044v^2/(2\cdot6024^2)+O(v)$, impossible since blocks partition pairs. Run [`python3 -B check_weights.py`](check_weights.py) here. The discovery LP minimized the sum of the symmetric matrix entries subject to the triple inequalities and $|w_{ij}|\le1$ for equal bins. I scaled the result by 92, rounded to integers and changed the bin sizes. The check uses only integers and fractions.

**Obstacle.** Endpoints break translation symmetry. Some triples spanning the two ends are legal even if a short cyclic arc contains them. A fractional solution on bins can still fail divisibility or leave a graph of uncovered pairs with no permitted triangles. Look for feasible bin profiles with slack in the span, then use the [colored difference constructions](../../grinds/steiner-cyclic-symmetry-price/proof.md) to cover pairs between bins and reserve legal trades for the leftovers. Verify the within-bin pairs first.

**Success rule and fallback.** Match a universal asymptotic bound to constructions at every sufficiently large admissible order, or separate the two limits rigorously. For **partial credit**, construct an infinite family with $\ell/v\ge5/18+\delta$ for an explicit fixed $\delta>0$. This would prove a genuine advantage from the endpoints. A finer dual mesh alone gets no credit.

**Prior work.** The source gives the older $1/4$ and $1/3$ bounds. [Horsley and Ó Catháin](https://arxiv.org/abs/2111.00858) seek guarantees for arbitrary partial systems, a different quantifier. I found no answer to Question 4. [Left to Solve source probe](https://lefttosolve.com/api/desk/board?problem=arxiv-2001.09103) and [related probe](https://lefttosolve.com/api/desk/board?problem=arxiv-2111.00858).

<a id="trees"></a>

