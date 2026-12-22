## 1. Cyclic Steiner sequencings

**Target.** For admissible $v\equiv1,3\pmod6$, let $L_c(v)$ be the maximum over all Steiner triple systems of order $v$ and all cyclic orderings of the largest $k$ for which every $k$ consecutive positions are block-free. Prove
```math
L_c(v)\le\left\lfloor(5v+19)/18\right\rfloor\quad(v\ge37),\qquad \limsup_{v\to\infty} L_c(v)/v=5/18.
```
More precisely, target $L_c(18t+7)=5t+3$ for every $t\ge2$. The full question asks whether the limit exists and what it is. [Blackburn–Etzion, Question 5 and §5](https://arxiv.org/pdf/2001.09103#page=36) discuss the gap between 1/4 and 0.329. [Erskine–Griggs](https://arxiv.org/abs/2204.02732) motivate the finite case. I found no later sharp extremal constant in the [citing works](https://api.openalex.org/works?filter=cites:W3002228404). This would fix the best possible asymptotic density even if some congruence classes lag behind.

**Why it extends.** The [21-point proof](../../sweeps/sts21-cyclic-7/proof.md) uses only the distances of the three pairs in a block and unique pair coverage. Both survive rescaling. Its cyclic starters suggest how to match a continuous weight bound with integral designs.

1. Set $K=\lfloor(5v+19)/18\rfloor+1$, $v=18t+r$, $H=(v-1)/2$, $B=4(H-2t)-2t$, $C=B-6t$. For sorted circular gaps $a\le b\le c$ the distances are $a,b,d$ with $d=\min(c,a+b)$. In a $K$-good ordering $a+b\ge K$ and $c\ge v/3\ge K$. Weight a distance $`i<K`$ by $\max(-C,6i-B)$, and $i\ge K$ by $\max(C/2,2B-6i)$. If $b\ge K$, two weights at least $C/2$ offset the worst negative weight. Otherwise the three linear bounds sum to at least $6(a+b-d)\ge0$.
2. Sum the two arithmetic progressions and constant pieces, with changes at $t,K,H-2t$. For $r=1,3,7,9,13,15$ respectively, the predicted sums over distances $1,\ldots,H$ are $-12(t-1),-2(t-1),-18t,-8t-4,-6t-6,-14t-16$. All are negative for $t\ge2$. Each distance occurs on exactly $v$ pairs, contradicting the block sums. This step uses no symmetry of the system.
3. For $t\ge2$, take $v=18t+7$. For $j=0,\ldots,2t$ put $x=t+1+j$, $y=3t+2+((j+t)\bmod(2t+1))$. Develop $`\{0,x,x+y\}`$ modulo $v$. The sums run once through $5t+3,\ldots,7t+3$. Use a [Skolem or hooked Skolem sequence, Theorems 2.1–2.2](https://arxiv.org/pdf/1303.3421#page=3) with $b_i-a_i=i$ for $1\le i\le t$. Develop $`\{0,i,7t+3+b_i\}`$. Ordinary positions $1,\ldots,2t$ give the last $2t$ distances for $t\equiv0,1\pmod4$. For $t\equiv2,3\pmod4$, hooked positions replace $2t$ by $2t+1$. The overshoot $9t+4$ has shorter circular distance $9t+3$, exactly the missing one. Check the distance partition and the shortest containing window, of length at least $5t+4$. [Tests](probes.py) checked every pair and the minimum window at all 13 orders $18t+7$ from 25 to 241, the local inequality from 37 through 253 and the six sum formulas through 2001 at admissible orders. The order 25 test is only a construction check.

**Counts as success only if** the bound holds for arbitrary systems in the stated range and a construction attains it for every $18t+7$ with $t\ge2$. A full answer to Question 5 additionally needs the liminf, including orders $3\pmod6$. Spend any second day on that missing direction.

<a id="target-2"></a>

