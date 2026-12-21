## 10. The exact price of prescribed cyclic symmetry

**Target.** For every $v\ge37$ with $v\equiv1,3\pmod6$ and **every divisor** $s\mid v$, let $L(v,s)$ be the greatest length of cyclic windows free of whole triples in any Steiner triple system on $\mathbb Z/v$ invariant under $x\mapsto x+s$. Extra symmetries are allowed. Determine $L(v,s)$ exactly. With $U=\lfloor(5v+19)/18\rfloor$, test
$$
 L(v,s)=U-\mathbf1\{(v\bmod18\in\{9,15\}\text{ and }s=1)
              \text{ or }(v\bmod18=15\text{ and }s=5)\}.
$$
The unrestricted problem is $s=v$. The base already gives $U$ outside the exceptional residues and whenever $3\mid s$. Its minimum possible positive shift of three leaves the other incomparable subgroups undecided.

**Why it can work.** The [distance weights](../../grinds/steiner-exact-formula/base/base/ESCALATION.md) give an obstruction at $s=5$ as well. For $3\nmid s$ in these two residues, the subgroup has order $v/s$ divisible by three. Only equally spaced triples can have short orbits, of size $v/(3s)$. If $b$ such orbits occur, counting all blocks gives $b\equiv s(v-1)/2\equiv s\pmod3$. At threshold $U$ their contribution forces $b/s\le S/w(v/3)$ in the [base notation](../../grinds/steiner-exact-formula/proof.md). For $v=18t+15$ the right side is $(4t+8)/(16t+26)<2/5$, ruling out $s=5$. For $18t+9$ it is $(10t+8)/(16t+14)>2/5$. This necessary test does not prove existence.

1. First close the full-shift lower bound $U-1$ at residues 9 and 15. Reserve $v/3$ and partition the remaining distances by $x,y,\min(x+y,v-x-y)$ with the last at least $U-1$. [22 exact covers](cyclic.json) work for $2\le t\le12$ in both residues. Use the [older table](../../grinds/steiner-exact-formula/base/proof.md) where it already suffices, then fit bounded affine omissions by parity, reusing the [repair search](../../grinds/steiner-exact-formula/discovery/README.md). This also gives the $s=5$ lower bound in residue 15.
2. For the remaining groups index pairs by distance and short-arc start modulo $s$. Use [equation (1)](../../grinds/steiner-exact-formula/proof.md) modulo $s$ and reserve $b=s\bmod3$ short colors initially. Our [verified constructions](fixed.json) achieve $U$ at $(v,s)=(45,5),(51,17),(63,7),(135,5)$. Restricting to the previous spare distances was usually too rigid. Releasing all rows and fixing short colors helped. A timeout at 99, 105 or 117 gives no exclusion.
3. Use divisibility before searching. A witness for a divisor of $s$ also works for $s$, so after 3 and 5 the key families are primes $p\ge7$ and, where needed, $25$. Split cores by these cases and $t$ parity. Seek templates using a bounded set of distance types whose color runs tile $\mathbb Z/s$ apart from the one or two reserved colors. Prove the endpoint identities symbolically and verify all finite exceptions by developing the blocks. A separate template for each tested prime does not resolve unbounded $s$.

**Openness and value.** [Blackburn–Etzion](https://arxiv.org/abs/2001.09103) ask about unrestricted growth. [Erskine–Griggs](https://arxiv.org/abs/2204.02732) study good point sequencings, and [Skolem constructions](https://arxiv.org/abs/1303.3421) address cyclic designs. I found no prescribing-subgroup formula. Design theorists would learn when large automorphism groups are compatible with optimal local avoidance. The unbounded color problem is the principal risk.

**Counts as success only if** the exact maximum is proved for every allowed pair $(v,s)$, correcting the proposed cases if necessary. Closing $s=1$ would be a useful intermediate theorem. It would leave this target open.

