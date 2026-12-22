# Open questions and settled patterns

Notation is that of [proof.md](proof.md): a policy is $`(s,S,t,T)=(s_1,S_1,s_2,S_2)`$. *The small example* is the one of [§4](proof.md#4-a-small-example-checked-in-lean).

## Open

1. **When is the authors' rule right?** Is there a simple condition on the parameters under which the first rise of $`F`$ marks the optimum? In the 280 parameter sets of Tables 5 to 8 the joint search fails only for $`b=100`$, $`K_o=10`$, $`\nu=1`$ and $`\mu\ge1/4`$.
2. **Can two separate searches lose a lot?** In the three table rows where searching $`T\le S`$ and $`T>S`$ separately fails, the loss is at most 0.21%. The [theorem on unbounded loss](proof.md#5-the-loss-has-no-upper-limit) is about the joint search only.
3. **A simple upper limit for the best $`S`$.** The [rule in §6](proof.md#6-a-stopping-rule-that-is-always-right) needs a numerical solution at each step. A formula in the parameters that is sharp enough to be useful would be simpler.
4. **Is a threshold enough in the small example?** Keep its parameters. At a failure, a more general rule could choose any order-up-to level $`y(i)\ge i`$ for each stock $`i`$. For every pair $`s<S`$, is a rule of the form "if stock is at most $`t`$, order up to $`T`$" still best?
   *Evidence:* it is best for all 820 pairs with $`S\le40`$, checked exactly in [check_zero_lead.py](checks/check_zero_lead.py). We have no proof for larger $`S`$, and we do not claim it for other parameters.

## Settled

| Pattern | Status |
|---|---|
| The first rise of $`F`$ marks the optimum (Conjecture 1 of the source) | False, [§§3 and 4](proof.md#3-counterexamples-in-the-papers-own-table-7) |
| $`F`$ is convex | False, for zero lead time and for exponential lead times, [§§4 and 7](proof.md#7-regular-orders-that-take-time) |
| In the small example, a larger $`s`$ always costs more | **False,** see below |

**Larger $`s`$ can be cheaper.** Let $`G(s,S)`$ be the least cost over $`t`$ and $`T`$. For $`S\le6`$ the small example has $`G(s+1,S)>G(s,S)`$ for all $`s\le S-2`$. An early draft asked whether this holds for every $`S`$. It does not. For example

```math
G(7,13)=\frac{13805955257258}{770790247051}\approx17.911430\ <\ G(6,13)=\frac{1870071267620455}{104314597831631}\approx17.927225 .
```

At $`s=6`$ the best emergency rule is $`(7,13)`$. At $`s=7`$ it is cheaper to give up emergency orders. For $`S\le40`$ this happens exactly at $`(s,S)=(6,12),(6,13),(6,14),(6,15)`$, and $`s=0`$ is the best choice for each of these $`S`$. The referee found this, and [check_zero_lead.py](checks/check_zero_lead.py) checks it exactly.
