# Open questions

## When can the second conjecture fail?

For nonnegative payoffs and positive fitnesses in every mixed state, what is the least $`N`$ for which both single mutants fix with probability greater than $`1/N`$ but $`T<N(N-1)`$? The [proof and example](first-and-second.md) give $`15\le N\le2494`$ for that least size. A floating-point search by a later referee found no failure at 2493 or at 15 other sizes from 15 to 2480. Away from nearly neutral games, the smallest ratio $`T/T_0`$ it found at 2493 was about $`1.000012`$. This is evidence only. No size from 15 to 2493 is excluded by proof. With signed entries the corresponding interval is $`[15,150]`$.

## How small must selection be?

The [turning-point theorem](proof.md) holds for sufficiently small positive $`w`$. What explicit range of $`w`$ gives a single turn for the dove game?



## Unproved for arbitrary size — full coefficient support

Use the polynomial $`\mathcal P_N`$ and $`x,y,u,v`$ in [Part III](proof.md). For every $`N\ge4`$, we conjecture that **all** monomials of degree $`N-1`$ involving at least one of $`x,u`$, at least one of $`y,v`$, and at least one of $`u,v`$ have strictly positive coefficients. Every other coefficient is zero for the elementary reasons in Part III. The separate $`N=3`$ polynomial is $`xv+yu`$.

**Evidence.** The exact check for every $`N=4,\ldots,100`$ counts $`\binom{N+2}{3}-(3N-2)`$ positive coefficients per size and no negative ones. This saturates the elementary upper bound. The first counts starting at size four are 10, 22, 40, 65, 98. Reproduce with `python3 checks/check_coeff.py cert/coeff.txt` and `python3 checks/check_counts.py cert/coeff.txt`. The coefficient records cover all exponents, with no sampling of fitness parameters. The all-size time bound controls the sign after evaluation at positive parameters. The count saturation is the reason to expect the stronger assertion.

**Limits of the approaches tried.** The forward transfer maintains two large positive expressions whose difference is the desired gap. The backwards transfer starts with signed suffix counts. Neither has an immediate induction preserving coefficient signs. In fact the $`V`$ entry in the backwards recursion is negative, so the $`W`$ update subtracts positive terms at every stage. The analytical proof also uses order comparisons that need not hold coefficient by coefficient. For instance, for $`N\ge5`$, at lag 1 in layer 1 the index $`(a,i)=(1,2)`$ maps to itself. Its pair contributes, after clearing the fitness product,
```math
 G_1(F_2F_3+G_2G_3-2F_2G_3)\prod_{i=4}^{N-1}F_i .
```
The coefficient of $`u^2v^{N-3}`$ is negative. Only the last term in the parentheses allows those degrees, since the first has only one possible $`u`$ in the whole word and the second has only $`N-4`$ possible $`v`$ factors. Thus a termwise proof using those pairs fails. The unresolved issue is compensation across pairs or layers.
