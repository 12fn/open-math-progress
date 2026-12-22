# Unproved pattern

Let $R_n=\varphi^{5n}/(n a_n)$ for $n\ge2$, with $a_n$ the unrestricted three-row count.

**Conjecture.** $R_{n+1}>R_n$ for every integer $n\ge3$. The first step is exceptional, with $R_2>R_3$. In particular this would put every $R_n$ strictly below the limiting denominator $D$, since also $`R_2<D`$.

**Evidence.** Run `python3 generate.py` and `python3 check.py` with Python 3.11 or later. The certificate gives all values for $2\le n\le100$ and the additional widths 500, 2000 and 5000. The checker confirms strict increase for every consecutive step starting at 3 through the step from 99 to 100, and $`R_{100}<R_{500}<R_{2000}<R_{5000}<D`$. Those last comparisons do not test intervening widths. The first three ratios round to 61.4959346906, 56.8333638807 and 60.9959674754. The large-width values are in the results table.

**Reason and limitation.** The saddle expansion proves eventual increase with positive leading difference $D\gamma/n^2$. The Taylor and tail estimates use unspecified neighborhood and remainder constants, so this method as carried out supplies no cutoff to connect to the certified prefix. Direct coefficient evaluation tests individual indices only. I did not try to optimize a global error bound or prove a recurrence inequality. This is the only additional pattern I inferred from these computations.
