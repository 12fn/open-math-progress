# Fixation from several mutants and a question about coefficients

## 1. Fixed initial counts are settled

The [referee’s proof](fixed-counts.md) shows that adding one resident strictly lowers fixation from **every fixed starting number** of mutants below the original size. This was a conjecture in the earlier draft.

As a check, `python3 checks/check_extension.py` tries all 441 dominated effective matrices with entries from $`\{1,2,5,20,100,10000\}`$. It checks all $`1\le k<N`$ at each $`2\le N\le40`$, giving 343,980 exact comparisons. It uses first passage. Write $`q_i`$ for the chance of reaching $`i+1`$ before zero from $`i`$. A downward move requires a return to $`i`$ before trying again. With $`f_i,g_i`$ the respective fitnesses of A and B, conditioning on the next change gives

```math
q_0=0,\qquad q_i=\frac{f_i}{f_i+g_i(1-q_{i-1})},\qquad
h_N(k)=\prod_{i=k}^{N-1}q_i .
```

## 2. Coefficientwise positivity — unproved for arbitrary size

Use effective payoffs. Set

```math
 F_N=\prod_{i=1}^{N-1}\big(a(i-1)+b(N-i)\big),\quad
 D_N=F_N/\rho_N,\quad C_N=D_{N+1}F_N-D_N F_{N+1}.
```

These are polynomials by the [product formula](proof.md). In fact $`C_N=F_N F_{N+1}(1/\rho_{N+1}-1/\rho_N)>0`$ under dominance. For each order below, write its entries in descending order $`p_1>p_2>p_3>p_4`$. Substitute $`p_i=\sum_{\ell=i}^4 z_\ell`$. Conjecturally **every monomial coefficient** of $`C_N`$ in the four $`z`$'s is nonnegative for every $`N\ge2`$. Zeros are allowed.

**Evidence.** Run `python3 checks/check_counts.py`. This expands the polynomials for every starting size $`2,\ldots,23`$. Each row sums the numbers of monomials across these 22 polynomials. In each individual polynomial at least one coefficient is positive.

| Order | Positive | Negative |
|---|---:|---:|
| $`c>a>d>b`$ | 90,849 | 0 |
| $`c>d>a>b`$ | 57,200 | 0 |
| $`d>b>c>a`$ | 95,447 | 0 |

For verification, let $`f_i,g_i`$ be the fitnesses multiplied by $`N-1`$. The denominator sum can be evaluated from right to left by starting with 1 and replacing the tail $`t`$ by $`1+(g_i/f_i)t`$. If the previous fraction is $`P/Q`$, use numerator $`f_i Q+g_i P`$ and denominator $`f_i Q`$, with no reductions. At the end these are $`D_N,F_N`$. Multiplying by the other size's successive linear factors yields the two terms of $`C_N`$. The checker uses exact integer coefficients and four explicit exponents.

**Why plausible and where the proof stops.** Repeated absence of negative coefficients through degree 45 on three different cones is stronger evidence than payoff sampling. Direct expansion proves only those sizes. The all-size proof splits by the sign of $`bc-ad`$, which need not be fixed by the ordering. In particular $`d>b>c>a`$ allows either sign by varying $`d`$ and $`a`$. The sign-dependent inequalities therefore do not supply a coefficientwise decomposition on that entire cone. Positivity of a polynomial on the positive orthant alone does not imply the proposed coefficient property.
