# Open questions

**How accurate can five digits be?** Use ratios of cubics with constant coefficients 1 and six positive decimal coefficients of at most five significant digits each. Require the local ratio $`R`$ in [§2](proof.md#2-one-weighted-mean-for-both-distances) to increase strictly on the positive axis. At density 0.3 let $`E_1,E_3`$ be the largest percentage errors for sources 1 and 3 over all allowed lenses. How small can

```math
\max\left\{\frac{E_1}{0.02},\frac{E_3}{0.01}\right\}
```

be? The [five-digit example](five-digits.md) puts it below 0.415. The minimality proof for rounding the exact coefficients does not answer this question.

**Which weights have the same property at every order?** In [§6](proof.md#6-why-the-positive-sign-persists-at-every-diagonal-order) take $`G(x)=\int_0^1 w(xu^p)\,du`$ for $`p>0`$ and let $`S_n`$ be its diagonal Padé approximant. Does

```math
\frac{S_n(x)+px S_n'(x)}{w(x)}
```

increase strictly for all $`x>0`$ and all orders when $`w(x)=(1+\lambda x)^{-\alpha}(1+\mu x)^{-\beta}`$ with distinct positive scales and positive exponents summing to at most one? The proof covers a single scale. We have no conclusion for two.
