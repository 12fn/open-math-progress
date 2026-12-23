# Open points

None of this is proved. The notation is that of [proof.md](proof.md) and [several-fares.md](several-fares.md).

## 1. Rate of convergence

Is there a constant $`c`$, depending on $`\lambda_1`$, $`\lambda_2`$ and $`p_1/p_2`$, with

```math
T_{n+1}-T_n=\delta+\frac c{n^2}+o(n^{-2}),\qquad T_n=\delta n+x_\infty-\frac cn+o(n^{-1})\ ?
```

*Evidence:* numbers only. In the [table](README.md#numbers-and-which-program-gives-them), $`n^2`$ times the error settles for four sets of rates and prices, up to $`n=6400`$ for three of them. The largest sizes come from one program only. All four sets have $`\lambda_2\ge\lambda_1`$. If $`\lambda_2/\lambda_1`$ is small, the approach is slow. For rates 5 and 1/2 and prices 4 and 3, a referee found 1407 at $`n=2000`$ and 2338 at $`n=4000`$, which has not settled.

The proof gives no rate for the steps. For the two moments in the offset formula it gives an error bound of order $`n^{-1/2}`$. A term of this order in $`T_n`$ would have to cancel, and in the numbers it does.

## 2. Offsets for three or more fares

Does $`T^j_n-\delta_jn`$ converge for $`k\ge3`$ fares? Theorem E says only that it is bounded.

*Evidence:* numbers only. It varies slowly in all instances we ran, up to $`n=1000`$ or $`2000`$. The identities (6.3) of the proof get extra terms at the neighbouring thresholds. These should be exponentially small, but this was not written out.

## 3. Sign of the difference

Does $`T_{n+1}-T_n-\delta`$ keep one sign for all large $`n`$? Is it positive when $`p_1/p_2`$ is close to 1, and negative when $`p_1/p_2`$ is large?

*Evidence:* weak. Seven sets of rates and prices, $`n\le1600`$, one program.
