# Open questions

None of these is proved. The notation is that of [proof.md](proof.md).

1. **The worst drawer for shoes with a given number of colours.** For alternating draws and every $`n`$, $`D(p,p)`$ is maximised over distributions on $`n+1`$ colours by some $`p(n,x)`$. Arratia and DeSalvo mention this analogue of their Conjecture 2 for shoes and say they have no evidence for it.
   * *Evidence:* free numerical optimisation always returned this shape ([ref_shoes.py](audit-opus/ref_shoes.py)). The maxima are 0.0669805, 0.0832111, 0.0942996, 0.1025300, 0.1089720 and 0.1142033 for 3, 4, 5, 6, 7 and 8 colours.
   * *What is missing:* the reduction to one special colour, (B1), loses a little for a finite number of colours. The loss vanishes in the limit. If a fair coin picks left or right, the statement is proved (Section B5).

2. **An inequality that would remove the computer from Conjecture 5.** $`Y(x,\beta)\ge\tilde Y(c)`$ for all $`c>0`$ and $`0<\beta\le1`$. The proof uses only the weaker (B2).
   * *Evidence:* on a grid of 19 values of $`c`$ from 0.03 to 32 and 8 values of $`\varepsilon=\sqrt\beta`$ from 0.01 to 1, the gap is positive. Divided by $`\varepsilon\tilde Y(1-\tilde Y)`$ it is at least 0.453, with the smallest value in the corner $`c\approx32`$, $`\varepsilon=1`$ ([ref_chk.py](audit-opus/ref_chk.py)).

3. **Speed for shoes.** With $`D_n'=\max_xD(p(n,x),p(n,x))`$, the scaled gap $`\sqrt n\,(l^*-D_n')`$ tends to the number $`\kappa'`$ below.
   * *Evidence:* a heuristic expansion gives this number. The scaled gaps are 0.26969, 0.27940, 0.28462 and 0.28734 for $`n=100`$, 400, 1600 and 6400 ([ref_rate.py](audit-opus/ref_rate.py)). For socks the corresponding limit is proved (Theorem A7).

With $`c=1.562239\ldots`$, the maximiser of $`l`$ for shoes,

```math
\kappa'=\int_0^\infty2c\Big[e^{-ct-t^2}\big(\tfrac12c^2t-c+ct^2-\tfrac12t\big)-e^{-2ct-t^2}\big(c^2t-\tfrac32c-\tfrac12t\big)\Big]dt=0.290127165\ldots
```
