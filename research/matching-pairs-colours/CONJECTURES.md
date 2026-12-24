# Open questions

## Still open

None of these is proved. The notation is that of [shoes-every-n.md](shoes-every-n.md).

4. **Is the worst share unique for shoes?** For every $`n\ge1`$, is there only one $`x`$ at which $`D(p(n,x))`$ takes its maximum $`M_n`$? For socks this is proved (Theorem A6 in [proof.md](proof.md)). It is the analogue of Conjecture 3 of Arratia and DeSalvo.
   * *Evidence:* on a grid of 240 values of $`c=\sqrt n\,x/(1-x)`$ from 0.05 to 30, $`X_0-Y_0`$ (the distance $`D(p(n,x))`$ for $`c\ge1/\sqrt n`$; for smaller $`c`$ the distance can have a second peak) has one peak for $`n=1,\ldots,40`$ and for $`n=60`$, 100, 200 and 400.
5. **A proof without a computer** of the worst drawer of shoes (Theorem 1), and of Conjecture 5. For Conjecture 5 it would be enough to prove Lemma D in Section 10d, an inequality in one variable $`\frac1{50}\le s\le1`$ and a whole number, by hand.
6. **When is drawing in turn better than a random order?** For $`s=x/q\ge1`$, alternating draws have the largest $`Y(x,\beta)`$ of all orders (Lemma B). For every $`s<1`$ this fails: if the first $`j`$ draws of each side are done and $`j`$ is large, "left, left, right, right" gives a larger $`Y`$ than "left, right, left, right". In numerical tests, alternating draws are worse than a fair coin when $`c`$ is below a limit between $`1.00\,\varepsilon`$ and $`1.12\,\varepsilon`$.

The second referee of [shoes-every-n.md](shoes-every-n.md) also pointed out three ways to shorten its proof. They are in its Section 12.

## Answered

An earlier version of this page listed three open questions. All three are now answered, partly by computer (AI-generated, read by two AI referees, no human review).

1. **The worst drawer for shoes with a given number of colours.** *Yes:* for every $`n\ge1`$ it is some $`p(n,x)`$, and only drawers of this form are worst ([Theorem 1](shoes-every-n.md#1-statement)). Arratia and DeSalvo mention this analogue of their Conjecture 2 and say they have no evidence for it.
2. **$`Y(x,\beta)\ge\tilde Y(c)`$ for all $`c>0`$ and $`0<\beta\le1`$.** *Yes,* and the inequality is strict ([Theorem 4](shoes-every-n.md#10-the-second-question-theorem-4)). It gives a second route to Conjecture 5. We had hoped that it would remove the computer. It does not quite: a short computation in one variable is left.
3. **The speed for shoes.** *Yes:* $`\sqrt n\,(l^*-M_n)\to\kappa'`$ with the number below ([Theorem 3](shoes-every-n.md#8-the-speed-theorem-3)). The formula was found by a heuristic expansion and is now proved.

With $`c=1.562239\ldots`$, the maximiser of $`l`$ for shoes,

```math
\kappa'=\int_0^\infty2c\Big[e^{-ct-t^2}\big(\tfrac12c^2t-c+ct^2-\tfrac12t\big)-e^{-2ct-t^2}\big(c^2t-\tfrac32c-\tfrac12t\big)\Big]dt=0.290127165\ldots
```
