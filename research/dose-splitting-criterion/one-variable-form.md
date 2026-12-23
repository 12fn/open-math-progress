# The criterion as a test in one variable

> **Status: weaker than the main proof.** Section 1 was written by an AI referee (Anthropic Claude) who had just checked [proof.md](proof.md), and checked by one more AI session, the one that built this page (also Claude). That session read every step of the proof, agreed with it, and compared the statement with its own program, [one_variable.py](checks/one_variable.py). No human has read it. No separate search for prior work was made for it. **Sections 2 and 3 are observations in floating point. They are not proved.** This is about a published model and is not advice about treatment.

Notation is that of [proof.md](proof.md): $`L_i(D)=\alpha_iD+\beta_iD^2`$ with $`\alpha_i>0`$, $`\beta_i\ge0`$, and $`\varphi_w=we^{-L_1}+(1-w)e^{-L_2}`$. Condition (C) says that $`\varphi_w(x)\ge\varphi_w(D_{\max})^{x/D_{\max}}`$ for all $`w\in[0,1]`$ and $`x\in[0,D_{\max}]`$. It has two variables, $`w`$ and $`x`$. Here $`w`$ is eliminated.

## 1. The proposition

Write $`D=D_{\max}`$. For $`0<x<D`$ put $`\theta=x/D`$ and

```math
a=e^{-L_1(x)},\quad b=e^{-L_2(x)},\quad A=e^{-L_1(D)},\quad B=e^{-L_2(D)} .
```

If $`A\ne B`$, put $`\mu=\dfrac{a-b}{A-B}`$ and $`\lambda=a-\mu A`$.

**Proposition (due to the AI referee).** Condition (C) fails at this $`x`$ for some $`w`$ if and only if $`A\ne B`$, $`\mu>0`$, the point $`t_0=(\theta/\mu)^{1/(1-\theta)}`$ lies strictly between $`A`$ and $`B`$, and

```math
\Big(\frac{\lambda}{1-\theta}\Big)^{1-\theta}\Big(\frac{\mu}{\theta}\Big)^{\theta}<1 .
```

*Proof.* Let $`t=\varphi_w(D)=wA+(1-w)B`$. Since $`L_i`$ is convex and $`L_i(0)=0`$, we have $`L_i(x)\le\theta L_i(D)`$. So $`a\ge A^\theta`$ and $`b\ge B^\theta`$.

If $`A=B`$, then $`t=A`$ and $`\varphi_w(x)\ge\min(a,b)\ge A^\theta`$, so (C) holds at $`x`$.

Let $`A\ne B`$. Then $`\varphi_w(x)=\lambda+\mu t`$, because both sides are affine in $`w`$ and agree at $`w=0`$ and $`w=1`$. As $`w`$ runs over $`[0,1]`$, $`t`$ runs over the interval between $`A`$ and $`B`$. So (C) at $`x`$ says that $`h(t)=\lambda+\mu t-t^\theta\ge0`$ on this interval. The function $`h`$ is strictly convex, and $`h\ge0`$ at both ends by the inequalities above. So it is negative somewhere if and only if it has a minimum strictly inside with a negative value. Since $`h'(t)=\mu-\theta t^{\theta-1}`$, such a minimum needs $`\mu>0`$, and it is at $`t_0`$. There $`\mu t_0=\theta t_0^\theta`$, so the value is $`\lambda-(1-\theta)t_0^\theta`$.

If $`t_0`$ is strictly inside, then at the smaller end $`s`$ we have $`h'(s)<0`$, that is $`\mu s<\theta s^\theta`$. With $`h(s)\ge0`$ this gives $`\lambda\ge s^\theta-\mu s>(1-\theta)s^\theta>0`$. So the power in the statement is defined. Finally, $`\lambda<(1-\theta)t_0^\theta=(1-\theta)(\theta/\mu)^{\theta/(1-\theta)}`$ is the displayed inequality, after raising to the power $`1-\theta`$. $`\square`$

So (C) can be tested by looking at $`x`$ alone. For equal $`\beta`$ the [closed form](proof.md#13-explicit-forms) is simpler.

**Check.** In floating point the proposition and (C) agree in all random cases of [one_variable.py](checks/one_variable.py), including about 27,000 cases close to the border. The referee's own test, [ref_tests.py](audit-opus/ref_tests.py), found no disagreement in 1500 cases.

## 2. For unequal beta half the cap is not always the worst amount

*Floating point only.* For equal $`\beta`$, if (C) fails anywhere, it fails at $`x=D/2`$. For unequal $`\beta`$ this is not so. With

```math
\alpha\approx(3.980,\,0.127),\quad\beta\approx(0.0220,\,1.534),\quad D\approx1.460,
```

(C) holds at $`x=D/2`$ for all $`w`$, with the left side at least about 1.2% larger than the right. It fails at $`x\approx0.064\,D`$ and $`w\approx0.941`$, where the left side is about 0.3% smaller. In our random test (C) failed in 842 cases, and in 100 of them it did not fail at $`x=D/2`$. The shares depend on how the cases are drawn.

So the argument for "every single pair $`(N,m)`$" in Corollary 1(b) does not carry over directly to unequal $`\beta`$. Whether the statement does is [open](CONJECTURES.md).

## 3. Size of the amounts in the limit problem of Theorem 3

*Floating point and a heuristic only.* Consider the limit problem in [section 3](proof.md#3-equal-ratios-interior-minimizers-for-every-n-and-m) of the proofs, with $`q=\kappa/r_2`$ fixed and $`r_2\to\infty`$. Balancing the main contributions just before and just after the end of a window suggests that the best amount there, measured by $`u=L_1(D_h)`$, is about $`v\,\ell r_2`$, where

```math
v\,\big(1-(1-q)e^{-qv}\big)=1 .
```

For one window and $`r_2=10^5`$ the computed minimizer agrees:

| $`q`$ | root $`v`$ | computed $`u/(\ell r_2)`$ | $`1/q`$ |
|---|---|---|---|
| 0.3 | 1.7183 | 1.7183 | 3.3333 |
| 0.5 | 1.3431 | 1.3431 | 2.0000 |
| 0.708 | 1.1487 | 1.1487 | 1.4124 |
| 0.9 | 1.0408 | 1.0407 | 1.1111 |

The last column is there because an earlier draft gave $`1/q`$, which is wrong. The table was made with the referee's program [dose_size.py](audit-opus/dose_size.py) and agrees with ours. For windows before the last, the amounts are lost in rounding if $`G`$ itself is minimized. If the derivative in each $`u_h`$ is scaled by its own size near window $`h`$, they can be computed. For $`N\le3`$ and $`r_2`$ up to 12800 an AI referee found nearly the same ratio $`v`$ in all windows. What is proved is only the bound $`4\ell r_2`$ for large $`r_2`$, for the choice of $`q`$ made there.
