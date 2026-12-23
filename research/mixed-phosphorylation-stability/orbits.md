# Explicit periodic orbits, and Conjecture 6.2(2)

> *Status. The orbits marked "two programs" were first proved by the AI referee and then proved again by a second AI session, with a different method and separate code. The orbits marked "one program" rest on the second session's program alone. Section 4 is the referee's argument, reworked by the second session. A third AI session, on our other machine, has since read that program line by line, rerun all seven proofs and checked section 4. No human has reviewed any of this. Nothing here is in Lean.*

The model is equation (2) of Conradi, Mincheva and Shiu, [arXiv:1809.02886v2](https://arxiv.org/pdf/1809.02886). Species and rates are numbered as there. Totals are listed as $`(K,P,S)`$: kinase, phosphatase, substrate.

## 1. The examples

In each example $`x^*`$ is the only steady state with these totals. Exact Routh–Hurwitz tests in [checks/steady_states.py](checks/steady_states.py) show that it is positive and locally exponentially stable.

**Example 1. Ordinary rates.** Every rate is within a factor of two of the paper's Table 1.

```math
\begin{aligned}
(k_1,\ldots,k_{10})&=(1,\,1,\,9/10,\,3/5,\,180,\,3/5,\,3/2,\,2,\,3/5,\,180),\\
(K,P,S)&=(121/15,\ 611/375,\ 61821/700),\\
x^*&=(76/21,\ 7/5,\ 8/3,\ 4,\ 7/6,\ 2/125,\ 8/5,\ 301/4,\ 1/75).
\end{aligned}
```

**Example 2. The paper's own Table 1 rates.** The rates are $`(1,1,1,1,100,1,9/10,3,1,100)`$. The totals and the free phosphatase at rest are

```math
(K,P,S)=(700,\ 1009274599/4500000,\ 164592310/91533),\qquad x_6^*=30511/500000 .
```

At rest the free kinase is $`x_2^*=300`$ and $`x_3^*=x_4^*=200`$. The other values follow from the steady-state equations.

**Example 3. One member of the family in Theorem A,** at $`u=37/500`$.

```math
\begin{aligned}
(k_1,\ldots,k_{10})&=(150000/37,\,1,\,1/2,\,1/10,\,7500,\,1,\,1/2,\,101/6,\,1,\,100),\\
(K,P,S)&=(1201/100,\ 2011/1000,\ 18621/250),\\
x^*&=(37/500,\ 1/100,\ 2,\ 10,\ 2/5,\ 1/1000,\ 2,\ 60,\ 1/100).
\end{aligned}
```

**The limit system.** With Table 1 rates, $`P=2063/450`$ and $`S=6029/225`$, letting $`K\to\infty`$ gives the five equations (L) in section 4.

## 2. What is proved about the orbits

**Theorem C.** Each system below has a periodic orbit with the period and the range of $`x_5`$ shown. On it all concentrations stay positive, none of the orbits is constant, and in Examples 1 to 3 the orbit has the same totals as the stable steady state.

| System | Orbit | Period | $`x_5`$ from | to | Multiplier | Proof |
|---|---|---|---|---|---|---|
| Example 1 | unstable | 15.958597 | 0.6214 | 1.9419 | 1.02874 | two programs |
| Example 1 | attracting | 20.159506 | 0.1891 | 3.7410 | 0.86697 | one program |
| Example 2 (Table 1 rates) | unstable | 5.424892 | 57.293 | 82.951 | 1.0000811 | two programs |
| Example 2 (Table 1 rates) | attracting | 5.480508 | 44.062 | 104.450 | 0.9995526 | one program |
| Example 3 | unstable | 42.466638 | 0.39675 | 0.40293 | 1.01272 | two programs |
| Example 3 | attracting | 49.087458 | 0.39068 | 0.40730 | 0.95183 | one program |
| Limit system | attracting | 4.858440 | 0.3683 | 1.8042 | 0.88234 | two programs |

Periods and multipliers are rounded to the digits shown. The ranges of $`x_5`$ are rounded outwards. The program prints an enclosure for each of them. "Multiplier" is the largest Floquet multiplier in absolute value, apart from the trivial multiplier 1. It says by what factor a small disturbance changes in one period. Below 1 the orbit attracts all trajectories that start close to it and have the same totals. Above 1 it is unstable. In every case the multiplier 1 is simple. "Two programs" refers to existence, period and positivity. The multipliers, and with them the words "unstable" and "attracting", come from the second program alone.

So in all three examples a stable steady state and an attracting cycle exist side by side with the same totals. One periodic orbit is already enough to answer the question of the paper.

In Example 2 the multipliers are very close to 1. The two orbits are close to merging, and trajectories approach or leave them slowly. In the referee's numerical scan, coexistence at the Table 1 rates occurs only at large totals (roughly $`K>200`$, $`P>65`$ and $`S>8P`$) and in a thin range of parameters, about 0.01% in $`x_6^*`$ here. That scan is numerical.

## 3. How the proofs work

There are two independent routes.

**Route 1 (referee).** The orbit is written as a Fourier series with unknown coefficients and frequency. A Newton-type map is shown to be a contraction near a computed trigonometric polynomial, with bounds that cover all the infinitely many modes. Programs: [p1_orbit_proof.py](audit-opus/p1_orbit_proof.py), [p2_limit_proof.py](audit-opus/p2_limit_proof.py) and [p3_roundrates.py](audit-opus/p3_roundrates.py). The attracting cycles of Examples 1 and 3 have sharp spikes, and this route did not close for them. The attracting cycle of Example 2 was not tried.

**Route 2 (second session).** This is a proof by integration in time, in [checks/orbit.cpp](checks/orbit.cpp). It uses no library beyond the C++ standard library.

1. Every number is a ball: a midpoint in 128-bit arithmetic and a radius that is enlarged at every operation to cover rounding.
2. The conserved totals remove three species. The flow $`\varphi_T`$ and its derivative $`V`$ are then enclosed by a Taylor method of order 26. The remainder is bounded on a box that is proved to contain the solution during the whole step (a $`C^1`$ Lohner method).
3. Let $`x_0`$ be a computed point near the orbit, and let the columns of $`E`$ span a hyperplane that the flow crosses at $`x_0`$. The orbit is a zero of
```math
F(s,T)=\varphi_T(x_0+Es)-(x_0+Es).
```
4. A Krawczyk test shows that $`F`$ has exactly one zero in a small box. The test also shows that $`DF=[\,(V-I)E\mid f\,]`$ is invertible throughout the box, where $`f`$ is the vector field at the end point.
5. If $`DF`$ is invertible, the orbit is not constant, because $`f\neq0`$. The multiplier 1 is also simple: the $`n-1`$ columns $`(V-I)E`$ are independent, so the kernel of $`V-I`$ is spanned by $`f`$, and $`f`$ is not in the range of $`V-I`$.
6. Gershgorin discs, after a numerical change of basis, enclose the remaining multipliers.
7. Positivity is checked on the enclosure of every step, so it holds for all times and not only at grid points.
8. The program also checks that $`x_5`$ exceeds a certain level only during an arc shorter than half the period. If the least period of $`x_5`$ were $`T/m`$ with $`m\ge2`$, the level would be exceeded at $`m`$ equally spaced times in each period, and no arc shorter than $`T/2`$ contains them all. So the least period of $`x_5`$ is the full period.

Route 2 trusts the compiler, IEEE double precision and the compiler's 128-bit arithmetic. Route 1 uses ordinary floating-point matrices with a-priori error bounds. The two agree on every orbit they share.

## 4. Large kinase totals and Conjecture 6.2(2)

The conjecture (pp. 19–20 of the paper) continues part 1:

> "For such values of Ptot and Stot and for sufficiently large Ktot, the compatibility class P contains a periodic orbit such that this orbit in x5 (the concentration of S2) does not depend on the value of Ktot."

**Theorem D.** Take the Table 1 rates and the totals $`P=2063/450`$, $`S=6029/225`$ of Theorem B. There are a number $`K_1`$ and a family of positive, attracting, nonconstant periodic orbits, one for each $`K>K_1`$, with these two properties.

1. As $`K`$ grows, the period converges to that of the limit system (L), with error $`O(1/K)`$. After a suitable shift in time, the curve $`x_5(t)`$ converges to that of (L), uniformly over one period, also with error $`O(1/K)`$. The limit period is $`4.858439\ldots`$
2. For two different values of $`K`$ above $`K_1`$, the curves $`x_5(t)`$ of these two orbits are different, even after a shift in time.

So at these totals the orbit asked for exists, and it becomes independent of $`K`$ in the limit. In this family it is never exactly independent. This is a **partial** answer to 6.2(2). The argument gives no value for $`K_1`$. It does not exclude another periodic orbit in the same class that behaves differently, and it says nothing about other totals. For those of Figure 5(C), a similar result was public earlier ([credit](PRIOR_WORK.md)). The word "attracting" rests on route 2 alone. The rest needs only facts that both programs prove. Route 1 gives them as follows: its linearised problem with free period is invertible, so the multiplier 1 is simple, and the first Fourier coefficient of $`x_5`$ is not zero, so $`T`$ is its least period.

### Existence and convergence

Put $`\varepsilon=1/K`$ and $`y=Kx_1`$. Since $`x_2=K-x_3-x_4`$, the first equation becomes

```math
\varepsilon\,y'=-y\,\bigl(1-\varepsilon(x_3+x_4)\bigr)+x_3+100x_9 .
```

The other equations are smooth in $`\varepsilon`$. At $`\varepsilon=0`$ we get $`y=x_3+100x_9`$, and the rest is the limit system

```math
\text{(L)}\qquad
\begin{aligned}
x_3'&=-x_3+100x_9, & x_4'&=x_3-x_4,\\
x_5'&=x_4-100x_5x_6+x_7, & x_7'&=100x_5x_6-\tfrac{19}{10}x_7,\\
x_9'&=3x_6x_8-101x_9, & &
\end{aligned}
```

with $`x_6=P-x_7-x_9`$ and $`x_8=S-x_3-x_4-x_5-x_7-x_9`$.

By Theorem C this system has a positive periodic orbit whose multiplier 1 is simple, and its other multipliers are smaller than 1 in absolute value. Let $`N`$ be a compact neighbourhood of this orbit in the space of $`(x_3,x_4,x_5,x_7,x_9)`$. In the fast time $`t/\varepsilon`$, at $`\varepsilon=0`$, the points $`y=x_3+100x_9`$ over $`N`$ are equilibria, and the derivative in the $`y`$ direction is $`-1`$ at every one of them. So this surface is normally hyperbolic and attracting, uniformly over $`N`$. The equations are polynomial in all variables and in $`\varepsilon`$. By Fenichel's theorem, for any finite $`r`$ and all small $`\varepsilon\ge0`$ there is a locally invariant attracting surface $`y=h(x_3,x_4,x_5,x_7,x_9,\varepsilon)`$ over $`N`$, with $`h`$ of class $`C^r`$ also in $`\varepsilon`$, and $`h=x_3+100x_9`$ at $`\varepsilon=0`$. The flow on it is therefore a $`C^r`$ perturbation of (L) of size $`O(\varepsilon)`$. The multiplier 1 of the limit orbit is simple, so the implicit function theorem for the return map gives, for each small $`\varepsilon`$, exactly one periodic orbit near the limit orbit, with error $`O(\varepsilon)`$. Its multipliers within the surface depend continuously on $`\varepsilon`$, so they stay smaller than 1 in absolute value. The remaining multiplier, across the surface, is of size $`e^{-T/\varepsilon}`$ up to a factor in the exponent close to 1. So the orbit attracts.

Positivity: $`x_3,\ldots,x_9`$ stay close to positive limits, $`x_1=\varepsilon y`$ with $`y`$ close to $`x_3+100x_9>0`$, and $`x_2=K-x_3-x_4>0`$.

### Different kinase totals give different curves

Suppose the second claim fails for every choice of $`K_1`$. Then there are totals $`K_n\ne K_n'`$, both tending to infinity, whose orbits have the same curve $`x_5`$ up to a time shift. Let $`T_n,T_n'`$ be the periods of the orbits, $`T`$ the period of the limit orbit, and $`p_5`$ its fifth component. Start the orbits at phases for which both converge to the limit orbit.

1. **The periods agree.** Otherwise the common curve $`x_5`$ has the nonzero period $`T_n-T_n'`$, which tends to 0. Then the limit $`p_5`$ would be constant, which it is not. So $`T_n=T_n'`$ (after passing to a subsequence).
2. **The shift can be taken small.** In the limit the shift is a period of $`p_5`$. By step 8 of section 3 the least period of $`p_5`$ is $`T`$. So after subtracting a multiple of $`T_n`$ the shift tends to 0. Apply the shift to one of the two orbits. Now both orbits have exactly the same $`x_5(t)`$ and both still converge to the limit orbit.
3. **The triples $`(x_7,x_8,x_9)`$ agree.** For given $`x_5(t)`$ they solve a closed system that does not contain $`K`$:
```math
x_7'=100x_5x_6-\tfrac{19}{10}x_7,\quad
x_8'=\tfrac{9}{10}x_7-3x_6x_8+x_9,\quad
x_9'=3x_6x_8-101x_9,\quad
x_6=P-x_7-x_9 .
```
The right side is quadratic. So the difference $`d`$ of the two triples solves a linear system $`d'=A_n(t)d`$ with period $`T_n`$, and $`A_n`$ converges to the linearisation along the limit orbit. Let $`U`$ be the matrix that carries solutions of that linearisation over one period. Both programs prove that it has no nonzero periodic solution, that is, that $`U-I`$ is invertible. This persists for large $`n`$. The difference $`d`$ is periodic, so $`d=0`$.
4. **Everything else agrees.** The equation for $`x_5'`$ gives $`x_4`$. The equation $`x_4'=x_3-x_4`$ gives $`x_3`$. The substrate total gives $`x_1`$, which is positive. The equation $`x_3'=x_1x_2-2x_3`$ gives $`x_2`$. Hence $`K_n=x_2+x_3+x_4=K_n'`$, a contradiction.

This proves Theorem D.

**Numbers (ordinary simulation, no proof).** From [checks/simulate.py](checks/simulate.py), after a long run at the totals of Theorem D:

| $`K`$ | Period | Least $`x_5`$ | Greatest $`x_5`$ |
|---|---|---|---|
| 100 | 4.9794 | 0.3049 | 2.0971 |
| 1000 | 4.8701 | 0.3608 | 1.8345 |
| 10000 | 4.8596 | 0.3676 | 1.8072 |
| 100000 | 4.8586 | 0.3683 | 1.8045 |
| limit system | 4.8584 | 0.3683 | 1.8042 |

This fits the paper's remark that the curves look alike for large $`K`$.
