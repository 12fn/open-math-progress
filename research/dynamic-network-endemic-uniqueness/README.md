# Is there exactly one endemic state in a network that keeps changing?

> **Checking status (24 December 2026): AI-generated, read by AI referees, no human review.** An AI agent (Claude, Anthropic) wrote the proofs. Fresh AI referees read them, each section by at least one, and a further one read the parts that were changed after the first reports. The referees found no wrong theorem, but one proof had a gap, which has been closed. All required corrections have been applied. The exact computations have not been re-checked on our other machine yet.

**A conjecture of Leung and Diekmann (2017) is partly proved.** It says that in their model an infection has exactly one steady level above the threshold, and none below. Without recovery this is now proved for at most two partners at a time, for three or more partners when partnerships form slowly enough, and for all rates when the number of possible partners is astronomically large. The rest is open.

**Links:** [proofs](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [referee reports](audit/README.md)

## In plain words

Picture a large population. People are born and die. They form partnerships, and the partnerships end again after a while. Each person can have at most $`n`$ partners at the same time. An infection passes from one partner to the other. People who are born are not infected.

If the infection passes easily enough, it can stay in the population for ever, at a steady level. The usual measure is $`R_0`$, the average number of people that one infected person infects at the start. The threshold is $`R_0=1`$.

Could there be two different steady levels above the threshold? Then the same model with the same rates would allow a low and a high level. Leung and Diekmann conjectured that this cannot happen: exactly one steady level for $`R_0>1`$, and none for $`R_0<1`$. They stated it as a conjecture, and they described their own attempt at a proof as unsuccessful. Nothing here corrects them.

This is hard because the network and the infection act on each other. The infection changes who is still susceptible at which age, and that changes who can meet whom.

## What is proved

**The rates.** Two free places pair at rate $`\rho`$, partnerships break up at rate $`\sigma`$, people die at rate $`\mu`$, an infected partner infects at rate $`\beta`$, and infected people recover for good at rate $`\gamma`$. A person has $`n`$ places for partners, called *binding sites*. $`F`$ is the fraction of sites that are free. It is fixed by the rates: $`F(\sigma+2\mu+\rho F)=\sigma+2\mu`$.

"The full statement" means: only the state without infection for $`R_0\le 1`$, and exactly one more state for $`R_0>1`$. The case $`R_0=1`$ is not part of the original conjecture.

**Without recovery** ($`\gamma=0`$):

| Partners at a time | Rates | What is proved |
|---|---|---|
| $`n=1`$ | all | the full statement (possibly known) |
| $`n=2`$ | all | the full statement |
| every $`n\ge 3`$ | $`\rho F\le\sigma+\mu`$; for this $`\rho\le\sigma+\mu`$ is enough | the full statement |
| $`n\ge 3\cdot10^{15}`$ | all | the full statement. **This covers no realistic $`n`$.** |
| every $`n\ge 2`$ | all | no steady infection for $`R_0\le 1`$, at least one for $`R_0>1`$ |
| every $`n\ge 2`$ | just above the threshold | exactly one; the size of the range is not estimated |

**With recovery** ($`\gamma>0`$):

* For every $`n`$ there is at least one steady level of infection when $`R_0>1`$.
* For $`n=1`$ the full statement holds, with an explicit formula. This is possibly known.
* For very small $`\gamma`$ the rows for $`n=2`$, for $`n\ge 3`$ and for $`n\ge 3\cdot10^{15}`$ carry over when $`R_0\ne 1`$. For $`R_0<1`$ this holds for every $`n\ge 2`$ and all rates. How small $`\gamma`$ must be is not quantified. It depends on the other rates and on $`n`$.

Two further results are in [proof.md](proof.md). Without recovery the branch of steady states leaves the threshold in the forward direction, that is towards $`R_0>1`$ (section 7). And the route that Leung and Diekmann tried cannot work in their variables, because one property that it needs fails (section 8).

## What is open

* **Without recovery:** uniqueness for $`R_0>1`$ when $`n`$ is an integer with $`3\le n<3\cdot10^{15}`$ and $`\rho F>\sigma+\mu`$. So every realistic $`n`$ from 3 on is open when partnerships form fast.
* **With recovery and $`n\ge 2`$:** uniqueness for $`R_0>1`$, and that there is no steady infection for $`R_0\le 1`$, except for the very small $`\gamma`$ above.
* **Stability:** whether the population really moves to the steady level in the course of time. We did not study this.

We know no counterexample in the open cases. [CONJECTURES.md](CONJECTURES.md) lists what we expect and why.

## An example with numbers

Take $`n=2`$, no recovery, $`\mu=\sigma=1`$ and $`\rho=6`$. One unit of time is then an average lifetime. Half of all sites are free, $`F=1/2`$. Since $`\rho F=3`$ is larger than $`\sigma+\mu=2`$, partnerships form too fast for the third row of the table, and the row for $`n=2`$ applies.

We look at one site of a person who is still susceptible at age $`a`$. It is free ($`x_0`$), or it has a susceptible ($`x_1`$) or an infected ($`x_2`$) partner. Let $`F_+`$ be the fraction of sites that are free and belong to an infected person, and $`L`$ the mean number of infected partners of a susceptible partner of a susceptible person. With $`k=\beta L`$,

```math
\begin{aligned}
x_0'&=-3x_0+2(x_1+x_2),\\
x_1'&=6(\tfrac12-F_+)\,x_0-(2+k)\,x_1,\\
x_2'&=6F_+x_0+k\,x_1-(2+\beta)\,x_2,\qquad x(0)=(1,0,0).
\end{aligned}
```

Put $`p=x_0+x_1+x_2`$ and $`\langle f\rangle=\int_0^\infty e^{-a}f(a)\,da`$. A steady state is a pair $`(F_+,L)`$ that reproduces itself:

```math
\text{(I)}\ \ \langle x_0\,p\rangle=\tfrac12-F_+,\qquad\qquad \text{(II)}\ \ L=\frac{\langle x_1x_2\rangle}{\langle x_1p\rangle}.
```

The infected fraction of the population is then $`1-\langle p^2\rangle`$. The threshold $`R_0=1`$ is at $`\beta=1.695820`$. For three values above it, solving (I) and (II) directly gives

| $`\beta`$ | $`R_0`$ | $`F_+`$ | $`L`$ | infected fraction |
|---|---|---|---|---|
| 2 | 1.10722 | 0.042950 | 0.035299 | 0.115152 |
| 4 | 1.57864 | 0.167031 | 0.110397 | 0.440644 |
| 10 | 2.11809 | 0.250607 | 0.103415 | 0.644740 |

At $`\beta=0.5`$, $`1`$ and $`1.611`$, below the threshold, we found no state with infection. As a further test we ran the whole population model with $`\beta=4`$ from 30% infected until it came to rest. It ends at the same state.

![Left: the infected fraction against R0, zero up to R0 = 1 and one rising curve after it. Right: the two conditions at beta = 4 as curves in the plane, which cross once.](picture.svg)

*Left: the infected fraction against $`R_0`$. Right: conditions (I) and (II) at $`\beta=4`$. They cross exactly once. That they never cross twice is what the theorem adds to such a picture.* The numbers and the picture come from [checks/example.py](checks/example.py), which uses only the definition of the model.

## Why it works

**A positive matrix.** Let $`F_-=F-F_+`$ be the fraction of sites that are free and belong to a susceptible person. Without recovery the equations for a steady state can be written as

```math
v=A(v)\,v,\qquad v=\Big(\frac{F_+}{F_-},\,k\Big),
```

where $`A(v)`$ is a $`2\times2`$ matrix with positive entries. At $`v=0`$ its largest eigenvalue is $`R_0`$. For $`R_0>1`$ this gives a solution by a fixed point argument. For $`R_0\le 1`$, every steady infection would make the largest eigenvalue of a simpler matrix larger than 1. Exact computer algebra shows that this is impossible.

**Why the usual method stops.** A classical theorem of Krasnoselskii gives uniqueness if the map of the fixed point problem is increasing and if shrinking its input by a factor shrinks the output by less. Leung and Diekmann proved both for the $`F_+`$ component. For the $`L`$ component both can fail. For $`n=2`$ and no recovery there are explicit rates, and two admissible points one above the other, where the higher point has the lower value of $`L`$ (about 0.4843 against 0.5106). For other rates the second property fails (section 8). This rules out the route in these variables. It does not rule out every form of the method.

**Counting along rays.** We therefore count solutions directly. Fix the ratio $`C`$ of the two coordinates of $`v`$ and move along the ray. The first equation holds at most once on each ray, because $`x_0`$ and $`p`$ fall along it. This is true for all rates. So its solutions form a single curve, with one point for each $`C`$ in an interval. Follow the second equation along this curve. If it can only be crossed downwards, it is crossed at most once, and there is at most one steady state. So everything comes down to the sign of one number $`T`$, which must be positive at every solution. $`T`$ is an average plus a covariance over the age of the susceptible people. The results for $`n\ge 3`$ and for $`n\ge 3\cdot10^{15}`$ are the ranges where we can prove $`T>0`$. The other rows of the table have their own proofs. In the open range that sign is what is missing.

## Who did what

* **Leung and Diekmann** made the model, the fixed point problem and the conjecture: K. Y. Leung and O. Diekmann, *Dangerous connections: on binding site models of infectious disease dynamics*, [J. Math. Biol. 74 (2017), 619–671](https://doi.org/10.1007/s00285-016-1037-x), [arXiv:1601.05249](https://arxiv.org/abs/1601.05249), Section 4.4. They also proved the two properties of the $`F_+`$ component. The network comes from earlier work with M. Kretzschmar. See [PRIOR_WORK.md](PRIOR_WORK.md).
* **An AI agent (Claude, Anthropic)** wrote the proofs and the programs. **Fresh AI referees** read them and wrote programs of their own. Their four [reports](audit/README.md) are here. One of them found the gap mentioned above, and another wrote a short proof in section 12.7, which has been checked by one other AI session only. No theorem depends on it.
* **A separate AI audit** looked for earlier work. It found no proof of the cases above for this model, except that $`n=1`$ is possibly known. This does not show that there is none.
* **No human has read the proofs.** The work was directed by Finnegan Norris.

## Limits

* This page is about the equations of a model. It says nothing about any real disease, and it is not medical or public-health advice.
* The statements that rest on computer algebra are: no steady infection for $`R_0\le 1`$, uniqueness for $`n=2`$, and the forward direction at the threshold (Theorems 3, 4 and 5 in [proof.md](proof.md)). Their certificates are checked in full with exact arithmetic. All other proofs are by hand, and for them the programs only test sampled points.
* The bound $`3\cdot10^{15}`$ comes from generous estimates. It is certainly not the best one.
* Nothing has been checked in Lean or another proof assistant.

## Running the checks

You need bash and Python 3.9 or later with `numpy`, `scipy`, `sympy` and `mpmath`. Set `PYTHON` to choose an interpreter. No network is used.

| Command | What it does |
|---|---|
| `bash verify.sh` | About three minutes. All exact certificates, the constants for $`3\cdot10^{15}`$, the example and the picture, 15 altered certificates or statements that must be rejected, small samples of the numerical tests, and 25 errors planted in the test programs. |
| `bash verify.sh full` | About 37 minutes. The same with large samples and a slow test of the matrix form. It prints its running time. |
| `python3 checks/example.py` | The example alone, a few seconds. |

The first lines of each program in [checks/](checks) say what it tests. The certificates are in [data/](data) as plain JSON with exact numbers.
