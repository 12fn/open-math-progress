# How far off is a standard shortcut for blocked calls?

> **Checking status (22 December 2026): AI-generated, read by two AI referees, no human review.** Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude). The referee followed every proof, compared the claims with separate programs and found no gap in the proofs. The referee asked for two corrections: a statement about the best constant under overload was false as worded, and a credit was missing. Both are applied. **Re-checked on our other machine by a separate AI session:** a second referee (also Claude) read the corrected text and the four refinements, rederived the proofs, and wrote separate programs, including a second certificate for Theorem 2. It found no gap and asked for small wording changes, which are applied. It had no access to the cited papers. The [four refinements](refinements.md) were written by the first referee. Nothing here is in Lean.

**At critical load with full availability, the true blocking probability is less than $`2/\sqrt\pi\approx1.128`$ times the estimate called IESA, for every group size and every number of groups.** This proves Conjecture 1 of Yin-Chi Chan and Eric W. M. Wong (2018), who asked for the weaker factor $`\sqrt2\approx1.414`$. The factor $`2/\sqrt\pi`$ cannot be lowered. For groups of one server the limit and the sharp conjecture were already in Chan's thesis of 2016. New here is the proof, for every group size.

**Links:** [proof](proof.md) · [four refinements](refinements.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

Think of several groups of telephone lines, of mobile base stations, or of beds in intensive care units. A request first tries its own group. If that is full, it tries the others in random order. If all the groups it may try are full, it is lost. The *blocking probability* is the chance of being lost.

For real systems this probability is hard to compute, and simulation is slow. So engineers use quick estimates. One of them is IESA, the *Information Exchange Surrogate Approximation*. The question is how wrong it can be.

Chan and Wong conjectured a guarantee for a clean test case:

* **Full availability:** every request may try all groups.
* **Critical load:** each group is offered exactly as much work as it could carry if it were never idle.

In this test case the exact answer is a classical formula, so the estimate is not needed there. That is what makes it a good place to test the estimate. We show that the guarantee holds, and find the best possible one.

| Servers per group | 2 groups | 3 groups | 10 groups | 100 groups | limit |
|---|---|---|---|---|---|
| 1 | 1 | 1.0038 | 1.0276 | 1.0813 | 1.1284 |
| 2 | 0.9994 | 1.0042 | 1.0327 | 1.0886 | 1.1284 |
| 10 | 0.9973 | 1.0041 | 1.0413 | 1.1001 | 1.1284 |
| 100 | 0.9950 | 1.0032 | 1.0470 | 1.1075 | 1.1284 |

The entries are true blocking divided by the estimate at critical load, rounded. Above 1 means that the estimate is too low. The table is an illustration in floating point. The bounds are proved.

## Exact statements

**Model.** There are $`G`$ groups of $`N`$ servers. Each group receives its own independent Poisson stream of new requests, with an average load of $`\rho N`$ servers' worth of work. Service times are independent and exponential. Critical load is $`\rho=1`$. All results need full availability, $`k=G`$, where $`k`$ is the number of groups a request may try. The true blocking probability is then $`B=E(GN,G\rho N)`$, where

```math
E(n,a)=\frac{a^n/n!}{\sum_{i=0}^n a^i/i!}
```

is the Erlang B formula. The estimate $`B^{\rm IESA}`$ is defined by the recursion (19), (21), (22) of the paper, written out in [§1 of the proof](proof.md#1-statement-and-identification-of-the-model). Let

```math
R_{N,G}(\rho)=\frac{B}{B^{\rm IESA}},\qquad R_{N,G}=R_{N,G}(1).
```

**Theorem 1 (critical load, upper bound).** For all positive integers $`N`$ and $`G`$,

```math
R_{N,G}<\frac2{\sqrt\pi}<\sqrt2,\qquad \lim_{G\to\infty}R_{N,G}=\frac2{\sqrt\pi},
```

and the limit is uniform in $`N`$. So $`2/\sqrt\pi`$ is the best constant for each single group size. It is never reached.

**Theorem 2 (critical load, lower bound).** $`R_{N,G}>L`$ for all $`N`$ and $`G`$, with the best possible constant $`L=0.99350717434\ldots`$, approached for two groups of growing size. A formula for $`L`$ is (9) in the proof. For each $`N`$ the ratio increases strictly with $`G`$ from $`G=2`$ on. It is exactly 1 for one group, and for two groups of one server. It is below 1 for two groups of at least two servers, and above 1 for three or more groups.

Together: at critical load the true blocking is less than 12.9 percent above the estimate, and the estimate is less than 0.66 percent above the true blocking.

**Theorem 3 (other loads).** With full availability:

| Load | What happens to true blocking divided by estimate |
|---|---|
| $`\rho>1`$ | Below $`2/\sqrt\pi`$ for all $`N`$ and $`G`$. No smaller constant works for all overloads together. At each fixed overload the best constant is smaller, and it is the maximum over finitely many sizes. |
| $`0<\rho<1`$ | **No guarantee.** No finite upper bound and no positive lower bound holds for all sizes. |

Below capacity the failure is large. For example, with 100 groups of 10 servers at 90 percent load the true blocking is about $`5.9\cdot10^{-5}`$ and the estimate about $`3.7\cdot10^{-6}`$, too low by a factor of 16 (floating point). For groups of up to four servers the ratio always tends to infinity as groups are added. For each $`N\ge5`$ there is one threshold $`\rho_N<1`$. Up to and including the threshold the ratio tends to 0, between the threshold and full load it tends to infinity.

**The best overload constant needs all sizes, including single servers.** At $`\rho=2`$ the ratio for eight single servers is about 1.00123. With at least two servers per group it never exceeds about 1.00069 (both values in floating point). An earlier draft left out single servers. The referee found this.

## Why it works

At critical load, each step of the recursion adds to the load exactly the average number of idle servers in a group. This number shrinks as the load grows, roughly like one over the excess load. So the square of the excess, suitably scaled, grows by about 2 per group, and the excess itself grows like $`\sqrt{2G}`$. The true blocking follows a square-root law as well, with another constant. The quotient of the two constants is $`2/\sqrt\pi`$. The work lies in showing that the ratio stays below this number at every finite size.

Theorem 1 is proved on paper, with no computer. Theorem 2 also uses a finite computer check in whole-number arithmetic, which covers all group sizes for up to 25 groups. More groups are handled on paper. Theorem 3 is on paper, apart from one identity between polynomials that the same program checks.

## Credit

* **The conjecture and the setting** are from Yin-Chi Chan and Eric W. M. Wong, [*Blocking Probability Evaluation for Non-Hierarchical Overflow Loss Systems*](https://doi.org/10.1109/TCOMM.2017.2784450), *IEEE Transactions on Communications* 66(5) (2018), 2022–2036. Conjecture 1 is on p. 2032. They proved the factor $`\sqrt2`$ for $`N=1`$ (Corollary 3), and that IESA equals the older estimate OPCA at full availability (Proposition 3).
* **One server per group, known since 2013.** Eric W. M. Wong, Bill Moran, Andrew Zalesky, Zvi Rosberg and Moshe Zukerman, [*On the Accuracy of the OPC Approximation for a Symmetric Overflow Loss Model*](https://doi.org/10.1080/15326349.2013.783284), *Stochastic Models* 29(2) (2013), 149–189, proved that the estimate is never above the truth, is exact for one and two servers, and is off by a factor of at most $`\sqrt2`$ at critical load.
* **One server per group, the sharp constant.** Chan's [PhD thesis](https://www.ee.cityu.edu.hk/~zukerman/Yin_Chi%27s_PhD_Thesis.pdf) (City University of Hong Kong, 2016), p. 42, proves the limit (Corollary 4.1) and conjectures that $`2/\sqrt\pi`$ is a bound for every $`G`$ (Conjecture 4.1). **So for $`N=1`$ the limit and the sharp conjecture are theirs.**
* **New here, as far as we found:** the proof for every $`N`$ and $`G`$, with strict inequality, the lower bound with its best constant, the growth with $`G`$, the overload bound, and the behaviour below capacity.
* **The four refinements** are the referee's.

The search was limited, and we do not claim to be first. Details are in [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* **Partial availability is not covered.** If a request may try only some of the groups ($`k<G`$), nothing here applies. That is the case the estimate is really needed for, because there is no simple exact formula.
* All groups must have the same size and the same load. New requests must arrive as Poisson streams.
* Below capacity there is no guarantee, as Theorem 3 shows. The ratio can be bad there even when both probabilities are tiny.
* The finite maximum for a fixed overload can range over very many sizes when the load is close to critical.

## Running the checks

From this folder, run `bash verify.sh`. It needs Python 3 with its standard library and takes about half a minute.

| Command | What it checks |
|---|---|
| `python3 checks/certify.py` | The finite check behind Theorem 2 and one polynomial identity for Theorem 3, in whole-number arithmetic with safe rounding. The expected output is [certificate.txt](checks/certificate.txt). |
| `python3 checks/crosscheck.py` | 792 cases straight from the definition, with safe rounding. An illustration: no proof uses it. |
| `python3 checks/refinements.py` | The table above, the examples at 90 percent load and at $`\rho=2`$, and the [refinements](refinements.md). Its part C is exact and is used in that file. The rest is floating point. Written by the page builder, output in [refinements.log](checks/refinements.log). |

The programs in `audit-opus/code/` are the referee's, with their output in the `.log` files. They are not part of `verify.sh`, and `ser.py` runs for some minutes. They need mpmath or sympy, and `bmp.py` and `cap.py` also need `checks/` on the Python path.
