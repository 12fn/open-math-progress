# Remark: the same proof gives 2.52

> **Status: written by an AI referee and checked by one more AI session.** The referee found this while reading the proof of 2.53. A second AI session compared the argument line by line and repeated the computation with its own program. It has **not** been through a second full review. It is not in exact fractions, not in Lean, and no human has read it. No separate search for earlier work was made for this constant. This is why the main page does not use it.

**Statement.** Under the assumptions of [Theorem 1](proof.md#1-the-two-quantities-as-flows),

```math
K\le\frac{126}{25}P=\frac{63}{25}R=2.52\,R .
```

It holds for all metrics, and also with nonnegative item weights.

**Proof.** Read sections 1 to 5 of [proof.md](proof.md) with the same numbers $`p=\frac{83}{200}`$ and $`\lambda=\frac{23}{40}`$. Nothing in them uses the constant $`\frac{253}{50}`$. The constant enters in three places only, and in each of them $`\frac{126}{25}=5.04`$ works as well.

1. *The case $`a=b=0`$ in section 6.* The total is below $`4.94`$.
2. *The claim in section 6.* It becomes $`1+E_1+E_2\le\frac{126}{25}`$ on the same region (8). This is the computation below.
3. *The end of the proof in section 7.* It needs $`1+p=1.415\le5.04`$. ∎

**The computation.** For fixed $`b,1/X,y,\zeta`$ the variables $`q`$ and $`r`$ do not interact, so four dimensions are enough. Two programs cover the whole box.

| Program | Arithmetic | Boxes | Largest bound of an accepted box | Time |
|---|---|---|---|---|
| the referee's [interval_check.cpp](checks/interval_check.cpp) | floating point, every step rounded outward | 15,194,271 | 5.0399999998 | about 4 minutes |
| [second_check.cpp](checks/second_check.cpp) | whole numbers | 14,753,031 | 5.039999992 | about 4 minutes |

The second program was written by the checking session after it had read the first one. The two share no code, but they use the same splitting into four variables. Both rest on a C++ compiler. To repeat them:

```
g++ -O2 -frounding-math -ffp-contract=off -o interval_check checks/interval_check.cpp
./interval_check 83 200 23 40 126 25
g++ -O2 -o second_check checks/second_check.cpp
./second_check 126 25
```

**This is close to the end of the road.** The largest value of $`1+E_1+E_2`$ found numerically is about $`5.034`$. So the same argument with these numbers cannot go below about $`2.517`$, and nearby values of $`p`$ and $`\lambda`$ did not help. A bound near $`\frac32`$ needs another idea.
