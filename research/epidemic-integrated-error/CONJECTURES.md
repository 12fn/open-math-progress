# Open questions

We state no new conjecture. These questions are left open by [every-network.md](every-network.md) and [small-seeds.md](small-seeds.md). The evidence is numerical unless we say otherwise. $`I`$ is the integral of the normalised error, $`c_0`$ the seed fraction, $`w`$ the slope in the formula and $`\lambda`$ the largest eigenvalue of $`B-S`$.

1. **Networks that become homogeneous only in the limit, with vanishing seeds.** Theorem B leaves out one case: the limiting network has equal curing rates and equal row sums, and $`c_0\to0`$. When does $`I\to0`$?

   *Proved:* if the curing rates and row sums are equal along the whole sequence and the seed is parallel, $`I=0`$. If the curing rates are equal only in the limit, $`I`$ can tend to infinity for parallel seeds. The proof is at the end of section 2 of [small-seeds.md](small-seeds.md).

   *Evidence:* on the 5-cycle with curing rates $`1+d_i/\sqrt{\log(1/\epsilon)}`$, $`d=(0,\,0.4,\,-0.2,\,0.1,\,-0.3)`$, and $`\log(1/c_0)=\log(1/\epsilon)^3`$, the second referee found $`I=0.94`$, $`2.17`$, $`3.91`$ at $`\epsilon=R_0-1=10^{-2}`$, $`10^{-3}`$, $`10^{-4}`$. A full answer must compare the rate at which the curing rates become equal with $`\log(1/c_0)`$.

2. **The size of the integral for very small seeds.** Let the limiting curing rates be unequal and the seed parallel. Is

   ```math
   I=\left(\frac1w-\frac1\lambda\right)\log\frac1{c_0}+O(1)
   ```

   uniformly as $`R_0\downarrow1`$ and $`c_0\to0`$, and does the bounded term converge?

   *Proved:* $`I\le C(1+\log(1/c_0))`$, by Theorem D. For a fixed network the lower bound $`(1-2\eta)(1/w-1/\lambda)\log(1/c_0)-O(1)`$ holds for each $`\eta>0`$. The main term is exactly the integral of the difference between the two logistic curves with rates $`\lambda`$ and $`w`$, and $`1/w-1/\lambda\to K_f`$ as $`R_0\downarrow1`$.

   *Evidence:* the difference between $`I`$ and the main term, from [checks/small_seeds.log](checks/small_seeds.log):

   | Network | $`R_0-1`$ | $`\log(1/c_0)=20`$ | 100 | 300 | 680 |
   |---|---|---|---|---|---|
   | path, curing rates 1, 1.7, 0.6 | 0.1 | -0.138 | -0.143 | -0.144 | -0.144 |
   | path, curing rates 1, 1.7, 0.6 | 0.001 | -0.155 | -0.160 | -0.161 | -0.161 |
   | pair, curing rates 1, 2 | 0.1 | -0.033 | -0.034 | -0.034 | -0.034 |
   | pair, curing rates 1, 2 | 0.001 | -0.038 | -0.040 | -0.040 | -0.040 |
   | four nodes, weighted | 0.1 | -0.100 | -0.118 | -0.121 | -0.121 |
   | four nodes, weighted | 0.001 | -0.107 | -0.126 | -0.129 | -0.130 |

   Meanwhile $`I`$ itself grows from about 2.6 to 93 on the path at $`R_0-1=0.001`$.

3. **The squared error for smaller seeds.** Theorem D describes $`\int_0^\infty E^2\,dt`$ when $`(R_0-1)(1+\log(1/c_0))^2\to0`$. What is its limit when this quantity tends to a positive constant?

   *Proved:* for unequal curing rates the integral then stays above a positive constant, so the condition cannot be replaced by boundedness.

   *Evidence:* with $`\log(1/c_0)=(R_0-1)^{-1/2}`$ and parallel seeds on a path, the second referee found 0.0019, 0.0022, 0.0024 at $`R_0-1=10^{-2}`$, $`10^{-3}`$, $`10^{-4}`$.

4. **Theorem 4 and Corollary 2 of the 2020 paper.** Do they need the same lower limit on the seed for unequal curing rates? We have proved nothing here.

   *Evidence:* Theorem 4 compares the model with a homogeneous one that grows at the rate $`w`$. On a path with unequal curing rates at $`R_0-1=10^{-4}`$, the second referee found the error divided by $`R_0-1`$ to be 0.091, 0.265, 0.548, 1.707 for parallel seeds with $`c_0=0.3`$, $`R_0-1`$, $`(R_0-1)^2`$, $`(R_0-1)^6`$. With equal curing rates it stayed at 0.140. Corollary 2 builds on Theorem 3.
