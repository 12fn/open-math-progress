# Open questions

We state no new conjecture. These questions are left open by [proof.md](proof.md) and [extension.md](extension.md). Below, $`M(n)`$ is the smallest possible total deviation for $`n`$ teams.

1. **How far is the true minimum from $`n^2/4`$?** We prove $`n^2/4-1\le M(n)\le n^2/4+O(n)`$, with a very large constant in the linear term. Does $`M(n)-n^2/4`$ grow at all?

   *Evidence.* $`M(8)=20`$, which is 4 above $`n^2/4`$, and $`M(10)=36`$, which is 11 above. Two values say little about growth.

2. **What is the smallest $`n`$ for which $`M(n)`$ reaches the lower bound?** The bound is $`n^2/4`$ if 4 divides $`n`$ and $`n^2/4-1`$ otherwise. It may never be reached.

   *Evidence.* It is not reached for 8 teams (20 against 16) or for 10 teams (36 against 24). For 12 teams we only know $`36\le M(12)\le70`$.

3. **Is there a practical method that comes near $`n^2/4`$?** The construction in Section 4 of proof.md starts at about 8.6 billion teams.

   *Evidence.* The schedules for 128, 130, 256 and 258 teams in `checks/certificates/` have totals 4864, 5376, 18176 and 19456. That is 1.19, 1.27, 1.11 and 1.17 times $`n^2/4`$. They come from a method that is not guaranteed to work for other sizes. The referee also built 16 complete schedules with 9,600 to 9,646 teams from the text of Section 4 with a smaller constant and some rules relaxed, at 1.18 to 1.19 times $`n^2/4`$.

4. **How small can the largest deviation of a single pair be?** It is always at least 2, by Section 4 of extension.md.

   *Evidence.* A cap of 2 can be met for 8, 10, 12, 14 and 16 teams. We do not know whether a fixed cap works for all sizes.

5. **What does a cap cost?** If no pair may deviate by more than $`L`$ slots, how small can the total be?

   *Evidence.* The best schedules we have for 8 and 10 teams contain single deviations of 4 and 5. With cap 2 our totals are 32, 60, 70, 120 and 152 for 8 to 16 teams, without any attempt to make them small.

6. **Are Hoshino's upper bounds for the other norms of the right order?** For $`p\ge2`$ we have the lower bound $`(n^2/4-1)^{1/p}`$, against Hoshino's upper bound $`n^{1+1/p}`$. The author conjectured that the upper bounds are close to optimal. We have no evidence for or against this when $`p\ge2`$.
