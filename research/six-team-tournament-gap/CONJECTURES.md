# Open questions

We state no new conjecture. Our computations cover only six teams, so they show no trend.

1. **The heuristic as it is described.** The procedure in Section 6 of [Hoshino and Kawarabayashi](https://arxiv.org/abs/1401.6049) fixes one order of the teams and uses only the schedules that are optimal for the line distances in that order. What is its largest possible loss with six teams? If the order may be any shortest path through the cities, the loss can be at least 3/43: their own 43-trip example costs 46 in the order t1, t3, t2, t5, t4, t6. The answer depends on the rule for choosing the order. This is the number a user of the heuristic would care about.
2. **The best of all orders.** Suppose the procedure is run for all 720 orders, each with only its own optimal schedules, and the best result is kept. The loss is at least that of the full library, so it can reach at least 9/193. Can it be larger than 9/193?
3. **More teams.** What is $`OG_n`$ for even $`n\ge8`$? This is the rest of the paper's Problem 1. Our method lists all schedules, which is far out of reach already for eight teams. Is there a bound that holds for every number of teams?
