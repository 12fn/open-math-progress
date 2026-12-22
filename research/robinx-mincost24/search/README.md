# Discovery code

Use [the independent verifiers](../RESULT.md) to check the conclusions. Repeating heuristic search is optional. From the project root on the same system, run each separately with GCC 13 or compatible and Python 3.

```sh
./scope search/replay upper
./scope search/replay lower
```

The wrapper uses the requested user systemd scope with a 6G memory cap and pins execution to CPUs 0–3. Each search is single threaded. All temporary replay outputs go under `logs/replay/`. The replays finish by comparing files. Floating point, compiler options, sorting ties and the C++ library can affect reproduction on another machine.

## Schedule search

`extract.py` uses line order and the published XML attribute order to make numeric input. `game.h` labels the 276 edges in lexicographic order. Variable $`276r+e`$ covers the edge row and the two corresponding team-round rows. It is charged the cheaper of the two orientations. The XML writer makes an explicit home choice. The discovery parser is deliberately separate from the certifiers.

The winning program `power.cpp` shares bookkeeping and price balancing with `walk.cpp`. It starts empty. The public games included in the input are only used for the exploratory `lns.cpp` run. Each exact-cover row has 23 incident variables. Starting with price $`q_v=c_v`$, sweep through the rows 150 times. On visiting a row add $`T\log\sum_v \exp(-q_v/T)`$ to the prices of its incident variables. This normalizes their exponential weights. For the replay use temperature 8 and round $`128(q_v/32)^{1.22}`$ to an integer for the move heuristic. The original costs remain the scoring function.

Choose a random uncovered row and insert an incident variable, evicting all conflicting variables. Evaluate moves by the change in heuristic prices, a penalty per eviction, a short tabu memory and random noise. Each complete cover is scored. Keep a pool of at most 40 distinct scores, restart from perturbed solutions, and periodically clear the pool. The winning replay uses seed 2 through iteration 333942630. A second parameter setting produced the same witness, saved in `logs/u1.xml`. The full commands after compiling as in `replay` were equivalent to

```sh
./scope logs/replay/power 1 1500000000 logs/replay/one 7 3 73 465 14 1.05 <logs/replay/input
./scope logs/replay/power 2 1500000000 logs/replay/two 8 3 64 430 0 1.22 <logs/replay/input
./scope logs/replay/power 3 1500000000 logs/replay/three 7 3 63 375 6 0.90 <logs/replay/input
```

The exploratory programs are round-based restricted exact cover (`lns`), ejection walks with varying or fixed penalty (`walk`, `fixed`), full-solution restarts (`elite`), biased relinking (`relink`) and partial-solution restarts (`partial`). See [NOTES.md](../NOTES.md). No exhaustive conclusion follows from unsuccessful runs.

## Lower bound

`cuts.cpp` uses a primal-dual interior-point iteration with a dense regularized Cholesky factorization. It drops the redundant team constraints of the final round. `parity.h` tries to grow subsets of exact-cover rows with small fractional parity boundary, meaning low total weight of variables meeting the subset an odd number of times. On a fractional exact cover this weight equals the size of the subset less twice the left side of its counting inequality. For an odd set a boundary below one thus gives a violated inequality. This heuristic need not find all violations. The earlier `lp.cpp` version only tried subsets from individual rounds.

To make a certificate, round the team and cut prices to millionths, clamp cut multipliers to nonpositive values and set each edge price to the minimum remaining slack across its rounds. Remove zero-multiplier cuts. The verification uses no floating point. All proof obligations are explained in [proof.md](../proof.md).
