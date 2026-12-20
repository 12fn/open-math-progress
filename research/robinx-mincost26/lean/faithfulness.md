# What the kernel checks

The reference for the cover conditions is [van Doornmalen et al., Problem 1 (SRR), p. 2](https://arxiv.org/pdf/2210.08292#page=2). For directed games and prices use [Van Bulck et al., RobinX, pp. 2 and 7](https://biblio.ugent.be/publication/8623970/file/8624025.pdf) and [the repository paper, §4.4](https://biblio.ugent.be/publication/8660937/file/8660938.pdf#page=7). The concrete data come from the [instance](../data/MinCost26.xml).

| Mathematical object | Lean definition in namespace MinCost26 |
|---|---|
| 26 teams | `teams` is the list of natural numbers below 26. |
| Single round robin match set M | `pairs` lists all pairs (i,j) of teams with i < j, nested in increasing index order. |
| A directed game, with home listed first | `Game` is a pair of natural numbers. `unordered` puts the smaller endpoint first for the cover test only. |
| Rounds R and assignment | A `Schedule` is a list of lists of games. The first conjunct of `Feasible` requires 25 rounds. Positions in the outer list give the rounds, starting at 0. |
| One game per team per round | For every round, `endpoints` lists both participants of every game. Its permutation equality with `teams` requires each valid team exactly once and excludes any other ID. In particular, loops are impossible. |
| Every pair meets once | `meetings` collects canonical unordered pairs over the whole list. Permutation equality with `pairs` includes multiplicities. |
| Total CR cost | `total` adds `charge` over indexed rounds, using the original ordered endpoints. `costs` stores the whole tensor in order [slot][home][away]. All entries are nonnegative, so natural arithmetic suffices. The default lookup value cannot be reached for feasible inputs because the table dimensions are 25 × 26 × 26 and all indices are in range. |
| Improvement | `improvement` checks the reference and proves existence of a feasible schedule of the stated smaller cost. |

The Boolean checker rearranges lists. The structural induction lemmas `put_perm` and `reorder_perm` prove the rearrangement preserves multiplicities, for **any** comparison function. Thus agreement with the explicit target lists suffices. The `sound` lemma gives the mathematical permutation conditions. All four concrete feasibility and cost tests use `decide +kernel`. The final theorem has the dependencies printed by `#print axioms`. The development needs only Std from the specified Lean 4.33.1 toolchain. No Mathlib build is necessary.

The kernel sees literal data. It does not parse XML. [generate.py](generate.py) independently reads the fixed files by attribute name using a text scanner and emits [Data26.lean](Data26.lean). The rerun script checks byte equality to the regenerated data before compiling. The separate ElementTree audit checks the original XML, including the SHA-256 of the instance and the actual price domain. This gives a short auditable translation boundary. The restriction to slots 0–24 and the inconsistency in available slot metadata are explained in [proof.md](../proof.md). The lower bound is a separate checked integer proof outside Lean.
