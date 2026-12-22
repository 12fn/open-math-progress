# Adaptive tournaments with a stake for both players

The question is from Marco Faella and Luigi Sauro, [Irrelevant matches in round-robin tournaments](https://doi.org/10.1007/s10458-020-09483-6), Autonomous Agents and Multi-Agent Systems 35, article 5 (2021), immediately after Theorem 13.

> It is an open problem whether there exist strongly relevant round-robin point-based tournaments for arbitrarily large n.

We prove existence at each of 9, 10 and 11 players by certificates. We also prove a necessary condition for any unbounded family in [the second part of the proof](obstruction.md). Neither establishes such a family or excludes one.

## The rule checked at each match

One match is played at a time, one per unordered pair along each path. Each has a winner, worth one point, and a loser, worth zero. The final ranking is by points, allowing ties. Let $`s_i`$ be points to date, $`r_i`$ the degree in the graph of unplayed matches, and $`I_i=[s_i,s_i+r_i]`$. A participant $`i`$ in the next match has a stake in the paper's sense if and only if

```math
\exists j\ne i\quad s_i\le s_j+r_j\quad\text{and}\quad s_j\le s_i+r_i .
```

In particular $`j`$ may be finished. This is the combination of Theorems 4 and 5. For $`s_j\ge s_i`$ only the second inequality needs checking, giving the paper's test with $`\theta_i`$. The other ordering gives the test with $`\lambda_i`$. The following independent argument spells out why the criterion still works with adaptive schedules.

Couple the two children by fixing winners of **all** other unplayed pairs. Each assignment gives exactly one path from each child, whatever the orders of play. It has the same positive probability in both under the paper's beliefs (fixed pairwise probabilities strictly between zero and one, multiplied along the path). Changing a loss to a win increases $`i`$'s score by one, decreases the opponent's by one, and leaves all other scores unchanged. Every comparison from $`i`$'s perspective therefore weakly improves. Under admissibility in §4, improving at least one comparison strictly, with none worse, is strictly preferred. If one assignment does this, at the cut just after its worse preference class the cumulative probability strictly decreases, and at no cut can it increase. This gives strict stochastic dominance as required by Definition 1. If all comparisons are fixed, weak dominance holds in both directions for each paired ranking, so the distributions coincide.

For completeness, suppose $`I_i`$ meets $`I_j`$. For each assignment above let $`D`$ be the final difference (points of $`i`$ minus those of $`j`$) in the loss child. In the win child it becomes $`D+h`$, where $`h=2`$ for the current opponent and $`1`$ otherwise. The least possible $`D`$ is $`s_i-(s_j+r_j)`$, obtained by having $`i`$ lose all and $`j`$ win all, and the greatest possible $`D+h`$ is $`s_i+r_i-s_j`$ by the reverse prescription. These extrema are compatible with the specified current result even if $`i,j`$ still have to play one another. The first is nonpositive and the second nonnegative. Moving from the first assignment to the second by flipping individual results changes $`D`$ by at most two at a time. Consequently some $`D`$ lies in $`[-h,0]`$ (no integer step of size at most two skips that whole interval). This strictly improves the comparison, counting entry into or exit from a tie. Conversely if all other intervals are disjoint from $`I_i`$, every comparison of $`i`$ is fixed. This proves the test without assumptions about a search heuristic.

## Finite proof

Use the records checked by the standalone program [checks/check.cpp](checks/check.cpp). The binary format uses zero-based indices and little-endian unsigned 32-bit words. Its first two words are the player count and the number of internal records. Record zero is the root. A record consists of two one-byte players, then two branches in order of winning player (first named, then second named). Each branch contains a destination word and a permutation of $`n`$ bytes taking current player labels to child labels. The all-ones word denotes termination. No scores or graph hashes are trusted.

The checker assigns the root all pairs and zero points. It processes records in discovery order. Every record must already have been reached. For each record it checks the chosen pair is present and checks both participants by the test above. On each branch it deletes exactly that pair, awards one point to the designated winner, verifies a bijection and transports **all** points and remaining pairs. A terminal reference must have no pairs left, and conversely. An internal reference must be in range. If known, the transported state must agree exactly with its assigned state. Otherwise it gets that state. File length and count are checked as well.

Induction on the remaining number of pairs now proves that each reachable record supplies a strongly relevant continuation. The permutations merely change names, and every internal arc decreases the number of pairs. Thus cycles are impossible. Unfold the DAG, composing the changes of labels, to obtain the required binary tree on the original players. The test at a node is independent of how any descendant changes labels or chooses the next pair. In particular the homologous paths used in the proof couple outcomes by **original** player names.

The search uses degree, score and information about neighbors to order players, identifies positions up to translations and reflections for discovery, and omits some choices. It can reuse a finished player's protection of both unit score segments incident to its score. A unit segment inside a player's interval with no other interval touching it rules out a solution by the first lemma in the second part. The search also favors completing a player before playing many matches among the other active players. Its success cache can use fingerprints. None of these choices is a premise of the finite proof. A failed search is inconclusive.

## What to reproduce

Run `bash verify.sh` as described in the [README](README.md). The source files [small.cpp](checks/small.cpp) for 9 and 10 and [policy.cpp](checks/policy.cpp) for 11 write the records to standard output. Use the two arguments `9 2`, `10 2` or `11 3`. The second is a search width. Use the build flags in the script and keep assertions enabled. Each run starts with empty caches. Moves are tried in deterministic order. The 11-player generator limits its success cache to about 51 million entries. None of the successful runs needs to fall back to a different search.

[SHA256SUMS](checks/SHA256SUMS) gives the hashes of the original **uncompressed** streams. The two checks of these streams are independent of the hashes and of the generators. The [referee checker](audit-opus/mychk.cpp) uses the two one-sided score tests and also reports a diagnostic count of paths. The proof uses exact state equality and induction. The path count is unnecessary. The negative tests in [mutate.py](checks/mutate.py) damage the 9-player stream, including an otherwise legal prefix with a missing stake.

The two extra graph statistics printed by the main checker use the number $`m`$ of players with games left, the number $`q`$ of remaining pairs and the smallest positive remaining degree $`d`$. The number of pairs already played among these players is $`\binom m2-q`$. After removing one of minimum degree the corresponding number is $`\binom{m-1}2-q+d`$. These are properties of individual schedules. See [the structural restriction](obstruction.md) for the limitation on keeping these numbers small.

A reader following a single path can use [play.py](checks/play.py) with a regenerated file. It announces matches in the original numbering and lists the other players whose comparisons could change. At end of input it stops after announcing the next game. A list of winners, one per line, therefore also works as input.
