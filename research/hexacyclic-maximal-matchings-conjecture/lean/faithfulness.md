# What the Lean files establish

Run from the problem directory with
`FC=~/lean/formal-conjectures ./lean/run.sh`. The wrapper reads the installed
package build paths, runs Lean 4.33.1 on each file with two worker threads,
and prints the axiom dependencies. No project checkout is modified.
`FC=~/lean/formal-conjectures python3 lean/mutate.py` submits corrupted
inputs separately on standard input.

## Five.lean

This proves a graph-level negation of the minimum clause. No transfer
formula enters the theorem.

| Source, Chen–Huang–Lei | Lean meaning |
|---|---|
| p. 622, edges and shared vertices | A natural number encodes a set of vertices by the positions of 1 bits. `edge_vertices` proves that `edge a b` has exactly the indicated endpoints. `Hits` asks for a common vertex. |
| p. 622, matching | `Matching m` requires distinct members of a finite edge set to have no common vertex. |
| pp. 622–623, maximality and total count | `zeta g` counts the members of the powerset of the edge set satisfying `MaximalIn g`. This predicate requires a matching that cannot be extended by any one omitted edge. Any proper matching extension would supply such an edge. Isolated vertices do not affect this definition. |
| p. 624, cyclic word and perimeters | `ring h w` joins $h$ blocks and `F` takes their edge set. Only indices $0,\ldots,h-1$ of `w : ℕ → Letter` are used. Every length-$`h`$ word extends to such a function. |
| p. 624, types | `block h i` represents hexagon $i+1$, whose left rung is $(i,i+h)$ and right rung belongs to the next block modulo $h$. Internal labels are $2h+2i$ and $2h+2i+1$. The top and bottom length pairs for `alpha,beta,gamma` are $(2,2),(1,3),(3,1)$. |
| p. 637, minimum | `refutation` negates the universal inequality for these word graphs. It uses $h=5$, `mixed` = BBBCC, `helical` = BBBBB. |

The identification with the paper's cylindrical graph model, including
the distance argument and embedding, is made in Section 2 of
[proof.md](../proof.md). No geometric embedding predicate is postulated
in Lean. The independent graph checker tests the distances and the cycle
intersections on both examples.

**Why the algorithm proves a cardinality.** `sol s r u` is the finite
set of matching completions on remaining edges $s$, avoiding already
covered vertices $u$, that ensure every edge in $r$ has a covered end.
`zeta_eq` proves the initial correspondence. `split_count` proves the
skip/take split by disjoint union and injective insertion. `count_eq`
handles interleaved edge tests. A test is permitted only once no pending
edge can affect it. `certify` needs the choices, tests, schedule validity,
absence of duplicate choices, self-incidence and the computed value.
The two instantiations discharge all six obligations by `decide +kernel`.
Thus even the scheduler's suitability on each input is checked.
`mixed_count` and `helical_count` are exact cardinality equalities.

## Tables.lean

This is an additional kernel verification of **arithmetic** for the paper
proof. Its theorems are closed Boolean equalities. The following
interpretation of the encoding is a paper argument. Neither it, the
transfer bijection, nor the cyclic reductions for all lengths were
formalized as Lean implications.

Set $b=2^{100}$. A family of $n$ matrices packs row $i$ as
$\sum_{s=0}^{n-1}\sum_{j=0}^7 X_s[i,j]b^{8s+j}$.
The rows are in the order of Section 3. `unit` holds the identity.
`A,B,P` are left matrix multiplication by row addition and permutation,
as can also be read from the first, second and fourth arrays in
`certificates/matrices.txt`. Thus `P (B (P x))` prefixes C and `B (P x)`
prefixes D. `cat` shifts by a whole family's width and adds. By induction,
successive applications of `anyABC`, `angular` or `anyBD` insert all
permitted letters exactly once per position. Identical expansion on the
two sides of a comparison gives matching orders. `units` processes all
64 choices of a row to read and a row to place it in, zeroing all other
rows. This is left multiplication by all matrix units.

There can be at most 34 letter matrices in any product here, including
two length-16 padded units and two D's. The maximum row sum of the
letter matrices is at most 6, and matrix units and P have row sums at
most 1. Every entry is therefore at most $6^{34}$, and even sums of
eight such entries plus the largest threshold fit below $2^{99}$
(use $`6^5<2^{13}`$). The row additions have no carries between digits.
In `traces`, shifting each row by its row index in digits aligns
diagonal entries at positions $8s$, which the mask keeps. The unused
positions sum at most eight entries each as well.

For a difference test at threshold $k$, digit
$2^{99}+a-(c+k)$ is in $[0,b)$, and its high bit is set iff
$a-c\ge k$. This explains `ge` and `traceGE`. The tests at $k$
and $k+1$ certify the exact minimum margin. For `countLT`, high-bit
flags are shifted into positions $8s$ and reduced modulo $b^8-1$.
This gives their sum since there are at most $3^{10}$ flags in a
short-word calculation. Subtracting from the family size counts traces
below the threshold.

* `row1`–`row7` check the seven margins in Section 4.
* `h5`–`h10` check the four end values, representative traces, and exact
  multiplicities by evaluating the counts below each value and below its
  successor. Rotations and side exchange account for these multiplicities.
  A single marked position gives $2h$ words when its side can vary.
  With two constant angular runs, there are $h$ rotations and side
  exchange doubles that number unless the runs are equal. The all-A
  orbit has size one and the all-angular constant orbit size two.
  The Python verifier also compares the full lists of words.
* `upperPair1` through `longLong` check the seven additional margins in
  Section 6. `shortShort` checks both orders of the two short gaps.
* The exploration of higher ranks in CONJECTURES.md is separate and is
  checked in Python only.
