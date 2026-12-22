# What Lean checks

The endpoint theorem is `Moran.interval` in [Interval.lean](Interval.lean).
The independent continuity argument in [Main.lean](Main.lean) gives the
existential version `Moran.simultaneous`. Both specialize to the same graph.
The model is the one in [Svoboda et al., arXiv:2401.14914,
pp. 3–4](https://arxiv.org/pdf/2401.14914#page=3).

## State space and graph

* `Site` is $\mathrm{Fin}\ 128$. A state is a Boolean function on
  vertices, true for a mutant. `bit` returns its real 0/1 indicator.
  `seed v` has a single mutant at $v$. `move x v u` copies $u$ into $v$.
* `Net.adj` is a Boolean relation, so there is no multiplicity or edge
  weight. `Net.Valid` requires symmetry, no loops, and a positive global
  integer $L$ with $`d_v\,\mathrm{fac}(v)=L`$ at every vertex. Thus no
  vertex is isolated and the factors are forced. `Net.Connected`
  requires an edge across every nontrivial cut. This is equivalent to
  connectedness since a proper connected component would violate it,
  and a path joining opposite colors crosses the cut.
* [Data.lean](Data.lean) defines the adjacency lists of the witness.
  [encode.py](encode.py) makes them from vertex predecessors, except that
  1, 2 and 65 have parent 0, then adds edges 62–64 and 125–127. This is
  precisely the graph in [proof.md](../proof.md). The theorem
  `Moran.layout` verifies adjacency against this edge description and
  checks the degree bound of three. The witness uses
  $L=6$. The benchmark `K` has adjacency $i\ne j$ and $L=127$.

## Transition law and event

`Net.rho bd r` uses $s=r-1$. `bd = true` means Birth–death.
The site indices in rates are target then parent. [Rules.lean](Rules.lean)
defines a rate for every ordered pair, including zero rates.
[Model.lean](Model.lean) divides by the sum of the rates in `step`.
For $u\sim v$ this gives the following transition probabilities.

* For true, the rate is $(L/d_u)(1+s x_u)$. Summing over targets and
  parents gives $L\sum_u (1+s x_u)$, so the probability is fitness
  divided by total fitness, times $1/d_u$.
* For false, the rate is $(L/d_v)(1+s x_u)/(1+s p_v)$ with $p_v$
  the fraction of mutant neighbors. Its sum over parents of any one
  target is $L$, so the probability is $1/128$ times the parent's
  fitness divided by the total fitness among the target's neighbors.

The global scale cancels. These identities relate the normalized-rate
definition directly to the two sampling rules in the paper. They are
explanations of the definition, not additional hypotheses in the proof.

`hit R t x` starts at the indicator of all-mutant and iterates the
normalized transition operator $t$ times. It is exactly the probability
of being all-mutant at time $t$, by conditioning on the first update.
All-mutant is absorbing, so this is the probability of fixation by
time $t$. Its supremum over natural times is the probability of eventual
fixation by continuity from below. Lean defines `fixProb` directly by
this supremum and proves harmonicity by monotone convergence of these
real numbers and finite sums. It does not need a path-space construction
or an assumed absorption time bound. `Avg` is the unweighted average
over the 128 singleton seeds.

## Certificate and comparison

* [Pair.lean](Pair.lean) proves the coefficient identity with **ordered**
  disagreements. [Rules.lean](Rules.lean) checks the source for both
  processes. The witness uses $S=10^{10}$ and multiplies both the
  linear weights and the quadratic coefficients of the paper proof by
  $S$. Their common normalization cancels. [Verify.lean](Verify.lean)
  computes local integer tests using neighbor lists.
  [Sound.lean](Sound.lean) connects these to the real-valued conditions.
* The large literals in [Data.lean](Data.lean) store rows of the text
  certificate as base $10^{11}$ integers, column zero least significant.
  The checker uses division and remainder. [Graph.lean](Graph.lean),
  [Birth.lean](Birth.lean), [Death.lean](Death.lean) and
  [Caps.lean](Caps.lean) use kernel decisions. Rebuilding also compares
  the regenerated source to the saved file. The validity of the theorem
  for the explicit Lean witness is independent of the encoder and solver.
* Lean uses **strict** signed drift at mixed states. A maximum argument
  compares a candidate to the harmonic fixation probability. On the
  witness, strict residuals imply connectedness since a cut without
  crossing edges would have zero drift. For the complete graph with
  $L=127$ and $S=1$, [Complete.lean](Complete.lean) uses off-diagonal
  coefficients $(1+10^{-6})/2$ for Bd and $(126+10^{-6})/2$ for dB.
  The small increase over the equality table makes upper drift strict
  and keeps the row cap 64. The proof in [Quant.lean](Quant.lean)
  uses the per-event sign $(x_u-p_v)(x_u-x_v)\ge0$ for dB, with
  $p_v$ replaced by zero for Bd. The resulting denominators are
  $1+66s$ and $1-64s$. [Interval.lean](Interval.lean) compares these
  slightly more conservative bounds directly. It includes equality
  at the stated upper endpoint.
* The formal theorems concern fixation inequalities. The derivative
  corollary, meeting-time identity and supplementary length survey
  are outside the formalization. Rebuild and mutation commands appear
  in [README.md](../README.md).
