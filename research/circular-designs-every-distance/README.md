# Can one circle of plots be balanced for neighbours at every distance up to k?

> **Checking status (22 December 2026): AI-generated, read by AI referees only, no human review.** Most of the mathematics was written by an AI agent (OpenAI GPT-6.3 Astra, via Codex). Theorems 1 and 3, and the construction behind Theorem 2, were then attacked by separate AI referees from another vendor (Anthropic Claude), which found no error in the mathematics. One of these referees also lowered the bound in Theorem 2 to 1,700,000. That improvement was refereed by a separate Codex session. It belongs to the same model family as the main author, so this is a weaker check. It found two gaps in the proof and gave repairs, which have been applied. A further AI referee (Anthropic Claude, in a separate session on our other machine) then read the final text of all three proofs, including the corrected lemmas, recomputed every number used for Theorem 2 with its own programs, and built complete circles of orders 17,532 and 17,550. It found no error in the theorems and asked for small corrections to the text, which have been made. **Lean checks only finite data and local lemmas.** None of the three theorems is proved in Lean.

**Yes, for every k, once the number of treatments is large enough.** Aldred, Bailey, McKay and Wanless asked in 2014 whether such circles exist beyond two distances, apart from one example with 17 treatments. We prove that for each $`k`$ there is a number $`N(k)`$ such that every order $`n\ge N(k)`$ has a single circle balanced at all distances $`1,\ldots,k`$. For three distances we show here that $`N(3)=1\,700\,000`$ is enough. *(23 December 2026: a [later page](../three-distances-from-408/README.md) lowers this to 408.)* For four or more distances we have no explicit value of $`N(k)`$.

**Links:** [proof for every k](proof-every-distance.md) and its [seed lemma](seed.md) · [three distances from 1,700,000](three-distances-explicit.md) · [later page: three distances from 408](../three-distances-from-408/README.md) · [prime-power orders](prime-power-orders.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean files](lean/README.md) · referee reports [on every k](audit/referee-every-distance.md), [on prime-power orders](audit/referee-large-orders-and-prime-powers.md), [on three distances](audit/referee-three-distances-explicit.md)

## In plain words

You want to compare $`n`$ treatments, and the plots lie in a circle. The source paper starts from a real case: a marine biologist hung samples around the wall of a round tank. A plot may be affected by the treatment next to it. So a fair design lets every treatment have every other treatment as its right-hand neighbour equally often. If effects reach further, the same should hold for second neighbours, third neighbours and so on. The same circles can order the treatments of one patient in a trial over many periods, when a treatment still has an effect some periods later.

The shortest circle of this kind that never puts a treatment next to itself has $`n(n-1)`$ plots. Then each ordered pair of different treatments occurs exactly **once** as (plot, next plot), exactly once as (plot, second plot along), and so on up to distance $`k`$.

**Example (17 treatments, from the source paper).** Name the treatments $`*,0,1,\ldots,15`$. Start with the 17 plots

```text
* 0 2 11 12 9 15 6 11 14 12 0 11 5 1 9 8
```

Append the same row with 1 added to every number, then with 2 added, and so on up to 15, counting modulo 16 and leaving $`*`$ alone. The result is a circle of 272 plots. Take any two different treatments, say 3 and 7. Going round the circle, there is exactly one place where 7 comes directly after 3, exactly one where it comes two plots after 3, and exactly one where it comes three plots after 3.

Why is this hard? It is much easier to share the pairs among *many* separate circles, and for large $`n`$ that has long been known to be possible. One would then like to cut the circles open and join them into one. But every cut changes the neighbours at distances $`1,\ldots,k`$ around it. The proofs make many cuts at the same time, chosen so that the pairs lost at one cut reappear at another, at every distance at once.

## Exact statements

A *circle of order $`n`$* is a cyclic word $`s`$ of length $`n(n-1)`$ on $`n`$ letters. It is *balanced at distance $`j`$* if the pairs $`(s_i,s_{i+j})`$, with positions counted around the circle, run through all ordered pairs of different letters, each exactly once. In particular no letter is paired with itself.

**Theorem 1.** For every $`k\ge1`$ there is a finite $`N(k)`$ such that for every integer $`n\ge N(k)`$ there is one circle of order $`n`$ that is balanced at each of the distances $`1,\ldots,k`$. ([proof](proof-every-distance.md))

**Theorem 2.** For $`k=3`$ this holds for every $`n\ge1\,700\,000`$. ([proof](three-distances-explicit.md); a [later proof](../three-distances-from-408/proof.md) gives every $`n\ge408`$.)

**Theorem 3.** For every $`k\ge1`$, every odd prime $`p`$ and every $`d\ge100(k+1)^2`$, there is one circle of order $`n=p^{2d}`$ that is balanced at each of the distances $`1,\ldots,k`$. ([proof](prime-power-orders.md))

Theorem 1 uses [Wilson's theorem](https://doi.org/10.1016/0097-3165%2875%2990067-9) (1975) on pairwise balanced designs as an outside result. The referee relied on the statement in the [Encyclopedia of Mathematics](https://encyclopediaofmath.org/wiki/Pairwise_balanced_design) and did not see the 1975 paper itself. Theorem 1 gives all large orders, but its proof produces no usable value of $`N(k)`$. Theorem 3 gives only some orders, but names them. The proof of Theorem 2 needs a computer for finitely many cases. The proofs of Theorems 1 and 3 do not.

The source is Aldred, Bailey, McKay and Wanless, [*Circular designs balanced for neighbours at distances one and two*](https://doi.org/10.1093/biomet/asu036), *Biometrika* 101 (2014), 943–956 ([open copy](https://users.cecs.anu.edu.au/~bdm/papers/CircularDesigns.pdf)). They call these circles *idempotent Eulerian circular sequences*. At the end of §5, on p. 949, after the example of order 17, they write

> It remains an open question as to what other examples of this type exist. It is also not clear whether an idempotent Eulerian sequence can be balanced at greater distances.

## What is known and what is not

| distances | orders with one balanced circle | source |
|---|---|---|
| 1 | every $`n\ge2`$ | easy: an Euler circuit |
| 1, 2 | every $`n\ge6`$, impossible for 2 to 5 | Aldred, Bailey, McKay and Wanless |
| 1, 2, 3 | 17 | Aldred, Bailey, McKay and Wanless |
| 1, 2, 3 | 18 | follows from formulas and tables of Henriksson, Tufte and Davarashvili, see [prior work](PRIOR_WORK.md) |
| 1, 2, 3 | 19 to 33, and every odd multiple of 243 | our [earlier page](../three-distance-circular-designs/README.md) |
| 1, 2, 3 | 17,443, 17,532, 17,540 and 17,550 | complete circles built by two referees' programs |
| 1, 2, 3 | 116,376 to 190,304; 407,065 to 508,950; 557,698 to 796,250; 912,987 to 1,151,928; 1,168,537 to 1,560,650; 1,697,376 to 1,699,999; and many orders between these runs | same proof as Theorem 2, see [§7](three-distances-explicit.md#7-remarks) |
| 1, 2, 3 | every $`n\ge1\,700\,000`$ | Theorem 2 |
| 1, 2, 3 | 34 to 39, 41, 43, 59 orders from 273 to 398, and every $`n\ge408`$ | [later page](../three-distances-from-408/README.md) |
| 1 to k, for each fixed k | every $`n\ge N(k)`$, and the orders in Theorem 3 | Theorems 1 and 3 |

* **Three distances, orders 34 to 1,699,999.** Lemma 3 of the proof and the odd multiples of 243 settle 1,131,507 of these 1,699,966 orders. The [later page](../three-distances-from-408/README.md) settles all of them except 306 orders between 40 and 407, which are open as far as we know.
* **Three distances, orders 9 to 16.** Not settled here. Orders up to 5 are impossible, because they already fail for two distances. Orders 6, 7 and 8 are impossible as well. Two separately written exhaustive computer searches agree on this ([one of them](checks/small_orders.cpp)); there is no hand proof.
* **Four or more distances.** We do not know any explicit $`N(k)`$, nor the smallest order that works.

## How the proofs work

* **Start with many circles.** Divide the treatments into groups. A transversal design splits the pairs between different groups into many small blocks, and each block gets its own circle or circles.
* **Cut in a coordinated way.** Cut many circles at once and reconnect them. The cuts are indexed by points of a finite plane, so that at each distance the new pairs are the old pairs in another order.
* **Join everything into one circle.** The reconnections are chosen so that following the new circle visits every piece. For Theorem 1 the block sizes $`h`$ and $`h+1`$ are both needed, and the spare circles are inserted in pairs.
* **Pairs inside a group.** The circles for these pairs share only one letter with any block. Cuts in many different blocks together provide the partners. For three distances 24 blocks do this, listed explicitly.

## Limits

* These are existence theorems. The circles have $`n(n-1)`$ plots, which is about $`2.9\cdot10^{12}`$ for $`n=1\,700\,000`$. They are not designs that anyone would plant. For small sizes see orders 17 to 33 on the [earlier page](../three-distance-circular-designs/README.md), and orders 34 to 39, 41 and 43 on the [later page](../three-distances-from-408/README.md).
* We say nothing about statistical optimality at three or more distances. The source paper discusses optimality for its own designs.
* The version with many circles instead of one is **not new**. It follows from work of Lamken and Wilson, of Hartmann, and of an earlier Zhang. We claim only the single circle. See [prior work](PRIOR_WORK.md).
* One paper that cites the source, by [Xiande Zhang](https://doi.org/10.1002/jcd.21711) (2020), has a section on "k-difference sequences" that we could not read. It is the closest work we have not checked, so we cannot exclude an overlap.

## Credit

* **The question, the case of two distances, the construction from one developed row (their Proposition 1) and the example of order 17** are due to Aldred, Bailey, McKay and Wanless.
* **Order 18** can be read off a formula in [a deposit by Adam Henriksson](https://doi.org/10.5281/zenodo.25361393), which is about quasigroups and does not mention circles.
* **Pairwise balanced designs with prescribed block sizes** for all large orders are due to R. M. Wilson.
* **What we add** is the three theorems above for a single circle.

We found no earlier proof of them. The search was limited, and we do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Running the checks

From this folder, run `bash verify.sh`. It takes about a minute. The Python programs need only the standard library. The range check for Theorem 2 needs `g++`. The Lean step needs `lean` on the path and a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. We used Lean 4.33.1. If `g++` or Lean is missing, the script says which steps it left out.

| Command | What it checks |
|---|---|
| `python3 checks/three_distances.py` | The circles of orders 17 to 33, the strong circle of order 27, the table for the field of order 25, and the 24-block attachment, including one complete attachment on 650 letters. |
| `python3 checks/join_parameters.py` | The 71 joins used for Theorem 2, and the grid of group sizes for the infinite range. |
| `python3 checks/prime_powers.py` | Small cases of the switches in Theorem 3, and its inequalities at 108 choices of parameters. |
| `bash checks/referee/run.sh` | The referee's C++ programs: the joins again, and a certificate for every order from 1,700,000 to 8,000,000 and in the runs listed above. |
| `bash checks/referee/run.sh circle` | Builds the complete circles of orders 17,443 and 17,540 and reads every position. Needs about 1 GB of memory. |
| `checks/small_orders.cpp` | Exhaustive search for circles of order n balanced at distances 1 to k. Compile with `g++ -O2` and run with the arguments `8 3`, for example. Takes under a minute. |
| `bash lean/check.sh` | Compiles the Lean files and checks which axioms they use. |
| `bash verify.sh` | All of the above except the two large circles. Add `--circles` for these. |

The computations for Theorem 1 were made by its referee and are described in the [report](audit/referee-every-distance.md). They are tests, and the proof does not use them.
