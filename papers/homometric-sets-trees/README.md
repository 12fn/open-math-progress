# Larger homometric sets in trees

## In short

Think of a tree as a network of points and links without cycles. The distance between two points is the number of links between them. Choose some points and write down all distances between them, with repetitions. Now choose the same number of *other* points and do the same. If the two lists are equal, the two sets of points are called **homometric**.

**A small example.** This tree has ten points:

```text
              p   r
              |   |
  1---2---3---4---5---6---7
              |
              q
```

The sets {1, 4, 6, p, q} and {2, 3, 5, 7, r} are homometric. Each has ten pairs of points:

| distance | 1 | 1 | 2 | 2 | 3 | 3 | 3 | 4 | 4 | 5 |
|---|---|---|---|---|---|---|---|---|---|---|
| first set | 4p | 4q | 46 | pq | 14 | 6p | 6q | 1p | 1q | 16 |
| second set | 23 | 5r | 35 | 57 | 25 | 3r | 7r | 2r | 37 | 27 |

The two sets are not copies of each other. In the first set the two pairs at distance 1 share the point 4, in the second set they share no point.

How large are the largest homometric sets that *every* tree with n points must contain? In 2013 Radoslav Fulek and Slobodan Mitrović proved a guarantee of order $`\sqrt n`$. For *haircombs*, which are a path with at most one further path hanging from each of its points, they proved the order $`n^{2/3}`$. **We prove guarantees that are nearly linear in n:** for all trees n divided by a factor that grows more slowly than every power of n, and for haircombs $`n/\log n`$, up to a constant.

- **The improvement is asymptotic.** With the constants that we prove, the bound for trees is better than $`\sqrt{n/2}`$ only from about $`n=10^{108}`$, and the bound for haircombs is better than $`n^{2/3}`$ only from about $`n=10^{18}`$. **For smaller n the earlier bounds are better.**
- **The main question stays open.** Fulek and Mitrović "are prone to believe that the right bound in case of trees is linear in n". We neither prove nor disprove this, not even for haircombs.
- **Status:** hand proof. One AI referee checked the proof notes line by line with separate programs and found no mathematical error. Its corrections are made. The present text was written after that. A second AI referee checked it line by line with its own programs and found no mathematical error. The corrections to the wording are made. Nothing is checked in Lean, nothing is peer reviewed, and no human expert has reviewed it.

## What is proved

Let h(T) be the largest size of two disjoint homometric sets in the tree T, counted for one of the two sets. Let n be the number of points and $`\lambda=1+\lfloor\log_2 n\rfloor`$.

**Theorem 1.** For every tree T with n ≥ 2 points and every real K ≥ 2

```math
h(T)\ \ge\ \frac{n}{K\,(16000\lambda)^{1+\lfloor\log_K n\rfloor}} .
```

With the right K this gives, for n ≥ 16,

```math
h(T)\ \ge\ n\,\exp\bigl(-25\sqrt{\log n\,\log\log n}\bigr) .
```

**Theorem 2.** For every haircomb T with n ≥ 2 points

```math
h(T)\ \ge\ \frac{n}{16006\,\lambda} .
```

**When do the bounds say something?** The values are found numerically by [check/numbers.py](check/numbers.py). Fulek and Mitrović do not specify the constant for haircombs. Their proof gives about 0.198 if one ignores rounding.

| Bound | is larger than | from about |
|---|---|---:|
| Theorem 1 with the best K | 1 | $`n=10^{24.5}`$ |
| Theorem 1 with the best K | $`\sqrt{n/2}`$ | $`n=10^{107.5}`$ |
| The form with the constant 25 | $`\sqrt{n/2}`$ | $`n=10^{11000}`$ |
| Theorem 2 | 1 | $`n=10^{5.5}`$ |
| Theorem 2 | $`\sqrt{n/2}`$ | $`n=10^{11.3}`$ |
| Theorem 2 | $`0.198\,n^{2/3}`$ | $`n=10^{15.7}`$ |
| Theorem 2 | $`n^{2/3}`$ | $`n=10^{18}`$ |

**Limits of the method.** The paper also proves that the losses really occur for the construction that we use. For some haircombs neither this construction, started at an end of the comb, nor a shift of the comb along itself, the method of Fulek and Mitrović, gives more than order $`n/\log n`$. For some trees our construction, from a given root, loses more than every fixed power of log n. *These are statements about methods. They give no upper bound for h(T).*

**Small trees, computed.** We found h(T) for all 5,447 trees with at most 14 points by complete search. This is a computation, not a proof. The smallest values are:

| n | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| trees | 1 | 1 | 2 | 3 | 6 | 11 | 23 | 47 | 106 | 235 | 551 | 1301 | 3159 |
| smallest h | 1 | 1 | 1 | 2 | 2 | 2 | 3 | 3 | 3 | 3 | 3 | 4 | 4 |

## What was known, and what is new

- **The earlier bounds** are Theorems 1 and 2 of Fulek and Mitrović: $`\sqrt{n/2}-1/2`$ for trees and $`cn^{2/3}`$ for haircombs, with a fixed c > 0.
- **Their pairing strategy.** They take two paths of the same length that start at two children of the same point, put one into each set, and unite many such pairs. Our construction chooses the best of four options at each point. **Options 1 to 3 are instances of this strategy.**
- **The new kind of witness is option 4,** a group on six legs. Six paths hang from a long path. Points of both sets lie on the *same* legs, in depths chosen such that all differences between the two lists cancel. New is also the way in which the options are combined and counted. Fulek and Mitrović write that "our lower bound could be still improved by considering more general homometric sets". This is what we do.
- **Linear bounds for special trees were known.** Maria Axenovich and Lale Özkahya proved them for caterpillars, spiders and other classes.
- **For many haircombs the order n / log n was within reach.** It follows from the overlap estimate of Fulek and Mitrović if the points are spread over enough legs. Section 10 of the paper has the exact condition.
- **Very low and very long trees are immediate** from the earlier bounds in terms of height and diameter.
- **At least 73 of the 5,447 values in the table** follow from earlier work: 13 paths, 11 stars and 49 other trees.

## Why it is true

Take a long path with legs hanging from it. For three legs one can choose a few points on them for each set such that the lists of *depth plus position* agree for both sets, and also the lists of *depth minus position*. The distances do not agree yet, but the error has a simple form. A second group of three legs, with the two sets exchanged, has the opposite error, and all distances agree. Because the two other lists agree, many such groups along the path do not disturb each other.

So if the legs along a path are long in total, compared with the path, we find large homometric sets. For haircombs a count over all leg lengths finishes the proof and costs a factor log n. In a general tree the legs have branches. We cut the tree into bands, according to how much was found below each point, and use the count for paths in every band.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 16 pages. **Start here.** Section 2 is the plan in words, Sections 3 to 6 contain the complete proofs of both theorems |
| [check/example.py](check/example.py) | The example above. No largest pair in this tree consists of two copies of the same set, and no smaller tree has this property |
| [check/numbers.py](check/numbers.py) | The table of sizes and the constants of the proofs |
| [check/sixleg.py](check/sixleg.py) | The group on six legs, directly from the distances |
| [check/construct.py](check/construct.py), [check/verify.py](check/verify.py) | The construction on 13 trees with 2,593 to 4,257 points, and a separate check of all distances |
| [check/exact.cpp](check/exact.cpp) | The complete search for all trees with at most 14 points |
| [check/data/optima.tsv](check/data/optima.tsv) | Every tree with its value of h and a largest pair |
| [check/table.py](check/table.py) | Checks the list of trees and every pair in it, and counts the 73 known values |
| [check/optima2.py](check/optima2.py) | A second computation of the whole table, by another method |
| [check/referee/](check/referee/) | The AI referee's own programs: `identity.py` for the group on six legs, `tree.py` and `run_trees.py` for the construction and all inequalities on 147 trees, `exact.py` for the values up to 11 points. Comments were adapted and the need for the package networkx was removed |
| [check/run.sh](check/run.sh) | Runs the programs and compares the output with the `.log` files |

## Check it yourself

```sh
sh check/run.sh         # about ten seconds on one core, should end with ALL CHECKS PASS
sh check/run.sh long    # also the second computation of the table and the referee's programs, about a minute
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.10 or later and g++ with C++17. Only the long version needs a package, numpy.

**What the programs do not show.** The theorems rest on the proofs alone. In trees of a few thousand points the inequalities of the proof hold with enormous room, so these tests say little about the constants. In 9 of the 13 trees of `construct.py` no group on six legs is used, and only one tree really tests the rule with 32 legs. The programs here do not test the section on limits. The second referee tested haircombs from its first proof and small versions of the trees from its second proof.

## Credit and prior work

- **The bounds that we improve, the pairing strategy, the overlap method and the linear question:** R. Fulek and S. Mitrović, "Homometric sets in trees", European Journal of Combinatorics 35 (2014), 256–263, [doi:10.1016/j.ejc.2013.06.008](https://doi.org/10.1016/j.ejc.2013.06.008), [arXiv:1302.1386](https://arxiv.org/abs/1302.1386). The two quotations above are from Section 4, page 7, of version 2 of the preprint.
- **The first bounds for trees, and linear bounds for special trees:** M. Axenovich and L. Özkahya, "On homometric sets in graphs", Australasian Journal of Combinatorics 55 (2013), 175–187, [arXiv:1203.1158](https://arxiv.org/abs/1203.1158). Their Lemma 12 gives 49 of the known values in the table.
- **The question for graphs:** M. O. Albertson, J. Pach and M. E. Young, "Disjoint homometric sets in graphs", Ars Mathematica Contemporanea 4 (2011), 1–4, [doi:10.26493/1855-3974.174.027](https://doi.org/10.26493/1855-3974.174.027).
- **The value for stars:** A. Lakshmanan S., M. K. Menon and V. Anu, "Homometric number of graphs", International Journal on Recent and Innovation Trends in Computing and Communication 5 (2017), no. 7, 846–850.
- **Not read:** S. Mitrović, "Homometric sets in diameter-two and outerplanar graphs", MELECON 2014. We know only the title. Trees are outerplanar, so it may contain a bound for trees.
- **Related, but about the number of edges only:** M. Axenovich, R. Martin and T. Ueckerdt, "Twins in graphs", [arXiv:1303.5626](https://arxiv.org/abs/1303.5626), and B. Bollobás, T. Kittipassorn, B. Narayanan and A. Scott, "Disjoint induced subgraphs of the same order and size", [arXiv:1312.1680](https://arxiv.org/abs/1312.1680). There the two sets must contain equally many pairs at distance 1. Other distances may differ.

**What the searches found.** We searched on 22 December 2026, during the work and then in a separate audit by another AI session. We found no earlier proof of the two theorems.

**The searches have limits. The audit did not inspect GitHub.** One citation index did not deliver its lists of citing works, and a master's thesis on the subject could not be obtained. Work that is not indexed, or that uses other terms, can be missed. If you know of earlier work, please open an issue.

## What is still open

- Is there a constant c > 0 with h(T) ≥ cn for all trees? As far as we know, this is open also for haircombs.
- Is the loss for all trees at most a fixed power of log n? This needs more than a better count for the present construction.
- A Lean formalisation.

## Use of AI

GPT-6.3 Astra (OpenAI) produced the proofs and the programs for the construction and the table. Claude models (Anthropic) did the refereeing and the writing.

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Fulek and Mitrović for the earlier bounds, the pairing strategy and the linear question, and Axenovich and Özkahya for the first bounds for trees.

## Licence

Code, data and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
