# How much can data reveal when some compartments do not leak?

> **Checking status (23 December 2026): AI-generated, read by two AI referees, no human review.** An AI agent (Anthropic Claude) wrote the proofs. One fresh AI referee (also Claude) read every step, found no error in the theorems for the coefficient map as defined in the proofs, closed three small gaps in Theorem 4, and asked for corrections. The main one is a convention for outputs that no input reaches. The corrections have been applied. A separate AI audit looked for prior work. **Re-checked on our other machine by a separate AI session** (also Claude): it derived the proofs again by hand, tested them with its own programs, and found no error in the theorems. It found a missing sentence on identifiability and one example that did not fit our convention, both corrected. It did not compare the definitions and quotations with the papers, and it did not run the *full* tests. Its report is not in this folder. Nothing here is in Lean.

**Count the flows. Then count the leaks that can be joined to different input or output compartments by paths that share no compartment. The sum is the number of independent quantities that the data determine.** This holds when two conditions are met: the model with leaks everywhere is as informative as it can be, and at most one "sink" of the model has no leak.

For some families of models the answer was known before, among them the rule for identifiability on all directed cycles, see [Credit](#credit). We found no earlier version of the bound or the formula for general graphs, but we could not read much of the literature from 1976 to 1999.

**Links:** [proofs](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open questions and false statements](CONJECTURES.md) · [referee report](audit-opus/AUDIT.md) · companion page: [Can input-output data reveal a hidden leak?](../extra-leaks-same-data/README.md)

## In plain words

A *compartmental model* follows a substance through a few well-mixed places, for example blood and tissue. Each place is a *compartment*. The substance *flows* from one to another at rates proportional to the amount present. A *leak* is a flow out of the whole system, for example by breakdown or excretion.

In an *input-output experiment* we add substance to some compartments (the inputs) and measure the amount in some compartments (the outputs). The others are hidden. All that the experiment can reveal is an equation that links the measured amounts to the input. Its coefficients depend on the rates.

How many independent quantities do these coefficients contain? This number is called the *dimension* of the model. If it equals the number of rates, then the rates are determined by the data, up to finitely many choices. If it is smaller, whole families of rates give the same data.

A leak set that is badly placed costs dimension. The companion page asks when nothing is lost. This page asks **how much** is lost.

## The formula

Let $`E`$ be the set of flows, $`L`$ the set of compartments with a leak, and $`T=\mathrm{In}\cup\mathrm{Out}`$ the set of all input and output compartments.

* **Paths.** $`\nu(L)`$ is the largest number of directed paths from $`T`$ to $`L`$ such that no two share a compartment. A single compartment that is in both sets counts as a path.
* **Sinks.** A *sink* is a group of compartments that can all reach each other, and that no flow leaves. Substance that enters a sink can only get out by a leak. A graph in which every compartment can reach every other is a single sink.
* **As informative as it can be.** With leaks everywhere the dimension is at most $`|E|+|T|`$. We call the model *maximal* if it is equal to this.

**Theorem 3.** Suppose every compartment has a path to an output, the model is maximal, and at most one sink has no leak. Then

```math
\text{dimension}=|E|+\nu(L).
```

If there is only one sink, this covers **every** leak set. Then without any leak the dimension is $`|E|`$, and each new leak adds 1 or nothing. The model is identifiable exactly when $`\nu(L)=|L|`$: every leak needs its own input or output, joined to it by a path of its own.

**Why.** Rescaling the amount in a hidden compartment changes the rates and not the data. In the maximal case nothing else is lost. The rescalings that keep every missing leak at zero form a linear system. Its rank is given by a classical theorem on disjoint paths.

## A worked example

Four compartments, input 1, output 2, and the flows 1→2, 1→3, 3→1, 1→4, 4→1. This is the first graph of Example 3.21 in the 2022 paper of Bortner and Meshkat. There are 5 flows and 2 input and output compartments. With all leaks the dimension is $`7=5+2`$, so the model is maximal. The only sink is compartment 2.

Compartment 2 flows nowhere, so its only path is to its own leak. All other leaks have to be reached from 1.

| leaks | disjoint paths | dimension | rates | determined? |
|---|---|---|---|---|
| none | 0 | 5 | 5 | yes |
| 3 | 1 | 6 | 6 | yes |
| 2, 3 | 2: from 2 to itself, and 1→3 | 7 | 7 | yes |
| 3, 4 | 1: both paths would start at 1 | 6 | 7 | **no** |
| 1, 3, 4 | 1 | 6 | 8 | **no** |
| 2, 3, 4 | 2 | 7 | 8 | **no** |

With leaks at 3 and 4 one degree of freedom is lost. Here are two sets of rates that no such experiment can tell apart:

| rate | set A | set B |
|---|---|---|
| 1→2 | 1 | 1 |
| 1→3 | 1 | 2 |
| 3→1 | 2 | 1 |
| leak from 3 | 1 | 2 |
| 1→4 | 2 | 1 |
| 4→1 | 1 | 2 |
| leak from 4 | 3 | 2 |

If $`u`$ is the input to 1 and $`y`$ the amount in 2, both give

```math
y''''+11y'''+36y''+34y'=u''+7u'+12u .
```

The script `checks/example.py` confirms all of this in exact fractions, for all 16 leak sets.

## What holds more generally

"Dimension" always refers to the coefficient map of the 2022 paper. Its coefficients are taken as they stand, **not divided by common factors**. Outputs that no input reaches are removed at the start, because the paper has no equation for them. We also assume that every compartment has a path to an output. [Section 1 of the proofs](proof.md#1-setting) reduces the general case to this. $`|E|`$, $`T`$, $`\nu(L)`$ and "maximal" then refer to the reduced model, in which a flow to a removed compartment counts as a leak. The dimension is the same for both models. Identifiability can be lost on the way back: if a compartment has two such exits, only the sum of their rates is determined.

**Theorem 2 (every graph, every leak set).** The dimension is never larger than $`|E|+\nu(L)`$, and never larger than the dimension with leaks everywhere. So an identifiable model always has $`\nu(L)=|L|`$, and never has more leaks than input and output compartments.

**Theorem 1 (a tool, every graph).** One matrix with generic entries decides, for all $`2^n`$ leak sets, which of them keep the full dimension. The matrix and the kernel of one Jacobian serve all leak sets. For each leak set one solves a new linear system and computes a rank.

* This is a test by linear algebra. **It is not a rule that can be read from the graph.**
* It is about keeping the full dimension. **It is not about identifiability.** The two agree only if the number of rates equals the full dimension.
* **The convention for outputs matters.** Take two compartments and no flows, input 1, outputs 1 and 2, one leak at 1. No input reaches the output 2. If its coefficients are counted all the same, Theorem 1 gives the wrong answer for the paper's map (`checks/convention.py`).

**Theorem 4 (partial progress).** The formula of Theorem 3 also holds for some leak sets that leave several sinks without a leak. We need a technical condition, called (∗) in [the proofs](proof.md#5-several-missed-sinks). It holds, for example, if all but one of these sinks receive their inflow at a single compartment. It always holds if there are at most four compartments. The condition comes from the method of proof and is probably not natural.

The referee also wrote three additions, among them one on equations divided by common factors. A second AI referee checked them by hand and by computer. They are kept apart in [extensions.md](extensions.md).

## What is not known

* **Several sinks without a leak.** In the maximal case, does the formula always hold? We have a proof only under (∗), and no counterexample.
* **Models that are not maximal.** The dimension can be below both bounds of Theorem 2. We know no formula.
* **When is a model maximal?** We have no rule for reading this off a general graph.

See [CONJECTURES.md](CONJECTURES.md).

## Credit

* **The model, the coefficient map and the example:** Cashous Bortner and Nicolette Meshkat, *Identifiable Paths and Cycles in Linear Compartmental Models*, *Bulletin of Mathematical Biology* 84 (2022), article 53, [doi:10.1007/s11538-022-01007-5](https://doi.org/10.1007/s11538-022-01007-5), [arXiv:2010.07203](https://arxiv.org/abs/2010.07203). They showed that in the maximal case the dimension is unchanged when every input and output leaks (Theorem 3.19), and that some models with more leaks than inputs and outputs are unidentifiable (Theorem 6.1). Theorem 2 implies the second result. Numbers are those of the journal version.
* **Directed cycles:** Ahmed, Crepeau, Dessauer, Edozie, Garcia-Lopez, Grimsley, Lopez Garcia, Neri and Shiu, *Identifiability of Directed-Cycle and Catenary Linear Compartmental Models*, *SIAM Journal on Applied Dynamical Systems* 25(1) (2026), 304–350, [doi:10.1137/25M1728636](https://doi.org/10.1137/25M1728636), [arXiv:2412.05283](https://arxiv.org/abs/2412.05283). Theorem 3.6 already determined exactly which of these models are identifiable. Their leak-interlacing condition is our disjoint-path condition on a cycle ([short proof](proof.md#4-an-upper-bound-for-every-graph-and-the-maximal-case)). **So on directed cycles the criterion is theirs**, and only the dimension formula adds anything.
* **Two-way trees and paths:** For trees with edges in both directions whose only input is also an output, the project [*tree-sensor-linkages*](https://github.com/ArtificialZeng/AI-Biology-Lab/tree/main/projects/tree-sensor-linkages) (AI-assisted, October 2026, unrefereed) gave the disjoint-path criterion and the dimension before us. For paths with edges in both directions, an anonymous unrefereed paper (September 2026, [doi:10.5281/zenodo.22909459](https://doi.org/10.5281/zenodo.22909459)) gave a complete criterion.
* **Cycle models:** Nicolette Meshkat, Seth Sullivant and Marisa Eisenberg (2015), [doi:10.1007/s11538-015-0098-0](https://doi.org/10.1007/s11538-015-0098-0), [arXiv:1410.8587](https://arxiv.org/abs/1410.8587), proved that an identifiable cycle model stays identifiable with one leak in any compartment (Theorem 1.2), or with leaks only at inputs and outputs (Theorem 5.1).
* **Too many leaks:** Chan, Johnston, Shiu, Sobieska and Spinner (2021), [arXiv:2102.04417](https://arxiv.org/abs/2102.04417), Theorem 3.4, for strongly connected models with one input and one output. Theorem 2 implies it.
* **Moving and deleting leaks:** Gerberding, Obatake and Shiu (2022), [doi:10.1080/03081087.2020.1812497](https://doi.org/10.1080/03081087.2020.1812497), [arXiv:1910.13549](https://arxiv.org/abs/1910.13549), studied this for cycle, catenary and mammillary models.
* **Rank and disjoint paths:** That the generic rank of a structured matrix is a maximum number of vertex-disjoint paths is classical ([van der Woude 1991](https://doi.org/10.1007/bf02551379)), and the set functions that arise are the rank functions of gammoids ([Mason 1972](https://doi.org/10.1112/plms/s3-25.1.55); [Ingleton and Piff 1973](https://doi.org/10.1016/0095-8956%2873%2990031-2)). Our Lemma 3 is an application of this theorem, not a new rank theorem.

This partly answers a problem of Meshkat and Shiu ([2025](https://doi.org/10.1016/j.coisb.2025.100559), after Question 5.4), for leaks but not for edges, when the full-leak model has maximal dimension. They ask which parameters can be removed to make a model identifiable. Question 5.4 itself, on inputs and outputs, is not answered.

More neighbours, and what we could not read, are in [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* **The data are idealized:** without noise, for any input, and with nothing known about the hidden compartments.
* The formula holds at almost all rates. At special rates the data can say less.
* The models are linear, with constant rates.
* This page is about mathematics. It gives no advice about patients, doses or trials.

## Running the checks

From this folder, run `bash verify.sh`. It took about 40 seconds on our machine, on one core. `bash verify.sh full` adds the tests marked *full* and took about 8 minutes. Everything needs only Python 3.8 or later and its standard library, except two programs of the referee, which need `sympy`. They are skipped with a message if it is missing. To use another Python, set the variable `PYTHON`. No proof depends on these runs.

| Program | What it checks | Arithmetic |
|---|---|---|
| `checks/example.py` | The worked example, all 16 leak sets. `--altered` forgets that paths must not share a compartment. This must fail, and does. | exact |
| `checks/convention.py` | The two-compartment example. `--altered` uses Theorem 1 on the paper's map without the convention. This must fail, and does. | exact |
| `checks/check_theorems.py` | Theorems 1 to 4, Lemmas 2 and 3, Corollary 3 and the reduction. All models with 2 and 3 compartments, up to relabelling (52 and 3,040 cases of model and leak set for Theorem 1), and random ones. Three altered statements must fail, and do. *full*: more random models. | modulo a prime |
| `checks/count_exceptions.py` | Theorem 1 in the 35,122 cases with four compartments, one output that all of them reach, a dimension below the maximum, and a leak set for which the simple condition of the companion page fails (models up to relabelling). The dimension is kept in 12,405, and Theorem 1 finds exactly these. | modulo a prime |
| `checks/check_cycles.py` | Directed cycles: the two conditions agree in 21,576 cases (cycles of 3 to 7). Theorem 3.6 of Ahmed and others against 7,256 computed dimensions (cycles of 3 to 5). | exact; modulo a prime |
| `checks/check_steps.py` | Two steps in the proof of Theorem 4, on random examples and all small sinks. | modulo a prime |
| `checks/run_referee.py` | Runs the referee's programs in `audit-opus/code/` and compares their numbers. Theorems 1 to 3 in 4,348 cases (*full*: 10,126). Six large models that are not maximal. *full*: eight large maximal models with 384 leak sets where (∗) fails. | exact, at random points |
| the same, with `sympy` | The counterexamples in [CONJECTURES.md](CONJECTURES.md) that are marked symbolic, and the one at random points. | symbolic, one at random points |

`checks/leaks.py` holds the shared functions. Apart from the symbolic ones, dimensions are ranks at random points, or at one fixed point in the example. Such a rank is a lower bound. That it is not too small is very likely but not certified, except in the worked example, where Theorem 2 gives the upper bound.
