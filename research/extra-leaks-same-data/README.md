# Can input-output data reveal a hidden leak?

> **Checking status (23 December 2026): AI-generated, read by two AI referees, no human review.** An AI agent (Anthropic Claude) wrote the proofs. One fresh AI referee (also Claude) read every step, found no error in the theorems, and asked for six corrections: one false side remark, one overstated comment on the source paper, and missing qualifiers and credits. These have been applied. A separate AI audit looked for prior work. **Re-checked on our other machine by a separate AI session** (also Claude): it derived the theorems again by hand, tested them with its own programs, and ran all checks. It found no error in the theorems, one count stated without a needed condition, and a missing credit, both corrected. It also added a simpler form of the leak rule (Lemma 3), which one more AI session checked. It did not compare the quotations with the papers. **Lean covers only part 2 of Theorem A**, the equality of the two sets of equations. Conjecture 5.7 as stated, about dimension, and Theorems B and C are not in Lean.

**Once every input and output compartment leaks, adding or removing leaks elsewhere never changes what input-output data can look like, because the hidden compartments can be rescaled.** This proves Conjecture 5.7 of Cashous Bortner and Nicolette Meshkat (2022). They had proved the case of maximal dimension. We also prove their Conjecture 10.1, in the reading stated below.

The proof is short. The two-compartment case is familiar in pharmacokinetics. The general statement may be known in some form to specialists, or be in older literature that we could not read.

**Links:** [proofs](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

A *compartmental model* follows a substance through a few well-mixed places, for example blood and tissue. Each place is a *compartment*. The substance flows from one to another at rates proportional to the amount present. A *leak* is a flow out of the whole system, for example by breakdown or excretion.

In an *input-output experiment* we add substance to some compartments (the inputs) and measure the amount in some compartments (the outputs). The others are hidden. All that such an experiment can reveal is an equation that links the measured amounts to the input. It is called the *input-output equation*.

Can the experiment tell whether a hidden compartment leaks? If every input and output compartment leaks, the answer is no.

**Example.** Two compartments, blood (1) and tissue (2). We add to the blood and measure the blood. Here are two sets of rates:

| rate | with a tissue leak | without a tissue leak |
|---|---|---|
| blood to tissue | 2 | 1 |
| tissue to blood | 1 | 2 |
| leak from blood | 1 | 2 |
| leak from tissue | 1 | 0 |

Let $`u`$ be the input and $`y`$ the amount in the blood. Both sets give the same equation:

```math
y''+5y'+4y=u'+2u .
```

One unit put into the blood at time 0 gives $`y(t)=\tfrac13\left(e^{-t}+2e^{-4t}\right)`$ in both cases. Only the hidden amount differs: without the tissue leak, there is always half as much in the tissue.

The half has a meaning. In the first model, a particle in the tissue returns to the blood with probability 1/2, and otherwise leaks out. The second model follows only the particles that will return. The others are counted as leaking from the blood at once.

The script `checks/example.py` confirms this in exact fractions, together with a three-compartment example whose input and output are different compartments.

## Exact statements

**The model.** $`G=(V,E)`$ is a directed graph whose vertices are the compartments. Every edge has a rate, and so does every compartment in the leak set $`L`$. Write $`T=\mathrm{In}\cup\mathrm{Out}`$ for the set of all input and output compartments. The *coefficient map* sends the rates to the coefficients of the input-output equations. The *dimension* of its image is the number of independent quantities that the data determine.

**The reading.** We use the coefficient map of the 2022 paper: the coefficients as they stand, not divided by common factors of the equation. Theorem A and part 1 of Theorem B stay true if common factors are divided out first. Parts 2 and 3 of Theorem B, and Theorem C, are about the undivided map only. "Identifiable" means that at almost all rate values there is no other solution nearby (generic local identifiability).

The conjecture, in the words of the paper:

> Let M = (G, In, Out, V) represent a linear compartmental model. Assume that G is output connectable and |Out| = 1. Assume the dimension of the image of the coefficient map is k. Then, the corresponding model M̃ = (G, In, Out, L) where In ∪ Out ⊆ L also has dimension of the image of its coefficient map as k.

*Output connectable* means that every compartment has a directed path to an output.

### Theorem A: extra leaks are invisible

Let $`G`$ be any directed graph, with any nonempty sets of inputs and outputs, and let $`T\subseteq L\subseteq V`$. Compare leaks in $`L`$ with leaks everywhere.

1. The two models have the same dimension. This contains Conjecture 5.7.
2. If all rates are positive, the two models give **exactly the same set** of input-output equations.

**The reason, in four lines:**

1. For a hidden compartment $`r`$ without a leak in $`L`$, let $`d_r`$ be the probability that a particle in $`r`$ reaches a compartment of $`L`$ before it leaks out. Put $`d=1`$ on $`L`$.
2. Measure the amount in each compartment $`i`$ in new units: replace $`x_i`$ by $`d_ix_i`$. Inputs and outputs keep their units, so the input-output equations do not change.
3. The rate from $`j`$ to $`i`$ becomes $`d_ia_{ij}/d_j`$. By the choice of $`d_r`$, the leak at $`r`$ becomes zero.
4. The leaks in $`L`$ grow where needed to make up for it, so all rates stay positive. The step can also be reversed.

Compartments with no path to $`L`$ need a separate remark, see [the proof](proof.md#3-theorem-a-no-hypothesis-on-the-graph-any-number-of-outputs-same-positive-image).

### Theorem B: which leak sets work

What if some input or output does not leak? For a set $`X`$ of compartments without a leak, let $`N[X]`$ be $`X`$ together with all compartments it flows into directly, where all inputs and outputs count as one single element. The condition is

```math
\text{(H)}\qquad |N[X]|\ge|X|+1\quad\text{for every nonempty set }X\text{ of compartments without a leak.}
```

1. If (H) holds, the dimension is the same as with leaks everywhere.
2. Suppose every compartment has a path to $`T`$, and the model with leaks everywhere has the largest possible dimension, $`|E|+|T|`$. Then the dimension is kept **if and only if** (H) holds.
3. Suppose every compartment has a path to $`T`$, and there are exactly $`|T|`$ leaks. Then the model is identifiable if and only if the model with leaks everywhere has dimension $`|E|+|T|`$ and (H) holds.

**The same rule as a picture** (Lemma 3). Suppose every compartment has a path to $`T`$. Then (H) says that every input and output has its own directed path to a leak, and no two of these paths share a compartment. A path may consist of a single compartment, if an input or output leaks itself.

**Example 3.21 of the paper.** Four compartments, input 1, output 2, two leaks. The paper lists which pairs of leaks give an identifiable model, and notes that the answer depends on the graph. Condition (H) gives the same lists:

| edges | identifiable | not identifiable |
|---|---|---|
| 1→2, 1→3, 3→1, 1→4, 4→1 | {1,2}, {2,3}, {2,4} | {1,3}, {1,4}, {3,4} |
| 1→2, 3→1, 4→1, 1→3, 2→4 | {1,2}, {1,4}, {2,3}, {3,4} | {1,3}, {2,4} |

For the first graph, compartment 2 must leak: it flows nowhere, so for $`X=\{2\}`$ the set $`N[X]`$ has only one element. For the second graph with leaks {2,4}, take $`X=\{1,3\}`$. These flow only into 1, 2 and 3, and since 1 and 2 count as one, $`N[X]`$ has only two elements. In the picture: 1 can reach a leak only by way of 2, so 1 and 2 cannot have separate paths.

### Theorem C: rescaling to identifiable rates (Conjecture 10.1)

A model with leaks everywhere has too many rates to determine them all. Sometimes one can choose units for the hidden compartments, depending on the rates, so that all rates in the new units are identifiable. This is an *identifiable scaling reparametrization*. The paper conjectures when it exists:

> Let M = (G, In, Out, V) represent a linear compartmental model with G strongly input–output connected and |Out| = 1 or G strongly connected and |In| = 1. An identifiable scaling reparametrization exists if and only if M = (G, In, Out, V) is an identifiable path/cycle model.

In an *identifiable path/cycle model*, the product of the rates along each cycle and along each path from an input to an output is identifiable, and every rate occurs in such a product. The total outflow rate of a compartment counts as a cycle of its own.

**Theorem C.** The conjecture holds, if scalings are required to leave every input and output compartment unchanged. If every compartment has a path to $`T`$, such a scaling exists exactly when the dimension is $`|E|+|T|`$, and it can then be chosen as a product of rates for each compartment. In the new units a leak may come out negative, so the new model need not be a compartmental model in the strict sense.

* **The definition is a reading.** The 2014 paper of Meshkat and Sullivant defines these scalings for one compartment that is both input and output. We extend this to all inputs and outputs. The 2022 paper does not spell one out.
* **On a remark in the paper.** After the conjecture it says that certain models of maximal dimension "will not have an identifiable scaling reparametrization". This depends on the reading. With the undivided coefficient map, Theorem C gives such a scaling, also for the paper's Example 5.3. If the equation is first divided by common factors, as in the 2014 paper, the remark is not contradicted. The authors may have had such a notion in mind. Details are in [section 5 of the proofs](proof.md#5-theorem-c-identifiable-scaling-reparametrizations-conjecture-101).

## What is not known

* **Dimension below the maximum.** If the model with leaks everywhere does not have dimension $`|E|+|T|`$, condition (H) is enough but not needed. [A later page](../leak-dimension-formula/README.md) gives an exact test by linear algebra at one generic matrix. We do not know a condition that can be read off the graph.
* **Fewer leaks than $`|T|`$.** Theorem B does not say when such models are identifiable. For directed cycles this is known (Ahmed and others 2026, see Credit). For two-way paths and some two-way trees, the two unrefereed 2026 results listed there claim an answer. [A later page](../leak-dimension-formula/README.md) answers it when every compartment has a path to an output, the dimension with leaks everywhere is $`|E|+|T|`$ and at most one sink has no leak: every leak needs a path of its own from an input or output.
* **The maximal dimension itself.** Theorem B needs to know whether the dimension with leaks everywhere is $`|E|+|T|`$. We have no rule for reading this off a general graph. For two-way paths, the 2026 paper claims one.

See [CONJECTURES.md](CONJECTURES.md).

## Credit

* **Both conjectures, and the first one for maximal dimension:** Cashous Bortner and Nicolette Meshkat, *Identifiable Paths and Cycles in Linear Compartmental Models*, *Bulletin of Mathematical Biology* 84 (2022), article 53, [doi:10.1007/s11538-022-01007-5](https://doi.org/10.1007/s11538-022-01007-5), [arXiv:2010.07203](https://arxiv.org/abs/2010.07203). Theorem 5.8 there is the case of dimension $`|E|+|\mathrm{In}\cup\mathrm{Out}|`$. Theorem and example numbers on this page are those of the journal version.
* **Theorem C when input and output are the same single compartment** and the graph is strongly connected: Nicolette Meshkat and Seth Sullivant (2014), [Theorem 1.2](https://arxiv.org/abs/1305.5768), including the choice of products of rates.
* **A single leak in any compartment** of an identifiable cycle model: Meshkat, Sullivant and Marisa Eisenberg (2015), [Theorem 1.2](https://arxiv.org/abs/1410.8587). Theorem B contains this case.
* **The tools are standard.** Rescaling that fixes inputs and outputs is used by Meshkat and Sullivant (2014) and in earlier work on similarity transformations. Following only the particles that survive is the classical Doob transform.
* **The two-compartment case of Theorem A** is familiar in pharmacokinetics. We claim nothing new there.
* **One-way cycles:** Ahmed, Crepeau, Dessauer, Edozie, Garcia-Lopez, Grimsley, Lopez Garcia, Neri and Shiu, *Identifiability of Directed-Cycle and Catenary Linear Compartmental Models*, *SIAM Journal on Applied Dynamical Systems* 25(1) (2026), 304–350, [doi:10.1137/25M1728636](https://doi.org/10.1137/25M1728636), [arXiv:2412.05283](https://arxiv.org/abs/2412.05283). Theorem 3.6 decides identifiability for directed cycles with three or more compartments and any inputs, outputs and leaks. With exactly $`|T|`$ leaks, their condition on the leaks is equivalent to (H). **So on directed cycles (H) is not new**, and their theorem also covers fewer leaks. We added this credit later on 23 December 2026; the first version of this page missed it.
* **Two-way paths:** an anonymous, unrefereed paper of 23 September 2026, *A placement criterion for catenary compartment models*, [doi:10.5281/zenodo.22909459](https://doi.org/10.5281/zenodo.22909459), gives a criterion for every choice of inputs, outputs and leaks when the compartments form a path with edges in both directions. On these graphs it came first and claims more than part 3 of Theorem B: it also covers fewer leaks, and it decides when the maximal dimension is reached. Its condition on the leaks agreed with (H) in all 17,567 cases with exactly $`|T|`$ leaks on paths of up to 8 compartments. That is a computer comparison, not a proof.
* **Two-way trees:** ArtificialZeng/AI-Biology-Lab, [*tree-sensor-linkages*](https://github.com/ArtificialZeng/AI-Biology-Lab/tree/main/projects/tree-sensor-linkages) (AI-assisted, October 2026), settles all leak sets for trees with edges in both directions, when the only input is also an output. It came first on these graphs and also covers fewer leaks. With exactly $`|T|`$ leaks, its condition is equivalent to (H), see Lemma 3 in [the proofs](proof.md). **So on these trees (H) is not new.** A program also found agreement on all 44,195 choices of leaks and outputs in trees of up to 7 compartments.

We found no earlier proof of either conjecture, and make no priority claim. Many older papers could be read only as abstracts or titles. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* **The data are idealized:** without noise, for any input, and with nothing known about the hidden compartments. If something else is known, for example that a hidden compartment has no leak, the rates may well be determined. The data alone cannot supply that knowledge.
* If substance is present in hidden compartments at the start, its amount has to be rescaled too.
* Theorem A needs a leak at every input and output. Without that, leaks elsewhere can matter, as Example 3.21 shows.
* The models are linear, with constant rates.
* This page is about mathematics. It gives no advice about patients, doses or trials.

## Running the checks

From this folder, run `bash verify.sh`. It took a little over a minute on our machine. It needs Python 3. Some programs also need `python-flint`, `numpy` or `sympy`, and are skipped with a message if these are missing. The Lean step needs Lean 4 and a project with a built Mathlib; set `FC` to its folder. Without it the step is skipped with a message. To use another Python, set the variable `PYTHON`. No proof depends on these runs. The program for the comparison with the 2026 paper on two-way paths (17,567 cases, see Credit) is not in this folder.

| Program | What it checks |
|---|---|
| `checks/example.py` | The worked examples in exact fractions. With `--altered` it changes one leak rate, and must report a difference. |
| `checks/check_identity.py` | Theorem A on random models with 2 to 8 compartments, in exact fractions, in both directions. |
| `checks/check_ranks.py` | Theorems A and B by computing dimensions, without using the rescaling. All models with one output and up to 4 compartments, up to relabelling, and random ones with 5 and 6. |
| `checks/check_scaling.py` | Theorem C on small models, in exact arithmetic. |
| `checks/cross_check.py` | Two ways of computing dimensions agree. It uses `checks/compartment_leaks.py`. |
| `checks/check_linkages.py` | Lemma 3 on 66,661 graphs and leak sets, exactly. With `--altered` it tests a weakened (H), which must fail, and does. |
| `checks/own_rank_check.py` | Theorem A by a program from another AI session. With `--leaks miss-output` it tests an **altered statement**, leaks everywhere except at the output. This must fail, and does. |
| `lean/ExtraLeaks.lean` | Part 2 of Theorem A, for every finite graph without loops. [What it does and does not cover](lean/faithfulness.md). |
| `audit-opus/code/ref_ranks.py` | The referee's own test of Theorems A, B and C by dimensions. |
| `audit-opus/code/exact_checks.py` | The referee's exact test of Theorem A, and Examples 3.21 and 5.3. |

Dimensions in the Python programs are computed at random points, most of them modulo a large prime. They are evidence, not certificates. The output of a full run is in [checks/verify.log](checks/verify.log).
