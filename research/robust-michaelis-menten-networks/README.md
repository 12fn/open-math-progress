# When does a Michaelis–Menten mean predict enzyme noise?

> **Checking status (22 December 2026)** — AI-generated, read by two AI referees, no human review. The first referee read an earlier draft. All five corrections are in place. **Re-checked on our other machine by a separate AI session** (also Claude): it rederived both tests and compared them with the definitions on every network with up to three states and on millions of four-state networks, with no mismatch. It had no network access, so it did not check the quotations or the prior work. The [minimum-size result](minimum.md) was written by the referee and checked by one more AI session.

**A four-state enzyme has a Michaelis–Menten mean cycle time for every choice of its seven rate constants, yet the 2014 noise formula fails for every one of those choices.** With all constants equal to one, $`\mathbb E T=3+4/x`$ and $`(3x+4)^2r=4x^3+19x^2+24x+16`$.

[Proofs](proof.md) · [Minimum size](minimum.md) · [Prior work](PRIOR_WORK.md) · [Open question](CONJECTURES.md) · [Graph calculator](checks/README.md) · [Lean scope](lean/faithfulness.md) · [Referee report](audit-opus/AUDIT.md)

## One enzyme, two ways to bind

Watch a single enzyme make one product after another. Time the gap $`T`$ between releases. More substrate usually shortens the average gap. How much do the individual gaps vary? Moffitt and Bustamante (2014) asked whether the shape of the average curve determines the form of this noise curve.

Call a network robustly Michaelis–Menten if its mean cycle time is A + B/x for every choice of positive rate constants. This is our term. The source authors conjectured their noise formula, [Eq. 23](https://doi.org/10.1111/febs.12545), in 2014, and an equivalent form for $`1/r`$ [in 2010](https://doi.org/10.1073/pnas.1006997107), for any kinetic model with a Michaelis–Menten mean, and did not ask for all rate choices. We characterize the robust networks by their trees and forests. Even this stronger assumption does not force Eq. 23. It does force it when every cycle uses exactly one substrate edge, so that binding is never undone ([Section 6](proof.md#6-more-concentration-powers-and-higher-moments)). The failure needs the number of substrate edges used to vary from cycle to cycle. The authors' proved result for linear nearest-neighbour models is not affected.

Here $`x>0`$ is substrate concentration. The constants $`A,B`$ may change with the rates. Noise is the variance divided by the squared mean, $`r=\operatorname{Var}(T)/(\mathbb E T)^2`$. Eq. 23 requires

```math
 (Ax+B)^2r=x^2\operatorname{Var}(T)
```

to be a polynomial of degree at most two in $`x`$. The cubic term in the opening example rules that out.

**How the cubic arises.** Start in free shape $`S`$. The enzyme can switch to another free shape $`B`$. Both shapes bind substrate, but only the complex $`D`$ can make product. At unit rate constants the complete diagram is

```math
 C \overset{1}{\underset{x}{\rightleftarrows}} B
 \overset{1}{\underset{1}{\rightleftarrows}} S
 \overset{x}{\underset{1}{\rightleftarrows}} D
 \xrightarrow{1} S+\text{product}.
```

The upper rates are for moves to the right. A first jump to $`B`$ has probability $`1/(1+x)`$. From $`B`$ the mean time back to $`S`$ is $`1+x`$, since each detour through $`C`$ takes an extra unit of time on average. As substrate increases the detour becomes rarer but longer. Its contribution to the mean stays constant. Its contribution to the second moment grows.

Only $`D`$ releases product, at rate one, so the enzyme spends one unit of time there on average per cycle. Balancing arrivals and departures gives expected times in $`S,B,C,D`$ of $`2/x,2/x,2,1`$ respectively. They add to the stated mean. [Section 5](proof.md#5-counterexample-with-reversible-internal-edges) shows that the cubic coefficient stays positive for arbitrary rates.

**The graph was already known.** Kumar, Adhikari and Dua [draw it in Fig. 1(e)](https://arxiv.org/pdf/2010.00758#page=3). Kumar, Maity and Dua's [Eq. A1 (2015)](https://arxiv.org/pdf/1501.06144#page=22) gives its equations with symmetric switching. Wong and coauthors' Proposition 1 already implies its mean law. For this example our contribution, as far as the search found, is the failure of Eq. 23 at **every** choice of rates.

The [earlier counterexample at tuned rates](../enzyme-noise-counterexample/README.md) has a three-state version if the two bound states with identical release rates in its [Kou calculation](../enzyme-noise-counterexample/parallel.md) are merged, whereas the four-state example here needs no tuning.

## The two tests

Use a finite network with exponential transition clocks. Each arrow has its own positive constant $`k`$ and rate either $`k`$ or $`kx`$. Start each cycle afresh in a fixed state or with a fixed distribution, independent of concentration and rates. Direct releases to one absorbing product vertex. Every retained state must have a path to product.

A pair of states may be joined by both a constant edge and a substrate edge, which count as two edges. A release that returns the enzyme to the same state is still an edge to product. Delete unreachable states before counting anything.

### Both laws by counting closed components

A strongly connected component is a maximal group of states that can all reach each other by following arrows.

Keep just the constant edges, including those into the absorbing vertex. Count the strongly connected components with no edge leaving them, other than the absorbing vertex itself. A state with no outgoing constant edge counts as one component. A component with a constant edge to product does not count. Repeat with just the substrate edges.

**The mean and the noise formula both hold for every choice of rates exactly when the two counts add up to the number of enzyme states. If the mean is robust but the counts do not add up, the noise formula fails for every choice of rates.** The count takes linear time.

In the example the constant arrows leave one closed group, $`\{S,B\}`$. The substrate arrows leave two, $`\{C\}`$ and $`\{D\}`$. So $`1+2<4`$.

### The mean alone by counting substrate arrows

* **Trees.** Choose one outgoing arrow at each enzyme state so that every path ends at product. All such trees must have the same number $`d`$ of substrate arrows.
* **Forests.** Allow one more endpoint $`j`$ by choosing no arrow there. Every path must end at $`j`$ or product. Count only forests in which some possible start reaches $`j`$, even by a path of length zero. Each must have $`d`$ or $`d-1`$ substrate arrows.

Together these conditions are necessary and sufficient. The tests allow zero coefficients. For the usual $`A,B>0`$, require both forest counts to occur as well. In the example there is one tree, $`C\to B\to S\to D\to\text{product}`$, with $`d=1`$. Omitting the arrow from $`S`$ or from $`D`$ gives the two forest counts.

**What the proof adds.** Sufficiency follows directly from [Nam and Gunawardena (2025), Theorem 6](https://doi.org/10.1007/s11538-025-01524-z). The difficulty is necessity. Could different powers cancel in the ratio giving the mean? Varying the rates out of one state isolates the time spent there. [Section 2](proof.md#2-tree-identities-and-the-necessity-of-one-tree-degree) uses this to rule out a common factor that would hide different tree counts for all rates.

## Credit and limits

We found no prior settlement of the general tests in the limited search. The closest earlier work is [Wong, Dutta, Chowdhury and Gunawardena (2018)](https://doi.org/10.1073/pnas.1808053115), who gave structural conditions for the Michaelis–Menten formula with arbitrary parameter values, characterized the equilibrium case, and left the general nonequilibrium case open. Our mean test covers one output, the mean time between products, and is not a solution of their general problem.

Nam and Gunawardena (2023) counted substrate powers on linear chains and posed the extension to branches. Moffitt, Chemla and Bustamante (2010) proved the linear case and bounded the inverse noise at low and high concentrations, $`N_L`$ and $`N_S`$. [Prior work](PRIOR_WORK.md) explains what was already known about noise in chains and in several branched models. We found no earlier necessity proof or closed-component test in that search.

* [Section 8](proof.md#8-coefficient-bounds-and-their-sharp-range) gives the range of the mixed coefficient $`\alpha`$ across finite sizes. There is no finite upper bound on $`\alpha`$ even with the two endpoint parameters fixed. The 2010 paper proposed $`\alpha\le\max(N_L,N_S)`$ for linear models and conjectured that such constraints extend to general ones. Our example has an off-pathway state, so it refutes the extension and says nothing about linear models.
* [Section 11](proof.md#11-how-far-the-noise-can-depart-from-eq-23) shows that only $`x^3`$ and $`x^{-1}`$ can occur outside the quadratic for a robust mean, and both can occur together.

The [minimum-size proof](minimum.md) gives three states for a fixed start law and four if binding always leads from free to bound, no constant step does so, the enzyme starts free and release is constant from a bound state.

The exact range of noise parameters at a **fixed** number of states remains [open here](CONJECTURES.md).

## What Lean proves and how to run the checks

Lean checks the four-state mean from balance equations, the unit-rate solutions and cubic obstruction, a midpoint argument, a finite flow inequality and a linear algebra equivalence. The forest theorem, the graph tests, the all-rates noise failure and the link to a Markov process are outside Lean. See [faithfulness.md](lean/faithfulness.md).

Run `bash verify.sh` from this folder. Python 3 checks exact certificates and enumerates small graphs. SymPy checks the three- and four-state formulas. Lean uses a local toolchain and built Mathlib in the formal-conjectures checkout selected by `FC`. Missing optional checks are reported. The checks run offline. See [how to test a graph](checks/README.md).
