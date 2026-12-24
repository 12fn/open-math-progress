# Which network spreads a product most slowly?

## In short

People in a network take up a product, or catch an infection. Each person can get it **from outside** at any time, or **from a neighbour** who has it. After some time a person stops passing it on. This is the **Bass-SIR model**.

To compare networks fairly, everybody gets the same total push from the neighbours. Somebody with four neighbours gets a quarter of the push from each. **Which network is then the slowest?**

**What was conjectured.** In 2017 G. Fibich conjectured that, among large connected networks, two extremes bound all others. The slowest should be the *one-sided line*, where each person listens to one person only, the next one on the left. The fastest should be the network in which everybody is connected with everybody.

**What we find.**

- **The line is not the slowest connected network.** At early times every finite tree is slower, and so is every connected network with exactly one loop, except the plain ring. This holds for all rates, with or without recovery. It also holds for some networks of unlimited size, such as the *comb* (a ring with one extra person attached to each member).
- **The effect is small.** At the rates used in the source, the share of adopters is lower by less than 0.01 (one percentage point) in our computations. You would not see it in a plot. At later times the comb is often faster than the line. So the conjecture is wrong as stated, but the line is still a good guide to a slow network.
- **A lower bound that is true:** nobody is slower than a member of an isolated pair, two people who listen only to each other. Without recovery this is a theorem of G. Fibich and T. Levin (2024). We add recovery.
- **The upper bound of the conjecture is true.** This follows from known arguments about epidemics. Without recovery it is also a theorem of Fibich and Levin.

![Four networks: pairs, the one-sided line, the comb and the spider](figure/networks.svg)

**Status.** Draft, 8 pages. The proofs are by hand and do not use a computer. They were found and written by AI sessions. Two other AI sessions refereed the work, one the notes behind the paper and one this text. Neither found a gap in the proofs. No human expert has checked the work. Details are [below](#status).

## An example that you can follow

**Why is a tree slow at the start?** Take four people in a row, A – B – C – D. The two at the ends have one neighbour, the two in the middle have two.

A push can be wasted in two ways:

1. **Twice by the same person.** A hears only B. If B pushes A twice, the second push is lost. Somebody with many neighbours loses less in this way.
2. **An echo.** B may have got the product *from A*. This is no help for A.

One number C counts both kinds of loss. For each link, add 1/(number of neighbours) over its two ends and take the square. Then add up all links and divide by the number of people.

- Link A – B: (1 + 1/2)² = 2.25. Link B – C: (1/2 + 1/2)² = 1. Link C – D: 2.25.
- The sum is 5.5, and C = 5.5/4 = **1.375**.
- For the one-sided line C = **1**, by a more general formula for one-way links in the paper. A pair has C = **2**.

At early times the network with the larger C is slower. So the row of four is slower than the one-sided line. For the comb C = 10/9. For every tree C is larger than 1.

**What do the levels look like?** Say that each person gets the product from outside at rate 0.02 per week, the full push of the neighbours has rate 1 per week, and people pass it on for two weeks on average. This is the share of adopters:

| After | 1 week | 2 weeks | 5 weeks | 10 weeks | 20 weeks |
|---|---|---|---|---|---|
| isolated pairs | 2.61 % | 5.64 % | 14.52 % | 27.42 % | 47.30 % |
| comb | 2.79 % | 6.61 % | 19.73 % | 38.26 % | 60.61 % |
| one-sided line | 2.81 % | 6.66 % | 19.65 % | 37.43 % | 58.74 % |
| everybody connected | 3.12 % | 9.05 % | 42.96 % | 78.77 % | 88.30 % |

In the first four weeks the comb is behind the line, but never by more than 0.06 percentage points. After five weeks it is ahead. These numbers are rounded computations.

![Left: adoption levels over time for pairs, line, comb and the fully connected network. Right: the difference between comb and line, divided by the outside rate p, for three values of p](figure/curves.svg)

In the left picture "nonspatial" is the network in which everybody is connected, and the comb is dashed. The right picture has faster recovery (rate 2). There the comb stays behind for a longer time, and the longer the smaller the outside rate p is.

## The results

All nodes have the same rates p > 0 (from outside), q > 0 (full push of the neighbours) and r ≥ 0 (recovery). The weights of the influences on each node add up to q. **Equal weights** means that each of the k neighbours of a node has weight q/k, as in the source. Let f be the expected share of adopters, and Λ = p + q + r.

1. **Short times.** For every such network, f(t) = f_line(t) − (C − 1) p q² t³/6, with an error of at most 2Λ⁴t⁴. The error does not depend on the network, so this also works for infinite networks.
2. **Trees and one loop.** With equal weights C ≥ (number of nodes)/(number of links). So C > 1 for every tree, and for every connected graph with exactly one loop that is not itself a ring. All of these are below the line for 0 < t < (C − 1) q²/(36Λ³).
3. **How slow can a connected network be at the start?** With equal weights, two-way links and at least 8 nodes, C ≤ 5/4. A large *spider*, with many legs of two nodes, comes as close to 5/4 as you like.
4. **Later times.** If q ≤ r, the comb is below the line up to any given time, provided that p is small enough.
5. **Pair bound.** Every node is at least as fast as a member of an isolated pair. The paper has an explicit formula.
6. **Upper bound.** Every node is slower than the fully connected model. In the limit of infinitely many nodes "slower" has to be replaced by "not faster".

**An open question of 2024.** For r = 0, Fibich and Levin ask for the best lower bound among *connected* networks with M nodes, where the weights may be unequal. For even M it is again the pair bound: take a ring with weights that are in turn almost q and almost 0. This is a simple remark, for all r ≥ 0. For odd M the question stays open.

**A question of 2016.** Simulations by G. Fibich suggested that the spread on scale-free networks with m links per new node is almost the same as on an m-dimensional grid. The paper asks if they become identical for large networks. If the scale-free network has the known degree distribution of preferential attachment, the answer is no: at early times it is slightly slower. For m = 1 the paper proves this distribution, for larger m it is an assumption. The values of C are about 1.14, 0.58, 0.39, 0.29 for m = 1, 2, 3, 4, against 1/m on the grid.

**What stays open.** The best lower bound for connected networks with equal weights at a given later time; odd M with free weights; the fastest network with a fixed number of nodes (a conjecture of Fibich and Levin for r = 0).

**Limits.** All this needs the same p, q, r for all nodes and the same total weight q at each node. If the totals differ, the upper bound can fail, see [arXiv:2612.16774](https://arxiv.org/abs/2612.16774). This is mathematics about a model. It gives no advice on marketing or on health.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 8 pages. **Start here.** Section 1 has all statements, Section 3 the short times, Section 4 the comb at later times, Sections 5 and 6 the two bounds, Section 7 searches and status |
| [check/run.sh](check/run.sh) | Runs all tests and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/check.py](check/check.py) | The tests, with planted errors |
| [check/model.py](check/model.py) | The model and the formulas |
| [figure/figure.py](figure/figure.py) | Draws the pictures |

## Check it yourself

```sh
sh check/run.sh        # less than a minute, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

The first line needs Python 3.9 or later with numpy. The variable `PYTHON` selects the Python program. The script

- compares the first derivatives of f with exact ones for random networks;
- tests the error term and both bounds with the equations for all states of networks with up to 5 nodes;
- computes C for all connected graphs with up to 7 nodes and for random larger ones;
- tests the formulas for the comb, and computes the tables;
- plants wrong statements, which have to be noticed.

If something is wrong, the script stops with the line `CHECKS FAILED` and a non-zero exit code. **These are tests, not a proof.** The output is rounded. If another version of numpy changes a last digit, the comparison will report it.

## Credit and prior work

- **The model, the conjecture, and the formula for the one-sided line:** G. Fibich, *Diffusion of new products with recovering consumers*, SIAM J. Appl. Math. 77 (2017), 1230–1247, [doi:10.1137/17M1112546](https://doi.org/10.1137/17M1112546), Conjecture 5.1 (Lemma 4.4 there proves the lower bound for the line with two-way links); and *Bass-SIR model for diffusion of new products in social networks*, Phys. Rev. E 94 (2016), 032305.
- **The case r = 0:** G. Fibich and T. Levin, *Universal bounds for spreading on networks*, Chaos 34 (2024), 053101, [arXiv:2312.05450](https://arxiv.org/abs/2312.05450). They proved the upper bound and the pair bound, showed with separate pairs that the line is not a lower bound for all networks, and asked about connected ones.
- **The upper bound with recovery** is an application of known arguments: P. Donnelly (1993); B. Karrer and M. E. J. Newman (2010); E. Cator and P. Van Mieghem (2014); R. R. Wilkinson and K. J. Sharkey (2014); R. R. Wilkinson, F. G. Ball and K. J. Sharkey (2017); P. L. Simon and I. Z. Kiss (2018); C. Hall and B. A. Siebert (2023). The influence from outside is one more node that is always infected. Section 6 of the paper has the details.
- **The degree distribution of preferential attachment:** B. Bollobás, O. Riordan, J. Spencer and G. Tusnády (2001).

**What the searches found.** On 24 December 2026 we searched DataCite, OpenCitations and the web, also for works that cite the two main sources. We found no statement on connected networks below the line, and no pair bound with recovery, in these places. Crossref, Google Scholar and GitHub were not searched. Some of the older works are known to us only from abstracts or citations; the paper says which. If you know of earlier work, please open an issue.

## Status

- **One AI session found** the two bounds and the comb.
- **Another AI session refereed these notes** on 24 December 2026, without contact to the first. It proved every step again, used its own programs, and found no gap in the proofs. It asked for changes in the text, which are included. It also proposed the general statement for short times, with trees, graphs with one loop and scale-free networks, and the ring for the question of 2024.
- **A third session wrote this text** and proved everything again. It added some points that the first referee had not seen: smaller error terms, the constant 5/4, the details for scale-free networks, and the comb for all times up to a given one.
- **A fourth session refereed this text**, with these points, on 24 December 2026. It proved every statement again and found no gap. It used its own programs, among others for all connected graphs with up to 8 nodes. Its corrections are included. They concern the wording, the credit, and a short proof of the degree distribution for m = 1, which it added.
- Nothing is proved in Lean.
- No peer review, no human expert.

## Use of AI

The proofs, the programs, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite G. Fibich for the model and the conjecture, and G. Fibich and T. Levin for the case without recovery.

This work is at [github.com/12fn/open-math-progress](https://github.com/12fn/open-math-progress/tree/main/papers/bass-sir-network-bounds).

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
