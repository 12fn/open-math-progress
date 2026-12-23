# Prior work and credit

Searches run on 23 December 2026 by a separate AI agent (Claude). **We found no earlier proof of either conjecture. The two-compartment case of Theorem A is well known, and we could not check all of the older compartmental literature.** Not finding a proof does not show that none exists. We make no priority claim.

Each entry says how much was read. $`T`$ is the set of all input and output compartments.

| Result here | Known before | Not found in the search |
|---|---|---|
| Conjecture 5.7 | The case of maximal dimension (Bortner and Meshkat 2022, Theorem 5.8) | The other cases |
| Theorem A | The effect in two-compartment models. Similarity transformations as the standard method | The statement for every directed graph and any outputs, with equal sets of equations for positive rates |
| Theorem B | One leak anywhere in an identifiable cycle model. Leaks exactly at the inputs and outputs, for maximal dimension | A rule for where the leaks may go on general directed graphs. For directed cycles, two-way paths and some two-way trees, 2026 results came first, see below |
| Theorem C (Conjecture 10.1) | Input and output in one compartment, strongly connected graph (Meshkat and Sullivant 2014, Theorem 1.2) | Input and output in different compartments, several inputs or outputs, graphs that are not strongly connected |

## The source

**Cashous Bortner and Nicolette Meshkat**, *Identifiable Paths and Cycles in Linear Compartmental Models*, *Bulletin of Mathematical Biology* 84(5) (2022), article 53, [doi:10.1007/s11538-022-01007-5](https://doi.org/10.1007/s11538-022-01007-5), [arXiv:2010.07203](https://arxiv.org/abs/2010.07203), [open text](https://pmc.ncbi.nlm.nih.gov/articles/PMC8934029/). They stated both conjectures. They proved the first when the dimension is maximal, $`|E|+|T|`$ (Theorem 5.8). After Theorem 3.19 they say that leaks exactly at the inputs and outputs are sufficient but not necessary, and Example 3.21 lists the good and bad leak sets for two graphs. *Read: the relevant sections.*

## Closest results

* **Nicolette Meshkat and Seth Sullivant**, *Identifiable reparametrizations of linear compartment models*, *Journal of Symbolic Computation* 63 (2014), 46–67, [doi:10.1016/j.jsc.2013.11.002](https://doi.org/10.1016/j.jsc.2013.11.002), [arXiv:1305.5768](https://arxiv.org/abs/1305.5768). Theorem 1.2: for a strongly connected graph with input and output in the same compartment, identifiable scalings, monomial scalings and maximal dimension are equivalent. Theorem C extends this. The rescaling that fixes the input and output is also used there. *Read: Theorem 1.2, the definitions and part of the proof.*
* **Nicolette Meshkat, Seth Sullivant and Marisa Eisenberg**, *Identifiability Results for Several Classes of Linear Compartment Models*, *Bulletin of Mathematical Biology* 77(8) (2015), 1620–1651, [doi:10.1007/s11538-015-0098-0](https://doi.org/10.1007/s11538-015-0098-0), [arXiv:1410.8587](https://arxiv.org/abs/1410.8587). Theorem 1.2: an identifiable cycle model stays locally identifiable with a single leak in any compartment. Theorem B contains this case. *Read: the theorem statements.*
* **Cashous Bortner and Nicolette Meshkat**, *Graph-Based Sufficient Conditions for the Indistinguishability of Linear Compartmental Models*, *SIAM Journal on Applied Dynamical Systems* 23(3) (2024), 2179–2207, [doi:10.1137/23m1614663](https://doi.org/10.1137/23m1614663), [arXiv:2309.10861](https://arxiv.org/abs/2309.10861). Theorem A, part 2, is an indistinguishability statement in their sense (Remark 3.3: equal images of the coefficient maps), here over positive rates. Their Theorem 4.2 moves one leak along a path. Its leak sets do not contain $`T`$, so the two results are different. *Read: in part.* A related paper is [arXiv:2412.01135](https://arxiv.org/abs/2412.01135). *Read: abstract.*
* **Jasmijn Baaijens and Jan Draisma**, *On the existence of identifiable reparametrizations for linear compartment models*, *SIAM Journal on Applied Mathematics* 76(4) (2016), 1577–1605, [doi:10.1137/15m1038013](https://doi.org/10.1137/15m1038013), [arXiv:1509.02551](https://arxiv.org/abs/1509.02551), study which graphs reach the expected dimension when input and output share a compartment and all compartments leak. *Read: the relevant sections.*

## Directed cycles: overlap with Theorem B

Ahmed, Crepeau, Dessauer, Edozie, Garcia-Lopez, Grimsley, Lopez Garcia, Neri and Shiu, *Identifiability of Directed-Cycle and Catenary Linear Compartmental Models*, *SIAM Journal on Applied Dynamical Systems* 25(1) (2026), 304–350, [doi:10.1137/25M1728636](https://doi.org/10.1137/25M1728636), [arXiv:2412.05283](https://arxiv.org/abs/2412.05283). Theorem 3.6: a directed-cycle model with at least three compartments and any inputs, outputs and leaks is generically locally identifiable if and only if it is "leak-interlacing". Apart from one exceptional family, this means: going round the cycle, the stretch after one leak up to and including the next one always contains an input or output.

* **It came first on cycles, and says more there**, because it also covers fewer leaks than inputs and outputs.
* **With exactly $`|T|`$ leaks the interlacing condition is equivalent to (H).** By Lemma 3 in [proof.md](proof.md), (H) says that $`|T|`$ paths without a common vertex join $`T`$ to the leaks. If every stretch contains an input or output, walk to each leak from one in its own stretch. Conversely, a path to a leak cannot pass the leak before it, which lies on another path, so it starts in that leak's own stretch. With one leak there is nothing to check.
* **It covers only directed cycles**, and does not address Conjectures 5.7 and 10.1.

*Read in the arXiv version: the definitions and Theorem 3.6, not the whole proof.*

## Two-way paths and trees: overlap with Theorem B

An anonymous paper, *A placement criterion for catenary compartment models* (23 September 2026), [doi:10.5281/zenodo.22909459](https://doi.org/10.5281/zenodo.22909459), treats paths with edges in both directions. It gives a complete criterion for generic local identifiability with any inputs, outputs and leaks. The paper is unrefereed and calls itself a candidate.

* **It came first on this family, and claims more there.** It also covers fewer leaks than inputs and outputs, and it decides when the maximal dimension is reached. Part 3 of Theorem B does neither.
* **Its condition on the leaks looks the same as (H).** With exactly $`|T|`$ leaks, the two agreed in all 17,567 cases on paths of up to 8 compartments. This is a computer comparison, not a proof.
* **It does not treat other graphs**, and does not address Conjectures 5.7 and 10.1 in general.

It takes the question from the paper of Ahmed and others above, section 6. *Read: the statement and the first part of the proof of the anonymous paper.*

For trees with edges in both directions, the project [*tree-sensor-linkages*](https://github.com/ArtificialZeng/AI-Biology-Lab/tree/main/projects/tree-sensor-linkages) in ArtificialZeng/AI-Biology-Lab (AI-assisted, dated 26 October 2026, no human review) has one input, which is also an output, and any further outputs and leaks. It proves that the model is generically locally identifiable exactly when every leak can be joined to its own output by paths that share no vertex, and it gives the dimension in all cases.

* **It came first on these trees, and says more there**, because it also covers fewer leaks and the dimension when identifiability fails.
* **With exactly $`|T|`$ leaks** its condition and (H) agree: Lemma 3 in [proof.md](proof.md) proves that they are equivalent. So on these trees (H) is not new. A program also found agreement on all 44,195 choices of leaks and outputs in trees of up to 7 compartments.
* **It covers only these trees.** Theorem B allows any directed graph and any inputs.

*Read: its README and its literature notes, not its proof.*

## The familiar two-compartment case

It is a familiar warning in pharmacokinetics that plasma data from a two-compartment model cannot show whether a drug is also eliminated from the peripheral compartment. Theorem A extends this to every directed graph in which all inputs and outputs leak.

* Models with elimination from any compartment go back at least to Benet 1972, [doi:10.1002/jps.2600610408](https://doi.org/10.1002/jps.2600610408) (*title only*), and Nakashima and Benet 1988, [doi:10.1007/bf01062381](https://doi.org/10.1007/bf01062381), and 1989, [doi:10.1007/bf01062124](https://doi.org/10.1007/bf01062124) (*abstracts*).
* Wu, Nekka and Li 2016, [doi:10.1007/s10928-016-9483-z](https://doi.org/10.1007/s10928-016-9483-z), study indistinguishable two-compartment models with central or peripheral elimination (*abstract*).

## Standard tools

* **Rescaling hidden compartments** is a similarity transformation, a standard tool for deciding when two compartmental models are indistinguishable. See Godfrey and Chapman 1989, [doi:10.1007/bf01059030](https://doi.org/10.1007/bf01059030); Chapman and Godfrey 1989, [doi:10.1016/0025-5564(89)90056-4](https://doi.org/10.1016/0025-5564%2889%2990056-4); and Zhang, Collins and King 1991, [doi:10.1016/0025-5564(91)90092-w](https://doi.org/10.1016/0025-5564%2891%2990092-w) (*abstracts*).
* **Following only the particles that survive** is the Doob transform of a Markov process.
* **Lemma 1** of the proofs is standard M-matrix theory. We claim nothing new there.

## Removing or adding leaks

* Gross, Harrington, Meshkat and Shiu 2019, [doi:10.1137/18m1204826](https://doi.org/10.1137/18m1204826), [arXiv:1808.00335](https://arxiv.org/abs/1808.00335), and Chan, Johnston, Shiu, Sobieska and Spinner 2021, [arXiv:2102.04417](https://arxiv.org/abs/2102.04417), study how adding or removing leaks affects identifiability (*searched by keyword*).
* Gogishvili 2026, [doi:10.1137/24s1648478](https://doi.org/10.1137/24s1648478), [arXiv:2406.16132](https://arxiv.org/abs/2406.16132) (*section 5*), and Hughes 2026, [doi:10.5281/zenodo.25514496](https://doi.org/10.5281/zenodo.25514496) (*description*), study models that lose their only leak. Theorem A excludes this, because the inputs and outputs must keep their leaks.
* Schubr 2026, [doi:10.5281/zenodo.24802749](https://doi.org/10.5281/zenodo.24802749), adds a leak at the output and counts solutions (*description*). That is a different question.
* Haque and Eisenberg 2026, [arXiv:2612.17408](https://arxiv.org/abs/2612.17408), study limits of infinite rates, including leaks from unmeasured compartments (*skimmed*).
* The survey of Meshkat and Shiu 2025, [arXiv:2507.04496](https://arxiv.org/abs/2507.04496), records no progress on either conjecture (*sections 5 and 6 and the reference list*).

## Not opened and not searched

* **Older papers, title only:** Vajda 1981, [doi:10.1016/0025-5564(81)90012-2](https://doi.org/10.1016/0025-5564%2881%2990012-2); Walter 1983, *Some equivalent compartmental models*, [doi:10.1016/0025-5564(83)90009-3](https://doi.org/10.1016/0025-5564%2883%2990009-3); Landaw, Chen and DiStefano 1984, [doi:10.1016/0025-5564(84)90110-x](https://doi.org/10.1016/0025-5564%2884%2990110-x); Chen, Landaw and DiStefano 1985, [doi:10.1016/0025-5564(85)90046-x](https://doi.org/10.1016/0025-5564%2885%2990046-x). **An earlier form of Theorem A is most likely to be found in these four.**
* **Older papers, abstract only:** Vajda, DiStefano, Godfrey and Fagarasan 1989, [doi:10.1016/0025-5564(89)90042-4](https://doi.org/10.1016/0025-5564%2889%2990042-4); Vicini, Su and DiStefano 2000, [doi:10.1016/s0025-5564(00)00035-3](https://doi.org/10.1016/s0025-5564%2800%2900035-3).
* **Older papers, not opened:** Vajda, Godfrey and Rabitz 1989, [doi:10.1016/0025-5564(89)90024-2](https://doi.org/10.1016/0025-5564%2889%2990024-2); Godfrey and Chapman 1990, [doi:10.1016/0378-4754(90)90185-l](https://doi.org/10.1016/0378-4754%2890%2990185-l).
* **Books** by Jacquez, Anderson, Godfrey, Walter and DiStefano, and the literature on phase-type distributions beyond titles.
* **The texts of the Zenodo deposits** named above, except the paper on two-way paths.
* ***Input-output equations for linear compartmental models with multiple outputs*** (2026), [arXiv:2611.38222](https://arxiv.org/abs/2611.38222): abstract only. It gives an algorithm for finding such equations.
* **No complete list of papers citing the source.** OpenAlex, Semantic Scholar and Google Scholar were not available.
* **GitHub** was searched by topic phrases only. Nothing on the general conjectures was found.
* **Not searched:** zbMATH, MathSciNet, MathOverflow, Stack Exchange, isitsolved.com and mathdb.com.
