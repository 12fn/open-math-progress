# Publication edits (22 December 2026)

Updated [README.md](README.md) and [PRIOR_WORK.md](PRIOR_WORK.md) to credit the published full-table computation for every break size and the published one-chromosome, distance-one counts. The dated prior-work section states that the citation searches were incomplete and identifies the uniform running-time bound as the contribution. The result and implementation sections explain that the program uses smaller systems and that these runs do not demonstrate the stated bound.

The proof now credits Alekseyev and Pevzner's earlier Gröbner-basis computation of the packing score for a single pair, identifies (5) as a contiguity relation, and explains that §6 derives the recurrence independently while sharing the reduction and evaluation. The evidence distinguishes the verification that shares the base chromosome moments from the referee's independent checks of tables and packing scores. The run commands use plain Python and shell invocations. [Proof](proof.md) · [Parameter bound](parameter.md) · [Referee report](audit-opus/AUDIT.md)

## Reference checks

- Buchberger. The English translation of the 1965 thesis describes the algorithm in §4.2 and the modified algorithm in §6. [Buchberger, 1965 thesis, English translation 2006](https://www.sciencedirect.com/science/article/pii/S0747717105001483) · [Searchable translation](https://www.academia.edu/49414362/Bruno_Buchberger_s_PhD_thesis_1965_An_algorithm_for_finding_the_basis_elements_of_the_residue_class_ring_of_a_zero_dimensional_polynomial_ideal)
- Conti and Traverso. The publisher preview includes “Term Orderings” and “The Problem, and Its Translation.” Algorithm 2.12 in the later exposition gives the fiber optimum as a Gröbner normal form. [Conti and Traverso, 1991](https://page-one.springer.com/pdf/preview/10.1007/3-540-54522-0_102) · [Algorithm 2.12, §2.3](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1175-5.pdf#page=4)
- Sturmfels. Theorem 4.7 and Lemmas 4.8–4.10 give the circuit and minor argument for the degree bound on primitive relations. Theorem 5.5 characterizes the Gröbner normal form as the unique sink in each fiber. O’Shea and Thomas define a Stanley decomposition in Definition 3.1. [Sturmfels, *Gröbner Bases and Convex Polytopes*](https://math.berkeley.edu/~bernd/GBCP.pdf#page=22) · [O’Shea and Thomas, Definition 3.1](https://sites.math.washington.edu/~thomas/papers/ot.pdf#page=5)
- Lipshitz. The publisher record confirms the diagonal theorem. Chyzak's §2.2 confirms the dimension-counting argument, and Chen and Li identify the elimination step as Lemma 3. The publisher's full text was unavailable during the check. [Lipshitz, *The diagonal of a D-finite power series is D-finite*](https://www.sciencedirect.com/science/article/pii/0021869388901664) · [Chyzak, §2.2](https://mathexp.eu/chyzak/Publications/Chyzak-2014-ACT.pdf#page=15) · [Chen and Li, §1](https://arxiv.org/pdf/1110.5577#page=1)
- Woods. Theorem 1.5, implication 1 to 3, gives a rational generating function for a Presburger set, here the graph of the optimal score. [Woods, *Presburger Arithmetic, Rational Generating Functions, and Quasi-Polynomials*, Theorem 1.5](https://arxiv.org/pdf/1211.0020#page=2)

## Verification rerun

The smaller run used the functions in `verify.py`. The script has no size flags, so the driver ran `check_families()` with its built-in bounds and restricted the table loop to $`1\le n\le12`$ and $`2\le k\le6`$. It compared each pair with the base and with any corresponding stored table or BFS file. It forced the recurrence when $`k\ge n`$, and ran the checked all-ones center cases $`(12,4),(10,5),(8,6)`$. Both commands exited with status 0. They ran sequentially on one CPU core each, with a per-process address-space limit of 3,906,250 KiB.

Family and moment output and the final summary follow. The 60 intervening lines each reported `cells OK` for one parameter pair.

~~~text
q=3  1 rules  2 boxes  65 inventories
q=4  3 rules  4 boxes  8385 inventories
q=5  16 rules  19 boxes  969 inventories
q=6  32 rules  55 boxes  3876 inventories
moment check 18 3 {'point': (0, 0), 'systems': 2, 'lag': 2, 'regular': 16, 'singular': 3}
moment check 18 4 {'point': (0, 0, 0), 'systems': 8, 'lag': 3, 'regular': 62, 'singular': 10}
moment check 12 5 {'point': (0, 1, 0, 0), 'systems': 79, 'lag': 4, 'regular': 106, 'singular': 78}
PASS 60 parameter pairs, 3250 cells, 10 stored tables and 26 BFS files
~~~

Verification took 4.73 seconds with a peak resident size of 19,968 KiB.

## Example

`python3 -B fpt.py 12 6` printed the following table. The 12 rows sum to $`23!!`$, the total number of adjacency matchings on 24 ends.

~~~text
12 6 1 1 2137861 38382065674 43365402864 0 0 0 0 0 0 0 0
12 6 2 0 2541792 56916955932 66517394436 0 0 0 0 0 0 0 0
12 6 3 0 1110340 34741906308 42526987064 0 0 0 0 0 0 0 0
12 6 4 0 229515 11714992365 15230845576 0 0 0 0 0 0 0 0
12 6 5 0 22968 2449211790 3438218682 0 0 0 0 0 0 0 0
12 6 6 0 924 335219049 518510267 0 0 0 0 0 0 0 0
12 6 7 0 0 30686634 53715222 0 0 0 0 0 0 0 0
12 6 8 0 0 1872105 3846663 0 0 0 0 0 0 0 0
12 6 9 0 0 73490 187870 0 0 0 0 0 0 0 0
12 6 10 0 0 1707 5993 0 0 0 0 0 0 0 0
12 6 11 0 0 18 114 0 0 0 0 0 0 0 0
12 6 12 0 0 0 1 0 0 0 0 0 0 0 0
~~~

The example took 0.77 seconds with a peak resident size of 19,212 KiB.
