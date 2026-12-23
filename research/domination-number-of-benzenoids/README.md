# The domination number of benzenoids

**In short.** Take a piece of a honeycomb. Choose some of its corners such that every corner is chosen or is next to a chosen one, along a side. How few chosen corners are enough? This smallest number is called the **domination number**, written γ. In chemistry, connected pieces without holes are called **benzenoids**: they show the carbon atoms of molecules like benzene and naphthalene.

In 2018 L. Hutchinson, V. Kamat, C. E. Larson, S. Mehta, D. Muncy and N. Van Cleemput published bounds that a computer program had guessed. For a piece with m sides and h hexagons (a side shared by two hexagons counts once) the main one says

```math
\gamma\le\frac m2-h .
```

They proved it for the pieces in which no corner lies in three hexagons, wrote that they can also prove it for some very regular pieces, and left the general case open.

- **The bound is true for every benzenoid.** Even a slightly stronger bound holds, and for every finite set of hexagons, also with holes or in several parts.
- **Three more bounds from the same list are false:** no. 3 and no. 5 for a piece with 22 hexagons, by a short count, and no. 4 for a piece with 323 hexagons. We could not settle no. 1 and no. 2.

![22 hexagons: a zigzag row of 12, with one more hexagon hung on each of the 10 inner ones. The 12 end hexagons are grey. 26 of the 90 corners are black, and every other corner has a black neighbour](example.svg)

*The example with 22 hexagons. The 26 black corners are enough, and 25 are never enough. No. 3 of the list would give at most 25.5, no. 5 at most 25.*

> **Checking status (23 December 2026):** hand proofs, with exact computer tests. The notes behind this page were refereed once, by a separate AI session with its own programs. The verdict was "sound with fixes": the proof of the theorem was right, and side remarks and credits had to be corrected. That referee also added the examples against no. 3 and no. 5, the example with 323 hexagons, and the extension to any finite set of hexagons. These were proved again when this page was written. The text of this page was then refereed by another separate AI session. It found no error in the proofs, and it computed γ again with its own program for all 849,285 benzenoids with at most 12 hexagons. Its verdict was "ready with fixes", and the fixes were made. **After that, the bound for every finite set of hexagons and the examples against no. 3 and no. 5 were proved in Lean 4** ([lean/](lean/README.md)). No. 4 and the cases of equality are not in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier proof for all benzenoids and no earlier example against no. 3, 4 or 5. **But one important paper was not available to us:** S. Bermudo, R. A. Higuita and J. Rada, *Domination number of catacondensed hexagonal systems*, J. Math. Chem. 59 (2021), 1348–1367, [doi:10.1007/s10910-021-01243-5](https://doi.org/10.1007/s10910-021-01243-5). By its title and by a listing it answers the conjectures for *catacondensed* systems (no corner in three hexagons). We take this to mean the first list of the source, not the one treated here. But we cannot be sure: a later paper says that the three authors "answered all of these conjectures" of the source, without saying which. And our example with 22 hexagons is catacondensed too, so the paper may contain examples against no. 3 or no. 5. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## Two examples by hand

**One hexagon.** It has 6 corners. A chosen corner takes care of itself and its two neighbours, so of 3 corners. So we need 2, and two opposite corners are enough: γ = 2. The bound is 6/2 − 1 = 2.

**Two hexagons (naphthalene).** There are 10 corners and 11 sides. A corner has at most three neighbours, so it takes care of at most 4 corners. Two chosen corners reach at most 8, so we need 3. And 3 are enough: choose one end of the common side. In each hexagon three corners in a row remain, and we choose the middle one. So γ = 3. The bound is 11/2 − 2 = 3.5.

## The source

L. Hutchinson, V. Kamat, C. E. Larson, S. Mehta, D. Muncy, N. Van Cleemput, *Automated Conjecturing VI: Domination Number of Benzenoids*, MATCH Commun. Math. Comput. Chem. 80 (2018), 821–834, [PDF](https://match.pmf.kg.ac.rs/electronic_versions/Match80/n3/match80n3_821-834.pdf). On page 832 the authors write:

> We proved above that for catacondensed benzenoids, γ ≤ m/2−h. In fact, this conjecture appears regularly in the general (non-catacondensed) case. Despite our best efforts, publicizing it, and even offering a $10 prize for its resolution, it has not been resolved.

Then there are two lists of bounds, as the program printed them. The first one is for catacondensed benzenoids. Before the second list page 833 says: "The remaining conjectures should be interpreted for *all* benzenoids."

```text
1. γ(x) <= hexagons(x)+number_of_external_3_3_edges(x)+1
2. γ(x) <= 1/2*number_of_2_2_edges(x)+number_of_internal_3_3_edges(x)-1
3. γ(x) <= -number_of_external_3_3_edges(x) + 1/2*size(x)
4. γ(x) <= 1/2*degree_2_vertices(x) + 2*number_of_2_3_edges(x)
5. γ(x) <= maximum(hexagons(x), number_of_2_3_edges(x))+1
```

Here `size` is the number m of sides. The *degree* of a corner is the number of sides that end there, 2 or 3. A `2_3_edge` is a side with one end of degree 2 and one of degree 3. A side is *external* if it lies in only one hexagon of the piece.

## What is proved

**Theorem.** Let G be formed by any finite set of h hexagons of the honeycomb. Let m be the number of sides, and let e be the number of sides that lie in only one of the hexagons and have both ends of degree 3. Then

```math
\gamma(G)\le\frac m2-h-\frac e6 .
```

One of twelve explicit choices of corners always has at most this size.

| Bound for all benzenoids | Result |
|---|---|
| γ ≤ m/2 − h | **true**, by hand |
| no. 1 and no. 2 | not settled here; true for at most 12 hexagons, by computer |
| no. 3 and no. 5 | **false** with 22 hexagons: γ = 26, against 25.5 and 25, by hand. Also false with 20 hexagons, by the same count, and with 18, by computer |
| no. 4 | **false** with 323 hexagons: γ ≥ 180, against 178. The counts of corners and sides are by computer. A larger example, 17 rings around a hexagon, is done by hand |

**When is the stronger bound exact?** Among all benzenoids with at most 12 hexagons, equality holds for exactly one each with 1, 4, 7 and 10 hexagons, and for no other. This is a computer result. We do not know whether there are infinitely many such cases.

All proofs are in [PROOF.md](PROOF.md).

## How the proofs work

**The theorem.** The corners of the honeycomb can be labelled with 0, 1, 2, 3 such that a corner and its three neighbours always have four different labels.

![A piece of the honeycomb with the labels 0, 1, 2, 3 at its corners. The corners with label 0 are black](labels.svg)

So in the endless honeycomb the corners with one label are a perfect choice: they take care of everything, and nothing is covered twice. This is known (Vukičević and Klobučar, 2007). In a finite piece some corners at the border lose their chosen neighbour. We choose more corners there. Neighbouring gaps lie in the same hexagon, at most three in a row, and one extra corner repairs all of them. There are four labels and three ways to turn the pattern, which makes twelve choices. Their mean size is exactly m/2 − h − e/6, so one of them is at most this large.

**No. 3 and no. 5.** In each of the 12 grey end hexagons there is a corner such that it and its two neighbours have only two neighbours each. One of these three must be chosen, and it takes care of only 3 corners instead of 4. So 25 chosen corners reach at most 12 · 3 + 13 · 4 = 88 of the 90 corners.

**No. 4.** This bound only depends on the border of the piece. But at least a quarter of all corners must be chosen, and in a large round piece the inside wins.

## What is not proved

- No. 1 and no. 2 of the list.
- We do not know the smallest examples against no. 3, 4 and 5. For no. 3 and no. 5 they have between 13 and 18 hexagons.

## Credit

- **The question, both lists and the proof for catacondensed benzenoids:** Hutchinson, Kamat, Larson, Mehta, Muncy and Van Cleemput (2018).
- **The perfect choice in the endless honeycomb:** D. Vukičević and A. Klobučar, *K-dominating Sets on Linear Benzenoids and on the Infinite Hexagonal Grid*, Croat. Chem. Acta 80 (2007), 187–191, Theorem 1.
- **The six bounds for at most 9 hexagons:** T. Newton, *Domination Inequalities for Benzenoid Graphs: A Boundary Identity and an Exact Finite Theorem*, Zenodo, November 2026, [doi:10.5281/zenodo.24409414](https://doi.org/10.5281/zenodo.24409414). It also proves the identity $`n_{22}-e=6`$, which appears in our proof in a more general form. Here $`n_{22}`$ is the number of sides with both ends of degree 2.

Two other pages here treat **other questions**, and only for catacondensed systems: the *independent* domination number and its difference from the domination number. See [hexagonal-systems-independent-domination](../hexagonal-systems-independent-domination/README.md) and [hexagonal-systems-domination-gap-all](../hexagonal-systems-domination-gap-all/README.md).

## Check it yourself

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

Set `PYTHON` to choose an interpreter.

- [check.py](check.py) uses whole numbers only. It tests the labels, computes γ for all 446 benzenoids with at most 7 hexagons and for the examples with 4 to 26 hexagons, and runs the twelve choices also for 600 random sets of hexagons ([check.out](check.out)).
- [picture.py](picture.py) draws both pictures and tests that the 26 black corners are enough.

**Computed with other programs, not included here:** γ for all 849,285 benzenoids with at most 12 hexagons, with two separate programs. A third method, integer programming, was used for the examples with 18 and 22 hexagons (22 and 26 corners), for the 446 small benzenoids, and for 58,910 random ones with 9 to 45 hexagons. For the random ones only the bound γ ≤ m/2 − h was tested, and it held for all of them. The theorem does not rest on any of these programs.

## Not checked

- **Not read:** the paper of Bermudo, Higuita and Rada (2021), and D. Muncy, *Automated Conjecturing Approach for Benzenoids*, master's thesis, Virginia Commonwealth University, 2016.
- The definitions and the quotations were compared with the page images of the source.

## Use of AI

The notes, the programs, the Lean proof, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Hutchinson and the other authors of the source for the question and the lists.
