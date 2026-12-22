# The sharp volume gap for ideal triangulations

> **Checking status (22 December 2026): AI-generated, checked by separate AI referees, one of them on our second machine with new code; no human review.**
>
> * **Main result (orientable manifolds, 21 knots): AI-generated, read by one AI referee, no human review.** Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude). The referee went through the proof line by line, repeated the finite search with independent code, found no mathematical error and asked for corrections to wording and credit, all applied.
> * **Extension (all manifolds, the next orientable value, 2 knots): found by that AI referee, then read by a second AI referee** (OpenAI GPT-6.3 Astra again, in a separate run). The second referee repeated the search with its own program and confirmed the results. It found gaps in the written proof and supplied the repairs, which are applied here.
>
> Both parts are computer-assisted. Lean covers only the counting step of the main result. Re-checked on our second machine by a further AI referee (Claude) with new code. That referee found no mathematical error, and asked for corrections to one step of the written proof, one check script and wording, all applied.

**A cusped hyperbolic 3-manifold built from $`c`$ ideal tetrahedra has volume at most $`c\,v_3`$, where $`v_3=1.01494\ldots`$ is the largest volume of one tetrahedron. We show that the volume either equals this bound or falls short of it by a definite amount, and we find the smallest possible shortfall:**

| Manifolds | Smallest positive shortfall | Attained by |
|---|---|---|
| Orientable | 0.0881669881908… | exactly one manifold, with 10 tetrahedra |
| All, orientable or not | 0.0868450484739… | exactly one manifold, nonorientable, with 17 tetrahedra and three Klein bottle cusps |

**Among orientable manifolds the next value is 0.0892245219296…, attained by exactly three manifolds.** As a consequence, the least number of tetrahedra is now known for 23 more knots.

**Links:** [proof of the main result](proof.md) · [the extension](extension.md) · [prior work and credit](PRIOR_WORK.md) · [the 32 changed knot rows](changes.tsv) · [scope of the Lean proof](lean/faithfulness.md) · [first referee report](audit-opus/AUDIT.md) · [second referee report](audit-second/AUDIT.md) · [the earlier result with the constant 0.078](../ideal-triangulation-volume-gap/README.md)

## In plain words

Take a knotted loop of string and look at the space around it, with the string itself removed. For most knots in the usual tables this space, the *knot complement*, has a natural geometry of constant negative curvature, called *hyperbolic*. It has finite volume, although it stretches out without end near the missing knot. Such an endless, ever thinner end is called a *cusp*, and a space of this kind is a *cusped hyperbolic 3-manifold*.

Many of these spaces can be cut into *ideal tetrahedra*. A tetrahedron is a pyramid with four triangular faces. It is ideal if its four corners lie infinitely far away, out in the cusps. Its volume is still finite, and never more than $`v_3\approx1.01494`$, the volume of the most symmetric one.

How few tetrahedra are enough? The least number is the *complexity* of the space, written $`c`$. It is hard to find, because one has to rule out every way of gluing together fewer pieces. Volume gives a simple test: a space of volume $`V`$ needs at least $`V/v_3`$ tetrahedra. Some spaces meet this bound exactly. We ask how close all the others can come. The answer is a definite gap: they always waste at least 0.08684… units of volume, and at least 0.08816… if the space is orientable, as every knot complement is. (A space is *nonorientable* if some path through it brings a traveller back as their own mirror image.)

This makes the volume test stronger. If using $`n`$ tetrahedra would waste a positive amount smaller than the gap, then $`n`$ tetrahedra cannot be enough. For 23 knots this one extra tetrahedron closes the question.

## The result

Let $`M`$ be a cusped hyperbolic 3-manifold of finite volume $`V(M)`$, let $`c(M)`$ be the least number of tetrahedra in an ideal triangulation of $`M`$, and let

```math
d(M)=c(M)\,v_3-V(M).
```

All ideal triangulations count, not only geometric ones. There is no limit on the number of tetrahedra or cusps.

**Main theorem (orientable, computer-assisted).** For a connected orientable cusped hyperbolic 3-manifold of finite volume,

```math
d=0,\qquad d=d_*,\qquad\text{or}\qquad d>0.088167,
```

where

```math
d_*=10v_3-V(M_*),\qquad 0.08816698819086938428<d_*<0.08816698819086938429.
```

The smallest positive value is attained by exactly one manifold up to orientation, the one-cusped manifold $`M_*`$ with [this ten-tetrahedron triangulation](example.json). It is `o10_150682` in the census of cusped hyperbolic manifolds with ten tetrahedra ([arXiv:2512.02142](https://arxiv.org/abs/2512.02142)), as distributed with SnapPy. Every minimal triangulation of it has the signature `kLvALAQkcffegijihjjqlpqcctgwlm`.

This replaces the constant 0.078 of our [earlier result](../ideal-triangulation-volume-gap/README.md) by the best possible one.

**How the manifold was found.** The candidate $`M_*`$ was first noticed in a floating-point scan of the 212,641 orientable cusped census manifolds with at most ten tetrahedra. The census is due to its authors and to the SnapPy and Regina projects. The scan is not used in the proof.

**Extension.** The next two theorems are proved in [extension.md](extension.md), also with a computer.

**Theorem A (the next orientable value).** If $`M`$ is orientable and $`d(M)\le0.0893`$, then $`d(M)`$ is $`0`$, $`d_*`$ or

```math
d_2=16v_3-V=0.0892245219296\ldots,\qquad V=16.1498411806248\ldots
```

The value $`d_2`$ is attained by exactly three manifolds. They have exactly the same volume and two cusps each, and each has only one triangulation with 16 tetrahedra.

**Theorem B (all manifolds, orientable or not).** If $`d(M)\le0.0869`$, then $`d(M)`$ is $`0`$ or

```math
d(N)=17v_3-V(N)=0.0868450484739\ldots,\qquad V(N)=17.1671622604901\ldots
```

Here $`N`$ is a single nonorientable manifold with 17 tetrahedra and three Klein bottle cusps. So 0.0868450484739… is the best constant when nonorientable manifolds are allowed, and also the best one for nonorientable manifolds alone. It is smaller than $`d_*`$.

The four triangulations are listed in [extension.md](extension.md).

## Idea of the proof

* On average six tetrahedra meet along an edge of the triangulation. If exactly six meet at every edge, then $`d=0`$. Edges with fewer or more cost volume. Counting these costs shows that for $`0<d\le0.088167`$ there is exactly one edge of degree five, one of degree seven, and all others have degree six.
* A finite computer search then builds up all ways to glue tetrahedra around these two edges and onward from there. A branch ends when an inequality shows that it wastes more than 0.088167, or when the degrees no longer fit.
* One pattern of two open faces could repeat for ever. A short argument by descent shows that it never closes up in a finite triangulation.
* The search visits 97,707 states in its final stage, with at most 21 tetrahedra, and ends with one triangulation, that of $`M_*`$.
* The extension uses the same method with a higher limit, and for nonorientable manifolds with all ways of gluing two faces. The counting step is applied to the orientable double cover and carried back down.

**What is computer-assisted.** The counting step rests on 216 numerical inequalities, and the search on 4,725 more in its certificate. They are proved with integer interval arithmetic in units of $`10^{-24}`$. The searches of the extension rest on further inequalities, proved in integer or ball arithmetic by four programs that agree. The search itself, the volume of $`M_*`$ and all knot rows are checked by program. The straightening of triangulations, the descent argument, and the reasons why the search misses nothing are written proofs.

## New exact complexities among the 2,772 KnotInfo knots treated earlier

Let $`n`$ be $`V/v_3`$ rounded up. If $`0<n\,v_3-V<d_*`$, then $`c\ge n+1`$. By Theorem A the same holds if $`n\,v_3-V`$ lies strictly between $`d_*`$ and $`d_2`$. For these 23 knots a triangulation with $`n+1`$ tetrahedra was already public, so the complexity of the knot complement is exactly $`n+1`$.

| Knot | Volume V | n | n v₃ − V | KnotInfo range | Exact value |
|---|---:|---:|---:|---:|---:|
| 9_41 | 12.09893602… | 12 | 0.08036325… | 10–13 | **13** |
| 11n_162 | 13.10687612… | 13 | 0.08736476… | 10–14 | **14** |
| 12n_237 | 13.11098130… | 13 | 0.08325958… | 10–14 | **14** |
| 12n_379 | 13.11521350… | 13 | 0.07902737… | 10–14 | **14** |
| 10_69 | 14.12650517… | 14 | 0.08267731… | 10–15 | **15** |
| 12a_147 | 14.12166947… | 14 | 0.08751301… | 10–15 | **15** |
| 12n_63 | 14.12424027… | 14 | 0.08494221… | 10–15 | **15** |
| 12n_225 | 14.12424027… | 14 | 0.08494221… | 10–15 | **15** |
| 12n_412 | 14.12851119… | 14 | 0.08067129… | 10–15 | **15** |
| 11a_87 | 15.13807155… | 15 | 0.08605253… | 10–16 | **16** |
| 12a_1244 | 15.14375276… | 15 | 0.08037132… | 10–16 | **16** |
| 12n_498 | 15.14229720… | 15 | 0.08182689… | 10–16 | **16** |
| 11a_151 | 16.15823191… | 16 | 0.08083378… | 10–17 | **17** |
| 11a_353 | 16.15098543… | 16 | 0.08808027… | 10–17 | **17** |
| 12a_737 | 16.15319112… | 16 | 0.08587458… | 10–17 | **17** |
| 12n_410 | 16.16019038… | 16 | 0.07887532… | 10–17 | **17** |
| 12n_727 | 16.15331355… | 16 | 0.08575214… | 10–17 | **17** |
| 11a_72 | 17.17298897… | 17 | 0.08101833… | 10–18 | **18** |
| 12a_858 | 17.17433907… | 17 | 0.07966823… | 10–18 | **18** |
| 12a_931 | 18.18592849… | 18 | 0.08302041… | 10–19 | **19** |
| 12a_629 | 21.23403252… | 21 | 0.07974120… | 10–22 | **22** |
| 10_32 (by Theorem A) | 12.09093687… | 12 | 0.08836240… | 10–13 | **13** |
| 12n_783 (by Theorem A) | 18.17980855… | 18 | 0.08914036… | 10–19 | **19** |

The digits shown are truncated. Knot names denote the KnotInfo diagrams, which are listed in [changes.json](changes.json) for the first 21 and in [extension/knots.json](extension/knots.json) for the last two.

This raises the total from 386 to 409 of 2,772 (386 + 21 + 2), taking the other rows from the [earlier table](previous.tsv). The main theorem changes 32 rows, with gluing certificates in [changes.json](changes.json). Theorem A changes the two rows in [extension/knots.tsv](extension/knots.tsv). The diagrams, moves and volumes of all 34 were rechecked here.

For the other 11 rows changed by the main theorem the lower bound goes up by one, which leaves two possible values: 11a_93, 11a_170, 11a_179, 12a_220, 12a_322, 12a_571, 12a_915, 12a_1195, 12n_409, 12n_732 and 12n_802. They are in [changes.tsv](changes.tsv).

## What is new and what is not

**Not new:**

* The bound $`c\,v_3\ge V`$ is due to Thurston. The manifolds with $`d=0`$ are the tetrahedral manifolds of [Fominykh, Garoufalidis, Goerner, Tarkaev and Vesnin](https://arxiv.org/abs/1502.00383) ([journal version](https://doi.org/10.1080/10586458.2015.1114436)).
* The manifold $`M_*`$, its complexity 10 and the fact that it has only one minimal triangulation are in the ten-tetrahedron census of [Li](https://arxiv.org/abs/2512.02142) ([conference version](https://doi.org/10.4230/LIPIcs.SoCG.2026.73)).
* The upper bounds for all 23 knots are public, in KnotInfo and, for 22 of them, also in SnapPy's tables.
* That a triangulation with $`k`$ tetrahedra is minimal once $`(k-1)v_3<V<k\,v_3`$. [Fominykh](https://nomc.math.tsu.ru/company/partners/Fominykh.pdf) and [Nagibin](https://kmc.sfu-kras.ru/conf2025/files/sbornik_2025.pdf#page=109) study such *almost tetrahedral* manifolds. This gives the complexities 10, 16 and 17 of our examples as soon as the triangulation and the volume are known.
* The value 13 for 9_41, and also for 10_32, has a second, independent route. A [census of manifolds with twelve tetrahedra](https://github.com/Shakugannotorch/snappy_12_tets) was released on 20 December 2026 and claims to be complete. The volumes 12.09893… and 12.09093… of these two knot complements lie strictly between two neighbouring volumes in that table, 12.08943… and 12.17929…, so twelve tetrahedra do not suffice if the table is complete. We drew this conclusion from the released data and have not seen it stated by the author. So if the table is complete, the value 13 for these two knots is not new.
* For nonorientable manifolds with up to nine tetrahedra, the data of [Burton](https://arxiv.org/abs/1405.2695) already show the values of $`d`$. The smallest positive one there is about 0.0901, for `m187`.

**New, as far as we could find:** the proof that no orientable manifold of any size has a positive $`d`$ below $`d_*`$, that only $`M_*`$ attains it, Theorems A and B with the four manifolds in them, and the matching lower bounds for the knots (for 9_41 and 10_32 with the reservation above). Our search had limits, listed in [PRIOR_WORK.md](PRIOR_WORK.md), and we do not claim to be first.

## Limits

* No human expert has read the proofs. The finite searches were repeated by the referees with separate code, but all of them use the same written reduction and the same rules for discarding partial gluings.
* The second referee is the same AI model as the author of the main result, in a separate run. It read the extension and took the main result as given.
* The text of [extension.md](extension.md) merges the first referee's proof with the second referee's repairs. The merged text was read by a third AI referee, of the same vendor as the first. Section 4 there, on slightly higher limits, was added later and has not been refereed.
* The Lean proof covers only the counting step of the main result, and takes the geometry and the local inequalities as assumptions. See [lean/faithfulness.md](lean/faithfulness.md).
* The proof builds on our earlier result, which has the same checking status: its signed straightening of triangulations, and its way of passing from a knot diagram to a triangulation.
* The other 2,738 knot rows are taken from the earlier table. `crosscheck.py` reruns the earlier checker on all of them.

## How to check

`python3 -B check.py` checks the main theorem, and `python3 -B knots.py` the knots. Both need only Python 3.12 and take a few seconds together. `check.py` ends with `OK sharp gap`, and `knots.py` reports 21 exact rows and 11 of width one.

`bash verify.sh` runs everything in the first table that is marked "yes", in a temporary copy. It takes about a minute and a half and writes nothing into this folder. The extension has its own script, described after the table.

| Program | What it checks | In `verify.sh` |
|---|---|---|
| `check.py` | The 216 inequalities, the whole search with its certificate `tree.txt`, and the volume of the example | yes |
| `knots.py` | The 32 changed knot rows: diagram, moves, volume and both bounds | yes |
| `audit.py` | The edge circuits and starting configurations by a second method. Six damaged inputs are rejected | yes |
| `lean/check.sh` | The Lean proof. Needs a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib, whose place is read from `FC` (default `~/lean/formal-conjectures`). We used Lean 4.33.1 | yes |
| `audit-opus/corrupt.py` | The first referee's sixteen changed inputs. Fifteen are rejected. The other changes an angle that the program recomputes, so it has no effect | yes |
| `extension/enumerate.cpp` | The first referee's own search, in double precision, with two orders of branching | if `g++` is found |
| `audit-opus/leafcheck.py` | The inequalities of that search in ball arithmetic | if python-flint is found |
| `crosscheck.py` | Our inequalities a second time in ball arithmetic, and all 2,772 rows of the earlier table | if python-flint 0.9.0, database_knotinfo 2026.12.16 and the earlier result are found |
| `propose.py` | Not a check. It writes a new certificate from numerical optimisation: `python3 -B propose.py NEWFILE` | no |

If the optional packages are in another Python, name it with `PYTHON=/path/to/python bash verify.sh`. If the earlier result is not in the neighbouring folder, set `EARLIER`. Steps that are left out are named at the end. The certificate `tree.txt` can be verified without running discovery, installing packages, using a census or accessing the network. It also contains the choice of face at each branching, because with a poor order the search may not finish.

**The extension.** `bash extension/verify.sh` also works in a temporary copy and names the steps it leaves out.

| Step | What it checks | Needs |
|---|---|---|
| `newknots.py` | The two knots 10_32 and 12n_783, and the total 409 | only Python 3.12 |
| `enumerate.cpp`, `leafcheck.py` | The first search, and its inequalities in ball arithmetic | `g++`, python-flint |
| `frontier.py` | The second referee's independent search | python-flint, numpy |
| `tables.py`, `stationary.py`, `samevolume.py` | The four manifolds: cusps, homology, double covers, volumes, and the exact equality of three volumes | also regina, sympy, snappy |
| `ext_orient.py`, `ext_nonor.py` | The search with the exact program of the main theorem | `FULL=1`, about a minute more |

The versions we used are in [extension/packages.txt](extension/packages.txt). The numbers of calls and of inequalities in `enumerate.cpp` and `frontier.py` depend on the processor, the compiler and the numerical library. So the script compares the starting counts and the tables found, and proves the inequalities of its own run if they differ from ours.

The third referee's search is in `checks/`. `bash checks/run.sh` repeats both theorems with it, and `FURTHER=1 bash checks/run.sh` also repeats the later computation at 0.08935 and 0.087 (about a minute). It needs `g++`, and the same packages for the inequalities and the geometry.

The second referee's own replay of everything they did is `bash audit-second/reproduce.sh`. It needs all these packages and the earlier result. It compares the inequalities written by `enumerate.cpp` with ours byte for byte, so it can stop on another machine.

The first referee's other programs in `audit-opus/` need SnapPy, Regina, python-flint and database_knotinfo. Their output is in the `.log` files.

## What is still open

* Which of the two remaining values is right for each of the 11 narrowed rows. A further 2,352 rows of the earlier table are not exact either.
* The values of $`d`$ above 0.0893 (orientable) and above 0.0869 (all manifolds). Our searches first ran into their size limit of 40 tetrahedra at 0.0894 and 0.087. A later computation with a larger limit, which nobody has refereed, finished at 0.08935 and 0.087. It indicates that the next orientable value is 0.0893251005…, with 20 tetrahedra, and that no further value appears up to 0.087 for all manifolds. At 0.0894 it met more than a thousand closed tables with numerical values between 0.08935 and 0.0894, so the values may accumulate there. We have no proof. Details are in section 4 of [extension.md](extension.md). Item 2 of the earlier [list of conjectures](../ideal-triangulation-volume-gap/CONJECTURES.md) would give an accumulation point near 0.10129.
* That item itself, about two families of one-cusped manifolds.
