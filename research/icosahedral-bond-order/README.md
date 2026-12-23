# Which arrangement of up to twelve bonds has the fewest different angles, most often?

> **Checking status (23 December 2026): AI-generated, read by two AI referees, no human review.** One AI agent (Anthropic Claude) wrote the proofs. A first AI referee (also Claude, in a separate session) then went through them as described in the [report](audit-opus/AUDIT.md) and found no error in a theorem or lemma. The referee asked for four corrections, three on how sources are described and one missing sentence. All are applied, but the referee has not read the corrected text. **Lean checks the main result with its uniqueness statement, and nothing else on this page.** The Lean files were compiled again in a clean copy. **Re-checked on our other machine by a separate AI session** (also Claude): it went through every proof again with programs written separately, and reran the published checks and the Lean files there. It found no error in a theorem or lemma, one fault in the script verify.sh, which could report success after its first check had failed (corrected), and a few points of wording. It opened none of the sources and made no search for earlier work.

**The regular icosahedron is the only arrangement of at most 12 bonds of equal length with the largest extracopularity parameter $`E`$.** This proves a conjecture of John Çamkıran, Fabian Parsch and Glenn D. Hibbard (2026). Uniqueness was not part of the conjecture.

**Links:** [proof](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean proof](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

Take one atom in a liquid, a crystal or a small cluster. Draw an arrow, a *bond*, from it to each of its neighbours. These arrows are the bond arrangement around the atom. Any two of them make an angle. With 12 bonds there are $`12\cdot11/2=66`$ pairs, so 66 angles.

In an ordered arrangement the same few angles come back again and again. In a disordered one nearly every pair has its own angle. The *extracopularity parameter* $`E`$ measures this. It is large when there are few different angles and each occurs often. If all angles are different, it is 0.

**Why the icosahedron?** At most 12 equal balls can touch a ball of the same size, and the 12 vertices of a regular icosahedron are one way to place them. The angles are few and evenly shared. Here is the count by hand.

<img src="icosahedron.svg" width="400" alt="A central atom with twelve bonds to the vertices of a regular icosahedron. The 30 pairs at 63.4 degrees are blue, and one of these angles is shaded.">

Pick one vertex. Five others are its neighbours, at 63.4°. The opposite vertex is at 180°. The remaining five are the neighbours of the opposite vertex, at 180° − 63.4° = 116.6°. This is the same for all 12 vertices, and each pair is seen from both ends:

| angle | from each vertex | pairs in total |
|---|---|---|
| 63.4° | 5 | 12 · 5 / 2 = 30 |
| 116.6° | 5 | 12 · 5 / 2 = 30 |
| 180° | 1 | 12 · 1 / 2 = 6 |

Together these are the 66 pairs. The parameter is the average of $`\log_2`$(number of pairs with the same angle) over all pairs:

```math
E_{\rm ico}=\frac{30\log_2 30+30\log_2 30+6\log_2 6}{66}\approx4.6958 .
```

For comparison, the 12 nearest neighbours in a face-centred cubic crystal form a cuboctahedron. Its angles split 24, 24, 12, 6, and $`E\approx4.2213`$.

## Main statement

Let $`X`$ be a set of $`k`$ vectors in space, all of the same positive length. Let $`n_1,\dots,n_m`$ be the numbers of pairs that make each occurring angle. The parameter is equation (15) of [the paper](https://arxiv.org/abs/2602.10779),

```math
E(X)=\frac{1}{\nu}\sum_{i=1}^m n_i\log_2 n_i,\qquad \nu=\frac{k(k-1)}2 .
```

The paper calls a bond set *spherical* "if it has $`k>2`$ elements of the same length" (Definition 9). Proposition 12 (page 12) proves the analogous statement for a simpler lower-bound coefficient, $`\log_2(\nu/m)`$. On page 15 (Section IV.B.1) the authors write:

> It is therefore reasonable to conjecture that E too is maximized by the icosahedral arrangement under those same conditions.

The conditions are "spherical bond sets in $`D=3`$ with $`k\le12`$".

**Theorem 1.** If $`2<k\le12`$, then

```math
E(X)\le\log_2 6+\tfrac{10}{11}\log_2 5\approx4.6958 .
```

Equality holds only if $`X`$ is the vertex set of a regular icosahedron.

No smallest angle between bonds is assumed. The bonds may be closer together than touching balls would allow.

## The best arrangements for 4 to 12 bonds

**Theorem 2.** For each number of bonds, this is the largest $`E`$, and these are all arrangements that reach it, up to rotation and reflection.

| bonds | pairs per angle | largest $`E`$ | arrangements |
|---|---|---|---|
| 4 | 6 | 2.5850 | regular tetrahedron |
| 5 | 8, 2 | 2.6000 | octahedron without one vertex |
| 6 | 12, 3 | 3.1850 | octahedron |
| 7 | 12, 8, 1 | 3.1914 | two subsets of the icosahedron |
| 8 | 15, 11, 2 | 3.5235 | two subsets of the icosahedron |
| 9 | 18, 15, 3 | 3.8449 | two subsets of the icosahedron |
| 10 | 21, 20, 4 | 4.1484 | two subsets of the icosahedron |
| 11 | 25, 25, 5 | 4.4328 | icosahedron without one vertex |
| 12 | 30, 30, 6 | 4.6958 | icosahedron |

Any 12 bonds that do not form a regular icosahedron have $`E<4.6628`$. The proof is on paper, but from 7 bonds on it uses a finite classification that programs check.

## More than twelve bonds, and other cases

* **13 bonds.** Still true: $`E<4.685`$ for 13 bonds. The proof relies on a theorem of Shinohara that we did not prove again, see the table below.
* **14 and 15 bonds.** Open. The best arrangements we found have $`E=4.4400`$ and $`4.6280`$, below the icosahedron. These come from weak searches and prove nothing.
* **16 bonds.** False: 16 suitable vertices of a regular dodecahedron have $`E=4.8185`$.
* **Points on one circle.** The regular $`k`$-gon is the only maximiser for every $`k\ge3`$. This is close to known results.
* **Very many bonds.** The largest $`E`$ is $`\log_2 k+O(\log\log k)`$. This is a short corollary of known theorems.

## Why it works

Take two bonds that are not opposite. At most two other bonds can make a given angle with both. Counting with this fact shows that among 12 bonds no angle occurs more than 30 times. (Right angles need a separate argument.) The function $`n\log_2 n`$ is convex, so $`E`$ is largest when the 66 pairs are packed into classes as large as possible, and that is 30, 30, 6. If these numbers occur, the smallest angle must occur 30 times. The 30 lines drawn between such pairs then cut the sphere into triangles, and this forces the icosahedron.

## What is new and what is not

As far as a limited search shows, the following was not in print: the proof of the conjecture for $`E`$, the uniqueness of the icosahedron, the table for 4 to 12 bonds, and the statements on 13 and 16 bonds for $`E`$. **We do not claim to be first.**

Not new, or not claimed as new:

* **The parameter, the question and its history** are due to the authors. In 2022 they introduced the coefficient $`\log_2(\nu/m)`$ and already conjectured that the icosahedron maximises it under equal sphere packing ([arXiv:2107.02117](https://arxiv.org/abs/2107.02117), [J. Chem. Phys. 156, 091101](https://doi.org/10.1063/5.0079985)). Proposition 12 of the 2026 paper settles that version. The conjecture proved here is the one for $`E`$ from the 2026 paper.
* **Few angles.** That at most 6 points have two or fewer distances is due to Croft (1962). The six arrangements of 6 points are due to Einhorn and Schoenberg (1966). We only checked them again, and only for points on a sphere.
* **Counts of equal angles.** Our bounds are lemmas by a standard counting method.
* **Points on a circle** are close to theorems of Altman and Fishburn. **Many bonds** rests on Guth and Katz and on Rudnev and Selig, who credit the version for the sphere to Tao.

Details and links are in [PRIOR_WORK.md](PRIOR_WORK.md).

## What this does not say

* **Exactly equal angles only.** $`E`$ counts two angles as equal only if they are exactly equal. The theorem says nothing about nearly equal angles in measured or simulated data. The paper has a version for noisy data, equation (22). It is not treated here.
* **Nothing about energy.** We do not say which structure a real liquid or cluster chooses, or that the icosahedron is favoured by nature.
* **Equal length is needed.** If bonds of different lengths may point in the same direction, 12 parallel bonds make only the angle 0, and $`E=\log_2 66>4.6958`$.
* **14 and 15 bonds are open**, and 16 vertices of a dodecahedron already beat the icosahedron.

## How far each part is checked

| Part | Basis |
|---|---|
| Up to 12 bonds, inequality and uniqueness | Proof by hand, and a Lean 4 proof. |
| Table for 4 to 12 bonds | Written proof. For 7 or more bonds it uses the known list of six arrangements of 6 points with two angles. Two programs that work in different ways find it again, and a third checks the remaining finite steps exactly. |
| 13 bonds | Written proof that relies on a theorem of Shinohara: the icosahedron is the only 12-point set on the sphere with exactly three distances ([arXiv:1309.2047](https://arxiv.org/abs/1309.2047), Theorem 1.1(ii), quoted there from Shinohara's PhD thesis). It also follows from Theorem 1.2 of that preprint, for 12 points anywhere in space, whose proof uses computer calculations. Szöllősi and Östergård confirmed that theorem by computer ([arXiv:1804.06040](https://arxiv.org/abs/1804.06040), Theorem 4.5). |
| 16 bonds | Exact computation with integers. |
| Points on one circle | Written proof. |
| Very many bonds | Written proof that relies on the theorems named above. |

**What Lean proves.** Four theorems in Lean 4 with Mathlib: `extracopularity_le` (the inequality for at most 12 bonds), `icosahedron_attains` (the icosahedron reaches the bound), `icosahedron_maximises` (both together) and `eq_of_max` (only a regular icosahedron reaches it). They use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

**Not in Lean:** the table for 4 to 11 bonds, 13 and 16 bonds, points on a circle, and very many bonds. See [lean/faithfulness.md](lean/faithfulness.md).

## Running the checks

From this folder, run `bash verify.sh`. It needs Python 3 and takes about a minute. The classification of 6-point sets also needs sympy, networkx and mpmath. If they are missing, the script says that this part was skipped. To choose a Python, set the variable `PYTHON`.

| Command | What it checks |
|---|---|
| `python3 checks/draw_icosahedron.py` | The split 30, 30, 6 from exact coordinates. It also draws the figure. |
| `python3 checks/check_all.py checks/certificate.json` | All finite steps of Theorems 1 and 2, except that the list of six sets is complete. |
| `python3 checks/mutation_test.py` | That 65 altered certificates are rejected. |
| `python3 checks/check_thirteen.py` | The arithmetic for 13 bonds. |
| `python3 checks/check_dodecahedron.py` | The 16 vertices of the dodecahedron. |
| `python3 checks/mutation_test_extra.py` | That 13 altered versions of the last two are rejected. |
| `python3 checks/compare_sets.py` | Runs both classification programs and compares their lists with the certificate. |
| `bash verify.sh` | All of the above. |
| `bash lean/run.sh` | Compiles the Lean files and checks the axioms. Not part of `verify.sh`. |

The Lean script takes about a minute. It needs Lean 4.33.1 on the path and a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`.

Not part of `verify.sh`: `checks/search_pools.py` and `checks/dodecahedron_small.py`, the searches behind [CONJECTURES.md](CONJECTURES.md).
