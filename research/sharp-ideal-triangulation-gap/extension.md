# Beyond the main theorem: nonorientable manifolds and the next orientable value

> **Checking status (22 December 2026): AI-generated, checked by separate AI referees, one of them on our second machine with new code; no human review.** The two theorems were found and first proved by the AI referee of the main result (Anthropic Claude, [first text](audit-opus/EXTENSION.md)). A second AI referee (OpenAI GPT-6.3 Astra, via Codex) wrote its own exhaustive search, confirmed both theorems and both knots, and found that the proof needed repairs ([report](audit-second/AUDIT.md)). All of its corrections are applied here. The two texts were merged by an AI agent (Claude). The merged text was then read by a third AI referee (Claude), who repeated both searches with a new program on another machine, and whose corrections are applied here. Nobody has refereed section 4, which was added afterwards. Computer-assisted. Lean covers nothing on this page.

Sections of [proof.md](proof.md) are quoted as "§1", "§2" and so on.

## 1. Statements

Let $`M`$ be a connected, cusped, complete, finite-volume hyperbolic 3-manifold. Let $`c(M)`$ be the least number of tetrahedra in an ideal triangulation of $`M`$ with all vertices ideal, and put

```math
d(M)=c(M)\,v_3-V(M),\qquad v_3=1.0149416064\ldots
```

As in the main theorem, $`d_*=0.0881669881908\ldots`$ is the value of the manifold $`M_*`$ with ten tetrahedra.

**Theorem A (orientable).** If $`M`$ is orientable and $`d(M)\le0.0893`$, then $`d(M)`$ is $`0`$, $`d_*`$ or

```math
d_2=16v_3-V=0.0892245219296136406415\ldots,\qquad V=16.1498411806248443596977\ldots
```

The value $`d_2`$ is attained by exactly three manifolds $`A_1,A_2,A_3`$ up to isometry, orientation reversal allowed. Each has two cusps and a unique 16-tetrahedron all-ideal triangulation up to combinatorial isomorphism, allowing orientation reversal.

**Theorem B (orientable or not).** If $`d(M)\le0.0869`$, then $`d(M)`$ is $`0`$ or

```math
d(N)=17v_3-V(N)=0.0868450484739493013032\ldots,\qquad V(N)=17.1671622604901623240571\ldots
```

Here $`N`$ is a single nonorientable manifold with 17 tetrahedra and three Klein bottle cusps. No other manifold has the value $`d(N)`$, and the triangulation of $`N`$ with 17 tetrahedra is unique up to combinatorial isomorphism.

So 0.0868450484739… is the smallest positive value of $`d`$ among all cusped hyperbolic 3-manifolds. Since $`N`$ is nonorientable, it is also the smallest positive value among the nonorientable ones. Among the orientable ones the smallest positive value is $`d_*`$, and the next is $`d_2`$.

The triangulations, as Regina signatures:

| Manifold | Signature | First homology |
|---|---|---|
| $`A_1`$ | `qLvLPLMALMQkcfhekjjkjlnonopoplluuaaaaqarrsrqfn` | $`\mathbb Z^2`$ |
| $`A_2`$ | `qLvLALMPLPQkcghfjjkjkmmpoonpphuphhehadlgibbrxa` | $`\mathbb Z^2\oplus\mathbb Z/3`$ |
| $`A_3`$ | `qLvLvQzAzQQkaefhhiljopnopnopnjxwgkaliaattetixi` | $`\mathbb Z^2`$ |
| $`N`$ | `rLvLPQLLvPQQcaefefhiklnpmqnopqqjxedekafufbskoqoki` | $`\mathbb Z\oplus(\mathbb Z/2)^2`$ |

**Corollary (two knots).** For the KnotInfo diagrams of 10_32 and 12n_783 in [extension/knots.json](extension/knots.json), the knot complements have

```math
c(10\_32)=13,\qquad c(12n\_783)=19.
```

## 2. Proof

Let $`T`$ be an all-ideal triangulation of $`M`$ with $`m`$ tetrahedra and $`D=mv_3-V`$. It is enough to find all $`T`$ with $`D\le0.0893`$ (for A) and $`D\le0.0869`$ (for B).

### Step 1. Reduction to one edge of degree five and one of degree seven

Use the conventions of §1, and allow Klein bottle links as well as tori when $`M`$ is nonorientable. The positivity argument of §2 needs only a deficit below $`v_3`$.

For orientable $`M`$, §2 and §3 apply to $`T`$ directly. For nonorientable $`M`$, take the connected orientation double cover. It has $`2m`$ tetrahedra, twice the volume, and deficit $`2D\le0.1738<v_3`$, so all its straightened tetrahedra are positive. The corners are labelled by the parabolic fixed points of the lifted ends. These are unique, so the deck isometry carries corners to corners and preserves the unsigned angles.

An open edge is an interval, even if both its ends lie in one cusp. So every edge has two lifts, each with the same degree and the same list of incidences. Hence there are $`m`$ edges downstairs, the angles around each add up to $`2\pi`$, and the local losses add up to $`D`$. Equivalently, lift every multiplier in inequality (1) of §3 to both copies and divide by two.

Let $`S`$ be the total by which short edges fall below degree six. Then §3 gives $`D\ge0.044958\,S`$, so $`S\ge2`$ would give $`D\ge0.089916`$, above both cutoffs. If $`S=0`$, all degrees are six, and §2 on $`M`$ or on its orientation cover gives $`D=0`$. Conversely, $`D=0`$ forces all degrees to be six. In the remaining case $`S=1`$ there is exactly one edge of degree five, one of degree seven, and all others have degree six.

### Step 2. Rules for partial tables

Use §4 with incidences counted with multiplicity. For Theorem B allow all 24 permutations that extend a face map, which is six for a given source and target face. For Theorem A use coherent labels and odd permutations only.

* **Reversed edges.** Discard a closed edge circuit whose transport exchanges its two ends. It would identify different interior points of an edge, against §1. An *open* path with reversed transport is allowed. For odd extended maps this test is never needed. At each step the ordered edge frame changes by the face permutation and an interchange of the two transverse vertices. The product is even, so a return that fixes the transverse frame cannot swap the ends.
* **Exterior allowance.** The bound for missing seven-edge incidences counts incidences with the largest cost per incidence. It does not use parity. It does need the exact set of present incidences.
* **Two exposed faces.** The descent rule of §4 counts free ports on faces, and holds for all vertex bijections and for repeated tetrahedra. In outline: pairing the two exposed faces with each other would split a total length of nine into circuits of length six. Any other old partner adds at least two occurrences to the path of length five. A fresh partner forces its next face onto the other exposed face, and the same pattern of paths of lengths one, three and five returns with one tetrahedron fewer to spend. A finite completion is impossible by descent.

### Step 3. The search

In the positive case, build all partial tables as in §5, starting with all ways to close the edge of degree five. For Theorem B make three changes in §5. On an old tetrahedron try all 24 orders with an unused local edge, and at an exposed face try all six maps to each free face. A fresh tetrahedron still needs only one gluing, because any relabelling of it is allowed. Equal codes are compared under relabellings of either parity, and an isomorphism carries completions to completions without any condition on parity. At both cutoffs, as in §5, two markings with no occurrence of the edge of degree seven are not excluded by a bound. Each has an open path of length six with both ends on one face, which is impossible.

Both searches exclude a branch only by the rules above, by the edge degrees, or by a lower bound for $`D`$ that is proved to be strictly above the cutoff. Both finish without any exclusion by a size guard.

The closed tables left after the exclusions, up to combinatorial isomorphism allowing reflection, are

* for Theorem A: the table of $`M_*`$ and the three tables $`A_1,A_2,A_3`$ with 16 tetrahedra;
* for Theorem B: the table $`N`$ alone.

The surviving values are strictly below the cutoffs, so neither endpoint occurs in its class. Section 3 gives the counts of four programs.

### Step 4. Geometry and minimality

Check validity, connectivity and the cusp links of each listed table (`tables.py`). Then work on the table itself, including that of $`N`$, not on a cover.

Let $`Xz=b`$ be the tetrahedron and edge angle equations in units of $`\pi`$, with right sides 1 and 2. Let the columns of $`K`$ be a rational basis of $`\ker X`$. The interval certificates in `stationary.py`, described below, give solutions with all angles positive and

```math
K^t\log(2\sin(\pi z))=0,
```

with sine and logarithm taken entry by entry. Thus the logarithm vector belongs to the row space of $`X`$. The factors and corner lengths of §7 then give matching horocycles across every face. This construction uses unsigned lengths and works with every vertex bijection. In face $`ikl`$ the corner length at $`i`$ is $`\eta L_{kl}/(L_{ik}L_{il})`$, whichever side the face is approached from. Each edge has total angle $`2\pi`$, no exchange of ends and no displacement along the edge. The compact flat links, tori or Klein bottles, give complete cusps. So the glued metric is complete, and the volume is the sum of the values of the Lobachevsky function.

**Minimality.** For any competitor with $`k`$ tetrahedra, $`V\le kv_3`$ by §2, applied on the orientation cover and divided by two if necessary. In every listed case $`V>(m-1)v_3`$, so $`c=m`$. This step is a known general remark, see [PRIOR_WORK.md](PRIOR_WORK.md).

**The interval certificate.** For a single table write $`z=c+Lx`$ for the solutions of $`Xz=b`$, and

```math
F(x)=H\log\bigl(2\sin(\pi(c+Lx))\bigr),\qquad H=K^t,\ L=K.
```

For $`N`$ there are 51 angles with 20 free coordinates.

The three tables $`A_i`$ are treated together. A zero-one matrix $`P_i`$ copies 21 common angle entries into the 48 angle slots of table $`i`$. Numerical fits only suggest these matrices. All equations $`X_iP_iz=b_i`$ are imposed together. This rational system is consistent and has rank 14. The rows of the stacked matrices $`K_i^tP_i`$ have rational rank seven. So seven independent log-sine equations in seven variables remain, and $`H`$ is a basis of these rows. This gives a stationary point in the *full* angle space of each table, not only in a symmetric part of it.

In both cases take a dyadic centre $`x_0`$ and the box around it with radius $`r=2^{-144}`$ in the maximum norm, at 240 bits. The program checks that all angles stay interior on the box, that a matrix $`Y`$ is invertible, and that

```math
\|YF(x_0)\|_\infty<r/4,\qquad \sup_x\|I-YF'(x)\|_\infty<1/4 .
```

Hence $`x-YF(x)`$ maps the closed box into itself and contracts, and its fixed point solves every equation.

### Step 5. Three different manifolds, and uniqueness

Equal volumes cannot tell $`A_1,A_2,A_3`$ apart, but their double covers do. Write $`(r,t,k)`$ for a cover with first homology $`\mathbb Z^r\oplus\mathbb Z/t`$ and $`k`$ cusps, where $`t=1`$ means no torsion. All connected double covers:

| Manifold | Double covers |
|---|---|
| $`A_1`$ | (2,3,2), (2,13,2), (2,39,2) |
| $`A_2`$ | (2,48,2), (3,3,3), (3,3,3) |
| $`A_3`$ | (2,16,2), (3,1,3), (3,3,3) |

An isometry induces a bijection of these covers and preserves the data. So the three manifolds are pairwise different, even when orientation reversal is allowed.

A second minimal triangulation of one of the listed manifolds would have the same deficit, so it would occur in the exhaustive list and be the same table up to relabelling. Conversely, a table determines the manifold, and its complete hyperbolic structure is unique up to isometry by Mostow–Prasad rigidity. For $`N`$ apply rigidity on the orientation covers. The isometry there commutes with the deck involutions, by uniqueness in the homotopy class, and descends.

### Step 6. The three volumes are exactly equal

This follows from the common solution in Step 4: after reversing the orientation of $`A_1`$, the three tables use the same seven cyclic shapes with multiplicities 4, 4, 2, 2, 2, 1, 1.

A second proof uses complex shapes (`samevolume.py`). Eliminate the third principal logarithm of each positive shape by the sum $`i\pi`$. The three tables together have 48 edge equations with right side $`2\pi i`$ and 12 cusp equations with right side 0. The program checks that these are the actual right sides. In the seven unknown shapes the rational coefficient matrix and the augmented matrix both have rank seven. A Krawczyk inclusion for seven independent rows therefore gives a common positive solution of all 60. Numerical clustering only proposes the substitutions.

The common shapes and multiplicities give equal volumes exactly. This completes the proof of Theorems A and B.

### The knots

For $`n=12`$ (10_32) and $`n=18`$ (12n_783), certified volumes give

| Knot | n | n v₃ − V lies between |
|---|---:|---|
| 10_32 | 12 | 0.088362404983 and 0.088362404984 |
| 12n_783 | 18 | 0.089140360062 and 0.089140360063 |

Both intervals lie strictly between $`d_*`$ and $`d_2`$. The volume bound gives $`c\ge n`$. Theorem A excludes equality, so $`c\ge n+1`$. The certified gluing tables have $`n+1`$ tetrahedra. These are the only rows of the [earlier table](previous.tsv) whose interval meets the range between $`d_*`$ and $`d_2`$. The number of knots with a known exact value becomes $`386+21+2=409`$ of 2,772.

## 3. How it was checked

Three programs did the search. The first is the first referee's own. The second is the program of the main theorem, run by the first referee at the new cutoffs. The third is by the second referee, uses none of the others' code, tables, signatures or certificates, and stores the boundary of a partial table in a different way.

A fourth program was written afterwards by the third referee, from the text of this page and before reading the other programs. It is in [checks/](checks/search.cpp).

| Search | Orientable, cutoff 0.0893 | All face maps, cutoff 0.0869 |
|---|---|---|
| `enumerate.cpp`, two orders of branching | 44,036 and 35,604 calls; 14,673 and 13,193 certified inequalities; 4 tables | 16,038 and 15,074 calls; 4,010 and 3,956 certified inequalities; 1 table |
| The program of the main theorem with new cutoffs (`ext_orient.py`, `ext_nonor.py`) | 513,803 final-stage visits, at most 24 tetrahedra; weakest bound above 0.08930011890; the same 4 tables | 174,446 final-stage visits, at most 22 tetrahedra; weakest bound above 0.08690176319; the same table, after excluding that of $`M_*`$ |
| `frontier.py`, by the second referee | 430,178 final-stage visits, at most 25 tetrahedra; 12,097 exclusions, weakest bound above 0.08930004737609; the same 4 tables | 205,906 final-stage visits, at most 22 tetrahedra; 5,494 exclusions, weakest bound above 0.08690137934828; the same table |
| `checks/search.cpp`, by the third referee | 56,882 distinct states, at most 24 tetrahedra; 6,407 certified inequalities, weakest bound above 0.08930014550; the same 4 tables | 19,162 distinct states, at most 22 tetrahedra; 1,589 certified inequalities, weakest bound above 0.08690098100; the same table |

* The orientable searches begin with 141 ways to close the edge of degree five, in 15 classes. The searches with all face maps begin with 261 ways in 24 classes. `ext_nonor.py` filters reversed circuits later, so it starts with 391 records in 33 classes.
* `ext_nonor.py` inherits a rule that lets the table of $`M_*`$ pass. It returns twice, and is excluded because $`d_*>0.0869`$. With the rule switched off the result is the same (`audit-second/control.py`).
* `enumerate.cpp` searches in double precision. Each distinct inequality it used was then proved in ball arithmetic (`leafcheck.py`). Its counts and its certificate files depend on the compiler and the processor. The table gives those of our recorded run. On an x86-64 machine the orientable search took 43,591 and 36,801 calls, and found the same four tables. We get the same counts on our own machine (aarch64) with the compiler option `-ffp-contract=off`. The 14,537 and 13,850 inequalities written in that run were also proved in ball arithmetic.
* `checks/search.cpp` also searches in double precision, and `checks/leafballs.py` proves its inequalities in ball arithmetic. On the x86-64 machine it wrote 1,588 inequalities for Theorem B in place of 1,589.
* The program of the main theorem and `frontier.py` use numerical guesses only to propose multipliers, and prove every inequality they use, with integer intervals and with ball arithmetic respectively.
* The counts cannot be compared across rows. `enumerate.cpp` counts recursive calls before merging, the Python programs count visits to the final stage, and `checks/search.cpp` counts states after merging. The counts of `frontier.py` can change slightly with the numerical library. A size guard is only a diagnostic, and any hit would make a run invalid. None was hit at these cutoffs.

**To run the checks:** `bash extension/verify.sh`. It works in a temporary copy. Where counts depend on the machine, it compares the starting counts and the tables found, up to relabelling (`sametables.py`). If a run writes other inequalities than the recorded ones, it proves the new ones too. The two knots need only Python 3.12. The C++ search needs `g++`, and the rest needs the packages in [extension/packages.txt](extension/packages.txt); name their interpreter with `PYTHON=/path/to/python`. The longest step, the program of the main theorem at the new cutoffs, runs with `FULL=1`. Steps that are left out are named at the end. The steps that need Regina, SnapPy or python-flint were run on our own machine (aarch64) only. The x86-64 machine did not have those packages. The second referee's own replay is `audit-second/reproduce.sh`. It is left as written. It compares the inequalities written by `enumerate.cpp` with ours byte for byte, so it can stop on another machine.

The third referee's search has its own script, `bash checks/run.sh`. It needs `g++` and Python, and python-flint for the inequalities. With `FURTHER=1` it also repeats section 4.

## 4. A further computation (not refereed, not part of the theorems)

The guard of 40 tetrahedra is a choice of ours. The third referee noticed that slightly higher cutoffs can be reached with a larger guard. We repeated this with that referee's program and with `enumerate.cpp`, in both orders of branching.

| Class, cutoff | Largest table met | Guard hits | Tables left |
|---|---|---|---|
| All face maps, 0.087 | 42 (`search.cpp`), 42 and 29 (`enumerate.cpp`) | none | $`N`$ alone |
| Orientable, 0.08935 | 36 (`search.cpp`), 36 and 37 (`enumerate.cpp`) | none | $`M_*,A_1,A_2,A_3`$ and two more tables with 20 tetrahedra |

Every inequality used in these runs was proved in ball arithmetic. The two further tables are

* `uLvLPLzPQLzPPQccefhjkjmmlkooqrsrtssttuulqqalququtagngesvn`, with double covers (2,13,2), (2,3,2) and one with first homology $`\mathbb Z^2\oplus\mathbb Z/3\oplus\mathbb Z/15`$ and two cusps;
* `uLvLvQzALLQAMQcaefhhiljnonrprqssttstjxwgkaliaaeaiddtalatt`, with double covers (2,52,2), (3,1,3), (3,3,3).

Both are orientable with two torus cusps and first homology $`\mathbb Z^2`$, and their double covers tell them apart. The interval certificate of Step 4 gives a positive complete structure on each, and for each of them

```math
V=20.20950702768274670353\ldots,\qquad 20v_3-V=0.08932510051032579689\ldots
```

The two volumes agree to within $`10^{-34}`$. We have not proved that they are equal.

If this computation is right, the third positive orientable value is 0.0893251005…, or there are two values that agree in at least their first 30 decimals, and 0.0869 can be replaced by 0.087 in Theorem B. The bound $`S\ge2\Rightarrow D\ge0.089916`$ of Step 1 covers both cutoffs. But no referee has read this section, and we do not count it among the results.

At 0.0894 the guard is hit. A run of `search.cpp` with guard 40, which proves nothing, met 1,376 closed tables with up to 40 tetrahedra. Apart from the six above, their numerical values lie between 0.08935 and 0.0894, most of them between 0.08936 and 0.08937. This suggests that values accumulate there. We have no proof.

## 5. Limits

* These are verified cutoffs. With branching order 1 at 0.0894 the orientable search hit the size-40 guard 13,503 times. The general search finished at 0.08698 and 0.08699 with this order and hit that guard at 0.087. These observations establish neither an infinite search tree nor accumulation of deficits. Section 4 goes a little further with a larger guard.
* The second referee took the main theorem as given and did not referee it again. It did not check the topology lemmas of the earlier result or its other 2,770 diagram certificates, the theorems on straightening and rigidity, or the libraries and compilers. It did not look at triangulations with additional finite vertices. The full list is at the end of [its report](audit-second/AUDIT.md).
* All four searches rest on the same written reduction and the same rules for partial tables (§§2–4 and Steps 1 and 2 above).
* What was known before, and what our search for earlier work could not reach, is in [PRIOR_WORK.md](PRIOR_WORK.md).
