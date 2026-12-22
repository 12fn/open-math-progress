# Hostile audit: single-source acyclic orientations on the 4.8.8 lattice

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

22 December 2026. Referee: Claude Opus (fresh, not the author). All checks below were written from scratch; nothing was imported from `check.py`.

## Verdict: SOUND WITH FIXES

The mathematics is right and the Lean proves what the text says it proves. **The novelty statement is wrong.** The strict inequality is a special case of a result already in our own square-grid package, `grid-single-source-bound/tilings.md` (19 December; and **already public**, byte for byte, at https://github.com/12fn/open-math-progress/blob/main/research/acyclic-orientations-square-lattice/tilings.md), which proves the strict product bound for all the usual Archimedean tilings by the same method. PRIOR_WORK.md says that work "concerns different targets". It does not. Do not publish this as a separate first settlement. It is a good explicit and formalised instance of the general statement.

| Claim | Verdict |
|---|---|
| Face records determine a rooted orientation (§1) | SOUND |
| Rooted representative, root independence, packing injection (§1) | SOUND |
| Square 1..3, octagon 1..7, (1,1,1) and (3,7,7) impossible, 145 triples (§2) | SOUND |
| 435 per pair of cells, finite bound for free rectangles (§3) | SOUND |
| Joint limit exists; free, wrapped and iterated limits agree (§4) | SOUND |
| Irregular planar pieces with vanishing boundary density (§5) | SOUND |
| 435^(1/8) < 21^(1/4), decimal bracket 2.137032648..2.137032649 | SOUND (exact integer check) |
| Lean: builds, axioms, statements match | SOUND |
| (5.5) is a conjecture of Chang and Shrock | CORRECT, but README.md never says "conjecture" and omits that it was first made in the companion paper |
| "No earlier settlement found" / square-lattice work is a different target | **WRONG, must be fixed (F1, F2)** |
| ESCALATION.md: the general tiling statement is an open 1-2 day extension | **WRONG, already written up in `tilings.md` (F3)** |

## 1. Proof, line by line

**Records and injectivity.** If two orientations agree on every bounded face, the signed difference sums to zero round every cycle (add up the faces inside), so f-g is a potential difference t(v)-t(u). Along an arrow of f, t cannot fall; along an arrow of g, t cannot rise. An acyclic orientation whose only source is r has a directed path from r to every vertex. Applied to both f and g, this gives t(v)=t(r). The prescribed common source is used exactly here: without it the records only determine the orientation up to source flips. Correct.

**Rooted representative.** With R the set reachable from r, every edge between R and the rest points into R. Reversing the whole cut keeps the orientation acyclic, preserves every record, and strictly enlarges R. Correct. Packing disjoint connected pieces is then injective, including when extra edges join vertices of one piece.

**Vertex obstruction.** I rechecked the geometry: the octagons south-west-indexed (x,y) and (x+1,y) and the square (x+1,y) meet at that square's north port. They share three edges, each counted once whatever its direction. So the sum is 3 plus the number of forward edges on a 14-edge closed rim, which cannot be 0 or 14. The range 4..16 is right and removes exactly (1,1,1) and (3,7,7): 147-2 = 145. My separate enumeration of the bare three-face patch finds exactly 145 rooted orientations, so 145 is the best possible value for that patch.

**Count.** 3 x 145 = 435 per two cells = eight vertices. The padded value 4 never hits an excluded triple. With m odd the last column has squares only and the last octagon column is stored with the previous pair. Correct.

**Limits.** Supermultiplicativity gives the joint limit as a supremum. The seam estimate (new cycle of length d+1 has at most d values) is right, with d = 3m-1 and 3n-1. The total seam cost is at most (3m)^n (3n)^m, which is negligible in the joint limit. The iterated cases are handled separately and correctly. The wrapped graph's bounded-face records alone are *not* injective (my 2 by 2 torus has 47,367 orientations but only 567 record vectors), and the proof does not claim they are; it uses the free spanning subgraph.

**§5.** The deficient-vertex count, potential range and block comparison are correct.

## 2. Independent computation

`patches.py` + `enum.cpp` (log `patches.log`). Every acyclic orientation with the chosen sole source was listed; T(1,0) was computed separately from the q->0 subset expansion.

| Patch (cells) | vertices | T(1,0) = enumerated | distinct bounded-face records |
|---|---:|---:|---:|
| 2x2 free (all 16 roots) | 16 | 567 | 567 |
| 3x2 and 2x3 free | 24 | 34,587 | 34,587 |
| 4x2 free | 32 | 2,107,539 | 2,107,539 |
| 2x2 torus (all 16 roots) | 16 | 47,367 | 567 |
| 3x2 torus | 24 | 14,277,664 | 34,587 |

No face had record 0 or its full length. The finite bound and the seam inequality hold in every case.

`diag.py` reproduces the paper's free-strip numbers to every digit checked for L_y = 2 to 5: 21^(1/8), 1.65063068, 1.75020633, 1.81176342 and the ratios 2.10084938, 2.08644655, 2.08041720. `strips.py`, on axis-parallel strips, gives ratios falling from 2.12291 to 2.07260 at width 8. Extrapolating by eye, alpha_0 is about 2.071. That is an estimate, not a bound.

**Correction to the audit brief:** 2.077301063 is the paper's inferred *upper endpoint* (4.2), not its estimate. The paper's interval is 2.032649948 to 2.077301063, and its table value is 2.055 +/- 0.022.

## 3. Source and worth

arXiv:1810.11322, §V. The sentence introducing (5.4)-(5.5) begins "The conjectured upper bounds on" alpha and alpha_0. The text above it says the authors "conjectured" this in their earlier paper, arXiv:1810.07357, where it is (4.12). So (5.5) is an explicit conjecture, not a theorem, and it is supported by strip data. Equation (5.19) is quoted correctly: 3^(1/4) x 7^(1/4) = 2.140695143. alpha_0 is defined in §I as the limit of a_0(G)^(1/n) with n the number of *vertices*, so 1/(4mn) is the right power. The authors infer, but do not prove, that boundary conditions do not matter. This package proves it.

**What it is worth.** Modest. The true constant is near 2.07. The conjectured threshold is 2.1407 and the proved bound is 2.1370, so only 0.0037 of a gap of about 0.07 is closed. The threshold itself is just the first (width 2/1) entry in the authors' own table of upper estimates. The non-strict bound alpha_0 <= 21^(1/4) is immediate from the record encoding: 3 choices per square, 7 per octagon. The new step is strictness, and it is one local observation. It is still a valid, clean proof of a stated conjecture, and it makes rigorous something the authors only extrapolated.

**Easy improvements, if wanted.**
- Use the overlapping stars along a row of octagons instead of disjoint ones. Each octagon pair allows 3 middle squares, or 2 if both are 1 or both are 7. The top eigenvalue is 10+sqrt(115), giving alpha_0 <= (10+sqrt(115))^(1/4) < 2.13363 with no computer.
- Strips of k squares and k octagons per row give upper values 2.13327, 2.11247, 2.10184, ..., 2.08435 for k = 1, 2, 3, ..., 8 (`cut.cpp`, floating point, no certificate yet). From the trend, beating 2.0773 this way would need k near 17 to 19, so (4.2) is not a quick win.

## 4. Lean

A scratch copy, without old build products, compiles in under a minute with Lean 4.33.1 (`lean-rebuild.log`). The author's log and the 144-for-145 negative test reproduce. I also printed axioms for `strict`, `convergence`, `rectangle`, `uniform` and `pack` (`lean-axioms.log`): only `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`, `native_decide` or added axiom.

The edge list matches the tiling. `Valid.order` is equivalent to acyclic, `reach` is equivalent to "r is the only source" once acyclic, and the ranking is existential so it does not inflate the count. `rate` uses 4mn. `area` is the joint limit. `chang_shrock` alone gives only "a limit exists and is below 21^(1/4)"; the 435^(1/8) bound is `strict` together with `convergence`. The statement matches README.md, which correctly leaves the periodic, iterated and irregular cases to the paper proof.

`check.py` is correct but narrow. It checks one drawing and the arithmetic. It does not enumerate any orientation or test injectivity.

## 5. Other lattices: yes, all of them

For any vertex of degree d with faces p_1..p_d, the d spokes contribute exactly d to the sum of the records, and the rim cannot be a directed closed walk. So all-ones and all-(p_i - 1) are both impossible, and a positive density of face-disjoint stars gives a strict saving. Since |D_p(0)| = p-1, the product over faces is exactly the paper's threshold. I read the version in `tilings.md` and found no error in it.

This proves (5.5) for **all eleven Archimedean lattices**: 3.12.12, 4.8.8, 4.6.12, 6.6.6, 3.6.3.6, 3.4.6.4, 4.4.4.4, 3.3.3.4.4, 3.3.4.3.4, 3.3.3.3.6 and 3^6. For 3^6 the inequality already followed from the exact value 3.770920. `lattices.py` checks all eleven products against the paper's decimals and all eleven stars. In each case the star's exact count is prod(p_i - 1) - 2.

The same argument gives the dual conjecture (6.19) for all the dual tilings, with thresholds 4, 3 and 2^(4/3).

The sharper values also follow with slightly larger blocks. These are my sketches; the arithmetic is checked, but they need a written proof:
- **(5.29), 4.6.12, 2.097344955.** Give each 12-gon a run square-hexagon-square-hexagon-square of its neighbours. Excluding the forbidden vertex stars leaves 7147 codes per 12 vertices, below 9 x 805 = 7245, so alpha_0 <= 7147^(1/12) < 2.09497.
- **(6.29), dual of 3.12.12, 6^(2/3).** The three triangles at a degree-3 vertex have 6 codes, which gives exactly 6^(2/3). The degree-12 stars make it strict.
- **(6.31), dual of 4.8.8, 14^(1/2).** The four triangles at a degree-4 vertex have 14 codes, which gives exactly 14^(1/2). The degree-8 stars make it strict.
- **(6.33), dual of 4.6.12, 2 x 7^(1/3) = 3.825862.** Degree-4 stars cover every triangle once and give 14^(1/2) = 3.741657, which is already smaller.

The argument does **not** give the companion inequalities for all acyclic orientations, (5.4) and (6.18), because the records do not determine an orientation without the prescribed source.

**Recommendation:** publish one note, "Chang and Shrock's single-source conjecture holds for all Archimedean lattices and their duals", with this 4.8.8 result as the worked and formalised case.

## 6. Required fixes (exact text)

**F1. README.md, Trust and scope.** Replace "The prior-work recheck found no earlier settlement." with:

> The strict inequality is not new to this package. Our earlier square-grid package ([`tilings.md`](https://github.com/12fn/open-math-progress/blob/main/research/acyclic-orientations-square-lattice/tilings.md), 19 December 2026) already proves the strict product bound for periodic polygon tilings, including all Archimedean lattices, by the same face-record argument. What this package adds is the explicit constant 435^(1/8), a self-contained treatment of this lattice and its boundary conditions, and a Lean proof. Outside our own work, the recheck found no earlier settlement.

**F2. PRIOR_WORK.md.**
(a) Replace "I found no earlier proof or counterexample to (5.5) for the truncated square tiling." with:

> Outside our own work I found no earlier proof or counterexample to (5.5) for the truncated square tiling. Our own square-grid package already contains one: its `tilings.md` proves the strict inequality for all Archimedean lattices, without an explicit constant for this one.

(b) Replace "The excluded square-lattice work, and the separate independent-set and coloring problems on this tiling, concern different targets." with:

> The square-lattice package uses the same encoding and the same vertex obstruction, and its general tiling corollary covers the present inequality. The separate independent-set and coloring problems on this tiling concern different targets.

(c) Replace "The contribution claimed here is the rigorous strict lattice bound obtained by packing local exclusions, with the limit argument and formal verification." with:

> The contribution claimed here is the explicit constant 435^(1/8) for this lattice, with a self-contained limit argument and a formal verification. The method is that of our square-grid package.

**F3. ESCALATION.md, "EXTENSION".** Replace "This is a proposed generalization. The present proof and formalization concern the truncated square lattice." with:

> This generalization is already proved in `tilings.md` of our square-grid package. What remains is to work out explicit constants, the sharper values (5.29), (6.29), (6.31) and (6.33), and a formal version.

**F4. README.md, Exact statement settled.** Replace "write" (just before the first quotation) with:

> state as a conjecture, first made in their companion paper [arXiv:1810.07357, (4.12)](https://arxiv.org/pdf/1810.07357#page=24),

**F5. README.md, same section.** Replace "Their smaller 2.077301063 in (4.2) remains a stronger numerical inference. The proof does not validate their strip extrapolation." with:

> The gain is small. Chang and Shrock's strip data put the constant between 2.0326 and 2.0773, well below both 2.1370 and 2.1407. Those endpoints are inferred from finite strips, not proved, and this proof does not validate the inference. The non-strict bound 21^(1/4) follows at once from counting face records; the new point is that the inequality is strict.

**F6. README.md, Trust and scope.** Replace "An independent geometric checker and a Lean 4.33.1 formalization both verify the local arithmetic." with:

> A separate geometric script by the same author and a Lean 4.33.1 formalization both verify the local arithmetic. The script does not enumerate orientations or test injectivity; the Lean proof covers injectivity.

**F7. README.md, Trust and scope.** Replace "Lean proves the bound for every free rectangle, root independence and the strict inequality for the joint thermodynamic limit, including existence." with:

> Lean proves the bound for every free rectangle (`rectangle`), root independence (`root_eq`), existence of the joint limit (`convergence`), and that this limit is at most 435^(1/8) < 21^(1/4) (`strict`).

**F8. Typos.** proof.md §4: "`II–III" should be "§§II–III". PRIOR_WORK.md first bullet: "`I, III–V" should be "§§I, III–V".

**F9 (optional). proof.md §4.** Add after the sentence "Hence the data are injective on rooted orientations.":

> On a wrapped graph the bounded-face records alone do not determine the orientation, which is why the extra seam cycles are recorded.

## 7. Not checked

- The novelty search outside our own folders. I ran one web search and found nothing relevant; I did not redo the author's citation and repository checks.
- Theorems in the cited background papers (Gioan, Macauley-Mortveit and others). The proof does not depend on them.
- The journal versions of the two Chang-Shrock papers; I read the arXiv versions.
- The paper's cylinder and beta numbers, and free strips with L_y = 6.
- A written proof of the sharper values in section 5, or a certificate for the floating-point strip bounds.
- An injectivity test on patches larger than 32 vertices.
- `strips.py` hit my time limit before its last lines; `cut.cpp` completed those cases to k = 8.
