# Adversarial audit: tight fullerenes of every admissible order

Auditor: Opus 5.5 (independent referee). Date: 2026-12-20.

**Verdict: SOUND** (with minor presentational gaps; none affect the theorem).

Claim audited: a tight fullerene 5_n exists iff n = 20 or n even and n >= 24, settling the
Deza–Dutour–Fowler conjecture as quoted from Deza–Dutour, arXiv:math/0212352v2, §7, p. 29.

## 1. Definitions

| Item | Folder's usage | Check |
|---|---|---|
| 5_n | fullerene (simple = trivalent convex polytope, faces 5 and 6) on n vertices, dodecahedron included | Matches Deza–Dutour notation (5_n = {5,6}-polyhedron, n vertices). OK |
| zigzag | Petrie path / central circuit, alternating left/right turns | Not used in the proof (tightness is defined via railroads). My code computes them as a sanity check. OK |
| railroad | circuit of hexagons, each entered and left through opposite edges; self-intersections allowed | Matches the DD definition (§3, p.10 as quoted). Dual form: closed walk in degree-6 vertices, at each visit using link neighbours 3 apart. Correct translation. OK |
| tight | no railroad | Standard. No requirement on simple zigzags or IPR. OK |

The dual encoding is right: fullerene ↔ simplicial sphere with degrees 5/6. Steinitz plus polarity handles realisability. Opposite edges of a primal hexagon correspond to link neighbours at positions i and i+3.

## 2. Proof check (proof.md)

* **§1 construction.** The six-triangle disc grows by two triangles per step along the arc i+5, i, i+1, and closes with the reflected disc. I checked the boundary bookkeeping, the chord argument ({1,5} vs {m-4,m}, differences 1/5/6 elsewhere) and the triangle count 6+2(m-6)+6 = 2m. All valid for every m = 10 and m >= 12.
* **§2 links / tightness.** The degree-6 vertices are exactly 5, 7..m-6 and m-4 = p-5, so the count is m-10 = V-12, which is consistent. At 5 the opposite pairs are (6,4), (11,0), (10,1), and each pair contains a degree-5 vertex. So 5 and, by reflection, p-5 lie on no railroad. At a middle vertex the opposite pairs have offsets ±1, ±5, ±6. A railroad's least-labelled vertex has its two walk-neighbours as an opposite pair, one of them smaller, which is a contradiction. The argument is uniform in n and handles repeated visits and crossings. **Valid for every n in the family, not just the checked ones.** Every even n >= 24 corresponds to m >= 12, and n = 20 to m = 10, so all residues are covered; no case split by residue is needed.
* **§3 necessity.** Odd n is impossible (cubic graph), n >= 20 holds (12 pentagons), and n = 22 is impossible. I re-derived the 22 argument line by line:
  * Separating triangles are impossible, because e >= 2t contradicts both simplicity and e <= 3t-6 for t <= 5.
  * The link of the hexagon has no chords.
  * Then x_i ≠ x_{i±1} and x_i ≠ x_{i+2}, and x_i ≠ x_{i+3} (the degree-6 contradiction).
  * Finally, the hexagon must be triangulated with exactly one diagonal per vertex, which the ear lemma rules out. Correct.

Minor gaps (low severity):

| Location | Severity | Issue |
|---|---|---|
| proof.md §1, "discs meet exactly in their common boundary" | Low | Terse. It relies on the reader noticing that all non-boundary edges of the reflected disc touch the new pole or are the chord. True, and confirmed computationally below. |
| proof.md §0 | Low | Steinitz plus polarity is used to pass from simplicial sphere to convex polytope. This is standard but outside Lean (RESULT.md says so honestly). |
| RESULT.md "proving the conjecture" | Info | The "only if" direction is classical (Grünbaum–Motzkin). The novel content is existence for all n, and the folder does not over-claim priority (the family is from Buchstaber–Erokhovets Construction 2.12.3; tightness for all n is the added part). |

## 3. Independent computation (my own code, no imports from the folder)

`audit_tight.py` rebuilds the dual from the prose of §1. It then:

1. Converts it to a primal rotation system and re-traces faces from scratch.
2. Checks cubic, simple, connected, V-E+F = 2, faces of size 5/6 only, 12 pentagons, face boundaries simple, and 3-connectivity by brute force for n <= 120.
3. Computes all zigzags (and checks that their lengths sum to 2E).
4. Detects railroads as cycles in the functional graph on states (hexagon, entry edge). This is the full railroad definition, including self-intersections.

* Detector validation: the capped (5,0) tubes C_{20+10k} have railroads for every k >= 1 (2k directed cycles, i.e. k rings × 2 directions), and the dodecahedron has none.
* Results: n = 20 and every even n from 24 to 200, plus 202, 512, 1000, 2026, 4002 and 10000: **all fullerenes, all with 0 railroads, 0 failures.** Zigzag counts are at most 6, consistent with the known bound of 15 zigzags for tight fullerenes. The dodecahedron gives 6 zigzags of length 10, matching the classical value. Log: `run_tight.log`.

`enum_fullerenes.py` is an independent exhaustive enumerator of degree-5/6 sphere triangulations. It fixes the star of a maximum-degree vertex, branches on the third vertex of every open dart, and identifies isomers up to mirror image by canonical BFS codes.

* Isomer counts: n = 20, 22, 24, 26, 28, 30 give 1, **0**, 1, 1, 2, 3. These are the classical counts, and they **confirm that no fullerene exists on 22 vertices.**
* Tight isomers among them: 1, 0, 1, 1, 2, 2 (n = 20…30). The non-tight C30 is the D5h tube.
* n = 32: 6 isomers, as in the classical count, and all 6 are tight (`run_enum.log`).

## 4. Lean

The definitions in `lean/Sphere.lean` are faithful to the dual model:

* `Sphere`: degrees 5/6, Nodup links, triangle-corner consistency, connectivity, degree sum 3N, and Euler 2V = N+4.
* `Railroad`: a periodic bi-infinite walk with opposite neighbours at every step, so self-intersections are allowed.

The descent certificate mirrors the least-label argument. Grep found no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` or `extern`. I re-ran the kernel check on a copy in `audit-opus/lean/` (Lean 4.33.1, exit 0). `Fullerene.tight_fullerene` depends only on [propext, Classical.choice, Quot.sound], and the mutation theorem `reject_change` also passes (`run_lean.log`). The Lean result is not load-bearing for my verdict, since the paper proof checks out and my independent computation agrees.

## 5. Bottom line

The existence proof is a uniform explicit family with a uniform, correct tightness argument covering every admissible n. The necessity direction (odd n, n < 20, n = 22) is classical and correctly re-proved. I found nothing that breaks it.
