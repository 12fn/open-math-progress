# A volume gap for ideal triangulations

> **Checking status (22 December 2026):** computer-assisted proof with interval arithmetic; Lean covers only the counting step and integer implications. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no mathematical error and asked for corrections to wording, credit, the files shipped and one missing assertion in the checker, all applied. Not yet re-checked on our other machine. **No human expert has reviewed it.**

Many hyperbolic 3-manifolds, including most knot exteriors in the usual tables, can be cut into ideal tetrahedra: tetrahedra whose corners lie at infinity. How few are enough? No ideal tetrahedron has volume above $`v_3\approx1.01494`$, so a manifold of volume $`V`$ needs at least $`V/v_3`$ of them. We show that if this bound is not attained exactly, it is missed by a fixed amount. The old bound and the new one together give the exact minimum for 386 knots that [KnotInfo](https://knotinfo.org/) lists only with a range. The old bound alone settles 286 of these.

## The result

Let $`M`$ be a connected orientable cusped hyperbolic 3-manifold of finite volume $`V`$. Let $`c`$ be the least number of tetrahedra in an ideal triangulation of $`M`$. All ideal triangulations are allowed, not only geometric ones.

**Theorem.** Either $`c\,v_3=V`$, or

```math
c\,v_3-V\ge 0.078 .
```

The best constant is now known. It is 0.0881669881908…, attained by exactly one manifold, which is made of ten tetrahedra. If nonorientable manifolds are allowed, it is 0.0868450484739…. Both are proved in [a later result](../sharp-ideal-triangulation-gap/README.md), which has also been read only by AI referees.

**Use.** Let $`n`$ be $`V/v_3`$ rounded up. If $`n\,v_3-V`$ is positive but less than 0.078, then $`n`$ tetrahedra cannot suffice, and $`c\ge n+1`$.

**Knots.** We took the 2,772 KnotInfo knots whose entry has the form "between 10 and N tetrahedra, not in the census". For each we give certified lower and upper bounds.

- For **386** knots the two bounds agree, so the minimum is known. Thurston's volume bound settles 286 of them. The volume gap theorem settles the other 100.
- For **14** knots we give a triangulation with one tetrahedron fewer than KnotInfo lists. Two of these, for 12a_309 and 12a_734, were already in a public data file from 2012.
- The other 2,386 stay open here: the bounds differ by one for 2,163 knots, by two for 222 and by three for one.

| Test for the lower bound | Rows | Exact |
|---|---:|---:|
| `volume`: Thurston's bound alone | 2,580 | 286 |
| `delta`: gap below δ ≈ 0.01759 | 45 | 25 |
| `five-halves`: gap below 5δ/2 ≈ 0.04397 | 61 | 31 |
| `star`: gap below 0.078 | 86 | 44 |
| Total | 2,772 | 386 |

Here "gap" means $`n\,v_3-V`$, and each row is listed under the first test that applies. The first test gives the lower bound $`n`$, the others give $`n+1`$. The thresholds δ and 5δ/2 settle 56 rows, among them 11n_167 = 15, 12n_24 = 14, 12a_225 = 19 and 11a_264 = 17. The row 12a_309 = 21 also needs a new triangulation, as does 12n_683 = 16, which uses only Thurston's bound.

The 14 smaller triangulations (a single number means the minimum is exact):

| Knot | KnotInfo upper bound | Now | Knot | KnotInfo upper bound | Now |
|---|---:|---:|---|---:|---:|
| 12a_211 | 19 | 17–18 | 12a_929 | 21 | 19–20 |
| 12a_309 | 22 | **21** | 12a_933 | 22 | 20–21 |
| 12a_321 | 20 | 18–19 | 12a_1080 | 21 | 19–20 |
| 12a_457 | 23 | 21–22 | 12a_1123 | 23 | 21–22 |
| 12a_734 | 21 | 19–20 | 12n_23 | 16 | **15** |
| 12a_853 | 20 | 18–19 | 12n_619 | 18 | 16–17 |
| 12a_902 | 21 | **20** | 12n_683 | 17 | **16** |

## What is not new

- KnotInfo's 10 is only the end of the nine-tetrahedron census. A wide range there does not by itself mark an open problem.
- KnotInfo's own upper bounds already suffice, with Thurston's bound, for 285 of the 286 classical cases. No new theorem is needed for these.
- Of the 386 exact values, 81 are 11 or 12, where existing census data may already contain the answer.
- Conversely, 67 of the rows still open here have upper bound 11. The published ten-tetrahedron census would settle them at 11 if none of these knots occurs in it. We do not use that census.
- Triangulations of the stated size were already public for at least 373 of the 386 knots. What we add for those is the lower bound, or a certificate.
- 9_31 = 12, 10_45 = 14 and 12a_499 = 18 follow from a theorem of Ishikawa and Nemoto.

## Credits

The volume bound is due to Thurston. The manifolds with $`c\,v_3=V`$ are the tetrahedral manifolds of [Fominykh, Garoufalidis, Goerner, Tarkaev and Vesnin](https://arxiv.org/abs/1502.00383), and Fominykh has studied the manifolds just above this bound. Local volume estimates close to ours are due to [Adams](https://arxiv.org/abs/1511.02372) and to [Abrosimov and Ogarko](https://zenodo.org/records/25244572). The censuses are by [Burton](https://arxiv.org/abs/1405.2695) and [Li](https://arxiv.org/abs/2512.02142); the ten-tetrahedron example is in Li's. The knots and the first upper bounds come from KnotInfo. We found no earlier positive gap that holds for all sizes, but our search had limits. [PRIOR_WORK.md](PRIOR_WORK.md) gives the details.

## Idea of the proof

Take a triangulation with total deficit $`c\,v_3-V`$ below 0.078. After straightening, every tetrahedron is positive and the angles around each edge add up to $`2\pi`$. On average six tetrahedra meet at an edge. If exactly six meet at every edge, the deficit is zero. An edge with fewer than six forces large angles, which cost volume. This leaves one case: one edge of degree five, one of degree seven and all others of degree six. A finite computer search over the ways to glue tetrahedra near these two edges shows that each costs more than 0.078. The weaker threshold 5δ/2 does not need this finite search. The full argument is in [proof.md](proof.md).

## How to check

You need Python 3.12. The checks take about one minute.

```sh
python3 -m venv .venv
. .venv/bin/activate
pip install -r requirements.txt
bash run.sh
```

`run.sh` runs four programs. Each can also be run alone.

| Program | What it checks |
|---|---|
| `python check.py` | The gap theorem's finite search, then every certificate against the KnotInfo diagram, all metrics and volumes, the three tables byte for byte and the counts on this page. Ends with `OK 2772`. |
| `python example.py` | The ten-tetrahedron example and the ten manifolds used in `CONJECTURES.md`. |
| `python two_bridge.py` | The three knots covered by Ishikawa and Nemoto. |
| `python mutate.py` | That 64 damaged inputs are rejected. |

`python gapcheck.py` runs the finite search alone. It must visit exactly 141, 224 and 18,306 cases, or it fails.

SnapPy and Regina were used only to find the triangulations. They are not needed to check them. The programs that searched for triangulations are not included.

**Source table.** We do not ship KnotInfo's data. `check.py` reads `csv_data/knotinfo_data_complete.csv` from the package [database_knotinfo 2026.12.16](https://pypi.org/project/database-knotinfo/2026.12.16/), which `pip` installs, and stops unless its SHA-256 is

```text
cd580442a521e35971680dfc233992ec88e44bc173de17b8eb1bcea22a65366a
```

The wheel `database_knotinfo-2026.12.16-py3-none-any.whl` has SHA-256

```text
511c1e5a81306de0605e5277b493f82500757ef06ace0ad88b7dd5cecb1111ee
```

The rows used are those of the exact form `[[10, N], hyperbolic, not in census]`. We read this as "at least 10, at most N"; KnotInfo does not define the bracket. The diagram (PD code) in KnotInfo defines the knot. This matters for 10_83 and 10_86, whose names are swapped in SnapPy. Both have minimum 15.

**Lean (optional).** With `lean` (elan) on PATH and FC set to a built [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) checkout, run `bash lean/run.sh`. Lean 4.33.1 checks the conditional counting proof for 5δ/2 and the 2,772 integer implications. The theorem itself, its finite search, the geometry, the volumes and the knots are not in Lean. See [lean/faithfulness.md](lean/faithfulness.md).

**The referee's programs (optional).** They need more packages, so use a separate environment.

```sh
python3 -m venv .venv-referee
. .venv-referee/bin/activate
pip install -r audit-opus/requirements.txt
cd audit-opus
python starsearch.py
python ivcert.py enum-cert-0.078.json
python closed.py 6
python conv.py
python trace.py closed6.pkl real57.pkl
python rows.py
python allrows.py
python census.py
python low.py
python corrupt.py
```

The first two repeat the finite search with an independent method and check its output. The next three test that our search misses no gluing. `rows.py` rebuilds 172 rows from the diagrams, `allrows.py` compares all 2,772 in floating point, `census.py` and `low.py` look through SnapPy's census, and `corrupt.py` damages certificates. It takes about three minutes in all.

## Files

- [proof.md](proof.md): statements and proof. [PRIOR_WORK.md](PRIOR_WORK.md): earlier work. [CONJECTURES.md](CONJECTURES.md): one unproved statement, and one that has since been proved.
- `knots.tsv`: all 2,772 rows. `exact.tsv`: the 386 exact ones. `improved.tsv`: the 14 smaller triangulations.
- `certificates.jsonl.xz`: for each knot, the moves from the diagram to the final triangulation and approximate angles.
- `supports.json`: the multipliers for the finite search. `example.json`, `family.json`: the example and the ten manifolds.
- `check.py`, `gapcheck.py`, `local.py`, `topology.py`, `metrics.py`, `example.py`, `two_bridge.py`, `mutate.py`: the programs.
- `lean/`: the Lean files. `audit-opus/`: the referee's programs and two reports, [on the full result](audit-opus/AUDIT.md) and [on an earlier version for four knots](audit-opus/AUDIT-four-knots.md).

In the tables, `V_lo,V_hi` and `gap_lo,gap_hi` are open intervals of width $`10^{-12}`$ for $`V`$ and for $`n\,v_3-V`$. `Thurston` is $`n`$. `lower,upper` are inclusive. `isosig` is the smallest triangulation found, and `saved` is how far it is below `KnotInfo_upper`.

## What is open

- The best constant was open when this page was written. It is now settled in [a later result](../sharp-ideal-triangulation-gap/README.md), which also gives exact values for 23 more knots.
- 2,386 of the 2,772 minima are not settled here. Some may follow from census data, as described above. The later result settles 23 of them.
- [CONJECTURES.md](CONJECTURES.md) states one unproved conjecture with the evidence for it, and one former conjecture that is now proved.

## Limits

- This is a computer-assisted proof, produced by an AI system and checked by a second AI system from another vendor. It has had no external peer review.
- It relies on published theorems, listed in [proof.md](proof.md), on KnotInfo's diagrams, on the Python programs here and on the interval arithmetic of FLINT/Arb. It uses no census.
- The referee reports were written on earlier drafts. The present text was edited afterwards by the AI that also provided the referee, and has not been reviewed again.
