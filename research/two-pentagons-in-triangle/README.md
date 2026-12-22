# Exact optimum for two free-size regular pentagons

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED, Lean rebuilt** (Pent.pentagons_in_triangle, Pent.solved). Independent linear programs over a 1° grid (5,184 angle pairs), 3,000 random pairs and a local search never beat 0.50395116314517; the grid attains it at sides 0.3601136 and 0.1438376. §§1–5 were read with no gap found. The link from the Lean definitions to ordinary pentagons with disjoint interiors is on paper only. Prior work was not re-audited there.

**Prior work and verification (20 December 2026).** The construction is Jonathan Viquerat's record on [Friedman's Pentagons in Triangles](https://erich-friedman.github.io/packing/penRtri/), and equal pentagons were already handled. We found no earlier exact formula or optimality proof for the unrestricted sum. An independent [Opus referee](audit-opus/AUDIT.md) verified the construction to 60 digits and checked the proof line by line. Lean passes, with the separation step outside Lean. Over 500,000 exact LPs and 240 local searches never beat the claimed value. Unpublished.

**DONE.** Put $`q=2\cos(\pi/15)`$. The greatest possible sum of side lengths is
```math
\boxed{M=\frac{3q^3+11q^2-11q-38}{10}},
\qquad 0.50395116314516816939<M<0.50395116314516816940 .
```

## Exact question settled

[Friedman, Pentagons in Triangles](https://erich-friedman.github.io/packing/penRtri/) gives the following wording, quoted from the start of the page.

> n regular pentagons packed inside a unit equilateral triangle, so that the total sum of the sides of the pentagons is as large as possible.

This settles **entry 2**, credited there to Jonathan Viquerat in June 2026 with a displayed record of .50395+. For $`n=2`$, maximize $`s_1+s_2`$ over regular pentagons of independently chosen positive side lengths $`s_1,s_2`$, positions and angles inside the closed unit equilateral triangle, with disjoint interiors. Touching is allowed. Total perimeter is $`5(s_1+s_2)`$. This interpretation is also explicit in [Harding, §2, equation (1)](https://zenodo.org/records/24179286/files/perimeter-packings.pdf?download=1).

The scout's cited [arXiv:2605.04850v2, §6.1](https://arxiv.org/pdf/2605.04850v2) fixes the inner circumradii to one. The original question here comes from the table. [PRIOR_WORK.md](PRIOR_WORK.md) quotes the arXiv formulation separately and reports the fresh literature and tracker checks. I found no prior proof settling this free-size value. The searches have coverage limits and do not establish priority.

## Proof and witness

[The full proof](proof.md) uses a separating line to allocate the available space between the two pieces. The possible orientations reduce to three intervals by an exact edge argument. After sorting the costs per unit side, two inequalities in one orientation and the separator suffice. Their short certificate has 21 rectangles and 84 corner inequalities, including 14 exact equalities.

With $`D=15+8q-4q^2-2q^3`$, one maximizing pair has sides $`Dq/2`$ and $`M-Dq/2`$, approximately 0.360113611984 and 0.143837551161. [Section 5](proof.md#5-a-packing-attaining-the-bound) specifies all ten vertices. The upper bound includes arbitrary translations and rotations. No uniqueness or exact identification with the original drawing is claimed.

## Trust and scope

* **Complete proof with two independent exact checks.** [check.py](check.py) uses Python integers and rational intervals, deriving wall coordinates by cosine recurrence and checking the polynomial identities, sector geometry, corner bounds, coverage, packing and digits. The search is outside its dependency chain. The finite data in [certificate.txt](certificate.txt) include the rows, the witness sectors and eighths (`W`), and the truncation with its precision (`D`).
* **Kernel verified.** [Pent.pentagons_in_triangle](lean/Trig.lean) proves an `IsGreatest` statement for arbitrary pentagon vertex coordinates. [Pent.solved](lean/Main.lean) also includes the decimal bounds. Only `propext`, `Classical.choice` and `Quot.sound` appear in the axiom reports. The formal definition uses barycentric coordinates, a 72-degree edge recurrence and a weak affine separator. [faithfulness.md](lean/faithfulness.md) gives the mapping. The dictionary to ordinary Euclidean polygons and disjoint interiors is proved on paper in sections 1 and 3. That dictionary is outside the Lean theorem.
* The independent Python mutations corrupt two weights or vertex choices, coverage, the witness and the decimal. A separate Lean test alters a weight from 59 to 65. All six mutations were rejected. The complete clean rebuild passed.
* There is no remaining numerical tolerance or unproved optimization assumption. The external trust boundary is the geometric reading of the formal definitions, the Lean kernel and standard toolchain, or alternatively the written proof with its reproducible arithmetic.

## Reproduction

Run from this directory. The complete check needs Python 3, Lean 4.33.1 via elan and the existing compiled Mathlib in the indicated formal-conjectures installation. No download or project update is required on the supplied machine.

~~~bash
export FC=~/lean/formal-conjectures
systemd-run --user --scope -q -p MemoryMax=6G ./verify.sh
~~~

[verify.sh](verify.sh) runs both Python tests, compares the three transcriptions of the rows, builds every local Lean module in dependency order with two workers and runs the Lean mutation. The final diagnostic about a proposition being false comes from the intentionally corrupted file. The script checks for this rejection and exits successfully. Local `.olean` files are build products.

The Python check is standalone and needs only the standard library. The following commands also show how to run the Lean stages separately.

~~~bash
python3 check.py certificate.txt
python3 mutate.py
export FC=~/lean/formal-conjectures
systemd-run --user --scope -q -p MemoryMax=6G ./lean/run.sh \
  Field.lean Model.lean Check.lean Rect.lean Rows.lean Optimum.lean \
  Vertices.lean Equiv.lean Edges.lean Sectors.lean Main.lean Trig.lean
systemd-run --user --scope -q -p MemoryMax=6G ./lean/mutate.sh
~~~

Optional discovery code in [search.py](search.py) reproduces a floating-point angle probe and searches for feasible weight ranges on the chosen partitions. Its outputs are exploratory and supply no premise to the proof.

~~~bash
systemd-run --user --scope -q -p MemoryMax=6G python3 search.py
~~~

See [NOTES.md](NOTES.md), [CONJECTURES.md](CONJECTURES.md) and [ESCALATION.md](ESCALATION.md) for the research log, unresolved claims and follow-up.
