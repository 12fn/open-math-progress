# Computation guide

## Finding witnesses versus verifying them

The main search starts directly at each KnotInfo PD. It operates on paired half-edges, with a priority queue favoring low crossing excess, low depth and few changes from an alternating traversal. The latter cost counts visits with the wrong parity relative to an alternating circuit, chooses the better of the two phases and divides by two. The hash stores cyclic relative distances between visits and local strand and rotation information. A collision can lose a witness. Every retained path has to pass the separate word checker in **verify.py**.

Type I and II additions in the search are limited to those exposing a legal triangle through a new vertex. Type II additions try a small subset of same-face placements. The alternative **macro.cpp** also suppresses additions when a reduction exists and immediately performs a type III after an addition. These are heuristic restrictions. The initial trial had a faulty type II insertion branch. It was removed for the baseline and corrected for the subsequent passes. I reran all selected paths using the clean sources. They reproduced without a change to the certificates. The Python checker accepts insertions only by verifying an actual deletion from the longer word.

The transcript names below identify the inputs of each pass by first column. Each output line gives the name, number of expansions, best cost and any returned moves. A move gives a type and up to three local port or position parameters. The named passes were applied to the full list, subsets of survivors and selected harder cases, with some overlap. They are replayed by **reproduce.py**.

| Transcript | Search variant | Expansion limit per row | Extra crossings allowed | Mode |
|---|---|---:|---:|---:|
| first | baseline | 500 | 3 | 0 |
| second | baseline | 30,000 | 5 | 1 |
| third | corrected | 1,500 | 3 | 0 |
| deeper | corrected | 30,000 | 4 | 1 |
| goals | corrected | 60,000 | 4 | 1 |
| macro | immediate triangle | 80,000 | 5 | 4 |
| batch | immediate triangle | 45,000 | 5 | 4 |
| two | baseline, accept cost at most two | 30,000 | 5 | 1 |
| twofix | corrected, accept cost at most two | 8,000 | 4 | 1 |

The main pass reads every input. Modes change priority weights, given explicitly in the C++ sources. A tree-size limit also applies. **assemble.py** chooses by number of switches, path length and then transcript line, exports half-edge diagrams as words via **export.cpp** and builds the endpoint PDs via **pack.py**. The checker has no dependency on any of them.

I also tried searching from the alternating census on difficult subsets and explored backward searches. These were discovery aids. Neither volume or polynomial matches nor nonmatches enter the claims. For the auxiliary scan, regenerate the workbook extract and Jones file, make the packages in **requirements.txt** available and run

```sh
python3 scan.py loose_in 13 14
python3 scan.py rest2 15 16
```

The script uses SnapPy's internal alternating DT data and is version dependent. This is an optional diagnostic. No exhaustive claim or timing estimate rests on it.

## Verifying exclusions

The proof is in **proof.md**. The following identifies the trust boundary of each file.

* **extract.py** reads the nested ZIP and worksheet XML. The source hash and the digest of **rows.json** are pinned. Only the input rows are relevant to the main proof. The auxiliary **kh.json** retains workbook data for exploration. No workbook homology ranks are accepted by the proof.
* **homology.py** contains eight pairs of cell locations, and **allcells.json** contains the other cell indices. They are advice, with dimensions recomputed from the original PD in the checker. **jones.json** is another advice file from Regina. Every Jones exclusion, extremal Jones test and graph target uses a separate direct bracket calculation in **bounds.py**. Each two-switch row must receive its own lower bound for the final table to match.
* **graphs.sh** drives **supportcheck.cpp** and **big.cpp**. Its numerical arguments select orders, so, for example, `bash graphs.sh 4 5` recomputes those orders for debugging. Use all nine orders as in **check.sh** for a proof. The printed intermediate support strings need not be distributed. They are regenerated and checked against their digests. The counts in the log files before the end line are progress messages. The final two numbers after `end` are input strings and recursion nodes. An empty survivor file is valid.
* **filter.py** decodes survivor masks, and **medial.py** checks embedding certificates and drives the two skein programs. After regenerating the survivors one may optionally recreate the rotation advice with NetworkX 3.7 and `python3 rotations.py b{3..11}` in Bash. Other versions may generate different valid choices which will not match the stored hash. The supplied advice suffices for a completely offline proof without NetworkX.
* **finalizegraphs.py** created the original manifest after completion checks. Do not regenerate the manifest when verifying the distributed calculation. A digest only detects change. Its evidentiary value here comes from actually recomputing the support and residue files. **graphverify.py** always recomputes the forced orders and **report.py** verifies that the selected rows are exactly the residual two-switch cases. Run `python3 report.py` to check against the supplied table. The option `--write` is only for making a table, not checking a supplied one.
* The separate `python3 eleven.py` uses no C++ code. It takes the five possible unmarked pairs on four vertices, allows absence as well as positive multiplicities and blends the absent and present polynomial values modulo a different power of two. Its sole knot input is the original PD. **positive.py** checks the formulas against actual one-switch diagrams by extracting the two graphs directly from the smoothings after the switch. **controls.py** sends two known positive cases, 8_21 and 9_49, through the five-vertex computation and requires matching survivors even after the skein tests.
* **mutate.py** tests the individual predicates, including the wrong height order on a genuine spherical face. In independent mode it additionally tries to pass the wrong knot and switch to the endpoint program. The Lean launcher temporarily writes the incorrect switch into the actual assertion and demands a kernel failure. The two target check, the eleven-crossing check, the positive formula test and the bibliographic crosscheck also include local negative tests.

## Literature diagnostics

What was known before is described in [PRIOR_WORK.md](PRIOR_WORK.md).

For the bibliographic cross-reference, download the [Zeković et al. supplement](https://www.mi.sanu.ac.rs/vismath/KauffmanKnots13.pdf) as `kp.pdf`. With the pinned optional packages installed and the same version of Poppler's PDF-to-text converter, `pdftotext -layout kp.pdf - | python3 prior_pairs.py` reads the old Mathematica font encoding and attempts the numerical matching. **paircheck.py** can check the saved cross-reference directly with no download. A negative result from an isometry routine would be inconclusive. The recorded labels are a guide to credit, not inputs to the classification.

## Polynomial cross-check for 12n_749

The 14 congruence survivors for this knot agree at $Q(3)=1121$. The pair of residues from the Kauffman evaluations is {29604446001, 13538775315096203921} for the original and {228446001, 7359604373556109969} for those candidates. **collision.py** reproduces these comparisons. It also confirms with Regina that the HOMFLY-PT polynomials of all 14 candidates agree with that of 12n_749. The candidates are diagrams of 7_1, which shares its Jones and HOMFLY-PT polynomials with 12n_749. The Kauffman evaluation is therefore essential here. The inputs and recorded results are in **b7**, **b8**, **planes.json**, **rows.json** and **collisions.log**.

## Audit counts

Run `python3 breakdown.py` after the replay. This compares the two sides of each graph target against **sides.tsv**. Counts include repeated weighted graphs compared to different targets or reached via more than one lower vector. The column **last_test_needed** describes the final kind of check on that side. The word **skein** includes either or both polynomial specializations. For a discarded side, the nominal forced degree is only a conditional constraint. A nonunit end needs no homology measurement.

| Black vertices | Distinct lower vectors including support | Residue survivors |
|---:|---:|---:|
| 3 | 1 | 0 |
| 4 | 13 | 28 |
| 5 | 71 | 789 |
| 6 | 564 | 3,480 |
| 7 | 3,282 | 355 |
| 8 | 45,486 | 2,283 |
| 9 | 285,649 | 6,734 |
| 10 | 652,636 | 4,681 |
| 11 | 96,672 | 0 |
