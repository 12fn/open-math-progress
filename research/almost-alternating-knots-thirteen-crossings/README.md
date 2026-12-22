# Almost alternating knots through thirteen crossings

> **Checking status (22 December 2026):** explicit witnesses for every positive case (Lean for the two headline knots) and a computer-assisted proof for the 346 exclusions. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the results, removed a false cross-check and asked for one missing step in the proof, all applied. **Re-checked on our other machine by a separate AI session** (Anthropic Claude) with its own programs: all 6,236 witnesses, all almost alternating diagrams with up to 13 crossings, and the graph enumeration up to seven vertices. **No human expert has reviewed it.**

**12n_370 and 12n_488 are both almost alternating. Each has Turaev genus 1 and dealternating number 1.** Six and seven Reidemeister moves respectively suffice to exhibit the diagrams. In each, switch the thirteenth crossing. The exclusions below hold for diagrams with any number of crossings; "thirteen" is the crossing number of the knots.

## The question and its answer

Slavik Jablan, [*Almost alternating knots with 12 crossings and Turaev genus*, p. 11](https://arxiv.org/pdf/1404.4967#page=11), writes

> For the remaining 35 non-alternating knots it is not known that they are almost alternating or not, …

The sentence asks also whether their Turaev genus is “1 or greater than 1.” The table immediately following includes both targets. **Only 12n_370 and 12n_488 of those 35 are almost alternating. The other 33 all have Turaev genus and dealternating number 2.** Eleven of those exclusions were already known.

Here and below the universe is the named prime knot census up to mirror. A dealternating change must make the diagram itself alternating. Almost alternating means nonalternating with dealternating number one. Changing to an alternating knot type after further moves is a different question.

| Knot | Moves in order | Final crossings | All-A and all-B circles | Switch, counting from one |
|---|---|---:|---:|---:|
| 12n_370 | four III, add one I, one III | 13 | 8 and 5 | 13 |
| 12n_488 | five III, add one I, one III | 13 | 9 and 4 | 13 |

Thirteen crossings are the fewest possible for an almost alternating diagram of either knot. An independent enumeration of all prime alternating diagrams with one switched crossing found none with at most twelve crossings and the Jones polynomial of either knot.

The Turaev surface of either endpoint has genus $(13+2-13)/2=1$. Nonalternation gives the matching lower bound. Section 2 of **proof.md** gives both explicit diagrams and a hand-readable move list. The short proofs do not depend on the longer exclusion calculation.

## Complete census verdict

**results.tsv** is the exact row-by-row answer, including both original fields, every name, the number of moves and endpoint crossings, both state counts, switches and the reason for the lower bound. Blank source fields stay blank. Switch positions in the machine files start at **zero**. A yes means both numbers are 1. A no means both are 2.

| Crossing number | Nonalternating primes tested | Yes | No | Undecided |
|---|---:|---:|---:|---:|
| 8 | 3 | 3 | 0 | 0 |
| 9 | 8 | 8 | 0 | 0 |
| 10 | 42 | 42 | 0 | 0 |
| 11 | 185 | 183 | 2 | 0 |
| 12 | 888 | 855 | 33 | 0 |
| 13 | 5,110 | 4,799 | 311 | 0 |
| **Total** | **6,236** | **5,890** | **346** | **0** |

For an explicit short list through twelve, every nonalternating prime is a yes except the following.

* **11n** — 95, 118.
* **12n** — 253, 254, 280, 285, 318, 323, 328, 356, 358, 371, 375, 407, 426, 439, 443, 451, 452, 462, 487, 591, 706, 729, 730, 749, 750, 801, 807, 809, 811, 830, 835, 838, 873.

At thirteen the indices run from 1 to 5110 without gaps. **summary.py** prints the complete negative index list directly from the verified table. Alternating knots are outside the sweep and have genus and dealternating number zero.

## What this adds to the records

The source is the [KnotInfo complete workbook archive](https://github.com/knotinfo-org/assets/blob/main/knotinfo_data_complete.xlsx.zip), retrieved 22 December 2026, saved as **data.zip**, SHA-256 `b69dcf6afe5e48c32fe20508ec530253d855387ffb60e41a7c7a915c1c791d93`. The extract uses the PD notation, almost alternating flag with whitespace stripped, and Turaev genus. The sweep included **every** nonalternating prime in the range to avoid guessing which blanks meant open.

* Of the 25 genus intervals through twelve, the two targets become 1. The other 22 twelve-crossing intervals and 11n_118 become 2.
* At twelve, seven affirmative flags and 846 blank flags with recorded genus 1 have one-switch witnesses. The other blanks are the 24 intervals and eleven previously known negatives. At eleven, 11n_118 is the only blank. At thirteen both fields were blank throughout.
* A blank flag is weak evidence of novelty. In particular [Jablan](https://arxiv.org/abs/1404.4967) already supplied many diagrams. [Dasbach–Lowrance](https://arxiv.org/pdf/1604.03501#page=15) had settled 11n_95 and eleven twelve-crossing negatives. [Lowrance–Spyropoulos](https://nyjm.albany.edu/j/2017/23-71v.pdf) counted the 70 Jones obstructions at thirteen, and [Dasbach–Lowrance, Example 5.3](https://arxiv.org/pdf/1812.11387) gave four more. [Zeković et al.](https://www.researchgate.net/publication/303976469_Unknotting_and_maximum_unknotting_numbers) report 80 thirteen-crossing positives. [Qazaqzeh–Chbili–Lowrance](https://arxiv.org/abs/2507.18855) identify 517 adequate genus-one knots there. These counts should not be subtracted as if disjoint.
* Two of the other 22 twelve-crossing exclusions, 12n_809 and 12n_835, were known **conditionally**, on a conjecture of [Dasbach–Lowrance](https://arxiv.org/pdf/1812.11387v2#page=25). Our proof does not use it.
* Earlier data already support at least 78 of the 311 exclusions at thirteen crossings. See [what was known before](PRIOR_WORK.md) for the full list, for the closest earlier method, and for the limits of our search. We found no earlier determination of the two target knots.

## Why negative answers are possible

Every row has a certified diagram needing at most one or two switches. Exhausting a bounded move search would give no lower bound. Instead 82 negative rows use the Jones ends, four use extremal Khovanov support and four use Khovanov width. For the other 256 rows, assume genus one. A theorem of [Armond–Lowrance](https://arxiv.org/abs/1507.02771) gives an almost alternating mutant. Up to mirror, an extremal mod-two Khovanov group forces the number of vertices of a marked checkerboard graph. Here the possible orders are at most eleven. A Jones coefficient counts certain small cuts. After enumerating simple supports, a congruence test on the Jones state sum covers all positive edge multiplicities, **without any bound on the diagram crossing number**. The remaining possibilities are checked for planarity and separated by specializations of the Kauffman polynomial. Sections 3–9 of **proof.md** prove completeness. Section 10 illustrates the argument separately for 11n_118.

**sides.tsv** records the test on each mirror choice. Of 512 sides, 132 have a nonunit end, four have multiple certified homological degrees there and four force fewer than three vertices. For the remaining 372 sides the calculation checked 1,084,374 distinct pairs of a simple support and a lower multiplicity vector, shared among the targets of each order. The 18,350 congruence survivors had no unresolved weights. Of those, 257 were nonplanar. The 18,093 planar comparisons involved 64 target knots. The $Q(3)$ evaluation separated 18,079. The remaining 14, all for 12n_749, were separated by the two-variable Kauffman test. They are all diagrams of 7_1, which has the same Jones and HOMFLY-PT polynomials as 12n_749, so HOMFLY-PT cannot separate them. KnotInfo's Kauffman polynomials for 7_1 and 12n_749 give the same two pairs of residues. This step is essential. Of the planar survivors, 9,304, for 34 of the target knots, have the same Jones and HOMFLY-PT polynomials as the target. No unresolved multiplicity family, oversized diagram or invariant collision remains. The full negative list by index is also printed in **totals.log**.

## Trust and limitations

* **The two knots.** A small exact move proof, a from-scratch word checker, a Lean kernel check of the concrete finite witnesses, and a separate endpoint check agree. Lean uses 4.33.1, Init and `decide +kernel`. Both theorem dependency reports contain only `propext`. The faithfulness note explains the mathematical interpretation.
* **Other positive results — exact computational witnesses.** The word checker derives every step from the two successive words, including the face and height test. Neither the heuristic search nor its hash is trusted. Regina independently checks all endpoint Jones equalities and switch sets without loading moves. SnapPy found orientation-preserving, meridian-extending isometries for both targets and 6,232 rows in total on the recorded run. It was inconclusive on 8_19, 10_124, 13n_4587 and 13n_4639. This numerical test is supplementary. Jones equality alone would not prove identity.
* **Exclusions — computer-assisted proof.** These rely on the cited theorems, the written reduction and the exact Python and C++ programs here, including the full enumeration. They have not been peer reviewed or formalized in Lean. Neither an unchecked embeddings library nor a numerical knot recognition test is needed. A cached replay alone cannot certify completeness of the enumeration.
* As with standard table work, the census, crossing numbers, primeness, PD-to-name correspondence, KnotInfo's Kauffman polynomials (used in **mutants.py** for Section 4) and cited mathematical results are inputs. The separate referee reproduced the graph enumeration with its own program up to seven vertices, which settles 121 of the 256 graph exclusions. The other 135 rest on this program and on full reruns on two machines with identical output. A second referee, on the other machine, also confirmed the forced orders of all 256 cases with its own Khovanov program and tested the identities behind the pruning on 6,019 real diagrams. We could not open the paper of Cheng and Gao cited in the proof (error 403). The fact taken from it is standard, and the proof gives the geometric reason. The programs also check input state counts giving a strict Jones span bound against alternation. There is no assertion about general equality of the invariants or minimality of the move counts.

## Reproduction

Run the commands in this folder. The exact proof replay is offline. It uses Python 3.12, Bash, GNU sort, and GCC 13 with C++17 and unsigned 128-bit integers. The default replay is sequential and uses one sorting thread. No package installation is required for the main proof.

```sh
python3 extract.py
python3 targets.py
python3 eleven.py
bash check.sh full
python3 summary.py
python3 breakdown.py
python3 positive.py
```

First download the workbook archive linked above and save it as **data.zip** in this folder (27 MB, not copied here). **extract.py** writes **input**, **rows.json** and **kh.json** from it. These hold KnotInfo's data, so they are not copied here. The first two commands alone suffice to replay the two examples. **check.sh full** rebuilds the extract from the pinned workbook, checks the extremal cells, compiles and runs the exhaustive graph computation, compares the regenerated sets, checks the remaining embeddings and polynomial values, replays all moves, compares the entire table, checks that no excluded knot shares its Kauffman values with an alternating knot (**mutants.py**), and runs the corruption tests. A clean, single-core replay took about 36 minutes here and matched every result. See **full.log** for the transcript. **check.sh cached** skips support and weight enumeration, verifies the saved digests and redoes the other mathematical checks. Both modes need `data.zip`. Use the full mode for a clean proof. **positive.py** is an extra test of the graph formulas on the eligible color choices of actual one-switch witnesses.

For the Lean checks use a [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) checkout in the default location or set the environment variable `FC` to that checkout. The launcher reads its toolchain and runs single-threaded. The source generator emits literal propositions, including concrete PD lists, with kernel proofs. The script checks the axiom output and tests a wrong switch.

```sh
bash formal.sh
```

The following additional tests require the versions in **requirements.txt**. Use a Python environment with these packages or install them into the collection as shown. Skip installation when the packages are already present. The independent endpoint program regenerates **dt.tsv** and **jones.json**. The positive graph controls require the full graph build above. **paircheck.py** compares the published Kauffman pair records up to mirror.

```sh
python3 -m pip install --target deps -r requirements.txt
export PYTHONPATH=deps OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 independent.py --all
python3 mutate.py --independent
python3 controls.py
python3 paircheck.py
python3 collision.py
```

The optional search reproduction is separate. **reproduce.py** builds the heuristic searches and repeats the recorded input batches, beginning with all 6,236 PD codes. It compares the best paths to **paths**. **assemble.py** reconstructs the certificates from the saved search transcripts. Rerun the word checker to test them.

```sh
python3 reproduce.py
python3 assemble.py
python3 verify.py
```

**certs.jsonl** contains knot names and successive cyclic words. **ends.jsonl** holds names, endpoint PD lists and zero-based switch sets. **checked.tsv** records the rediscovered moves, with a plus for insertions. **allcells.json** supplies homological degrees, with side 1 denoting a mirror. **forced** lists the surviving orders and relative Jones coefficients. **b3** through **b11** are the residue survivors. **planes.json** supplies independently checked rotations or forbidden subdivisions. **graph_manifest.json** binds these data to the exhaustive run. **mutate.py** includes spherical but illegal type II and III moves, damaged PD and strand data, bad switches, false Jones and homology witnesses, a missing graph row, an invalid rotation, a false subdivision and a corrupted answer. Further details are in [METHODS.md](METHODS.md), the proof in [proof.md](proof.md) and untested extrapolations in [CONJECTURES.md](CONJECTURES.md).
