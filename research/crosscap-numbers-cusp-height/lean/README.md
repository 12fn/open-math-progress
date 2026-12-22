# What the Lean files check

The files use Lean 4.33.1 and its standard library `Std`. From this directory:

```
lean -j1 States.lean
lean -j1 Table.lean
python3 mutate.py
```

Each file prints the axioms its theorems depend on. These are none, or `propext` and `Quot.sound` for `rank_bound` and `use_bound`. No proof uses `sorry` or `native_decide`.

**Lean does not check the geometry.** The hyperbolic structures, the cusp heights, the height inequality, the normal surfaces and the link between a state and a surface are outside these files. No knot invariant is defined in them.

## States.lean

- `diagram11` and `diagram12` are the PD codes of 11n_179 and 12n_669 in section 5 of `../proof.md`.
- `Witness` says that lists of arc labels are the state circles of a given state. The first two conditions say that the lists are nonempty and use every label once. The third says that their edges, counted with multiplicity, are the edges of the smoothing. The fourth finds two incoming ends smoothed together, which makes the surface nonorientable. The last is the count that gives first Betti number four.
- `rank_bound` is the integer step at the end of section 2 of the proof, with the height in thousandths.

## Table.lean

- `p12671`, `c12671` and `state12671` are the diagram, the state circles and the checked statement for 12n_671. The number is 1000 times the crossing number plus the index of the nonalternating knot. There are seven such knots.
- `rows` lists the 573 knots of `../ranges.csv` with the two ends of the KnotInfo range and the certified lower bound for the height in millionths.
- `use_bound` turns the strict height inequality into the integer bound.
- `size`, `gain_count` and `exact_codes` prove that there are 573 rows, that 572 lower bounds improve, and that the bound equals the upper end of the range for exactly 22 listed knots.

`generate.py` writes `Table.lean` from `../upper`, `../ranges.csv` and `States.lean`. To check the transcription, run it on a copy and compare. `mutate.py` checks that both files are accepted and that four changed versions are rejected.
