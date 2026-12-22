# The AI reviews and their programs

`AUDIT-two-knots.md` and `AUDIT-twenty-knots.md` were written by an AI system (Anthropic's Claude). The word "referee" in them does not mean a human peer reviewer. Each one covers an earlier, separate draft: the first for 11n_179 and 12n_669, the second for the other twenty knots and the tables. The present text merges the two drafts. Claude also did the merging, and the merged text was not reviewed again.

The reviewer's programs are in `two-knots/` and `twenty-knots/` (called "this folder" and `src/` in the reports). Only file locations were changed, so that the programs find the published files. They need the packages in `../requirements.txt`, and `indep.py` also needs `mpmath`. Run each program from its own folder.

In `two-knots/`:

| Program | What it does |
|---|---|
| `indep.py` | Rechecks the two integer certificates with separate code. Output in `indep.log`. |
| `attack.py` | Tests the interval arithmetic of `check_two_knots.py` and tries further corrupted certificates. Output in `attack.log`. |
| `prof.py` | Compares the diagrams with KnotInfo and the SnapPy census. |
| `sanity.py` | Applies the inequality to KnotInfo's numerical cusp data. |

In `twenty-knots/`, in this order:

```
python3 height.py ranges my_ranges.csv
python3 height.py known my_known.csv
python3 height.py 13a my_13a.csv
python3 compare.py
python3 second.py
g++ -std=c++20 -O3 st.cpp -o st
python3 states_check.py
python3 normal.py
python3 dtjoin.py
```

`height.py` computes the heights with separate code, using six processes. `compare.py` compares them with the CSV files. `second.py` is a floating-point route through Regina. `states_check.py` recomputes the state surfaces and `normal.py` the normal surfaces. `dtjoin.py` needs the files fetched by `../download_comparison_data.py`.

**A correction to the second report.** It says that filling the meridian gives a trivial fundamental group "in every row". In the saved output of `height.py` this quick test, which is tried once per knot, fails to recognize the trivial group for three knots: 12a_878, 12n_11 and 13a_2507. `compare.py` therefore lists these three as `peripheral`. We repeated the test 40 times for each of them. The group simplified to the trivial group every time, and Regina recognized each filled manifold as the three-sphere. The bounds are not affected.
