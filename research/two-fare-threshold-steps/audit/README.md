# Referee reports and programs

| Folder | Content |
|---|---|
| [proof/](proof/AUDIT.md) | Report on `proof.md`, by the AI referee who then wrote `several-fares.md` ("referee 1"), with programs |
| [several-fares/](several-fares/AUDIT.md) | Report on `several-fares.md` by a second AI referee ("referee 2"), with programs and output |
| [other-machine/](other-machine/SUMMARY.md) | Summary of the check of both files on our other machine ("referee 3"), with programs and output |

The programs are the referees' own and are not part of `verify.sh`, except that `checks/statement.py` uses `other-machine/dp.py`. They say "intercept" where the page says "offset". Outputs named below were copied from the referees' runs.

**proof/** (run inside the folder; the first program needs the MPFR library)

- `g++ -O2 -o ref_dp2 ref_dp2.cpp -lmpfr -lgmp`, then `./ref_dp2 1 1 10 1 1850 620 1600` prints `T n value` and the moments `Q m Q+ Q-`. With `1 1 1001 1` it gives the third row of the table. `ref_dp2-output.txt` holds selected lines of both runs, with the parameters put in front.
- `g++ -O2 -o mf2 mf2.cpp`, then `./mf2 4 2000 0.004 0.5 1 0.3 2 10 5 4 1`: several fares, long double.
- `ana.py` extrapolates the offsets. It reads files `out_lam1_lam2_p1_p2.txt` with the output of `ref_dp2`.

**several-fares/**

- `dp.cpp`: fixed point, any number of fares. `g++ -O2 -DF=5 -o dp5 dp.cpp` gives 320 fractional bits, `-DF=11 -o dp11` gives 704.
- `sand.py`: the explicit bounds. It needs `dp5` in the same folder, and scipy. Its output is `sand-output.txt`.
- `ident.py`: the rewritten sums against their definitions, 60 digits.
- `tab.py`: makes `tab.txt`, the table in the report, from the runs listed in `runs.txt`. The raw runs are not included because of their size.

**other-machine/**

- `python3 t1.py .` (step widths), `python3 t2.py .` (offset formula), `python3 t3.py .` (three and four fares, explicit bounds). `t3-output.txt` is the output of the last one.
- `python3 plant.py ../../checks FOLDER` writes copies of our programs with one planted error each into `FOLDER/plants` and runs them. All but the two copies named `base` must fail.
