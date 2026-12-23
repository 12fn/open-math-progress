# Referee reports

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

There are three reports, by three separate AI referees (all Anthropic Claude). Each has the verdict **SOUND WITH FIXES**. The paragraph above applies to each of them. No referee has read the corrected text, and no human has read any of it.

| Report | What was read |
|---|---|
| [AUDIT-A.md](AUDIT-A.md) | Theorem A, with its Lean file |
| [AUDIT-B.md](AUDIT-B.md) | Theorem B in its first, smaller version (cells 1 to 4). This referee then found the constants for larger ranges, which became cells 5 to 13, and proved them with separate programs |
| [AUDIT-B-plus.md](AUDIT-B-plus.md) | Theorem B in the ranges (a) to (e), cells 1 to 13, with another exact method. This referee then found and proved the ranges (f), (g) and (h), cells 14 to 16 |

**What no referee has read.** After the last report, cells 14 to 16 were added to the theorem. They are proved by the second referee's program `r7_extension.py` and by the author's `check_Bplus.py`. The session that built this page wrote a third program, `checks/second_reading.py`, which shares no code with the others and starts from the differential equations. It proves these cells, and all the other cells too. A separate AI session on a second computer has since read these parts and proved the inequalities again by another method. The same applies to the clean proof of Theorem A in Sections 1.1 to 1.4 of [proof.md](../proof.md), which the first referee wrote. The identity (A7) and Section 1.6 were written down by the session that built this page and by the search for earlier work, and are checked symbolically in `checks/check_theorem_a.py`.

**Numbers in the reports.** Section and equation numbers belong to the drafts. Equations (1) to (7), (E1) and (E3) keep their numbers in [proof.md](../proof.md). The points $`C_\pm`$ are called $`E_\pm`$ in the reports.

## The referees' programs

Run each one from its own folder.

| Folder | Programs |
|---|---|
| `programs/A/` | `check_proof.py` checks the proof of Theorem A. `trajectories.c` follows many trajectories in floating point: `gcc -O2 -fopenmp trajectories.c -o trajectories -lm`, then `./trajectories 25000000` |
| `programs/B/` | `01_derive.py` derives (5) and writes `theta.txt`, which `polys.py` reads. `02_bernstein.py` and `06_extension.py` prove the inequalities. `07_orbits.py` and `08_limits.py` are floating point. `09_assembled.py` tests the final inequality at rational points. `10_theta_short.py` checks the short form of $`\Theta`$ |
| `programs/B-plus/` | `r1_identity.py` derives (5) again. `r3_sturm.py` proves the inequalities with Sturm sequences, with logs `r3_a.log` to `r3_c.log`. `r4_points.py` tests rational points, `r5_controls.py` wrong inputs. `r6_flow.py` is floating point. `r7_extension.py` proves cells 14 to 16. Its log has some rows for trial ranges that are no longer in the program. Programs `r2` to `r5` and `r7` need the package `python-flint` |

We changed only comments, paths and one data format: `theta.txt` was a binary file.
