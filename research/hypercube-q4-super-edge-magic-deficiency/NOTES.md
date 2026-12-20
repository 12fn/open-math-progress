# Work log

Times are UTC on 2026-12-20, from the workspace clock.

## 15:34–15:35

Read item 4 and the source PDF (Ichishima and Oshima, J. Indones. Math.
Soc., Special Edition 2011, 59–69), especially pp. 60–61 and 68. The cited
source here is a journal paper. Problem 5 quantifies over n ≥ 4, while the
task is the n = 4 case. Page 68 appears to have a recursive subscript typo
in the cube definition. Use the ordinary four-fold Cartesian power of K₂.

The scout's solver is absent from this copy. Recomputed the sums in four
directions from the 16 numbers printed in SHORTLIST.md using Python. They
sort to 4 through 35 with complement labels 7, 10, 17 on the isolates.
Subtracting from 55 gives the edge labels 20 through 51. At order ≤ 18
the necessary 32 sums include one of the windows 3–7 or 31–35. The
low-window star argument works, and reflecting in 19 interchanges the
windows. Current result is a paper proof of 3. Plan to verify the full
labeling, both excluded windows, and formalize minimality in Lean. Confirmed
the systemd scope works and the requested Lean toolchain is available.

## 15:38–15:40

The independent Python checker reconstructs the Cartesian product, tests
the full vertex and edge permutations and magic equations, and checks the
two excluded windows by taking the Cartesian product of all pair choices.
It rejected all nine mutations, including two nearby but invalid exclusion
windows. No exhaustive search over vertex labelings was needed.

Lean 4.33.1 initially failed to synthesize decidability for a large sum-type
quantification. Splitting the sum and raising the local synthesis size limit
fixed this. The complete IsLeast proof now checks using Mathlib, with only
propext, Classical.choice and Quot.sound reported. A swapped pair of labels
makes the edge bijection check fail, as expected. The combined run passed.

Literature recheck in progress. Six Semantic Scholar citations screened,
including the 2026 Gallian survey at p. 182, which lists the original bounds.
OpenAlex reverse lookup was rate-limited. The same-paper counterexamples
found on the web were to Conjecture 1, concerning another graph family.

## 15:45

Finished the [prior-work check](PRIOR-WORK.md). No earlier public
settlement found. The journal download endpoint was unreliable, but the
linked PDF mirror supplied the full original and the ResearchGate text
agreed on the problem statement. No arXiv version of that paper surfaced.
Live MathDB access failed, so the check there used the ProbXiv archive.

Wrote the paper proof, theorem mapping, result and assessment. Added Lean
checks of graph sizes, edge coverage and uniqueness. The final
`FC=~/lean/formal-conjectures ./check-all.sh` run passed with all nine
Python rejections and the Lean mutation rejection. Compared the printed
vertex table with the JSON, Lean literal and result, and independently
recomputed each sum row by flipping its bit. All rows agree. Checked local
links and file sizes. Final result is exactly 3 for the four-cube. No
higher-dimensional search or solver-based assumption was needed.
