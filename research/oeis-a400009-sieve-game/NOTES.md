# A400009 work log, 2026-12-20 UTC

## 12:26–12:33

Read scout item 6 in SHORTLIST.md and NOVELTY.md. No sieve.cpp or separate
probe log in this copy. Read the live OEIS entry (revision 5) and b-file
through 65, and the relevant text in arXiv:1505.07416v2 (especially Lemma
2.21 and Definition 2.23) and arXiv:2101.09402v1. The web reader failed
for OEIS, direct read succeeded. The task is a data extension. There is
no source arXiv conjecture in the supplied citations. No result yet.
Checked that systemd scope enforces 6 GiB. Plan to compute the entire first
move table and independently verify all its entries.

## 12:37

The 7-smooth solver used 1,370,162 rows by 1,522 column sets (queries
include each original opening, even those on subsequently cancelled
primes). Produced openings.txt with first result 18 19 21 16 17 16 17 16
21 6 1 for 66..76. Initial compile failed on a C++20 namespace collision,
fixed by renaming to smooth. SymPy was absent so exploratory counting
used trial division. Independently wrote check.cpp to enumerate actual
label subsets with 5-smooth bases instead, including the 7-group and
the isolated moves. Replay in progress. Planning Lean verification of
the reduction and the outer arithmetic. Billions of inner states make
a full direct kernel evaluation impractical.

## 12:40

Independent C++ recomputation ACCEPT openings.txt. 272,328 normalized
remainders (retaining a lone star) by 14,814 base subsets, peak RSS
4,025,976 KiB, elapsed 194 s. Literal Python recursion through 27, all
row mexes, and comparison with the online 1..65 b-file passed. Mutation
replay running. Lean 4.33.1 with the local Mathlib checked exclusion,
attainment, relabelling and fixed-down-set cancellation. Pairwise
divisibility test for the replay split passed with decide +kernel after
switching bounded quantifiers to Fin 77.

## 12:43

Full mutation test passed including the root- and winner-preserving move
change at n=68, x=2 (4 to 5). Adjusted scratch names for relative
printing. Lean proved the conditional theorem Sieve.extension using
the prime group reduction, arbitrary replay recurrence, and the exact
11 mexes. Its premise is the large computation. The kernel has not
evaluated billions of positions. Lean input comparison passed.

## 12:51

Added an unconditional Lean proof of the isolated-point toggle and
its three applications in this interval. The clean, scoped Makefile
run finished at 12:47:51 UTC with the original accepted, the four
opening mutations and the summary mutation rejected, regenerated
certificate identical, Lean data matching and all printed dependencies
within the allowed set. No change in the numerical result.

Rechecked arXiv versions, related papers and citations, OEIS, Stack
Exchange, public code and AI problem trackers. No prior public extension
found. Coverage limitations and links are in PRIOR_WORK.md. OpenAlex
list calls and some other calls were rate limited. The JGAA host timed
out, so read the PDF via Semantic Scholar. Rechecked the live b-file
against the first 65 computed values. Compared the report table with
extension.txt, checked local links and the file-size limit. Wrote
RESULT.md, proof.md, lean/faithfulness.md, CONJECTURES.md and
ESCALATION.md. Removed compiled binaries using make clean.
