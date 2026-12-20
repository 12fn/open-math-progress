# Adversarial audit: A400009 terms n = 66..76

Auditor: Opus (referee pass), 2026-12-20. Scope: RESULT.md, proof.md, openings.txt, extension.txt.
All code in this folder is my own; none of the folder's solve.cpp/check.cpp/audit.py was run or reused.

## Verdict: SOUND

Claimed a(66..76) = 18, 19, 21, 16, 17, 16, 17, 16, 21, 6, 1. **Reproduced exactly**, and so was the
*entire* openings.txt (all 76 roots and all 2,850 first-move child values, byte-identical) and
extension.txt (winning moves = zero-valued children, rows 66..76).

## Game implemented (from the definition quoted in RESULT.md)

Position: surviving subset of {2..n}, start with all of it. Move: pick a survivor x, erase every
surviving multiple of x (including x). Last mover wins; a(n) = Sprague-Grundy value of the start.

## Independent computations

| Solver | Method | Reductions used | Range | Result |
|---|---|---|---|---|
| `brute.py` | literal memoised mex over survivor bitmasks | none | n = 1..30, roots + all children | = openings.txt |
| `comp.py` | literal states, xor over connected components of the comparability graph | disjunctive sum only (textbook SG) | n = 1..38, roots + children | = openings.txt |
| `twin.cpp` | literal states + components + isolated point = *1 + twin-maximal / equal-profile cancellation | own | n = 2..30 | = brute |
| `prof.cpp` | hash memo on (7-smooth base down-set, odd-multiplicity profile set) | equal-profile cancellation | n = 1..30, 46..53 | = brute / = dense |
| `dense.cpp` | dense byte table over all 1,370,162 base down-sets x 1,522 profile words (2.09e9 cells, 2.4 GB, 218 s, 1 core) | equal-profile cancellation, isolated prime = xor 1 | n = 1..76 | **= openings.txt, byte-identical** |

Reproduce: `g++ -O2 -o dense dense.cpp && systemd-run --user --scope -q -p MemoryMax=6G ./dense 76 | diff - ../openings.txt`.

## Mathematical review

* **Pair cancellation (proof.md §1 "Fixed points", §2).** Checked the mex proof of the involution lemma
  (Fenner-Rogers 2.21 form): correct. Its application is correct: for primes p, q >= 11 and n <= 76, all
  multiples of p*i stay in the p-group, a base d divides p*i iff d | i, so swapping equal-profile groups is
  an order automorphism whose fixed set is a down-set. Identical-profile cancellation does not require the
  two primes to have the same cofactor range — only the occupied labels matter — and proof.md handles this
  correctly via "room for their cofactors".
* **Isolated point flips the low bit (T(g) = g xor 1).** Correct; it is just G + *1.
* The proof correctly notes that the reduction preserves the value, *not* the option set, and that the
  openings are taken on the unreduced board. My dense solver does the same, and the literal solvers never reduce.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md / proof.md §3-4 | Low | The producer's method (7-smooth base x six-bit profile words, dense table) is the one my `dense.cpp` reimplements. My code is independent, but the method is not: for n = 54..76 the only check is "two implementations of the same reduction", one of them mine. The reduction is a proved lemma, and it is validated empirically against fully literal solvers through n = 38, and against a different reduced solver (twin.cpp) through 30, so the risk is small. A literal solver at n = 76 is not feasible (the reduced state count is already about 5e7 at n = 55). |
| 2 | RESULT.md "Verification" | Low | The match against the OEIS b-file for n <= 65 is run with a curl command. I had no network access, so I checked those terms by recomputation only. I could not confirm that openings.txt rows 1..65 equal the published b-file. My values for 1..65 agree with openings.txt. |
| 3 | proof.md §4 | Cosmetic | The "base size + local moves <= 62" bound is what lets every mex fit in one 64-bit word. My solver uses a 128-bit mex and an overflow check, so it does not rely on that bound. |
| 4 | RESULT.md | None | The claims "68 and 72 have one winning move each", "all eleven are first-player wins" and the full winning-move list are confirmed. |

I did not audit the Lean files or the priority/novelty claim. The scout already predicted the numbers. That bears on priority, not correctness.
