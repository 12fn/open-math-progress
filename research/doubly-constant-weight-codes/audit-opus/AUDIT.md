# Hostile audit: T(2,v;2,s;6) for odd v <= s <= 2v-1

*Written before the fixes. Since then the page leads with the all-length theorem, rows 61 and 63 have been added to the data and to Lean, `row167.py` checks row 167, and the `a = 8` note has been corrected. RESULT is now README.md, and PRIOR is part of it.*

**Verdict: SOUND WITH FIXES.** I found no error in the mathematics. The theorem as stated, for all odd v, survived every check. The fixes concern what it is said to complete. The exception list printed in the source paper is not the list its lemmas leave open, and the write-up missed that.

## Issues

**Fatal: none.**

**Major 1. The printed "165" is almost certainly a misprint for 167, and 167 is open in the paper.**
Lemma 6.12 covers 2t+1 in {83,87,95} for n1 = 4t+1 only, so 165, 173 and 189. The partners n1 = 4t+3 are 167, 175 and 191. No lemma in the paper covers 167: 2t+1 = 83 is excluded from Lemma 6.8 and absent from 6.10 and 6.11. Running the lemma hypotheses over all odd n1 <= 4999 leaves exactly the printed list with 165 replaced by 167 (`coverage.py`).
README.md notices that 165 is already covered but misses 167. The Lean theorem and the 575 certificates cover 165 and not 167, so they do not reach a row that was really open.
The all-length proof does cover 167: n = 83, q = 16, groups 16^5 3^1. I built all 84 codes for 167 from it and checked them (871,458 words, `rows167/`).
Fix: say this in RESULT, PRIOR and proof.md, and add row 167 to the certificates and the Lean theorem.

**Major 2. Rows 61 and 63 are also unproved in the paper.**
Lemma 6.8 includes 2t+1 = 31 (n1 = 61, 63) and its proof takes a (31,{5,7,9},1)-PBD from Theorem 2.6. Theorem 2.6 lists [27,33] among its exceptions, so 31 is excluded. That design does not exist:
- A 9-block forces degree at least 9*4 = 36 > 30 at a point off it.
- If 7-blocks exist, a point off one of them lies on at least 7 blocks. From 4a+6b = 30 it has type (a,b) = (6,1), and its single 7-block meets every other 7-block.
  - If there is only one 7-block, a point off it would need a second. Contradiction.
  - If there are two, they meet in one point p. Every other point has type (6,1), so all 7-blocks pass through p and partition the rest. Deleting p gives a TD(5,6), impossible since there are no two orthogonal Latin squares of order 6.
- With 5-blocks only, 20 does not divide 930.

The author's base files do contain 61 and 63. They pass my checker, and I also ran them through the author's Lean generator: both compile with the standard three axioms (`rebuild/extra/`).
Fix: the list to settle is {23,27,31,35,39,45,47,53,55,57,59,**61,63**,65,67,**167**,175,191}. Add 61 and 63 to `rows` and to `Main.lean`. This is a gap in the paper's proof, not a false statement: the present proof shows both rows attain the bound.

**Consequence of 1 and 2.** "The entire clause can be deleted" is true, but only through the all-length paper proof. The 16 Lean rows plus the paper do not give it. Lead with the all-length theorem and do not present the 16 Lean rows as completing Theorem 6.13.

**Minor 3. The a = 8 diagnosis in Lemma 8.12 is right but incomplete.** The list has 128 words where 136 are needed, one same-group entry (1,4;31,29), and 36 missing cross pairs. S index 32 and 33 never occur. The list is in fact a valid frame for a = 7, different from the one printed under a = 7. So an a = 7 list was printed under the a = 8 heading. Say that.

**Minor 4. 175 and 191 need almost nothing new, nor does 167.** See item 6. "Short adaptation" is fair, but do not present these three as hard cases.

**Minor 5. The journal version is unchecked.** IEEE Trans. Inform. Theory 62(11), 2016 may correct 165/167 or the 2t+1 = 31 case. Get that text before telling the authors about errors. All statements here concern arXiv v1.

## What I checked, and how

1. **Source.** Fetched arXiv:1512.08220v1; the arXiv page lists only v1. Read p. 15 as an image as well as text. The Theorem 6.13 quote is accurate. T is the largest size of an MCWC with the given weights and distance at least d, as claimed. Lemma 6.7(2) states T(2,5;2,7;6) = 6, citing Agrell, Vardy and Zeger for the upper bound; Table I gives six words.

2. **Certificates.** `dist.cpp` (mine) computes the actual Hamming distance for every pair of words: 575 codes, 3,452,929 words, 19,724,483,853 pairs. Every size equals the floor, all ranges and weights are right, and the only distances are 6 and 8. It flagged both files I corrupted deliberately.

3. **Lean.** Read Main, Code, Distance, Orbit, Lift, Verify, the generators, and parts of All and Row23.
   - `theorem_6_13_rows` states existence at the floor and the upper bound for the 16 printed v and every odd s with v <= s <= 2v-1. `odd_upper` states the bound for every odd v and any s. Hamming distance is defined directly on supports. Natural subtraction and division are harmless here. Neither statement is weakened.
   - No `sorry`, added axiom, `native_decide`, `implemented_by` or `unsafe`.
   - Full rebuild in a copy: 6 min 49 s, all 16 rows, axioms `propext`, `Classical.choice`, `Quot.sound`, and the mutation test fails as it should. The regenerated files are byte-identical to those shipped.
   - `leanchecker` replayed every project module through the kernel with exit 0. Mathlib was taken as built.
   - The all-length theorem, (5,7), and rows 61, 63 and 167 are not in the shipped Lean, and RESULT says the induction is not formalized.

4. **All-length proof.** Checked line by line.
   - Upper bound: correct, including the SAS and SAS* deficiency count.
   - Filling: each group code can miss the common cross pair, because words through the common S point use an even number of the odd number of V points. Two group codes share only the two common points, whose pair is unused.
   - Rounding: the group term (S_i+1)V_i/4 is an integer when m_i is even, and at most one m_i is odd. The identity gives floor(s(v-1)/4).
   - (5,7) as a local problem arises only for last group size 2 with one heavy point, and the stated rule avoids it. Last group size 1 is fine.
   - Designs: 5 to 9 groups for q = 8, 5 to 10 for q >= 16, never more than q+1. For n = 73..79 the F_9 lines give blocks of size 8 or 9. The field existence argument is correct.
   - `recur.cpp` is my own implementation and takes only the author's data files. It verified all 51 frames and all base codes for v <= 79 (818, plus (1,1) and (5,7)).
   - Coverage: for every odd v from 81 to 4001 and every odd s in range (2,002,181 pairs) a step applies with smaller valid local problems, the right capacities and the exact count. Every group design was checked point pair by point pair.
   - Explicit codes: every (v,s) with 81 <= v <= 301 (10,656 codes, 193,704,940 words), and 84 larger codes up to v = 2001, all valid.

5. **(5,7) = 6.** Exhaustive clique search with one word fixed by symmetry gives maximum 6 (78,121 nodes, `five7.py`). The hand argument in proof.md is also correct.

6. **Rows already in the paper.** 165 follows from Lemma 6.12 as stated. By the same method (truncate TD(6,16) or TD(7,16), add one row and one column, Construction 6.6(3) with the odd group last), all inputs being in Lemma 6.7:
   - 167 from 16^5 3^1, 175 from 16^5 7^1, 191 from 16^5 8^1 7^1.

   I found no such shortcut for the 13 smaller printed rows or for 61 and 63, but did not search exhaustively.
   I also checked every list in Lemmas 8.8 to 8.12: only k = 9, a = 8 is defective. The author's frames for k = 5..9 match the paper's except there.

## Not checked

- The IEEE journal text, and novelty or priority in general.
- The paper's other appendix tables, and its lemmas beyond their stated hypotheses and the 2t+1 = 31 step.
- Theorem 2.6 itself, apart from the case 31.
- The author's search code, `verify` script and symmetry conjecture.
- Lean for row 167. No cyclic certificate exists for it yet.

## Files

`dist.cpp`, `recur.cpp`, `five7.py`, `table.py`, `coverage.py` with their logs. The expanded 167 codes, the rebuild copy and the paper's text are not included here.
Rerun: `g++ -O3 -fopenmp dist.cpp -o dist && ./dist`; `g++ -O2 -std=c++20 recur.cpp -o recur && ./recur 4001 301 rows167`.
