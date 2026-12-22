SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *`EXTENSION.md` is now [refinements.md](../refinements.md), in a rewritten form. It has since been read by one other AI agent, who also replaced the solver runs for 37 to 52 symbols by a proof. `check.py` is now in [checks](../checks). Notes in square brackets were added for publication.*

The theorem is correct. Every step of `proof.md` checks. The Lean file proves what the notes say it proves. The fixes are to scope and attribution, not to the mathematics. A stronger result (524 is the exact optimum, 71 is the first separation) is in `EXTENSION.md`, unreviewed.

## 1. Sources and definition

Both PDFs were fetched and read; the figures were read as images.

| Claim | Finding |
|---|---|
| "(optimal) HTs for symbols with uniform frequencies ... It is unknown whether the same holds for HHTs", section 5, p. 1830 | Exact (PDF page 8). The original begins "Recall that". |
| Poster conjecture | Exact wording. |
| "At most three levels" conjecture, section 7 | Correct, p. 1838, PDF page 16. |
| Backtracking to 38, three-level tie at 38 | Correct: section 6.3, p. 1836; thesis PDF page 63. |
| Relaxed comparison to 4096 | Correct: section 6.1, p. 1833. |
| Theorem 5.2 (span <= 4 for all optima, <= 3 for some) | Correctly cited. |

**Paper (2022).** Section 2, p. 1825: every node at distance 1 from a symbol leaf is an error leaf, and every node is an error leaf or an ancestor of a symbol leaf. Distance is defined only between strings of equal length. For symbols x, y with |x| <= |y| this says exactly that the prefix of y of length |x| is neither x nor a neighbour of x, i.e. D(x,y) >= 2. The weak definition (p. 1826, contraction) does not move symbols. I compared the pairwise condition with a direct test of the two bullets on all 1456 sets of 2 to 4 words of length at most 3: no difference. Cost counts symbols only and "optimal" is minimum cost over all trees (p. 1826). **The definition matches.**

**Must an error leaf be at distance 1 from a symbol at its own level?** The completion in `proof.md` can create leaves that are not. The paper allows this: in its Figure 2(b), called strict, leaves 01 and 10 are error leaves while the symbols are 000 and 111.

**Do error leaves count as "leaves"?** The paper says "symbol leaves" when it states the k-level problem. The poster says "all leaves". It makes no difference:
* If all leaves lie on two levels, so do the symbol leaves. Failure for symbol leaves therefore refutes the poster conjecture under both readings.
* In the weak model the readings are equivalent: any error leaf not on the first symbol level can be expanded to the last.

**The poster's own definition.** Read literally it is stricter. It asks that, for each symbol a, all |c(a)| one-bit flips are themselves *leaves*. A flip of a long symbol then may not pass through an error leaf of a short one, so different lengths need distance >= 3. Under that sentence the 71-symbol witness (and the two-length code of total 525) is **not** a legal tree. It cannot be the intended meaning:
* The poster's Figure 1(b) violates it. Symbol 0110 has flip 0010, which lies below the error leaf 001.
* The poster states cost 3.8 for that tree. Under the literal sentence the optimum for 5 symbols is 20/5 = 4.0 (computed); under the reading used here it is 19/5 = 3.8.
* The poster's own two-level algorithm places long symbols below all nodes that are neither symbols nor their neighbours, i.e. distance >= 2.

Nothing is claimed here about the conjecture under the literal sentence. This must be disclosed (fix 1).

## 2. Proof, step by step

* **Trees and word sets.** Correct in both directions.
* **Constructions.** Counts, all pair types and totals correct.
* **Counting lemma.** Base case correct. One-sided split gives f(n-1,m)+m = f(n,m). Two-sided difference is (p-1)(q-1). Correct for all m >= 1.
* **Inequality (1).** One short word per row; a row with a short word supports no long prefix; at most k+r used prefixes; at most 2^(d-1) words below each. Correct.
* **Double rows and (2).** For a neighbouring row holding a short word bx', the used prefix bx with the same first bit is at distance one. Correct. It is valid for every m <= r by choosing m double rows.
* **s > h and one depth.** Correct, from N > M and M >= 7h > 3h.
* **s = h.** d = 1: r >= h, then k >= 1+h(h-1)/2 >= 3h exactly because h >= 7. d >= 2 and k >= h: correct. d >= 2 and k < h: r = 0; d = 2 impossible, d = 3 gives 3b >= 4h, d >= 4 trivial. Complete.
* **s < h.** d <= j impossible. The excess formula tN-(j+t)a is right. t = 1 and t >= 2 both check, including the two elementary inequalities, which are equalities at j = 1, and use M >= 7h and M >= 4h.
* The empty word is excluded because N > 1.

No gap found, for any s and d.

## 3. Independent computation

* `checks.py`: witnesses rebuilt from the description for h = 7, 8, 9, 11 and tested as trees; the supplied certificates for the same h also pass.
* `bounds.py`: two-length optimum from the paper's Theorem 4.1 (Korner-Wei formula, not the inequalities under review). The formula was checked exhaustively in Q1-Q4 and by CP-SAT in Q5. It reproduces 39 printed values from the paper's Tables 1 and 2. **It gives hN+4h for every h = 7..16**, in particular 525 at 71. For h = 3..6 it gives less than hN+4h (250, not 252, at N = 38), so h >= 7 is needed.
* **Smaller alphabets.** No separation exists at any N <= 70. For N <= 36 and 53-69 the relaxation of section 5 equals the two-length optimum. For 37-52 an exact 0-1 search finds nothing better (CP-SAT; HiGHS agrees on a separate formulation). This confirms the statement through 38 and extends it. N = 70 needs a hand proof (`EXTENSION.md`).
* **Exact optimum at 71.** Totals <= 523 were excluded by CP-SAT for first level 5, for first level 6, and for first level 7 with 57 symbols there (the tight case), and by hand in general.

## 4. Lean

Rebuilt in a copy: compiles, no `sorry`, no `native_decide`, only the three standard axioms. `Good`, `cost`, `Two` and `Optimal` say what they should, over arbitrary finite sets of words with no depth cap.

* `two_lower`, `separation`, `example71`: the full statement for H = h-1 >= 6, both bounds.
* `need_three`: an optimum exists and none satisfies `Two`.
* **Not in the Lean statements:** the tree/word equivalence (disclosed), and the counts (M-h,1,2h-1) and depths of the witness. Lean states only the witness's size, validity and total. The counts rest on the prose and the five certificates (fix 3).

`check.py` relies on the two counting inequalities, as RESULT.md says. It is not an independent check of the lower bound; `bounds.py` is.

## 5. What belongs to Lin, Oliveira, Pinto, Sampaio Jr. and Szwarcfiter

The model; the question and both conjectures; the exact two-level algorithm (Theorem 4.1), which already yields 525 at 71, and whose costs they report computing for all sizes up to 4096; the relaxation; Theorem 5.2; optimality of two levels up to 38 and the tie at 38. The neighbourhood formula is due to Korner and Wei, building on Katona.

New here: a code of total 524, the family, the closed form hN+4h and its elementary proof, the Lean proof.

## Required fixes

**Fix 1.** `proof.md`, "Codes and trees", append to the paragraph beginning "Indeed, contract":

> The added leaves are labelled as error leaves even when no symbol at their own level is at distance one, as in the paper's Figure 2(b). The 2020 poster words its definition differently: it asks that all one-bit changes of each codeword be leaves themselves. Taken literally, this would force distance at least three between codewords of different lengths. It would exclude the poster's own Figure 1(b), its stated cost 3.8 for five symbols, and its two-level algorithm. We therefore use the 2022 definition throughout.

**Fix 2.** `RESULT.md`, replace "Here Σ has equal frequencies. Even counting only symbol leaves, this fails. Error leaves carry no probability." with:

> Here Σ has equal frequencies. We use the definition of Hamming–Huffman tree in §2 of the 2022 paper, which is also what the poster's figure and algorithm use (see the proof for a difference in the poster's wording). The conjecture fails even if only symbol leaves are counted, hence also if error leaves are counted.

**Fix 3.** `RESULT.md`, replace "The equivalence to the paper's tree and contraction definitions is proved in prose and documented in the faithfulness note." with:

> The equivalence to the paper's tree and contraction definitions is proved in prose and documented in the faithfulness note. The Lean statements give the size, validity and total of the cheaper code, but not its symbol counts at each depth; those are in the prose proof and the certificates.

**Fix 4.** `RESULT.md`, replace "The paper provides the model and two-level optimization." with:

> The paper provides the model and an exact two-level algorithm (Theorem 4.1), which already gives the value 525 at 71 symbols; its authors report running it for all sizes up to 4096. What is new here is the cheaper three-length code, the closed form for the infinite family and its proof.

**Optional.** "Verdict — Yes" is followed by "The answer to their second sentence is no". Replace "**Verdict — Yes.**" with "**Verdict: three lengths can be necessary.**"

If `EXTENSION.md` survives an independent review, "No claim is made that 524 is globally minimal or 71 is the first separation" can be replaced by the positive statement. Until then it should stay.

## Not checked

* Priority and literature beyond the paper, the poster and the thesis passages above. The links in [the first note on prior work] were not re-followed, and the LAWCG 2022 abstract was not opened.
* The authors' repository and its programs.
* The proof of the Korner-Wei theorem (only small cases). The audited proof does not use it; my computations do.
* Theorem 5.2's proof was read, not formalised. The audited theorem does not use it; the search for 37-52 symbols does.
* Solver infeasibility results have no proof certificates. At 71 symbols with first level 7 the solver covered only the tight profile (57 symbols at level 7); the rest, and first level 7 at 70 symbols, is by hand.
* Lean's kernel and Mathlib are trusted.
