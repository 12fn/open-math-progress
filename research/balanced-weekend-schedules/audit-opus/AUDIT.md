SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *Notes in square brackets were added for publication. The Python checks are now in `checks/`. `EXTENSION.md` is now part of [`extension.md`](../extension.md), which also has newer results.*

Hostile referee report, 22 December 2026. I found no error in any theorem, proof step or Lean statement. The negative answer to Problem 3, the bound n²/4 − 1, and M(n) = n²/4 + O(n) all survive. The fixes are one reproduction failure, two missing disclosures and some wording.

## Findings, most serious first

**F1. RESULT.md omits that the paper conjectured its own upper bound is close to optimal.** The introduction (p. 6196) gives ‖S_n‖₁ < (7/4)n² and ‖S_n‖_p < n^{1+1/p} for p ≥ 2, "upper bounds that we conjecture are close to optimal". The new asymptotic puts the optimum for p = 1 at n²/4, a factor of 7 below that bound. A reader needs to know this. In RESULT.md, replace

> * **Prior result.** Hoshino already excluded exact mirroring and constructed schedules below $`7n^2/4`$.

with

> * **Prior result.** Hoshino already excluded exact mirroring and constructed schedules below $`7n^2/4`$. The paper gives no positive numerical lower bound. It conjectures (p. 6196) that its upper bounds are close to optimal. For the 1-norm the quadratic order is right, but Section 4 shows that the constant $`7/4`$ can be lowered to $`1/4+o(1)`$ and no further.

**F2. "Its constant is large" hides how large.** With K = 512, d_K = 268,697,600, so R ≥ 537,395,205 is needed and the written proof starts at about n = 8.6 × 10⁹ teams. Its linear term is about 49,307 n. The word "minimum" next to a table of small examples invites misreading. In RESULT.md, replace

> Its constant is large.

with

> The proof is purely asymptotic. As written it needs about $`n\ge 8.6\cdot10^9`$ teams, and its error term is about $`49{,}307\,n`$. It gives no schedule for a real league. For smaller sizes the best general upper bound here is Hoshino's $`7n^2/4`$.

**F3. verify.sh fails when run as documented.** The mathematical checks pass, then `lean/check.sh: line 8: lean: command not found`. [The shell used has no `lean` on PATH.] It passes after adding ~/.elan/bin. In lean/check.sh, after the `cd` line, insert

> `command -v lean >/dev/null || export PATH="$HOME/.elan/bin:$PATH"`

**F4. Internal process language in public files.** [Three quoted phrases] in RESULT.md and in proof.md, Section 1, mean nothing to an outside reader. In RESULT.md, replace

> [A sentence with the bound $`n(n-2)/8`$ from odd cuts and a remark on even cuts.]

with

> Counting the pairs that straddle each odd slot boundary gives $`n(n-2)/8`$. The even boundaries give the same amount again, and the signed sum captures both.

In proof.md, change the heading [of the last paragraph of Section 1] to "Relation to a cut count", and [two words after the displayed bound] to "from odd cuts alone". The mathematics of that paragraph is correct.

**F5. The exact optimum at n = 8 is easy to compute, and RESULT.md leaves it blank.** Exhaustive search gives M(8) = 20, against the bound 16 and the paper's 32. So q² − 1 (even q: q²) is not attained at n = 8. See EXTENSION.md. If the authors adopt it, "The exact minimum ... undetermined" should become "The exact minimum for general n ... undetermined". Until then no text change is required. [Adopted since.]

**F6. Optional simplification.** In Section 4.3 stage 1, the rule "choose partners from distinct reserve groups" is never used afterwards. Dropping it removes the exclusion 39·8 = 312. It does no harm as written.

## Step-by-step check

1. **Faithfulness: pass.**
   * Problem #3 (p. 6201) is quoted word for word apart from typography. "Valid" means conditions (a) to (e) on p. 6196. Each-Half makes each half a single round robin.
   * The halves split after slot n − 1, which is odd, so the middle weekend straddles them. The paper's own base search splits slots 1–7 and 8–14.
   * The norm is the sum over 1 ≤ i < j ≤ n, unordered pairs, of | |h − r| − (n − 1) |. This matches RESULT.md, proof.md and Lean.
   * Compactness forces even n. The problem says "all n ≥ 8", and restricting to even n is the only sensible reading. A negative answer needs only infinitely many sizes.
   * The only lower-bound content in the paper is that the norm cannot be zero.
2. **The paper's tables: pass.** I read Tables 4, 10 and 11, including bold for home, from the PDF text layer. They equal the certificates entry for entry. Norms are 32, 164, 248. The n = 8 distribution 7, 12, 7, 2 matches the paper's formula.
3. **Signed sum, Section 1: pass.** Re-derived by hand, including the middle weekend, the cancellation of same-side pairs and the factor 2 for cross pairs. The cut paragraph also checks out. My search uses it as a pruning rule.
4. **Numerical tests: pass.** Identity (1), the exact excess identity, T ≥ 2(n − 2), T ≤ 4E and the parity of D were asserted on 48 solver-generated valid schedules at n = 8, 10, 12, on every optimiser output, and on Hoshino's recursion for every even n from 8 to 260.
   * With No-Repeat dropped, the minima at n = 4 and 6 are 8 and 24 (bounds 3 and 8). With it, neither size has a schedule, as the paper says for n = 6.
   * At n = 8 the minimum is 20. Search with the pruning lemma turned off confirms nothing at 18 or below.
   * At n = 10 exhaustive search finds nothing at 26 or below, and there is a schedule with norm 36.
5. **Improvement to n²/4 − 1, Section 2: pass.** Checked the chain of signs, the two changes per non-constant team, at most one constant team per side, the excess identity, and T ≤ 4E.
6. **Hoshino's recursion, Section 3: pass.** Re-implemented from the paper. All sizes 14 to 260 are valid and satisfy D_n ≤ 2D_k + nu and D < 7n²/4. The final polynomial inequality is correct (value 35 at k = 8).
7. **Cyclic construction, Section 4: pass by hand.** Points attacked:
   * After-state in half one and before-state in half two give exactly the weekend pairs (1,2), (3,4)... and (2,3), (4,5)... plus the middle weekend.
   * Swapped matchings have equal signs because both switch slots are odd and the states agree. Formula (2) is right.
   * The offsets have distinct differences modulo R. Each group pair has one round. Six reserved shifts per group suffice.
   * At most 39 exceptional labels per slot and state, and 39 slots per label.
   * Stage 1 exclusions total 1,693 < 3,584. All of stage 1 precedes stage 2, so stage 2 edges are rightly absent from this count.
   * Stage 2 exclusions total 1,701, less than half of 3,545. Two groups share a same-state reserve role in at most two rounds, once for +F and once for −F. This is the delicate step and it is correct.
   * Residual degree at most 8,215, at most 49,290 finishing blocks, correct balance of A, and part sizes at least ⌊q/2⌋ − ⌊q/4⌋.
   * The leftover cross graph is regular of degree equal to the slots left. Consecutive rematch is possible only from slot m to slot m + 1, and it is avoided.
   * Every large q is covered, so every congruence class of n is covered.
8. **Cyclic construction, built: pass with smaller constants.** K = 512 makes a literal build impossible (F2), so cyclic.cpp implements the text with K as a parameter.
   * *Complete schedules.* K = 10, R = 601 or 603, padding 0 to 15: 16 schedules on n = 9,600 to 9,646, covering every class of q modulo 16. Each was checked from the signed matrix using only the definition. D equals formula (2) exactly, D/q² is 1.18 to 1.19, and D is below the written bound with the actual number of finishing blocks. At this K the stage 1 rules (one duty per round, distinct groups) had to be relaxed often, and the stage 2 group rule rarely. Freshness and home/away rules were never relaxed.
   * *Strict rules.* K = 40 (q = 54,400) and K = 48 (q = 80,633, with all 15 small groups): all 8R round slots completed with every written rule enforced and no relaxation. These runs cover Sections 4.2 and 4.3 only.
9. **Lean: pass.** Replayed on a scratch copy with Lean 4.33.1. Axioms are propext, Classical.choice and Quot.sound; reserveSlack uses none. Season and Balanced match the paper. I built a Season from Table 4 in Lean and proved it Balanced with norm 32, so the hypotheses are not vacuous and the norm is not off by a factor of 2. problem3 negates the right statement for even n ≥ 8.
10. **Author checks: pass.** check.py, mutate.py and replay.py all succeed.
11. **Wording: no overclaim about sports practice.** "Must have quadratic total spacing error" is a theorem about the total. proof.md correctly says it does not bound the worst single deviation. In my built schedules that is as large as about n/4 slots, consistent with the text.

## Not checked

* No fresh literature search: the web search budget for this session was used up. Priority rests on PRIOR_WORK.md, whose links I did not re-open.
* The construction at K = 512, and a single run that is both strict and complete.
* M(10) exactly, and any optimum beyond n = 8. [M(10) = 36 has been computed since, by one program. See `extension.md`.]
* Sections 2 to 4 are not formalised. My check of them is by hand and by the programs here.

## Programs in this folder

tables_from_pdf.py (tables against the PDF), mincost.py (solver, sampler, identity checks; needs ortools), exhaust.cpp (exhaustive minimum), recursion.py (Hoshino's recursion), cyclic.cpp (Section 4), Inst_tail.lean (Season instance).
