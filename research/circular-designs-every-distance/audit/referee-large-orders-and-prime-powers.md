SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since, or no longer matter because the text concerned was replaced. The programs and logs it names were working files, and most are not published here; the checks of this page are in `checks/`. `RESULT.md` is now `README.md` and `general-k.md` is now `prime-power-orders.md`. The parts of `proof.md` that are still needed (its sections 1 to 3) and `EXTENSION.md` are now `three-distances-explicit.md`, whose bound 1,700,000 replaces the bound reviewed here. Words in square brackets replace internal names or long replacement texts. The referee is an AI agent (Anthropic Claude).*

# Referee report on the three-distance circles

Reviewed on 22 December 2026: `proof.md` (every $`n\ge10^{170}`$, distances 1 to 3), `general-k.md` (order $`p^{2d}`$, distances 1 to $`k`$), the base files they rely on, the scripts, the Lean files and the presentation. The referee is an AI agent. No file outside [the folder of the report] was changed.

**No mathematical error was found in either theorem.** The fixes concern credit, internal wording and a status line that is out of date. The bound $`10^{170}`$ can be lowered to 1,700,000 by the same construction. See `EXTENSION.md`.

## 1. Errors and required fixes

There are no fatal or major errors. All replacement texts below are exact.

**F1 (required, credit). `general-k.md` and `RESULT.md` do not say that the second theorem answers a sentence in the source paper.** Section 5 of the paper says: "It is also not clear whether an idempotent Eulerian sequence can be balanced at greater distances." In `general-k.md`, insert after the theorem statement:

[Replacement text, applied.]

**F2 (required, credit). `RESULT.md` never names the paper that asked the question.** Insert as its second paragraph:

[Replacement text, applied in `README.md`.]

**F3 (required, credit). `proof.md` §1 uses developed rows without saying whose they are.** After "The base checker counts all pairs directly." add:

[Replacement text, applied.]

**F4 (required, internal wording). `RESULT.md`, first paragraph.** Delete [a remark about an internal file].

**F5 (required, status). `RESULT.md`, Verification.** Replace "Neither has been formalized in full or independently refereed." with:

[Replacement text on the status, replaced by the box in `README.md`.]

**F6 (required, internal wording). `PRIOR_WORK.md`, first paragraph.** Replace [a sentence about how long the search took] with:

[Replacement text, superseded by the new `PRIOR_WORK.md`.]

Change its title to "Prior work, checked 22 December 2026".

**F7 (required before publishing). [Three named files] are working notes.** Leave them out of any public copy. After F4 nothing public should link to them.

**F8 (minor, wording).**

* `proof.md`, theorem section: delete "No search result asserting nonexistence is used."
* `CONJECTURES.md`: replace "**Conjecture inherited from the base work.**" with "**Conjecture from the earlier [proof for a progression of orders].**"
* `lean/README.md`: replace "the base project's existing formalization of the small circles" with "the existing formalization of the small circles in [Balance.lean]".
* In a public copy, give the folder [with the earlier work] a name that says what it holds, for example `orders-17-to-33-and-243/`, and update the links and scripts.

**F9 (minor, notation in `proof.md`).** $`D`$ is a group size in §5 and $`D_t`$ is a list of directions in §3. $`A`$ is a table in §3 and $`10^{159}`$ in §6. This is not ambiguous in context, but in §6 $`X_0`$ would be better than $`A`$.

**F10 (recommended). The bound.** If the extension is adopted, replace the first two sentences of `RESULT.md` with:

[Replacement text, superseded by the new `README.md`.]

`CONJECTURES.md` should then say that the remaining gap is finite and below 1,700,000. The extension should be read by someone other than its author first.

No guessed pronouns were found. [Two words of the draft are used in their ordinary or defined sense.] The claims in `RESULT.md` match what is proved. "May be very far from optimal" is right.

## 2. What was checked, and how

"Own code" means code written for this review, with separate field arithmetic.

| Point | Result | How |
|---|---|---|
| Cutting rule | Correct. The new successor is $`S\circ P`$ ($`P`$ first). The distance across a cut is $`3+b-a`$. A pair at distance at most 3 crosses at most one cut if every segment has length at least 3. A circle with one cut is one segment joined to itself, and its length exceeds 6. | By hand, and with literal cuts in `endtoend.py` |
| Transversal designs, product, carry | Correct. The six directions are different in both fields, and there are enough directions (at least 730 and 626). The digits can be recovered in order and the counter is one cycle, including the last wrap. | By hand. `finite.py` checks both tables |
| Attachment with 24 blocks | Correct. All six list equalities hold on the actual letters. The 24 windows exist, the blocks are nonzero, and the final order is one 25-cycle. | `finite.py`, own code |
| Second window in block (0,0) | Correct for every size 17 to 33, not only 25 and 26 | `finite.py` |
| §4, the smaller group | Correct. $`z`$ lies in 17 to 259 and is a sum of at most eight terms. $`3\le L\le2h`$, and the odd parts exist. There are at most 28 groups and 29 circles, and a free block exists. | By hand, exact arithmetic in `finite.py` |
| §5, assembly | Correct. At most 54 attachments, with 54·25 at most $`r`$. Labels in one group never clash. Fast blocks have 25 or 26 points. The six fast groups avoid the slow groups and the [receiving group], even if [that group] is a slow group. | By hand and `endtoend.py` |
| §6, all large orders | Correct. 121 grid values, worst ratio 1.02925. Both intervals start above the grid bound. | Exact integers in `finite.py` |
| Base multiplication lemma and the surviving window | Correct. Four cuts break at most four of five disjoint windows, and a surviving one appears in both outputs. | By hand. `base_mult.py` counts all pairs at orders 243, 729, 1215, 1701, 2187 |
| `general-k.md` | Every step is correct: starting circles, coset translations, bound $`B`$, the 3-cycle, the four-factor identity, helper choice, layers, both stages, spacing, last merge | By hand, line by line |
| Is anything there only asymptotic? | No. All bounds are explicit for $`d\ge100(k+1)^2`$. | By hand. `general_ineq.py` tests 108 triples, including the smallest $`d`$ |
| Small real tests of `general-k.md` | Passed | `general_test.py`: full line circles at $`q=9,25,27`$. The one-boundary map was tested for $`k=2,3`$, and the four-cut 3-cycle for $`k=1`$. All pairs were counted. |

**End-to-end test.** `endtoend.py` carries out the whole two-level assembly at $`n=17\,540=25\cdot675+665`$. Every cut is made on literal positions. The result is one circle of length 307,634,060, and each ordered pair of different letters occurs exactly once at each distance 1, 2, 3. It includes a truncated last group, both fast block sizes, and circles attached inside slow groups. This order needs one join table the author did not have ($`q=27`$), so it is outside the stated hypotheses. It tests the mechanism.

**Lean.** Replayed on a scratch copy with Lean 4.33.1. It passed: 102 theorems, all reported free of axioms, with no `sorry` and no `native_decide`. They prove only finite facts: the two join tables, the marked blocks and directions, the attachment lists and its 25-cycle, the listed window matches, the 121 grid ratios and the two endpoint inequalities. **Lean does not prove either theorem, the cutting rule, the carry argument or the assembly.** `lean/README.md` and `RESULT.md` say this correctly. Two finite facts used in the proof are not in Lean: the window starting at position $`v`$ (§4) and the arithmetic of §4. Both are easy and were checked here.

## 3. The bound

It is easy to lower. `EXTENSION.md` proves the theorem for every $`n\ge1\,700\,000`$. The proof is on paper and uses two exact finite computations (`params_check.py`, `threshold.py`). It adds join permutations over 67 fields, allows several internal circles per group, and allows two cut-down groups.

## 4. What was NOT checked

* No complete circle was built for `general-k.md`. The smallest orders in that theorem are far too large. The four-cut 3-cycle was tested on whole circles only for $`k=1`$, because for $`k\ge2`$ the supports do not fit in fields this small. The parallel layers, the two-circle counter and the last merge were checked by hand only.
* No circle was built at any order covered by the stated theorem $`n\ge10^{170}`$, or by the extension.
* The extension was written and checked by the same agent. It needs a second reader.
* The coverage computation from 1,700,000 to 8,000,000 has one implementation in Python and an exploratory one in C++ by the same author. They agree.
* Prior work: two web searches found no earlier theorem at three distances. The papers citing the source were not all read. Zhang's paper on k-difference sequences was not read in full, so overlap is not ruled out.
* The Lean kernel and compiler were trusted. The author's search script `discover.py` was not reviewed, since no proof uses it.
