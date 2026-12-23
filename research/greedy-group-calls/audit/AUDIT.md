SOUND WITH FIXES

*This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`; of `EXTENSION.md`, E2 is now `equality.md` and E3 is section 7 of `proof.md`.*

The Main theorem of proof.md is correct as far as I can tell. I went through every line by hand looking for a gap and found none; no fix below repairs a mathematical
gap. The fixes are one literal misstatement in Lemma 3, superfluous conditions, missing credit, and one statement about the source that the arXiv version does not support.

## Line per result
- Main theorem: correct. m < g, J >= 2, J = 1, J = 0 cover every m <= 2g-2, and 2g-1 greedy calls complete.
- Lemma 1, Lemma 2, and the converse (multigraph to schedule): correct.
- Lemma 3: correct, including r = q, k = 2, n = k, and ties. Until call g the known sets are nested and people of one level have equal sets, so ties between different sets of one size do not occur. FIX 1 (M can be negative at m = 2g-1).
- Formula (1), b, n-b-k = Fq-r: recomputed, correct.
- (There is no Lemma 4; the numbering jumps from 3 to 5. Cosmetic.)
- Lemma 5: correct. a = 1, b = s, substitutes already present, and calls shrunk to 2 or 1 all work. n-1 >= k is exactly what refilling a seat needs. FIX 3 (credit).
- Lemma 6: correct, also with uncalled people, empty calls and calls that inform nobody new. Lemma 7: correct with holes.
- Formula (2): recomputed, exact. Lemma 8: correct. Charges to t are disjoint pairs, unreached people and unknown items at t never increase while t has two people, and f is subadditive.
- (3) and the case table, (4) "fails by exactly 2(q-r)": every inequality recomputed, correct, also for r = q, q = 1, q = 2, r = 1.
- Section 3.3: correct. The remainder has only full or empty calls with the same r, J, D_g; F' >= 1 because delta > 0. F = 1 and F >= 2 (r = 1, also k = 3) are complete.
- Theorem 1: correct.
- Set-up of section 4, (6), (7), Lemma 9: correct. Middle calls reached from a call of C stay in C.
- Lemma 10: correct. The induction is well founded: Theorems 2 and 3 for "all called" do not use Lemma 10 at the same n. The proviso is superfluous. FIX 2.
- Theorem 3: correct, both the construction (also g-1 > k) and the gap.
- Theorem 2: correct. (8) and its monotonicity, Case I with the descent, II.1, II.2 and the return to the process of 3.2 with b = 2r all hold. There Lemma 8 is not used, rightly, since b >= q is not needed. All reversals keep "all called", D, D_g and "not completable".
- Section 6 and the Remark (a) to (d): correct.

## 1. The source
arXiv:2506.17804v1, one download. Conjecture 8 is quoted word for word in our working notes. The total counts one's own item (Williams's sum is n^2 at completion), as here. "Every call maximises the amount of new gossip overheard" is
step-by-step greedy, as here. "Less than the minimal number of calls" equals "m calls cannot complete", since an extra call loses nothing.
- Exactly k people per call is the literal reading. With at most k the theorem still holds (EXTENSION.md, E3). "Some greedy sequence" and "every greedy sequence" agree by Lemma 3.
- formal-papers-2025: our local copy holds only a README, not the Lean file. The README describes the predicate as: 2 <= k <= n, m calls cannot complete, every greedy k-uniform sequence of length m maximises the total. That is the Main theorem. I could not compare the Lean text itself.
- Proved in arXiv v1: k = 2 only (Theorem 1, 0 <= m <= 2n-5). Its Lemma 2 (m <= n-1) is stated for two-person calls. "Every k while m(k-1) <= n-1" is NOT in v1. Not checked: whether the journal version has it. FIX 4.
- Section 3 of the paper points to Kleitman and Shearer (1980) for a "more general proof that works if calls are between k people". FIX 5.

## 2. Required fixes (old -> new)
FIX 1, proof.md, Lemma 3, second bullet.
OLD: `- m >= g: M = n - 1 - (m-g+1) q people are not fully informed, r = n - u_{g-1} (1 <= r <= q), and`
NEW: `- m >= g: M = max(0, n - 1 - (m-g+1) q) people are not fully informed, r = n - u_{g-1} (1 <= r <= q), and`

FIX 2, proof.md (not an error; the conditions are not needed, see EXTENSION.md E1).
OLD: `If somebody is never called then D >= D_g, provided for J = 0 that g <= r+1. (D_g`
NEW: `If somebody is never called then D >= D_g. (D_g`
OLD: `(More precisely: if all people are called and D >= 1 then D >= r^2.)`
NEW: `(More precisely: every schedule of m calls has D = 0 or D >= r^2.)`
OLD: `First, if g >= r+2 then m calls can complete, so g <= r+1 and Lemma 10 applies: n <= (g-1)k.`
NEW: `If somebody is never called, Lemma 10 applies. We also show that m calls can complete if g >= r+2, that is n <= (g-1)k.`
RESULT.md, item 4.
OLD: `4. A gap: with m = 2g-2 >= g calls, all people called, the number of missing`
NEW: `4. A gap: with m = 2g-2 >= g calls the number of missing`
OLD: ` For m = 2g-2 with g <= r+1 the bound holds without "all people called".`
NEW: (delete)

FIX 3, proof.md, end of the proof of Lemma 5 (missing credit: this generalises Williams's Lemma 3, which is taken there from Baker and Shostak).
OLD: `So all transmission through v is replaced: also, if a time path led from call t to call t' before, one still does, as long as both have at least
two people. QED`
NEW: `So all transmission through v is replaced: also, if a time path led from call t to call t' before, one still does, as long as both still have at least
two people after the removal. QED (For k = 2 this is Williams's Lemma 3, which is credited there to Baker and Shostak 1972.)`
RESULT.md, last line.
OLD: `Lemma 6 for k = 2 is Williams's Lemma 4.`
NEW: `Lemma 5 for k = 2 is Williams's Lemma 3 (after Baker and Shostak 1972); Lemma 6 for k = 2 is Williams's Lemma 4.`

FIX 4, RESULT.md, item 1.
OLD: `(Williams had k = 2, and every k while m(k-1) <= n-1.)`
NEW: `(Williams proved k = 2. For general k the range m < g is a one-line count, as in Lemma 2 there for k = 2.)`
proof.md, Plan. OLD: `m < g is Williams's range;` NEW: `m < g is the easy range (Williams's Lemma 2 for k = 2);`
proof.md, after Theorem 1. OLD: `and greedy attains this (Williams's range).` NEW: `and greedy attains this (for k = 2: Williams's Lemma 2).`
Our working notes make the same statement. Keep the old wording only if somebody has seen it in the Congressus Numerantium version, and then cite the place there.

FIX 5, CONJECTURES.md, item 1.
OLD: `so the literature on conference calls (not opened by us) may settle it. Check there first.`
NEW: `so the literature on conference calls (not opened by us) may settle it. Williams (section 3) points to Kleitman and Shearer, Further Gossip Problems, Discrete Math. 30 (1980) 151-156, for calls between k people. Check there first.`

FIX 6, RESULT.md, annealing line: no annealing program for those runs is in the folder, so the claim cannot be rerun.
OLD: `- Annealing, evidence only: about 2600 instances plus m = 2g-3 runs up to n = 46; greedy never beaten.`
NEW: `- Annealing, evidence only, program not kept: about 2600 instances plus m = 2g-3 runs up to n = 46; greedy never beaten.`

## 3. Own programs (written before opening theirs; all from sets of items, no call graphs)
- bf.cpp: all schedules, states = multiset of knowledge sets up to renaming items. 46 pairs (n,k): k=2 n=7..10; k=3 n=9..14; k=4 n=5..16; k=5 n=6,7,9..17; k=6 n=7,10..13,15..18; k=7 n=13,14,16,18; plus (5,2), (6,2), (4,3), (7,3), (8,3) up to 2g-1.
  Every m up to 2g-2, except three pairs stopped by the state limit: (10,2) after m=12, (13,3) and (14,3) after m=8. In every row: maximum = every greedy total = closed form whenever completion is impossible.
  At J = 0 and J = 1 with all called the smallest positive deficit was exactly r^2 and r^2+2rq in every case where all can be called. With somebody uncalled it was never below D_g. 2g-2 completes exactly when g >= r+2. 2g-3 never completed. 2g-1 always completed (10 pairs tried).
- lem.py (1560 rounds, k = 2..7, n <= 26): Lemma 5 with its exact substitution (9685 removals, 5689 with a=1,b=s, 5431 with the substitute already present), including sizes, knowledge, path relations and loss; Lemmas 6, 7, 8 (147 runs with s_t, e_t >= 1 at one call), (2), (6), (7), Lemma 9, (8), 487 schedules in Case II. No failure. Of the schedules tested for sections 4 and 5, 984 had D = D_g.
- ann.cpp: 96,536 annealing runs, k = 3..7, n near k^2 (all k) and near k^3 (k = 3, 4 only; n <= 67), J = 0..4, from random, truncated product and grid schedules and collect-and-spread starts. Greedy never beaten, reached in 87,355 runs.
  Note: the first version of ann.cpp printed "BEATS" lines, all at n = k^2+1. That was my bug: person numbers >= n, with totals above n^2. After the fix, with a validity check on every schedule and a sanitizer run, there were none.

## 4. Their programs, with planted errors
All seven compiled or ran clean in a scratch copy (exhaust and exhaust_gap for 6 parameter pairs each, check_gap for 6 triples, not every run RESULT.md lists). Planted errors were caught in all seven: wrong step in the closed form (exhaust, check_definition), D_g+1 at J = 1 (exhaust_gap), greedy not maximising (check_gap),
no substitute after b (check_budget), random substitute (check_main), Lemma 9 bound lowered by 1, tree degree q+1, blanks not refilled, and wrong matrix (check_steps45). One mild plant was missed: not refilling blanks of row 1 only in the completion test of check_steps45, where random filling hides it.

## 5. Claims against proof
Besides the fixes, RESULT.md claims nothing that proof.md does not give. On the least number of calls the text is careful: it leaves 2g-3 open outside g <= k+r+1 or 2r >= k+1, and both of these ranges are proved.
Shorter proof: none found for Theorem 2. The section 3 process alone cannot do it, because delta(b-q-2) is negative when 2r <= q+1. Theorem 3 gets a little shorter with E1.
EXTENSION.md (unreviewed): E1 no side conditions at 2g-2; E2 equality at 2g-2 (r people miss the same r items; brute force agreed on 13 pairs (n,k)); E3 calls of at most k people (brute force agreed on 15 pairs).

## 6. Lean
Start with section 4 for "all called", J = 0: Lemma 1, (6), (7), Lemma 9 and the second half of Theorem 3. It is short, needs only reachability on ordered calls and counting, and gives a complete theorem (the gap r^2). Then Lemma 10 at J = 0 and the greedy closed form (Lemma 3), which finishes the conjecture at m = 2g-2, apart from the construction, which is only
needed for the exact completion rule. After that Lemmas 6 and 7 (double counting) and the arithmetic (1) to (4) (nlinarith with case splits). Lemma 5 is the main piece of work: state it as "a token set grows" for arbitrary tokens, so that knowledge and path relations come from one induction. Then Lemma 8 and 3.3. Leave Theorem 2 for last; within it, Case II is arithmetic on top of
Lemma 9 and the process, and the descent in Case I needs the two trees and is best done as induction on the size of the pair of subtrees.

## Not checked
Journal version; the Lean file itself (we have only its README); novelty (separate agent); the least-calls literature; the runs in RESULT.md that I did not repeat; k^3 for k >= 5.
No request was refused.
