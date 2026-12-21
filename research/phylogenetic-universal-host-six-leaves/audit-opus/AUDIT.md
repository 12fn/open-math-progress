# Adversarial audit: n(6) = 19 (phylo-universal-host-6)

Auditor: Opus (referee pass), 2026-12-20. Independent code: `audit-opus/mine/ref.cpp` (written from scratch; shares no code with the submission). Logs are in `audit-opus/mine/*.log` and `audit-opus/their_verify.log`.

## Verdict: **SOUND**

The threshold n(6) = 19 holds. I checked the lower bound exhaustively with my own code. I checked the upper bound by hand, line by line, and it is correct. Adversarial search also backs it up: random-restart SPR plus leaf-swap search found avoiders for 16 of 16 sampled non-universal 19-leaf shapes within 3k iterations. It found none for the host or the 7 other starred shapes in about 350k iterations each. The "8 of 5,098" classification is consistent with everything I ran, but I did not independently prove the 8 positives (see G2).

## 1. Definition (what is actually claimed)

The statement in README.md is, for the label set L with |L| = n:

> exists T in B(L) such that for all U in B(L) there exists X subset of L with |X| = 6 and T|_X = U|_X (label-preserving isomorphism of restrictions, i.e. minimal spanning subtree with degree-2 vertices suppressed).

* **Host** = the fixed tree T. **Opponent** = any labelled tree U on the same labels. **Avoid** = no 6-set on which the two induced (homeomorphic) restrictions coincide, i.e. MAST(T,U) < 6. **Universal** = no opponent avoids T.
* It is **labelled** agreement on a **common 6-set** (induced/homeomorphic restriction, not just "displays some 6-leaf shape"). The quantifier is a selected host against every opponent, which is a different problem from Markin's worst-pair problem. The 6-set may depend on U.
* This matches the scout's reading of Habib et al. (Conclusions, p. 19) and the Vu-Le Formal Phylogenetics package (n(5) = 11, 18 <= n(6) <= 131) that this work extends. **Caveat:** I had no network access, so I could not re-read the BMC paper myself. The definition check is against the quotes in README.md, scout/SHORTLIST.md and scout/NOVELTY.md, plus consistency with the prior package's bounds.
* The code implements exactly this. Both `check.py` and my checker test equality of all 15 quartet topologies on each 6-set, which is equivalent to equal restrictions for binary trees. They test labelled trees on a shared label set, with host labels assigned a.. in reading order. The upper-bound proof's two "agreement" mechanisms (three cherries at a vertex; two rooted triples across an edge cut) each give a genuine common labelled 6-leaf restriction.

## 2. Independent computation

| Check | Result |
|---|---|
| Unrooted binary shapes by leaf insertion + canonical form (my enumerator, not centroid-based) | n=6: **2**, n=18: **2,410**, n=19: **5,098**. This is A000672 (1,1,2,2,4,6,11,18,37,66,135,265,552,1132,2410,5098 for n=4..19). |
| `pairs18.txt`, all 2,410 lines: parse, validate binary, distinct labels a..r, host shape canonicalised and matched to my enumeration, no duplicates, then **all C(18,6)=18,564 six-sets** tested for agreement | 2410/2410 avoiders verified, 0 bad, 0 shapes missing |
| `class19.txt`, all 5,098 lines, same tests with C(19,6)=27,132 six-sets | 5,090 avoiders verified, 8 starred, 0 bad, 0 shapes missing |
| Positive control: host19 vs. its own labelled copy | correctly flagged AGREES (the checker is not vacuous) |
| Adversarial search (random labelled start; SPR + leaf swaps; minimises the number of agreeing 6-sets), 25 s per shape | Calibration: 16/16 sampled unstarred 19-shapes reached 0 (avoider found) in 203–2,881 iterations. host19 and all 8 starred shapes: **no avoider** after about 350k iterations and 60+ restarts each, with best 1–3 agreeing 6-sets |
| Their `./verify` (run in `audit-opus/repl` copy) | all OK. Mutation suite rejects identical opponent, duplicate shape, bad label, incomplete mass, uncovered count matrix and false positive. EXIT 0 |

The 18-leaf lower bound is therefore verified **exhaustively** (not on a sample) with independent code. Monotonicity (Section 2 of proof.md: attach leaves to a smaller host and restrict any opponent back) is correct, so no host on fewer than 19 leaves exists.

## 3. Upper bound proof (proof.md Section 1): checked, correct

I walked every step:

* **Two-colour lemma.** Correct. With at least 5 coloured leaves one colour has at least 3, and the case split at the first fork of the coloured restriction is exhaustive.
* **Centroid.** On 19 leaves a vertex with all branches of at most 9 leaves exists. Row sizes are 6, 6, 7 and column sums are at most 9, so every row has an entry of at least 2 by pigeonhole.
* **Confinement.** Two rows confined to one column C each put at least 4 there. That leaves at most 1 of the third row in C, so the third row's daughters keep at least 2 each and at least 5 in total outside C. Two applications of the lemma across the cut (host edge to row k, opponent edge to C) give two common rooted triples, so the 6 labels agree.
* **Hall.** Since no row is empty and there is no confined pair, the only remaining obstruction is a column S with no large entry. Then |S| <= 3 and |A|, |B| >= 19 - 3 - 9 = 7.
* **"All A, B entries large".** If row i has at most 1 in A, the confinement step forces the others to have at least 2 each in A, at least 6 in total. The lemma then applies on both sides. Correct.
* **Choice of i.** If the first choice fails in A, the other rows have exactly 2 in A and at least 3 in B. Some other row meets S, since otherwise B would have at least 4+4+2 = 10 > 9. Switching to it gives at least 3+2 in A and at least 2+3 in B. Correct.
* **Final cut.** The triple b1 b2 | s is common: in the host it is given by the daughters of row i, and in the opponent the side away from A first splits B from S. The lemma applies on the other side. Correct.

This is a clean, complete hand proof that the stated 19-leaf family is universal. The family includes `host19.txt`, which I checked has branches 6/6/7 with forks (3,3), (3,3), (3,4). **The upper bound needs no computation.**

## 4. Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| G1 | README.md "Statement and attribution" | Low | I could not re-check the primary source wording offline. The definition is taken from the submission's and the scout's quotes, and it is consistent with the prior Vu-Le package. Before publication someone should eyeball Habib et al.'s definition of n(k) once more, in particular the labelled common-restriction quantifier. |
| G2 | proof.md Section 4, `positive.cpp`, "exactly 8 of 5,098" | Low (supplementary) | Universality of the 7 starred shapes outside the Section 1 family rests only on the flag/`dead` recurrence in `positive.cpp`. I did not re-derive that recurrence's exclusions independently. I only ran it (passes) and ran adversarial search, which found no avoiders. My search *supports* but does not *prove* those 7. The 5,090 negatives are exhaustively verified. The threshold does not depend on this. Publish "8 of 5,098" as computer-checked by a single implementation, not as independently verified. |
| G3 | README.md "Trust level", lean/ | Info | I did not replay Lean (it needs the formal-conjectures checkout). It is not needed: the lower bound is reproduced by independent code, and the upper bound is a correct paper proof. The faithfulness note honestly states the scope (representations only, not a graph-theoretic minimum). |
| G4 | README.md | Info | "One concrete universal host" is fine, but the proof shows the whole family (any shapes below the (3,3), (3,3), (3,4) forks) is universal. The 8 starred shapes include shapes outside that family, e.g. branches with forks (2,4) and (1,6). This is consistent, not a contradiction. |

No fake passes, weakened tests or curated subsets found. The certificates are full, the checker tests every 6-set, and the mutation tests are meaningful.

## Reproduce my checks

```
cd audit-opus/mine && g++ -std=c++17 -O2 -o ref ref.cpp
./ref enum 19
./ref pairs 18 ../../pairs18.txt
./ref pairs 19 ../../class19.txt
./ref search 19 hosts_pos.txt 25 7 ; ./ref search 19 hosts_neg.txt 25 11
```
(binaries and the repl copy were deleted after the audit)
