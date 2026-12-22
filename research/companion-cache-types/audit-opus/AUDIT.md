SOUND

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Referee: Claude (Opus), 22 December 2026. No error found in the theorem, its unequal-capacity extension, the potential section or the Lean files. No fix is required. Two optional edits are below.

## 1. Model, against the source

Source: author copy calcache.pdf, read in full where it concerns companion paging.

* p. 12, §4: "it would be interesting to extend our methods to show a tight lower bound of 2n + 1 (if this is indeed the true bound) for n + 1 types , κ = 1 and a companion cache of size n (no bypassing, no rearranging)." The quotation and page are right.
* p. 4, §1.2: "a new lower bound of 4.35 for n = 2 and three types. The old lower bound was 3 and the upper bound is 6 [4]." p. 11, §3.2 repeats 4.35. Right.
* **Cost**: p. 1, "the total number of page faults". Each fault loads one page into one slot, so per fault and per slot written agree.
* **Offline rules**: §3 compares with "offline algorithms" that sit in the same placements (8 for n=1, 24 for n=2) and pay for each eviction, so offline has the same restrictions. If offline alone could rearrange freely, the ratio would still be 2n+1. The upper proof uses only that an eviction needs a load, and the lower bound can only get stronger.
* **Start**: the paper fixes an arbitrary initial state "without loss of generality". Starting empty changes only the additive constant.
* **Pages**: the paper's sequences use pages 0,...,2n+1, two per type. The author's lower bound uses exactly those. The upper bound allows any number.

## 2. Lower bound (proof.md §§2-3)

Checked by hand.

* A type absent from the n shared labels exists. The chosen page is not in the online cache, including when slots are empty, since labels of filled slots are true and empty slots hold nothing.
* All K paths hold the request. A main slot of type i has a hole different from p by choice, other main slots have a hole of another type, and shared slots have a hole of a type other than i.
* Only the path of the overwritten slot changes, by one write, in both cases. In the shared case the request type has a page in shared storage because the hole type differs from it. Requiring only the *type* of a shared hole is what makes this work.
* A policy that always overwrites the same slot charges one path only. The other paths are then constant and cost at most K. This is consistent.
* A type with no other page online causes no trouble, since the virtual caches do not depend on the online contents beyond the labels.
* Lazy following: a real miss repairs one disagreeing slot and a virtual write creates at most one. The start costs at most K. The load is legal and creates no duplicate.
* The total is OPT <= K + T/K, which excludes every r < K.

## 3. Upper bound (§4)

* Every type with a shared mark has its main slot marked, because the main slot is tried first and marks last until the reset.
* At a blockage the n+|S| marked pages and the request need n+|S|+1 places. Only n+|S| slots accept those types, in any arrangement.
* Offline held each marked page just after its marking request, so one was evicted after that and no later than the trigger. The charging intervals are open at the first miss of a phase and closed at the first miss of the next, so they are disjoint. A trigger that is an offline hit causes no gap.
* The bound K OPT + K follows.

## 4. Unequal capacities (§5)

Correct with the stated hypotheses. The selective reset keeps the invariant, since every type with a shared mark is in S. One overwrite removes one page, and a page erased twice was marked again after the first reset, so no fault is charged twice.

* **Fewer pages than k_i+1**: the theorem survives if the maximum runs only over types with enough pages and there are at least n+1 of them.
* **Fewer than n+1 types**: the upper bound survives. Equality is not automatic, see [the extension](../bypassing.md). The author does not claim it.

## 5. Lean

Rebuilt from a copy without its object files, Lean 4.33.1. No sorry, no added axiom, no native_decide. I printed the final statements and axioms separately: propext, Classical.choice, Quot.sound.

* `necessary`: for every n, every deterministic policy with arbitrary memory, any page alphabet with two names, and naturals u, v, z, if v*cost <= u*d+z against every legal offline run, then (2n+1)v <= u.
* `attainable`: the marking policy satisfies cost <= (2n+1)d + (2n+1) against every legal run.
* `Run` and `play` have the right rules: start empty, free hits, one unit per miss, forced load into a compatible slot, no movement.

Together these are the exact competitive ratio for rational factors. The step to real factors, unequal capacities and §6 are on paper only, and faithfulness.md and RESULT.md say so. faithfulness.md is honest.

## 6. Consistency with known bounds

Mendel and Seiden, Table 1 (p. 3), gives n+1 to 2n+2 for κ=1 with neither bypassing nor reorganization. At n=2 that is 3 to 6, as in the paper. 2n+1 lies inside. n=1 gives 3, the known tight value.

## 7. My own computations (none use the author's code)

* `sim.py`: the slot-path adversary with explicit physical caches, seven capacity vectors up to n=5, four policies (including one that always writes the main slot, one that always writes a single shared slot, and one that fills empty slots first), 400 steps, every invariant asserted at every step. Bounds compared with an exact offline optimum for small cases.
* `sim.py`, `reorg.py`: marking against exact optima on random sequences, with offline as stated and with free rearrangement. Resets never exceeded OPT and the cost bound never failed.
* `few3.cpp`: my own game graph gives exactly 5 as forced ratio at n=2 with three types (3,018,339 states, fewer symmetries removed than the author), and 3 at n=1.
* `game.py`, `pot.py`: the two-increment potential formula of §6 agrees with the least potential at n=1 on all 896 states, for all ratios p/q up to 3 with q <= 8.
* The author's exploratory program, generator, checker and mutation tests rerun in a copy. The certificate is reproduced byte for byte.

## Optional edits

1. RESULT.md, second paragraph, add after "§1.2 reports 6 as the upper bound.": "For general n the published bounds were n+1 and 2n+2 ([Mendel and Seiden, Table 1](https://arxiv.org/pdf/cs/0406036#page=3), citing Brehob et al.)."
2. The working file on further questions, end of the paragraph beginning "Evidence comes from": "With fewer than n+1 types the criterion can already fail for a fixed page set: a referee computation at n=2, dedicated capacities (2,1) and three pages of each type found that always requesting the missing page forces less than 5."

## Not checked

Priority beyond the three papers opened (web-search budget exhausted). The full text of Brehob et al., seen only through the two later papers. The §6 potential formula by my own code for n >= 2; I read its proof and reran the author's checker at n=2.
