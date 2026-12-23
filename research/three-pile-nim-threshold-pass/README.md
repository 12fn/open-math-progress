# Three-pile Nim with a pass allowed while the total is at least m = 4k (Miyadera–Manabe, Conjecture 1)

**Status: rediscovery for k > 0.** We give an independent kernel-checked Lean proof. Our k = 0 case allows a pass even on the empty board.

**Prior work (audited 19 December 2026).** For [Miyadera–Manabe, Definition 4.1 and Conjecture 1 (2023)](https://math.colgate.edu/~integers/xg3/xg3.pdf#page=15), [Luke Michael Ayre, LuminaBench, 2 December 2026](https://github.com/LuminaBench/solved-conjectures/blob/main/solves/threshold-nim-pass/paper.pdf) proved the full losing set for [positive k in Lean](https://github.com/LuminaBench/solved-conjectures/blob/main/solves/threshold-nim-pass/Proof.lean#L111-L117). The losing xor is 1 exactly when the pass is unused and the total is at least 4k, and 0 otherwise. The [verification transcript](https://github.com/LuminaBench/solved-conjectures/blob/main/solves/threshold-nim-pass/verification.txt) reports the axiom check and 164,616 enumerated states.

Ayre’s theorem excludes zero. If taking the last stone ends play, (0,0,0,1) is losing, contradicting the displayed formula at k = 0. Under our rule the unused pass at threshold zero is a heap of size one, so [Bouton’s theorem](https://webdocs.cs.ualberta.ca/~hayward/cgt/asn/bouton1901.pdf) gives the formula immediately.

## Source

- R. Miyadera, H. Manabe, *Restricted Nim with a Pass*, Integers 23 (2023) #G3, Definition 4.1 and Conjecture 1 (p. 15). The conjecture is in the journal version only, not in [arXiv:2205.11851](https://arxiv.org/abs/2205.11851) v1.

## Theorem

For m = 4k (k ≥ 0) the P-positions of three-pile Nim with one pass, allowed only while x + y + z ≥ m, are

    {(x,y,z,0) : x⊕y⊕z = 0} ∪ {(x,y,z,1) : x+y+z < m, x⊕y⊕z = 0} ∪ {(x,y,z,1) : x+y+z ≥ m, x⊕y⊕z = 1}.

## Verification

- `PassNim.lean`: Lean 4 v4.33.1 + Mathlib, main theorem `PassNim.conjecture1`. No `sorry`, no `native_decide`, no new axioms. Re-checked for this release:

      'PassNim.conjecture1' depends on axioms: [propext, Classical.choice, Quot.sound]
      'PassNim.conjecture1'' depends on axioms: [propext, Classical.choice, Quot.sound]
      'PassNim.outcome_of_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]

- `faithfulness.md` compares the paper's text with the Lean definitions.
- Paper-only extras (`proof.md` §4, with brute force outside Lean): for **two** piles the same formula holds exactly for m ≡ 0, 3 (mod 4); for three piles it fails for odd m and for m ≡ 2 (mod 4), while m ≡ 3 (mod 4) shows only 1–5 mismatches in range and was left open here. That case is settled elsewhere: the study [nim-total-pass-threshold](https://github.com/richcfno1/formal-math-studies/tree/main/studies/nim-total-pass-threshold) (search record dated 20 December 2026) states, with a Lean proof that we have not rerun, that for three piles the formula holds exactly at the positive thresholds divisible by four, and classifies the positive thresholds for every number of piles; for four or more piles it fails (example: four piles, m = 4, (1,1,1,2) with the pass is a P-position with nim-sum 3). Whether the prior solution covers the two-pile case was not checked.

## Reproduce

    cd $FC   # a Formal Conjectures / Mathlib checkout pinned as in the top-level README
    PATH=$HOME/.elan/bin:$PATH lake env lean <repo>/research/three-pile-nim-threshold-pass/PassNim.lean

    python3 check_n.py 2 60 41   # piles, max pile size, max m
    python3 check_n.py 3 30 41
    python3 check_n.py 4 14 25
    python3 check_n.py 5 8 17

## Files

- `proof.md`: the proof and the remarks on other pile counts and thresholds.
- `PassNim.lean`: the Lean formalisation.
- `faithfulness.md`: paper text against the Lean definitions.
- `check_n.py`, `check_n2.out` … `check_n5.out`: brute-force checks for 2–5 piles.
