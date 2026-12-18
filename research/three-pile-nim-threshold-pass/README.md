# Three-pile Nim with a pass allowed while the total is at least m = 4k (Miyadera–Manabe, Conjecture 1)

**Status: rediscovery.** Conjecture 1 is proved here and the proof is **kernel-checked in Lean**, but the conjecture had already been proved and formalised by someone else before this work. This is an independent second proof.

## Source

- R. Miyadera, H. Manabe, *Restricted Nim with a Pass*, Integers 23 (2023) #G3, Definition 4.1 and Conjecture 1 (p. 15). The conjecture is in the journal version only, not in [arXiv:2205.11851](https://arxiv.org/abs/2205.11851) v1.
- **Prior solution:** `LuminaBench/solved-conjectures` on GitHub, `solves/threshold-nim-pass` (committed 2026-12-02), "Losing positions in three-pile Nim with a threshold pass": a Lean 4.33.1 proof of the same conjecture with axioms propext / Classical.choice / Quot.sound. Credit for the first proof goes there.

## Theorem

For m = 4k (k ≥ 0) the P-positions of three-pile Nim with one pass, allowed only while x + y + z ≥ m, are

    {(x,y,z,0) : x⊕y⊕z = 0} ∪ {(x,y,z,1) : x+y+z < m, x⊕y⊕z = 0} ∪ {(x,y,z,1) : x+y+z ≥ m, x⊕y⊕z = 1}.

## Verification

- `PassNim.lean`: Lean 4 v4.33.1 + Mathlib, main theorem `PassNim.conjecture1`. No `sorry`, no `native_decide`, no new axioms. Re-checked for this release:

      'PassNim.conjecture1' depends on axioms: [propext, Classical.choice, Quot.sound]
      'PassNim.conjecture1'' depends on axioms: [propext, Classical.choice, Quot.sound]
      'PassNim.outcome_of_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]

- `faithfulness.md` compares the paper's text with the Lean definitions.
- Paper-only extras (`proof.md` §4, with brute force outside Lean): for **two** piles the same formula holds exactly for m ≡ 0, 3 (mod 4); for three piles it fails for odd m and for m ≡ 2 (mod 4), while m ≡ 3 (mod 4) shows only 1–5 mismatches in range and is open here; for four or more piles it fails (example: four piles, m = 4, (1,1,1,2) with the pass is a P-position with nim-sum 3). Whether the prior solution covers the two-pile case was not checked.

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
