# Verified math results — December 2026

Three published problems in combinatorics and combinatorial game theory, settled or substantially advanced, with Lean 4 kernel checks wherever they fit.

**Author:** Finnegan Norris, independent researcher. AI disclosure: the proofs, certificates, Lean formalisations and cross-checks were produced by AI agents (Anthropic Claude models), directed and checked by the author. Independent agent referees and blind re-computations were used throughout. Write-ups for journal submission are in preparation.

## Highlights

| Problem | Result | How it is verified |
|---|---|---|
| **Mehiri's four conjectures on the parity-constrained four-peg Tower of Hanoi** (E.-M. Mehiri, arXiv:2510.22361; *Theor. Comput. Sci.* 1088 (2026) 116283) | **All four settled for every n.** Conjectures 1, 2 and 3 are true. Conjecture 4 is false as stated at n = 2, 4; the corrected form is proved for all n. | Conj. 1, 2, 3: **Lean 4, kernel-checked for all n** (`mehiri-parity-hanoi/lean`, `lean2`). Conj. 4: computer-assisted proof (exact certificate plus two paper lemmas), independently refereed; Lean formalisation in progress. |
| **Cup stacking on complete binary trees** (Conjecture 30 of Fay–Hurlbert–Tennant, *Discrete Math.* 347 (2024), arXiv:2310.06192; Veselovac, Osijek 2022) | **Proved: every vertex of T_h is a solvable target for every h ≥ 4** (Veselovac’s form). The printed range “h ≥ 1” fails exactly at h = 2, 3. | Computer-assisted (`cup-stacking-binary-trees/grind3`): replayed solutions for all depths of T_4–T_20, a uniform construction for large weights with a paper proof, exact checkers with mutation tests; two independent automated referee audits, both SOUND. Root case: **Lean 4, kernel-checked for all h** (`cup-stacking-binary-trees/lean`). |
| **Pyramid Nim** (Curran–Gray–Locke–Low, *INTEGERS* 22 (2022) #G2) | **All three conjectures are false.** Gr(T_14) = 13 (not 14), Gr(M_14(13,10)) = 15 (Conj. 3 says 11), Gr(T_14^2) = 10 (Conj. 1 says 12), and Gr(M_21(8,8)) = 4 (Conj. 2 says 1). | n = 14: **Lean 4, kernel-checked** over the full table of 9,694,845 positions (`pyramid-nim/lean`). n = 21: three independently written solvers agree (91.5 billion positions); not formalised. |

## What "kernel-checked" means here

- Every Lean theorem cited above depends only on the axioms `propext`, `Classical.choice` and `Quot.sound` (`#print axioms` output is in each STATUS file).
- No `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` or `extern` is used.
- Large finite verifications use `decide +kernel`.
- Data generators are untrusted; the kernel checks every entry.
- Definitions follow the source papers; each development has a faithfulness note.

## Layout

- `mehiri-parity-hanoi/` — proofs (`proof.md`, `conj4/`, `U/`), extraction certificate (`extract/`), referee report (`Uaudit/`), Lean (`lean/`: Conj. 1, 3; `lean2/`: Conj. 2).
- `cup-stacking-binary-trees/` — `proof.md`, checkers, `allv2/` (all vertices up to h = 14 and depth ≤ 14), `grind3/` (full conjecture, with both referee audits), `lean/` (root case).
- `pyramid-nim/` — `lean/` (n = 14 disproofs), `verify/` (blind solver, certificate, report), `conjecture2/` (n = 21 disproof of Conj. 2, two further solvers).

## Rebuilding

Lean builds need Lean 4.33.1 and a Mathlib project. Set `FC` to a directory where `lake env lean` works, then run the `build.sh`, `check_all.sh` or `lc.sh` in each `lean*/` folder. Each STATUS or README gives the exact command, runtime and memory. The Pyramid Nim checks need about 21 GB of RAM; the Conjecture 2 build for Mehiri takes about 45 minutes with 4 parallel jobs.
