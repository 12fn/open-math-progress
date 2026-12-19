# Local antimagic chromatic number of 2r((2s+1)P₂ ∨ O_m): Lau–Shiu Conjecture 4.1 is false

**Source.** G.-C. Lau and W. C. Shiu, "On local antimagic chromatic number of the join of two special families of graphs — II", arXiv:2410.17674; published in Utilitas Math. 124 (2025) 189–206. **Conjecture 4.1**: for r, s ≥ 1 and m ≥ 2, χ_la(2r((2s+1)P₂ ∨ O_m)) = 3.

**Result: the conjecture is false.**
- **Lean-checked counterexample.** 2(3P₂ ∨ O₂), with 16 vertices and 30 edges, has no local antimagic labelling with at most 3 distinct vertex sums (`lean/Counterexample.lean`; axioms `propext`, `Classical.choice`, `Quot.sound` only). An explicit labelling with 4 sums exists (`lab/`), so **χ_la(2(3P₂ ∨ O₂)) = 4**.
- **Human proofs of infinite families** (REPORT.md §3):
  - **Theorem B:** for a even, b odd and m = b, the graph a(bP₂ ∨ O_b) has no 3-colouring. So the conjecture fails for **every** r, s at m = 2s+1.
  - **Theorem C plus a corollary:** for a = 2, the conjecture fails for every s ≥ 1 and every 2 ≤ m ≤ 2s+1.
- **Computer evidence only:** further failures at (a,b,m) = (4,3,2), (6,3,2), (8,3,2), (4,5,4); explicit 3-colourings (where the conjecture does hold) for several m > b. The guess that χ_la = 3 exactly when m > b remains open.

**Checks.** My own clean Lean rebuild took 96 s. An independent adversarial referee (`audit/AUDIT.md`) checked faithfulness against the published version and the human proofs line by line, and wrote its own checker and its own CP-SAT model; its verdict is **SOUND**. A literature search (arXiv, zbMATH, the papers citing Lau–Shiu, and GitHub) found no prior disproof.

**Status:** unpublished and not peer reviewed; no human mathematician has checked the argument line by line.

**Re-run.** `cd $FC && lake env lean <this folder>/lean/Counterexample.lean` (FC = any Lean 4.33.1 + Mathlib project). `python3 code/check.py lab/k4_2_3_2.json` verifies the 4-labelling.
