# Local antimagic chromatic number of 2r((2s+1)P₂ ∨ O_m) — independent confirmation and two general families

**Source.** G.-C. Lau and W. C. Shiu, "On local antimagic chromatic number of the join of two special families of graphs — II", arXiv:2410.17674; published in Utilitas Math. 124 (2025) 189–206. **Conjecture 4.1**: for r, s ≥ 1 and m ≥ 2, χ_la(2r((2s+1)P₂ ∨ O_m)) = 3.

**Result: the conjecture is false.**
- **Independent Lean confirmation of Kang’s counterexample.** 2(3P₂ ∨ O₂), with 16 vertices and 30 edges, has no local antimagic labelling with at most 3 distinct vertex sums (`lean/Counterexample.lean`; axioms `propext`, `Classical.choice`, `Quot.sound` only). An explicit labelling with 4 sums exists (`lab/`), so **χ_la(2(3P₂ ∨ O₂)) = 4**.
- **Human proofs of infinite families** (REPORT.md §3):
  - **Theorem B:** for a even, b odd and m = b, the graph a(bP₂ ∨ O_b) has no 3-colouring. So the conjecture fails for **every** r, s at m = 2s+1.
  - **Theorem C plus a corollary:** for a = 2, the conjecture fails for every s ≥ 1 and every 2 ≤ m ≤ 2s+1.
- **Computer evidence only:** further failures at (a,b,m) = (4,3,2), (6,3,2), (8,3,2), (4,5,4); explicit 3-colourings (where the conjecture does hold) for several m > b. The guess that χ_la = 3 exactly when m > b remains open.

**Prior work (audited 19 December 2026).**

**Update (20 December 2026): partial classification.** For a even and b ≥ 3 odd, χ_la(a(bP₂ ∨ O_m)) is always 3 or 4, and it is 4 outside an explicit candidate set. This also refutes our own earlier guess that the value is 3 iff m > b. Two referee audits (one SOUND, one SOUND WITH GAPS); the long constructions are generator-backed. See [grind2/RESULT.md](grind2/RESULT.md).


**Counterexample.** Our result is an independent confirmation; priority belongs to [Myeongjin Kang, 4 November 2026, MathDB 2611.00049](https://mathdb.com/abs/2611.00049). For r = s = 1 and m = 2, [Kang’s manuscript](https://mathdb.com/pdf/2611.00049v1) excludes at most three weights and exhibits a four-weight labelling. It reports a Lean certificate for the disproof. The [problem page](https://mathdb.com/p/365453/the-local-antimagic-chromatic-number-conjecture-for-joins-of) marks the 7 November submission unverified.

**General families.** The audit found no earlier proof of our results for all r,s ≥ 1 with m = 2s+1, or for r = 1 throughout 2 ≤ m ≤ 2s+1.

**Checks.** My own clean Lean rebuild took 96 s. An independent adversarial referee (`audit/AUDIT.md`) checked faithfulness against the published version and the human proofs line by line, and wrote its own checker and its own CP-SAT model; its verdict is **SOUND**. The initial literature search missed Kang’s disproof.

**Status:** unpublished and not peer reviewed; no human mathematician has checked the argument line by line.

**Re-run.** `cd $FC && lake env lean <this folder>/lean/Counterexample.lean` (FC = any Lean 4.33.1 + Mathlib project). `python3 code/check.py lab/k4_2_3_2.json` verifies the 4-labelling.
