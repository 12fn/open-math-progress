# DONE — the maximum distance is 23

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026): CONFIRMED.** On our second machine an independent agent rebuilt all 15 Lean modules from clean. `Nine.exact_bounds` and `Nine.no_29_4_24` use only propext, Classical.choice and Quot.sound. It read the statements: a four-dimensional submodule over any field with 9 elements, exact minimum weight, no extra hypotheses. `verify.sh` passes, including its six corruption tests. Mathematics only; prior work not re-audited.



> **Prior work and verification (audited 20 December 2026).** [Kumegawa–Okazaki–Maruta (2017), Appendix Table 2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i1p50/pdf/#page=24) lists 29 ≤ n₉(4,24) ≤ 30, and codetables.de shows the matching one-unit gap. We found no earlier exclusion; a public scan covered the cell without settling it. An independent [Opus referee](audit-opus/AUDIT.md) checked the polynomial and five-good-point argument line by line, re-ran the planar exhaustion with its own code (0 solutions in about 10¹⁰ nodes), checked the [30,4,24] generator, and rebuilt all 15 Lean modules (standard axioms). Linear codes only. Unpublished; no human mathematician has checked it.

**No linear [29,4,24] code over GF(9) exists.** In fact every linear code of dimension four and length 29 over this field has minimum distance at most 23. The exact answers are
```math
d_9(29,4)=23,\qquad n_9(4,24)=30.
```

## Source and scope

Item 4 of the shortlist (unpublished note) asks “Is there a [29,4,24] code over GF(9)?” Its cited paper is a journal article. No arXiv ID for this item appears in the material supplied. I read [Kumegawa, Okazaki and Maruta (2017), Appendix Table 2, p. 24](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i1p50/pdf/#page=24). Under the headings “d g n” the exact entry is **“24 29 0-1”**. Page 3 defines the range as offsets from the Griesmer length. This settles that row at its upper endpoint. [Grassl's corresponding entry](https://www.codetables.de/BKLC/BKLC.php?q=9&n=29&k=4) reads “lower bound: 23 upper bound: 24” and is settled at its lower endpoint.

Only linear codes are addressed. The independent computation also proves that every 28-point set in PG(2,9) meeting each line at most four times is a unital. No assertion about equivalence classes of unitals is needed.

## Proof and trust

* [Paper proof](proof.md), Sections 1–5. The exclusion follows by counting and polynomial arguments over the order-nine field. There is no search assumption in this proof.
* [Section 6](proof.md#6-attainment) gives the [generator matrix](cert/generator.txt). Independent integer arithmetic and a Lean kernel computation verify attainment. The construction comes from Grassl's listed quasi-cyclic code.
* [Second exclusion](proof.md#7-independent-exhaustive-route), [certificate](cert/plane.txt) and [replay specification](CHECKS.md). A point-subset search produced the certificate. A separately written verifier reconstructs the field and incidences, verifies the entire case cover and uses line counters to check all terminal obstructions. The two routes share the elementary projection and counting setup.
* **Full Lean proof of the two equalities and the exclusion.** [Exact.lean](lean/Exact.lean) proves `Nine.exact_bounds` and `Nine.no_29_4_24` for every field of cardinality nine. [Codes.lean](lean/Codes.lean) defines the code directly as a submodule with exact minimum nonzero weight. [Faithfulness notes](lean/faithfulness.md) map the definitions and argument to the paper. Only `propext`, `Classical.choice` and `Quot.sound` appear in the dependency reports. There is no planar premise or dependence on a search for the main Lean result.
* **Trust boundary.** The exact code result is kernel checked, subject to the Lean toolchain, Mathlib and the stated axioms, with a separate human-readable argument. Only the stronger assertion about *all* 28-point sets relies on the external Python and C++ search verification. I have no unresolved case for either code equality.

## Reproduction

From this directory, with Bash, Python 3 and g++ supporting C++17, run

```sh
./verify.sh
./regenerate.sh
FC=~/lean/formal-conjectures ./lean/check.sh
```

The first command checks both certificates and requires rejection of all six corruptions. The second independently regenerates the files into a temporary directory and compares them byte for byte. The third requires the specified Lean 4.33.1 toolchain and prebuilt Mathlib. It rebuilds all local modules and additionally tests a damaged copy of the Lean matrix. See [verification log](checks.log) and [Lean log](lean/checks.log).

[Prior-work audit](PRIOR.md) records what was found and where access was limited. I found no earlier settlement. This is not a priority guarantee. The scout directory supplied here contained only three Markdown files. Neither its claimed search count nor its missing programs or logs are assumptions.
