# Theorem 3 of arXiv:2102.11553v1 (preprint version) does not hold as stated: the 11-state seven-qubit UPB is locally distinguishable on every 2|5 cut

> **Journal version (added 20 December 2026).** The published version no longer makes the preprint's claim, so this page corrects the preprint, not the journal theorem. The paper was published, revised, as Yize Sun and Baoshan Wang, [*The construction and weakly local indistinguishability of multiqubit unextendible product bases*](https://doi.org/10.1007/s11128-024-04379-w), Quantum Information Processing 23, 191 (2024), using the same 11 states. The journal version weakens the claim to **weak** local indistinguishability, which as used in its open [supplement](https://static-content.springer.com/esm/art%3A10.1007%2Fs11128-024-04379-w/MediaObjects/11128_2024_4379_MOESM1_ESM.pdf) means the set cannot be split into two disjoint subsets orthogonal on one side. **Our result does not contradict that weaker claim.** No such split exists on any 2|5 cut, and our protocol works without one. It shows that weak local indistinguishability is strictly weaker than LOCC indistinguishability here. Some of the supplement's Appendix G wording still argues at the ordinary-LOCC level and repeats the preprint's step (pp. 23–24). Its closing argument (p. 29) treats the 3|4 cuts as locally indistinguishable (the paragraph's wording also contains an apparent doubled "not"). Our 4→3 protocols conflict with that reading. This is pending the main text's definitions; we do not call it an error in the published paper. We have not read the paywalled main text (Definitions 8 and 10, Theorem 11), so this comparison is provisional. Notes: [audit-journal/JOURNAL.md](audit-journal/JOURNAL.md).


**Summary (20 December 2026).** [Sun and Chen, arXiv:2102.11553](https://arxiv.org/abs/2102.11553), Theorem 3, state that the 11 product states of their 11 × 7 UOM, Eq. (3), are locally indistinguishable when split as two qubits versus five. Their proofs use only the orthogonality pattern, so the theorem applies to every faithful realization. **Theorem 3 does not hold as stated** in the arXiv preprint (v1, the only arXiv version; the journal version has not been checked). For an explicit faithful realization, which we checked exactly for orthogonality and unextendibility, the five-qubit block can perfectly distinguish the states by one-way LOCC on all 21 two-versus-five cuts. That includes the cut {6,7} worked in the paper's Lemma 4. The same holds on all 35 three-versus-four cuts, and generically: in 13 of 30 random faithful realizations every 2|5 cut works. The gap is in Appendix B, immediately after (B1), with the same step repeated in Lemma 4: local reducibility is taken to imply a split into two subsets that are orthogonal on one side. Our protocol's outcomes overlap on labels while keeping all states orthogonal. The authors' combinatorial lemma is itself correct but does not imply the conclusion. The reverse direction (two-qubit block sending) is impossible on every cut.

**Verification.** An [Opus referee](audit-opus/AUDIT.md) re-checked the realization, unextendibility and protocols with exact arithmetic. A separate [adjudication](audit-adjudication/VERDICT.md) transcribed Eq. (3) and Appendix B from the paper, rebuilt the 2|5 protocols with its own exact rational code, and located the flawed step. The answer to the paper's strong-nonlocality question follows almost immediately for every realization; the substantive content is the explicit one-way protocols and the counterexample to Theorem 3. **Not yet checked:** the journal version of the paper, and whether the weak-indistinguishability claims in [Sun and Wang, QIP 2024](https://link.springer.com/article/10.1007/s11128-024-04379-w) for a related construction are affected. **Second-machine check (20 December 2026):** an independent agent on our second machine worked from the paper's PDF and wrote its own checker before seeing ours. It used a different realization (random rational complex rays) and confirmed perfect one-way 5→2 distinguishability on all 21 two-versus-five cuts, by exact strict diagonal dominance of the five-qubit Gram matrices (smallest margin 0.129). It identified the same gap in Appendix B. A later second-machine check confirmed the 3|4 cuts too: for each of the 35, a faithful realization (differing between cuts) is distinguished by one message with the four-qubit side first, proved in exact arithmetic. It also confirmed that no 2|5 or 3|4 cut admits a disjoint split orthogonal on one side. The reverse-direction impossibility, our single realization on all 3|4 cuts, and the genericity claims were checked on one machine. Unpublished; no human expert has checked it. Corrections are welcome.

**Verdict — DONE for shortlist item 1.** One faithful realization of Sun and Chen's array admits perfect one-way LOCC on **all 35** three-versus-four splits. It uses the same rays for every split. Across each of the 63 nontrivial bipartitions, the larger block can send to the smaller, and the reverse one-way task is impossible for this realization.

## Question and scope

[Sun and Chen, arXiv:2102.11553v1, p. 3, paragraph after Theorem 3](https://arxiv.org/pdf/2102.11553#page=3) ask, in their words,

> an open problem is whether the product states of the 11 × 7 UOM in (3) have strong nonlocality in multipartite system.

The preceding sentence raises three qubits versus four, and the following one excludes single-qubit splits. The entries of (3) are symbolic orthonormal pairs, with no fixed angles supplied. I take shortlist item 1 (unpublished note) to ask whether **there exists** a faithful assignment and a three-versus-four split with perfect one-way discrimination. The answer is **yes**. Consequently, a universal assertion of strong nonlocality forced by (3) is **false**. No convention on partial elimination is needed for this counterexample.

The laboratories can jointly measure their own blocks, with one copy, no entanglement shared across the cut, local ancillas allowed, and ordinary POVMs. With the first assignment the sender reduces the input to a singleton or a pair whose receiver vectors are orthogonal. One label can occur in several messages.

| Further conclusion | Exact scope |
|---|---|
| Two versus five | The same assignment works on all 21 cuts. This contradicts Theorem 3 of the **preprint** read as an ordinary LOCC statement about all faithful realizations. |
| Message count | On $`1234\to567`$ exactly 18 distinct classical messages are necessary and sufficient for the first assignment. |
| Reverse direction | On a dense open set of faithful parameters of full measure, no smaller block can be the sender in a perfect one-way protocol on any cut. The first assignment lies inside an open set where precisely the larger-to-smaller directions work. |
| Dependence on rays | A second faithful assignment forbids both one-way directions on $`1234\mid567`$, also on an open neighborhood. |
| Arbitrary faithful rays | On $`2346\mid157`$ a local orthogonality-preserving projection always has a possible outcome eliminating at least seven labels and allowing the receiver to finish. Its other outcome may be inconclusive. |

**Limits.** I do not settle perfect two-way LOCC for the second example, or whether every faithful assignment is perfectly distinguishable on some three-versus-four cut. The universal projection result excludes irreducibility if a possible eliminating branch suffices. It does not guarantee elimination in every branch. No claim is made for a different UPB of the same size, a change of basis in the span, or seven separated parties.

## Proof and audit

[proof.md](proof.md) gives the mathematics, a complete assignment table, the protocol, the impossibility proofs and the interpretation of the finite checks. The key distinction is that [Appendix B after (B1)](https://arxiv.org/pdf/2102.11553#page=13) assumes a first local split into disjoint orthogonal groups. Both local nonorthogonality graphs are connected on every three-versus-four and two-versus-five cut. This excludes such a split and coexists with our protocol.

[PRIOR_WORK.md](PRIOR_WORK.md) records the rerun. I found no prior settlement of this milestone. The [general Gram criterion](https://arxiv.org/pdf/2305.10153#page=6) is prior work. [Sun and Wang (2024)](https://link.springer.com/article/10.1007/s11128-024-04379-w) claim **weak** local indistinguishability. Their [supplement, Appendix G after (G2)](https://static-content.springer.com/esm/art%3A10.1007%2Fs11128-024-04379-w/MediaObjects/11128_2024_4379_MOESM1_ESM.pdf) uses the disjoint split. I make no claim against a restricted partition criterion. The main article was paywalled, OpenAlex was rate-limited, and some search sites were accessible only through indexed results. A negative search cannot establish priority.

## Reproduction

Run from this directory. No search, network access or third-party Python packages are needed for certificate verification. Tested with Python 3.12.3.

```sh
python3 -B check.py
python3 -B mutate.py
```

* [check.py](check.py) is standalone. It reads [certificate.json](certificate.json), [obstruction.json](obstruction.json), [rank.json](rank.json) and [direction.json](direction.json), in that order. It accepts four alternate paths in the same order. It uses a separate column transcription, tensor coordinate expansion, exact Gram reconstruction, exhaustive support checks, integer orthogonalization and modular elimination. No search modules are imported.
* [mutate.py](mutate.py) checks clean success and requires nine separate corruptions to fail with the expected diagnostics. One mutation passes the direct span condition but fails the stronger rank test. Temporary files stay under this directory.
* The following rebuilds every formal module in dependency order, first comparing the generated data literals with the checked-in text. Outputs go into `lean/`. The last module tests four corruptions. The build uses the existing Lean 4.33.1 and Mathlib installation.

```sh
export FC=~/lean/formal-conjectures
systemd-run --user --scope -q -p MemoryMax=6G bash lean/run.sh
```

**Trust level — exact certificates, independent computation, kernel-checked core and paper proofs.** All three commands passed, including a clean build. [lean/faithfulness.md](lean/faithfulness.md) maps the formal statements to the problem. In particular `UPB.both_bases` verifies the complex product-state UPBs up to normalization, and `UPB.all_protocols` proves existence of the local span isometries and the receiver orthogonality condition on every four-site sender. The printed dependencies were subsets of `propext`, `Classical.choice` and `Quot.sound`. The operational interpretation, extension to larger senders, algorithmic and generic rank arguments, and other bridges described there have paper proofs. This is not a complete formalization of LOCC. Source transcription and identification of the paper's intended question remain human judgments.

### Optional discovery replay

```sh
systemd-run --user --scope -q -p MemoryMax=6G bash search/run.sh
```

This compiles a single-process heuristic with `g++` and compares its output with search/angles.txt (unpublished note). Then it checks regeneration of the two assignments, weights and smaller-sender witnesses. The eight-row rank proof uses the explicit pivot choices in §6. Discovery replay matched here. Floating-point annealing may vary with compiler or platform. No floating-point value enters the proof. [NOTES.md](NOTES.md) records the exploration. See also [CONJECTURES.md](CONJECTURES.md) and [ESCALATION.md](ESCALATION.md).

