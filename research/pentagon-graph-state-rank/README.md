# Exact rank of the pure pentagon graph state

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED, Lean rebuilt;** the proof was read and the six-term sum checked. Prior work was not re-audited there.


**Verdict — proved.** The ordinary complex CP rank of the normalized five-qubit cycle graph state is **6**. Five arbitrary complex product vectors cannot sum to it. Six suffice. The proof allows arbitrary coefficients and keeps all five qubits separate.

**Prior work and verification (audited 20 December 2026).** Schatzki, Ma, Solomonik and Chitambar (arXiv:2209.06320, Thm. II.1) give 5 ≤ rank ≤ 6 for the five-qubit ring. We found no determination among the verified citing works; one 2025 citing work could not be identified, so priority is not fully certain. [Liu et al. (2021)](https://doi.org/10.1038/s41534-021-00397-z) quote a Schmidt measure of 3 for this state, which is incompatible with the six-term decomposition (log₂ 6 < 3). An independent [Opus referee](audit-opus/AUDIT.md) checked the 6-term decomposition exactly and re-derived the rank-5 exclusion with independent code. It rebuilt the Lean proof (standard axioms), and found numerical rank-5 fits stall at residual 2.0. Border rank is not addressed. Unpublished.

## Exact question

Schatzki, Ma, Solomonik and Chitambar, *Tensor Rank and Other Multipartite Entanglement Measures of Graph States*, [arXiv:2209.06320v2, Theorem II.1, Eq. (15)](https://arxiv.org/pdf/2209.06320#page=3), give
```math
2^n+1\le \operatorname{rank}(|R_{2n+1}\rangle)\le 3\cdot 2^{n-1}.
```
Their [§IV, p. 9](https://arxiv.org/pdf/2209.06320#page=9) reads, with mathematical typography transcribed,

> Based on numerical CP decomposition, we suspect $`\operatorname{rank}(|R_{2n+1}\rangle)=3\cdot 2^n`$, but the question remains open.

The printed exponent in this sentence conflicts with Eq. (15). For $`n=2`$ it would give 12. The precise problem settled here is which endpoint of **$`5\le \operatorname{rank}(|R_5\rangle)\le6`$** holds, using CP rank as in Eq. (1) and the graph in Fig. 2. The theorem proved is
```math
\operatorname{rank}_{\mathbb C}
\left(2^{-5/2}\sum_{a,b,c,d,e\in\{0,1\}}
(-1)^{ab+bc+cd+de+ea}|abcde\rangle\right)=6 .
```
The paper does not separately pose the five-site subcase in the quoted sentence. No assertion about all odd lengths, border rank, or mixed-state decompositions is intended.

## Proof and trust level

[proof.md](proof.md) gives a self-contained proof. The upper bound specializes the paper's endpoint split. For the lower bound, the four independent even rows of each consecutive triple leave a one-dimensional kernel for its odd rows in a hypothetical five-term representation. Multiplying entries at opposite vertices of the three-bit cube forces a weighted score of at least 11 per triple. The five triples require 55 points. The five products can contribute at most 50.

**Kernel-checked over the complex numbers.** [Pentagon.rank_R5](lean/Pentagon.lean) proves both inequalities. The clean build reports only `propext`, `Classical.choice` and `Quot.sound`. The finite mask lemma uses `decide +kernel`. See [lean/faithfulness.md](lean/faithfulness.md) for the connection between coordinates and the paper. The user-facing interpretation of the formal definitions and the Lean kernel and installed library environment are the relevant trust assumptions. No numerical solver, search result, or external rank theorem is needed.

**Independent finite verification.** [check.py](check.py) is a standalone integer checker. It reads [certificate.json](certificate.json) without importing the certificate writer or Lean. It applies the edge signs directly and checks every amplitude, transforms all five cuts, verifies the decoder on all eight rows per cut, reconstructs the 27 nonempty local support patterns, and recomputes the count and the capacity over 243 possible fixed-axis patterns. The Python checks cover the finite steps. The proof over all complex coefficients is in the paper proof and Lean.

## Reproduction

Run from this directory with Python 3.10 or newer, standard library only. These run sequentially. No heavy search was needed.

~~~bash
set -euo pipefail
python3 make_certificate.py | cmp - certificate.json
python3 check.py certificate.json
systemd-run --user --scope -q -p MemoryMax=6G python3 mutate.py
(
  cd lean
  export FC=~/lean/formal-conjectures
  systemd-run --user --scope -q -p MemoryMax=6G python3 verify.py --mutate
)
~~~

The Lean command uses the requested Lean 4.33.1 toolchain and prebuilt Mathlib dependencies in FC. It compiles each local module with three threads, warnings as errors, into a fresh directory under `lean/` and removes the temporary outputs on exit. Omit `--mutate` for just the theorem check. The Python checker can also take a candidate JSON file or `-` for standard input.

### Results on 20 December 2026 UTC

* Certificate regeneration matched byte for byte. The checker returned triple bounds $`(20,12,11,12,16,20)`$ for $`N=0,\ldots,5`$ and $`55>50`$.
* [mutate.py](mutate.py) accepted the control and rejected 302 separate corruptions with the expected diagnostics. These comprise 36 changes to the product sum, 16 decoder signs, 243 support flags or scores, six triple bounds and one capacity.
* [verify.py](lean/verify.py) returned `PASS: rank_R5` with the three axioms above. Lean separately rejected a wrong weight, a decoder denominator of 7, and a strengthened false mask inequality.

### Certificate format

`terms` lists weights and site words for the unnormalized tensor. The symbols 0, 1, +, − denote $`(1,0),(0,1),(1,1),(1,-1)`$. `decoder8` gives the integer matrix of the final output transformation before division by 8. Both pair indices are ordered 00, 01, 10, 11. Each key in `masks` describes a triple support after the middle transform, with `*` denoting both bits. Its values are the even occupancy flags in the order 000, 011, 110, 101, the odd flags in the corresponding antipodal order, and the score. `demand` lists the six lower bounds and `capacity` the global upper bound.

## Prior work and limitations

[PRIOR_WORK.md](PRIOR_WORK.md) records the renewed search. I found no prior resolution. The strongest directly overlapping work I found establishes three-qubit marginal properties. An older assignment of Schmidt measure 3 is incompatible with the explicit upper bound if read as the base-two logarithm of CP rank. I could not access the full PRA article or recover every citing record and catalogue. Priority is unconfirmed. I know of no remaining mathematical gap for the stated tensor.

[NOTES.md](NOTES.md) records the work. See also [CONJECTURES.md](CONJECTURES.md) and [ESCALATION.md](ESCALATION.md).
