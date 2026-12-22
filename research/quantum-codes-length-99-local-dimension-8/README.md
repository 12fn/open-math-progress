# Optimal length-99 quantum codes additive over F₂, local dimension eight

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by an AI agent with its own code. Not checked by any human.

**Prior work, scope and verification (21 December 2026).** The cells come from [Markus Grassl's tables of additive quantum codes](https://codetables.de), and their upper bounds are public. We found no earlier construction attaining any of the five values. An independent [Opus referee](audit-opus/AUDIT.md) wrote its own GF(128) arithmetic. It checked all 1,128 commutation pairs, and the ranks, and ran an exhaustive search for dependent column sets, up to all C(99,7) ≈ 1.49·10¹⁰ seven-site sets for k = 83. That confirms pure distances 4, 5, 6, 7 and 8. It also confirmed that the upper bounds (quantum Singleton, and the quantum-MDS length bound for k = 87, 85, 83) hold for general, non-additive codes, so **the optimum among all quantum codes is settled at these parameters**. **Scope caveat:** these codes are additive over F₂ (local spaces GF(128)/F₂), not GF(8)-linear. Whether they fill the corresponding cells of Grassl's table depends on that table's definition of "additive", which we have not yet confirmed. Unpublished.

**Verdict.** The maximum distances at $`k=92,90,87,85`$ are respectively **4, 5, 6, 7**. A single construction also gives **8 at $`k=83`$**. For each $`k`$, the maximum is the same for binary-additive stabilizers and for unrestricted quantum subspace codes of complex dimension $`8^k`$. All five optima are attained by pure stabilizers that can be chosen nested.

## Exact question and source

Item 1 of SHORTLIST.md (unpublished note) is “Four distances at length 99 over an eight-level alphabet”. It selects four entries of Markus Grassl's “Bounds on the minimum distance of additive quantum codes”. Here are the **exact bound strings** read on 20 December 2026, with the HTML cells separated by spaces. The fifth row is a corollary beyond the request.

| Grassl entry | Quoted text | Parameters attained |
|---|---|---|
| [Bounds on [[99,92]]₈](https://www.codetables.de/QECC.php?q=64&n=99&k=92) | “lower bound: 3 upper bound: 4” | $[[99,92,4]]_8$ |
| [Bounds on [[99,90]]₈](https://www.codetables.de/QECC.php?q=64&n=99&k=90) | “lower bound: 4 upper bound: 5” | $[[99,90,5]]_8$ |
| [Bounds on [[99,87]]₈](https://www.codetables.de/QECC.php?q=64&n=99&k=87) | “lower bound: 5 upper bound: 6” | $[[99,87,6]]_8$ |
| [Bounds on [[99,85]]₈](https://www.codetables.de/QECC.php?q=64&n=99&k=85) | “lower bound: 6 upper bound: 7” | $[[99,85,7]]_8$ |
| [Bounds on [[99,83]]₈](https://www.codetables.de/QECC.php?q=64&n=99&k=83) | “lower bound: 6 upper bound: 8” | $[[99,83,8]]_8$ |

The upper endpoint is attained by codes additive over F₂, so the optimum over all quantum codes is settled. If the table counts only F₈-linear codes, its cells stay open. The table URL uses 64 for local dimension eight. **The four questions come from the database.** The cited arXiv paper does not pose them as a four-part conjecture. [Ezerman et al., arXiv:2405.15057v2](https://arxiv.org/pdf/2405.15057) discuss the database in §VI and include “$`[[99,79,7]]_8`$” in Table VIII. The additive distance formula in Proposition II.1, (II.10), reads “$`\operatorname{swt}(C^{\perp_T}\setminus C)\ge\operatorname{swt}(C^{\perp_T})`$” in the $C\ne C^{\perp_T}$ branch of $d(Q)$. That branch applies here. We use the formulation also given by [Ketkar et al., Theorem 13](https://arxiv.org/pdf/quant-ph/0508070#page=11). All five optima equal the quoted upper endpoints.

## Proof and trust

[proof.md](proof.md) gives the complete argument. The [15 seed triples](orbits.txt) specify the 99 sites and all local forms. A single 48-row binary stabilizer suffices, with prefixes of lengths 21, 27, 36, 42 and 48. Interpolation proves the lower bounds on **all** supports. Five [logical errors](words.txt) attain them. A partial-trace argument proves the upper bounds even for degenerate and nonadditive codes.

**Trust level — exact certificates, two standalone implementations, a Lean kernel check and a paper proof.** [check.py](check.py) uses polynomial convolution, the original trace forms and ranks of column restrictions. [binary.py](binary.py) uses independently constructed log tables, converts to ordinary binary Pauli coordinates, checks the symplectic Gram matrix and row ranks and verifies that adjoining each logical error increases rank. Neither imports the generator or the other verifier. Randomness only finds the certificate.

[Q99.result](lean/Result.lean) checks the finite-field and additive-code theorem and the contradiction from the necessary upper-bound identities. It uses only propext, Classical.choice and Quot.sound. [The formalization map](lean/faithfulness.md) describes the definitions and scope. The identification with eight-level systems, the projector argument, nesting by compatible signs and the derivation of the marginal identities are proved on paper. This is a hybrid proof. There is no claim of a fully formalized complex quantum model or of $\mathbb F_8$-linearity.

## Replay offline

Run in the project root. Python 3.12 and Lean 4.33.1 with the specified prebuilt Mathlib were used. No Python packages are required.

```bash
set -euo pipefail
python3 -B check.py
python3 -B binary.py
python3 -B mutate.py
python3 -B bindings.py
export FC=~/lean/formal-conjectures
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0,1 lean/run
```

The direct check prints the five parameters, restriction deficits $3,3,3,3,6$ and full complementary ranks. The binary check prints augmented ranks $22,28,37,43,49$. [mutate.py](mutate.py) requires both implementations to pass the original and reject ten corruptions, including a swap preserving local validity and one changed symbol per error. [bindings.py](bindings.py) checks both text files against the displayed proof and the Lean literals with two negative controls. The Lean runner rebuilds each module in order and prints the axiom lists. `Q99.negative_controls` proves that two corrupted inputs fail their tests. On machines with a different allowed CPU set, select two permitted CPUs in place of 0,1.

Optional reconstruction, checking byte-for-byte agreement with the supplied files without overwriting them, and optional export of the binary matrix follow.

```bash
set -euo pipefail
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0 python3 -B search.py | cmp - orbits.txt
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0 python3 -B search.py --words | cmp - words.txt
python3 -B binary.py --matrix
```

The export prints 48 common check rows then five logical-error rows in table order. Each row has 99 space-separated blocks, each block ordered $X_0X_1X_2Z_0Z_1Z_2$. Use the indicated prefix for a given code. The ordinary checkers also accept alternate filenames as two positional arguments, orbits first and words second.

## Scope and credit

Prior-work review (unpublished note) records the repeat search and limitations. I found no public matching settlement in the sources checked. The strongest priority limitations are incomplete citation coverage and the closed tables of *Construction X4*. No priority, publication or database update is asserted. The scout supplied the four leads. Credit Bryan Sanchez for projected evaluations, local alternating forms and check completion, with related work by Bierbrauer and Edel and by Gary McGuire. The upper obstruction is classical in this area, including [Huber and Grassl's general MDS length bound](https://arxiv.org/pdf/1907.07733). The concrete contribution here is the common length-99 certificate and its verification.
