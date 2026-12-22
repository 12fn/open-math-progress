# Dice-lattice self-avoiding walks

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own exact checker and walk counter, plus a web prior-work audit. **Re-checked on our other machine** by a separate AI session: an independent lattice builder and walk enumerator (counts through n = 22), an independent exact certificate checker, and a full Lean rebuild of both certificates (standard axioms only). Not checked by any human.

**Prior work and verification (21 December 2026).** The previous best rigorous bound is **Alm's μ < 2.817739** (U.U.D.M. Report 2004:52, §5.3.5), with the same per-edge normalization used here. **The method is Hernandez's** forgetful-automaton technique ([Zenodo 24986341](https://zenodo.org/records/24986341) and related December 2026 deposits, which name Laves lattices as future work). What is new is its application to the dice lattice and the resulting bound. We found no other improvement. An independent [Opus referee](audit-opus/AUDIT.md) re-derived the moves and frame isometries from Eisenstein-lattice geometry, decoded the automaton masks from the specification, and verified both weight certificates in exact integers. Its raw depth-first walk counts on an explicitly built dice graph match the sweep's numbers, and the automaton never undercounts. The compact Lean proof (μ < 2.799798) rebuilt with standard axioms. The full 2.794375 certificate is checked twice in Python and kernel-checked in Lean (`lean/full`). The extension to odd lengths and face starts is a paper argument. Unpublished.

**DONE.** For every starting vertex of the dice lattice D(3.6.3.6), the connective constant per original edge satisfies

```math
\boxed{\displaystyle \mu\le\sqrt{\frac{2794375^2-1}{10^{12}}}<2.794375.}
```

This settles shortlist item 3 (unpublished note), “Aim for **μ < 2.801160**.” The target is the scout's benchmark. The exact statement improved is in Sven Erick Alm, [U.U.D.M. Report 2004:52, §5.3.5, printed p. 14](https://citeseerx.ist.psu.edu/document?doi=17863725272f56f85b6ace259e9b8724f7db96b3&repid=rep1&type=pdf#page=15).

> The matrix G(9, 25), with dimension 24 224, gives the bound µ < 2.817 739.

The same upper bound appears in [Table 1](https://citeseerx.ist.psu.edu/document?doi=17863725272f56f85b6ace259e9b8724f7db96b3&repid=rep1&type=pdf#page=18). See the [2005 publication](https://doi.org/10.1088/0305-4470/38/10/001). I read the report identified by the shortlist. I found no arXiv version of this source. The number 2.761 in the row is an estimate. I do not determine the exact constant or resolve the comparison with dual ruby.

## Evidence and trust

[proof.md](proof.md) proves the infinite statement, including the graph identification, the memory invariant, the count comparison, existence of the limit and its independence of starting type and parity. After projecting each pair of edges onto the triangular hubs, the verifier allows a child state to remember only sites the parent knows were visited. This keeps all genuine choices. A positive integer weight at each state bounds the sum over all next choices. Repeated application gives the bound for arbitrary lengths.

| Witness | Rows | Strict upper bound | Checks |
|---|---:|---:|---|
| [large.cert](large.cert) | 48,000 | 2.794375 | Python integers and Lean kernel |
| [small.cert](small.cert) | 3,447 | 2.799798 | Python integers and Lean kernel |

**Trust level** is a computer-assisted proof with an independent exact checker and formal verification. [check.py](check.py) uses no part of the C++ search, builds the choices from the incidence geometry and checks every row with integer arithmetic. [Lean](lean/faithfulness.md) independently checks candidate tables using `decide +kernel`, proves the bound for all even lengths starting at a hub and proves the growth limit for that sequence. The printed dependencies of the limit and upper-bound theorems are propext, Classical.choice and Quot.sound. The geometric identification of the recursive count with the kagome dual and the extension to all starts and lengths are paper arguments. No numerical eigenvalue estimate is used as a proof.

## Reproduction

Run from the directory containing this file. The [run wrapper](run) uses `systemd-run --user --scope -q -p MemoryMax=6G`, pins work to CPUs 0–3 and keeps compiler temporary files here. Run the commands sequentially. The Python check requires Python 3.10 or later, with no external packages.

```sh
./run python3 check.py large.cert 2794375
./run python3 check.py small.cert 2799798
./run python3 -B mutate.py
```

The last argument to the checker is the proposed strict bound in millionths. It subtracts one from the squared numerator. [mutate.py](mutate.py) first checks both intact inputs and tests six corruptions per input, including an invented visited site and a missing legal move. Failure to reject a mutation fails the test.

For Lean 4.33.1 with the existing compiled Mathlib dependencies, run the following. The first driver regenerates the larger modules and the second checks the smaller proof. The optional encoder command shown here regenerates the small proof data and common lookup tables from scratch.

```sh
export FC="$HOME/lean/formal-conjectures"
python3 lean/emit.py
./run lean/full
./run lean/build
```

Read [the mapping to the paper](lean/faithfulness.md), [the strong theorem](lean/Big/Result.lean) and [the compact theorem](lean/Certificate.lean). Both drivers print the axiom audit and check rejection of a witness whose first weight is changed to one. The larger build compiles groups in parallel inside one scope. The generated source modules are included. No compiled objects are required in this directory.

To repeat the optional floating-point search with GNU C++17, pack weights, recheck them and compare the resulting files byte for byte, run

```sh
./run ./reproduce
```

This passed here. Different floating-point environments may select different policies. Neither search replay nor byte equality is needed for the proofs with the supplied witnesses. The search programs are [grow.cpp](grow.cpp) with [pack.py](pack.py) and [refine.cpp](refine.cpp). The two policies share the same geometric idea. Independence of verification comes from Python and Lean.

## Scope and prior work

The [prior-work report](PRIOR_WORK.md) gives the citation and tracker recheck and its access gaps. I found no prior settlement of this numerical target. Priority is provisional. In particular the [December work of Juan Hernandez](https://zenodo.org/records/24986341) supplies the forgetful-automaton and policy-iteration precedent. Its archive's dual corollary concerns D(3.12²). Earlier work includes Alm's transfer bounds and Pönitz and Tittmann's finite-memory automata. The hub projection and frame were suggested by the scout. The contribution here is the dice-specific certified bound.

Two exploratory Lean object files exceeded the requested size limit during development. Both were deleted and replaced by a packed layout. All retained files and the final build outputs are below 5 MB. See [NOTES.md](NOTES.md), [CONJECTURES.md](CONJECTURES.md) and [ESCALATION.md](ESCALATION.md).
