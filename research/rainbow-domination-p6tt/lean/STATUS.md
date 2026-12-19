# Lean proof of Lange's Conjectures 25 and 26

Both formulas are proved for every natural t ≥ 2 in [Main.lean](Main.lean). The only argument besides t is its lower bound.

* `Rainbow.conjecture25` gives γ̃₂(P(6t,t)) = 18 at t = 3 and 5t + 1 + ⌊t/8⌋ + ⌊(t+5)/8⌋ otherwise.
* `Rainbow.conjecture26` gives γ̃₃(P(6t,t)) = 22 at t = 3, 6t at residues 1 and 5 modulo 6, 6t+3 at even t, and 6t+6 at residue 3 for t ≥ 9.

The [definition mapping](faithfulness.md) starts with Petersen adjacency, singleton labellings and the minimum feasible weight. The [certificate explanation](certificate.md) describes the alternative finite reduction.

## Scope

`Rainbow.MinPlus.gamma_trace` proves the twisted min-plus trace characterization at every budget. `Rainbow.MinPlus.lemma2` and `Rainbow.MinPlus.periodic_gamma` prove propagation from an entrywise certificate. The concrete all-entry identities T³⁰ = 42 + T²² and T¹⁴ = 36 + T⁸ are **not checked**. The main proofs bypass these larger intermediate statements using 98 potential tables, short-length checks, and explicit walks with repeatable segments. `Rainbow.period25` and `Rainbow.period26` prove the corresponding periods of the actual minima for t ≥ 4.

## Kernel checks

The large decisions use `decide +kernel`. The table loader emits natural numerals. All imported potential data and all witness sequences are subject to Lean proofs. There is no external computational hypothesis in the final theorem statements.

Output of the four `#print axioms` commands in [Main.lean](Main.lean) follows.

```text
'Rainbow.MinPlus.gamma_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rainbow.MinPlus.periodic_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rainbow.conjecture25' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rainbow.conjecture26' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Clean rebuild

Run from `research/rainbow-domination-p6tt/lean/` with the preinstalled formal-conjectures environment, Bash and Python 3.

```bash
FC="$HOME/lean/formal-conjectures" /usr/bin/time -v ./rebuild
```

The script obtains Lean and its search path from Lake, creates a fresh temporary directory under this directory, decodes [tables.txt](tables.txt), and compiles the proof sequentially with one Lean worker. No project build products are reused. It removes the temporary directory on exit. The measured environment was Lean 4.33.1 on aarch64 Linux, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

**Clean rebuild passed** in **5 min 47.69 s** wall time with **5,529,580 KiB** peak resident memory (5.27 GiB). All 96 Lean modules compiled with no warnings or errors. See the [build log](rebuild.log).

The optional `./generate/verify` regenerated all potential bits, Lean certificate modules and witnesses and found no differences. This separate check took 29.83 s wall time and 994,068 KiB peak RSS. Only the distributed source and table data are needed by the Lean build.
