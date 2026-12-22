SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

The counterexample is right for the problem (P) the paper writes down, and every printed number is exact. One gap matters. The paper tells the reader to optimize S₂ ≤ S₁ and S₂ > S₁ **separately**. Used that way, the stopping rule still finds the true optimum on the claimed instance. The fix is to add a second instance: a row of the paper's own Table 7 refutes the conjecture under that reading too, and the paper's own table prints the better policy.

I read the paper from its full XML on PubMed Central. No paper text is stored here beyond short quotes. My programs were written without using check.py. Outputs of the exact ones are in `exact_outputs.txt`.

## Verdict per claim

| Claim | Verdict |
|---|---|
| Quote of Conjecture 1, inequality (22) | Exact. |
| F(S₁) is the minimum over s₁, s₂, S₂ for fixed S₁ | Right. (P) asks for s₁ ≤ s₂, s₂ ≤ S₂, s₁ < S₁, nonnegative integers, no relation between S₁ and S₂. So s₁ = 0 is allowed. |
| Parameter conditions | The paper states none. The instance has K_e > K_o and c_e > c_o, as the text describes. |
| Lead time | Conjecture 1 is stated for zero regular lead time. §4 only repeats the convexity conjecture for exponential lead time and reuses the search. |
| Model, charges, lost sales, order timing | Match the paper: recovery orders at rate ν, demand-triggered orders of S₁−s₁, emergency orders only at the on-to-off switch, lost sales in both modes. |
| F(1..6) and C(0,11,7,13) | All seven fractions reproduced exactly by `exact.py`. First stop 5 is right. |
| Conjecture 1 false for (P) | **Proved.** |
| Convexity fails too | Proved. |
| Certificate argument, extension above 23, existence paragraph | Checked line by line. No error. |
| check.py | Logic is right and complete: all s < S for S = 1..6, all jumps to 23, tail, balance, exact cost. The seven mutations are rejected. |
| Lean | Compiles and replays with only propext, Classical.choice, Quot.sound. It proves what faithfulness.md says, for the joint problem (P) and this instance. The bridges to continuous time are listed there honestly as not formalized. |
| CONJECTURES.md item 1 | **False**, see finding 2. |
| CONJECTURES.md item 2 | No failure in 820 regular pairs (S ≤ 40, numerical, `patterns.py`). |

## The instance under each reading

| Reading | Claimed instance | Table 7 row: K_e/K_o=3, 1/ν=1, μ/ν=0.5 |
|---|---|---|
| (P), both cases together | false stop at 5 (exact) | false stop at 9 (exact) |
| S₂ > S₁ only | false stop at 5 | false stop at 9 |
| s₂ ≤ S₁ required | false stop at 6 | false stop at 12 |
| s₁ ≥ 1 required | false stop at 6 | false stop at 10 |
| No zero-size emergency orders, s₂ > s₁ | false stop at 5 | false stop at 9 |
| S₂ ≤ S₁ only | **stops at 13, the true optimum** (exact) | stops at 24. In this class alone the rule works |
| Two cases searched separately, better one kept | **finds the true optimum** | **fails** (exact): 24 and 9, optimum is 23 |
| Table 2 ranges read literally when S₂ > S₁ | stops at 1, which is optimal there | not run |

Rows without "exact" are double or long-double enumeration (`enum.cpp`).

Two readings needed their own parameters, both checked exactly in `readings.py`:

* **S₂ ≤ S₁ only.** λ=1, μ=0.08, ν=0.06, h=1, b=70, K_o=5, K_e=200, c_o=c_e=1. First stop 21 costs 27.135835. (0,24,10,24) costs 27.047223.
* **Literal Table 2.** Then (S₂, off) has no exit and costs h·S₂ forever. λ=h=1, μ=0.13, ν=0.022, b=0.13, K_o=19, K_e=57, c_o=c_e=0. First stop 1 costs 2. S₁=5 costs 1.479397. This reading contradicts the paper's ergodicity theorem and its tables. Table 5 prints (0,11,4,20) at 41.84 and Table 7 prints (0,10,84,97) at 103.60, while the literal reading would give 20 and 97.

My enumerator matches all 280 optimal costs and all 280 optimal S₁ values in Tables 5 to 8, so the model is the authors' model.

## Findings, most serious first

### 1. The separate-case reading is not covered (must fix)

After (P) the paper says the cases S₂ ≤ S₁ and S₂ > S₁ should be optimized separately and the smaller cost taken. A referee can say Conjecture 1 was meant inside each case. At the claimed parameters the S₂ ≤ S₁ search stops at 13, which is the global optimum. RESULT.md and proof.md do not mention this.

**Fix.** [Replacement text, applied: the Table 7 row is now the headline example in `README.md` and in §3 of `proof.md`. The first instance is §4, and the page says that Lean covers only that one.]

### 2. CONJECTURES.md item 1 is false

G(7,S) < G(6,S) for S = 12, 13, 14, 15, exact in `monotone.py`. At S=13: G(6,13) = 1870071267620455/104314597831631 ≈ 17.927225 and G(7,13) = 13805955257258/770790247051 ≈ 17.911430. The first is attained with (7,13), the second with no emergency orders.

**Fix.** [Replacement text, applied in `CONJECTURES.md`.]

### 3. The positive-lead-time variant can now be settled as well

RESULT.md says it is unresolved. The stopping rule also fails there, at the paper's own Table 10 row K_e/K_o=3, 1/ν=1/4, μ/ν=1/4 (λ=5, μ=1, ν=4, ℓ=1, h=1, b=100, K_o=10, K_e=30, c_o=c_e=5). `leadexact.py` proves with integer residuals that F(35) ≤ 60.5547655 < 60.5555022 ≤ F(36), that every F(1..35) is at least 60.4047, and that the paper's reported optimum (22,41) without emergency orders costs at most 60.0197468.

**Fix.** [Replacement text, applied: the global optimum is in §4 of `proof.md` and the lead-time example in §7.]

### 4. "Suggested convexity" understates the paper

The paper says it conjectures convexity. [Replacement text for two sentences, applied.]

### 5. The Table 2 discussion needs its best evidence

[Replacement text, applied in §1 of `proof.md`: the printed values 41.84 and 103.60 fit only the dynamics used here.]

### 6. verify.sh needs Lean on PATH

From a plain shell it stopped with "lean: command not found". With `PATH=$HOME/.elan/bin:$PATH` it passes. [Applied.]

### 7. Side notes on the paper, not needed for the claim

* In four rows of Table 10 (1/ν=1, μ/ν = 0.25, 0.1, 0.05, 0.01) the printed S₁ and S₂ appear to be swapped. As printed, (23,39,25,45) costs 65.39. With S₁=45 and S₂=39 it costs 64.14, the printed cost. The other three behave the same way. Numerical.
* Five printed policies in Tables 7 and 8 differ from mine in s₁, s₂ or S₂ with the same cost to two decimals or no emergency use. These look like ties or rounding.

## What I did not check

* Table 9 (constant lead time, simulated in the paper) and the paper's proofs of its steady-state formulas.
* Exact arithmetic for the 273 table rows without a false stop, and for the other 34 rows of Table 10.
* Table 7 row under the literal Table 2 reading.
* Whether the authors or others have already withdrawn or answered the conjecture. I did not redo the prior-work search.
* An event simulation (`sim.cpp`, 2 billion events per policy) agrees with the two headline costs of the Table 7 row within 1.5 standard errors. I ran it for that row only.
* I did not formalize any new instance in Lean.

One process note: I tried to stop one of my own numerical runs early, with a command that matched processes by name before killing by PID. The permission system refused it. Nothing was killed and the run finished by itself.

## Programs

`exact.py` (false stops, exact), `readings.py` (other readings, separate cases, large losses, exact), `run_safe.py` with `safe_rule.py` (global minima, exact, needs numpy), `leadexact.py` (exponential lead time, rigorous, needs numpy), `monotone.py` (exact), `enum.cpp`, `tables.py`, `leadtime.py`, `patterns.py`, `climb.cpp`, `search_le.cpp`, `search_literal.cpp`, `sim.cpp`, `family.sh` (numerical). See EXTENSION.md for the new results.
