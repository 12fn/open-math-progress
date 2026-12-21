# Adversarial audit: RobinX B8K2P30 optimum = 10

**Verdict: SOUND WITH GAPS.** The math holds up. The gaps are about provenance and record-keeping, not correctness.

I reproduced the claim three ways that don't depend on each other: my own XML checker, my own CP-SAT model (which proves P <= 9 infeasible), and their exact certificate replayed in Python and in the Lean kernel. All three give the same answer.

## What I checked

### Instance source
There was no network access (pip only), so I couldn't fetch the live instance myself. The sweep's own session had `curl`'d the live `B8K2P30.xml`, and the verbatim output is in `../../../logs/sweep-robinx-b8k2p30.log` lines 501–612. I saved those lines as `instance_from_log.xml`.

Two things corroborate it. First, the earlier scout log (`logs/scout-AE-under-targeted-applied.log` l.817–821) parsed the same instance separately: 30 CA1, 2 CA3, 1 BR2, 1 SE1, the same BR2 and SE1 attributes, and the first two CA1 rows. Second, their `audit.audit()` accepts my extracted file offline, which checks the CA1 set against `check.py` NO_H/NO_A, `places.txt` and the Lean masks.

The instance says:
- Format: 2RR, compact, gameMode NULL.
- 30 hard CA1 constraints with max=min=0, single team and single slot, so each one forces a venue.
- CA3 H and CA3 A: intp=3, max=2, GAMES mode, SOFT.
- BR2: REGULAR, LEQ 6, all teams and slots, SOFT.
- SE1: min=3, SOFT.
- Every penalty is 1.

### Semantics
The scoring follows the RobinX `ClassConstraint.cpp` excerpts quoted in the sweep log:
- **CA3 (GAMES):** for each team, over each run of 3 consecutive games, the penalty is max(0, cnt-2) + max(0, 0-cnt). Compactness makes this a 3-slot window, so a constant triple costs 1.
- **BR2:** a break is two consecutive games with the same venue. There is no break before the first game. Breaks are counted globally and the penalty is max(0, B-6).
- **SE1:** for each pair, the penalty is max(0, 3 - (s2-s1-1)) = max(0, 4-|Δ|).

This matches proof.md's P = max(0,B-6) + W + D.

### 1. Solution: (0, 10) confirmed
`my_check.py` is a generic XML-driven scorer: it reads the constraints from the instance and refuses any constraint types it doesn't support. It scores `certs/B8K2P30_Sol10.xml` as:
- infeasibility 0
- CA1 0
- CA3 0
- 16 breaks, so BR2 = 10
- SE1 0
- **objective 10**

I mutation-tested the checker. Swapping both legs of a pair, or swapping rounds, raises hard and/or soft penalties as expected, so it isn't vacuous. The scout's earlier solution (`scouts/AE-.../certs/B8K2P30.xml`) also scores (0, 10).

### 2. Lower bound: P >= 10 confirmed by my own model
`my_cpsat.py` uses OR-tools 9.15 CP-SAT with 4 workers. Its variables are booleans x[i,j,s] ("i hosts j in slot s"), with these constraints:
- each ordered pair is played exactly once;
- each team plays exactly once per slot;
- the 30 CA1 constraints are hard;
- break indicators are exact (both directions);
- CA3 window and SE1 deficit indicators are bounded from below only. That is a valid relaxation for proving infeasibility, because a solver can always pick the minimum value.

Results:
- **`P <= 9`: INFEASIBLE** in 39 s wall time (1.66M conflicts).
- **Minimizing:** OPTIMAL, P = 10, bound = 10, in 64 s.
- **Model sanity check:** fixing x to their solution gives P = 10. So the model isn't over-constrained against the real optimum.

This proof is a solver status, not a certificate. CP-SAT can emit LRAT, but I didn't. It does agree with their exact certificate.

### Certificate structure (`certs/lower.txt`)
I re-derived the soundness of their checker by reading it, then replayed it.

Each line has 8 home-masks and a preorder split tree. Here is why the argument works:
- P <= 9 implies B+W+D <= 15.
- The enumeration covers every 7-home word that meets CA1, with 4 hosts per slot and distinct words. Words have to be distinct, because two teams with the same word could never meet.
- Pruning is done by price with a sorted `break`, which is valid.
- The two halves are joined on a carry-free decimal key.
- Each tree branches over every (s,t) for one pair with the correct roles and remaining budget. Reaching a completion would mean asking for a label from an empty set, and the checker rejects that.

I found no hole. Their `check.py` printed: `lower bound 10 verified, 2474 matrices, 4822 nodes`.

### 3. Their checkers
- `check.py`: passes, in 0.6 s.
- `mutate.py`: all 10 corruptions rejected, each for the expected reason.
- `audit.audit()` on the extracted instance, run offline: "Instance matches...". I couldn't run the network half or the ALNS rescore.
- Lean, run in a throwaway copy (`lean/verify` regenerates files in place): `lean/verify` built all modules and all 16 `decide +kernel` cases in 3m47s.
  - `B8.optimum` depends only on `propext`, `Classical.choice` and `Quot.sound`. There are no `sorry`, `native_decide` or `extern` uses.
  - `Mutations.lean` checks cleanly.
  - The regenerated Lean literals are byte-identical to the committed ones.
- `Model.lean` faithfulness: I checked by hand that the masks match the CA1 placement table for teams 0 and 3, and `audit.py` checks all 8. `repeats`/`breaks`/`triples`/`deficit`/`score` match the semantics above.
  - `valid` has no explicit "one game per team per slot" constraint. It gets the same effect from `apart`, applied to every pair of pairs that share a team. Combined with 14 distinct dates for each team over 14 slots, that is equivalent.
  - If the model were weaker in some way, that would only make the lower bound stronger. The upper bound is backed by the XML, which I checked separately.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | Instance provenance | Minor | Every offline check, mine included, depends on one capture of the live XML by the sweep's own session. Two partial captures (scout log, audit.py) corroborate it, but I couldn't re-fetch the live instance. Run `python3 audit.py` with network before publishing. |
| 2 | Upper-bound acceptance | Minor | The maintainer's official RobinX validator hasn't been run on `B8K2P30_Sol10.xml`. My semantics come from the quoted validator source, not from executing it. |
| 3 | `certs/B8K2P30_Bound.xml` | Cosmetic | Contributor is "OpenAI Codex". Change it to the human submitter before submitting. The `InstanceName` path format is different from `Sol10.xml`'s, which is harmless. |
| 4 | Scope / novelty | Info | The scout had already found 10. The new contribution is the matching lower bound. README.md says this correctly. The old 12-break Nurmi problems are a different target, and README.md correctly makes no claim about them. |
| 5 | Their scripts | Info | Importing `check` or `audit` creates `__pycache__/` in the project directory, and `lean/verify` rewrites the Lean sources and `.olean` files in place. That's harmless but not read-only. I deleted the `__pycache__` I created. |
| 6 | My checker | Info | `my_check.py` raises an exception on a team-slot collision instead of scoring it. That doesn't affect the solution being audited, which has no collisions. |

## Artifacts (this folder)
- `instance_from_log.xml`: the instance extracted from the sweep log.
- `my_check.py`: the independent scorer.
- `my_cpsat.py` and `cpsat_{le9,min,fix}.log`: the CP-SAT model and its runs.
- `lean_verify.log`, `lean_mut.log`: output from the Lean replay.

The venv and the Lean copy, including the `.olean` binaries, have been deleted.
