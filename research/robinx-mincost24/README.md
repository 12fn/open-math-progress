# RobinX MinCost24 — a feasible schedule of cost 9,837

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **Schedule CONFIRMED.** An independent scorer finds cost 9,837 and rescores the previous best to 12,494. The 8,873 lower bound was not re-checked there. Mathematics only; Lean and prior work were not re-checked there.


**Verdict.** The [new schedule](certificates/MinCost24.xml) costs **9,837**, an improvement of **2,657** (21.27%) over the [12,494 public schedule](sources/incumbent.xml). The [proof](proof.md) and [lower certificate](certificates/lower.dual) establish

```math
\boxed{8{,}873 \le \mathrm{OPT} \le 9{,}837}.
```

**Prior work and verification (audited 20 December 2026).** RobinX lists 9,040 / 12,494 for MinCost24 (the incumbent is Van Bulck's ALNS schedule, 2020). We found no earlier submission below 12,494. An independent [Opus referee](audit-opus/AUDIT.md) wrote its own scorer from the instance XML: valid compact round robin, cost exactly 9,837; the incumbent rescores to exactly 12,494. It also checked the 8,873 dual certificate, which is weaker than the listed 9,040, so optimality remains open. The official RobinX validator has not been run. The schedule has not been submitted to RobinX. A second AI reader (Claude) checked the page again on 23 December 2026: it rescored both schedules, compared all 13,248 prices with the original data and rechecked the lower certificate with its own program. Its corrections are included.

**Global optimality remains open in this work.** RobinX reports a stronger lower bound of 9,040. I did not independently certify that number.

## Exact statement settled

The target is a cheaper 24-team schedule for MinCost24. The [RobinX table](https://robinxval.ugent.be/RobinX/costRepo.php) has the cells “MinCost24”, “(0, 9040)” and “(0, 12494)” for instance, best lower bound and best upper bound. The first component is infeasibility.

The particular threshold comes from that benchmark. The related [arXiv paper, Problem 1, p. 2](https://arxiv.org/pdf/2210.08292#page=2) requires that “every team plays a single match per round and each match is played in some round.” It uses generated binary costs in §6.1 and does not pose a MinCost24 record question. The [RobinX repository paper, §4.4, p. 7](https://biblio.ugent.be/publication/8660937/file/8660938.pdf#page=7) states “Given these costs, the objective is to find a feasible timetable that minimizes the sum of the scheduled games’ costs.”

**Proposition proved here.** For [this instance](sources/MinCost24.xml), there exists a choice of one directed fixture for every unordered pair of distinct teams 0–23, assigning each fixture to one round 0–22, with every team appearing exactly once in every round and with the sum of the XML home-away-round prices equal to 9,837, strictly below 12,494. In particular the public incumbent is suboptimal.

**Slot convention.** The XML declares 46 slot resources but supplies costs for exactly slots 0–22. These 23 rounds agree with compact single-round-robin play and with the published solution. The original Uthus file matches this priced prefix entry for entry. Neither extra slots nor default costs are used. The discrepancy and the scope of the lower bound are addressed in [proof.md](proof.md).

## Confidence and reproduction

Trust is high for the finite comparison. Two Python computations independent of the C++ search verify the witness, and Lean 4.33.1 checks the transcribed problem, both schedules and exact totals by kernel reduction. The lower bound has a weighted-counting proof and standalone integer checker. The XML-to-Lean correspondence and the interpretation of the repository remain external to the kernel. See [faithfulness.md](lean/faithfulness.md). No online validator or submission was used.

The Uthus data file is not stored in this repository. Download it first with `curl -fsSL http://daviduthus.org/srrmvp.zip -o sources/srrmvp.zip` (512,882 bytes, SHA-256 `db69a16bd20bc61164e06411336de9eb63d18571c0900dfd1dea1f2fc6ad8bee`). Without it `./verify`, `compare.py` and `mutations.py` stop with an error; `check.py` and `check_bound.py` still run.

From the project root, using Python 3.12 with its standard library, run

```sh
./verify
FC=~/lean/formal-conjectures ./scope lean/run
```

The first command runs the offline checks, including mutations, textual correspondence to the Lean inputs, and the optional [12,414 intermediate witness](certificates/first.xml). The second builds the Lean files locally with the FC toolchain and checks [Result.lean](lean/Result.lean) and [Mutation.lean](lean/Mutation.lean). The printed dependencies of `improved` are `propext` and `Quot.sound`. The rejection theorem uses only `propext`. Logs are in [verification.log](logs/verification.log) and [lean.log](logs/lean.log).

Individual checks can also be run separately.

| Command | What is checked |
|---|---|
| `python3 -B check.py` | Pinned instance and incumbent bytes, XML rules, all pairs, team-rounds and directed prices selected by each schedule |
| `python3 -B compare.py` | All 13,248 table entries against [Uthus's original data](http://daviduthus.org/srrmvp.zip), bitsets of opponents and dates, and independent scoring |
| `python3 -B check_bound.py` | 265 odd sets, signed integer multipliers, every directed price inequality and the rounded lower bound |
| `python3 -B mutations.py` | Positive controls, seven corrupted schedules for both scorers and five corrupted lower certificates |
| `python3 -B lean/generate.py --verify` | Recomputed DOM transcription equals the checked Lean constants |
| `cmp logs/u1.xml logs/u2.xml && cmp logs/u2.xml certificates/MinCost24.xml` | Two search settings returned the same witness |

The search is unnecessary for verification. Both optional replays, `./scope search/replay upper` and `./scope search/replay lower`, reproduced the stored certificates on this system. [Search notes](search/README.md) describe the algorithm and portability limits. All heavy searches used `systemd-run --user --scope -q -p MemoryMax=6G` via the [wrapper](scope).

## Prior work and remaining uncertainty

The [prior-work report](PRIOR.md) records the recheck on 19 December 2026, Denver time. The [row history](https://robinxval.ugent.be/RobinX/history.php?instanceFileName=CostOptimization/Instances/MinCost24.xml&repositoryName=CostOptimization) still listed 12,494. I found no public solution already settling the improvement. Priority is uncertain because of incomplete indexing, inaccessible full texts and possible unpublished results. The mathematical comparison does not depend on novelty. No records were submitted.

See [NOTES.md](NOTES.md), [CONJECTURES.md](CONJECTURES.md) and [ESCALATION.md](ESCALATION.md).
