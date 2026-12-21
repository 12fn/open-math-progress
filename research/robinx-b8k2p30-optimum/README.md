# B8K2P30 has optimum (0, 10) (under the strict SE1 reading)

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by an AI agent with its own code. Not checked by any human.

**Prior work and verification (21 December 2026).** The [RobinX validator](https://robinxval.ugent.be/) lists 11 as the best known penalty for B8K2P30, with no lower bound. **New here are a schedule scoring 10 and a matching lower bound**, so 10 is optimal under the rule that three slots must lie strictly between the two meetings (SE1); the official validator has not yet been run on our solution. Under a reading of SE1 as a slot difference of 3, a penalty-9 schedule exists. An independent [Opus referee](audit-opus/AUDIT.md) re-scored the solution with its own checker (0 hard violations, penalty 10). Its own CP-SAT model returns infeasible for penalty ≤ 9 and optimal 10; that is a solver status, consistent with the exact certificate, which Python and Lean both re-check (standard axioms only). Before submitting to RobinX, run the official validator on the solution and re-fetch the instance online. Unpublished.

**Verdict — DONE, under the strict reading of SE1 (three slots strictly between the two meetings).** The minimum soft penalty over all hard-feasible schedules for [RobinX SoftConstraintOptimization/B8K2P30.xml](https://robinxval.ugent.be/validator/Repository/SoftConstraintOptimization/Instances/B8K2P30.xml) is **10**. The [solution XML](certs/B8K2P30_Sol10.xml) has 16 breaks, no constant three-game windows and no separation deficit. Six breaks are free. The [lower-bound XML](certs/B8K2P30_Bound.xml) records the matching bound. Its mathematical certificate is [lower.txt](certs/lower.txt), verified independently and also used as hints in a Lean kernel proof.

## Exact target and scope

Shortlist item 4 (unpublished note) asks

> Lower the B8K2P30 penalty from 11

The [RobinX table](https://robinxval.ugent.be/RobinX/softConRepo.php) displayed the following row, with cell whitespace normalized.

> B8K2P30  8  14  2RR, C, NULL | BR2, CA1, CA3, SE1 | SC  (/, /)  (0, 11)  David Van Bulck  history

The [RobinX paper, §3.3](https://biblio.ugent.be/publication/8623970/file/8624025.pdf) says the SC objective “minimizes the total penalty resulting from violated soft constraints while still respecting all hard constraints.” This benchmark question comes from the live instance and record. Neither scout file cites an arXiv conjecture for item 4. I used the cited original papers and the RobinX sources. See PRIOR.md (unpublished note) for the source and priority audit.

In particular this answers the converted SC question only. Kyngäs and Nurmi and later Nurmi et al. reported 12 **breaks** with a different separation requirement and hardness conventions. The adjacent 10-break row is B8K0P30. I draw no optimality conclusion about those historical problems. David Van Bulck's 2021 ALNS file scores 11 here. The supplied scout already reported the score 10, the cutoff-9 observation and the pattern idea. The linked scout programs and certificates were absent. I reconstructed the search, supplied the XML and branching certificate, and proved the lower bound. I found no earlier public settlement of the converted row in the sources checked. Priority is uncertain. No results were sent or posted.

## Checks

From this directory on Linux, the short offline check requires only Python 3 and the supplied certificates, with the resource wrapper requested for this run.

```sh
./scoped python3 check.py
./scoped python3 mutate.py
```

The checker reads no search output beyond the two XML certificates and the forest. It verifies the schedule, regenerates all candidate pattern matrices by joining two groups of four teams, and checks all branches. Expected totals are 2,474 matrices and 4,822 nodes. The ten mutations include changing the score, slot, venues, rounds and bound, omitting or duplicating a matrix, truncating a branch, reusing a pair and leaving an extra node. The [proof](proof.md) gives the certificate grammar, complete counting argument and score breakdown.

For the formal check with the supplied Lean 4.33.1 toolchain, run

```sh
export FC=~/lean/formal-conjectures
lean/verify
lean/run lean/Mutations.lean
```

The first command after the export regenerates the Lean literals from the certificates and checks all modules from source, including sixteen finite cases with `decide +kernel`. It took about four minutes here. [B8.optimum](lean/Result.lean) proves existence at 10 and the universal lower bound in the same model. Its printed axioms were exactly `propext`, `Classical.choice`, `Quot.sound`. The last command proves the expected rejection of two corruptions. See [lean/faithfulness.md](lean/faithfulness.md) for the mapping and proof architecture.

Two optional checks are available.

```sh
python3 audit.py
./rebuild
```

* `audit.py` needs network access. It reads the public instance and the published ALNS XML in memory, compares all rule parameters and the three encodings of the hard requirements, and re-scores the incumbent. A changed or unavailable site can cause this check to fail.
* `rebuild` needs g++ with C++17. It reruns both searches and regenerates `certs/lower.txt`, `rounds.txt` and the solution XML in place before checking them. The bound XML is a static summary. I confirmed byte-identical regeneration of the certificates and Lean sources. The C++ solver is unnecessary for verification.

`scoped` runs under `systemd-run --user --scope -q -p MemoryMax=6G` on CPUs 0–3. The scripts assume a user systemd session and these CPU IDs.

## Trust and limits

The theorem has a **kernel-checked exact proof** plus a separate exact integer verifier. The search uses team-by-team masks. The standalone checker uses decimal column sums, and Lean branches by slot. The game splits are shared suggestions, with their completeness checked independently. No floating point or optimization-solver status is needed.

Mapping the external rules to the mathematical model, parsing XML, and the status of the public record lie outside the kernel. The live audit and independent verifier help check that boundary. The files follow the repository examples. The maintainer's online validator was not run and no acceptance or repository update is claimed. No uniqueness or enumeration of all optimal schedules is claimed.
