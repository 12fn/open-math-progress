# B8K2P30 has optimum (0, 10) (under the strict SE1 reading)

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked by a separate AI agent** (21 December 2026) with its own code. Not checked by any human.

**Prior work and verification (21 December 2026).** The [RobinX validator](https://robinxval.ugent.be/) lists 11 as the best known penalty for B8K2P30, with no lower bound. **New here are a schedule scoring 10 and a matching lower bound**, so 10 is optimal under the rule that three slots must lie strictly between the two meetings (SE1); the official validator has not yet been run on our solution. This is the rule in the RobinX paper ("at least k time slots between two consecutive mutual games") and in the published validator source. It is also the only one of the two readings that gives the listed 2021 schedule its listed score of 11. If SE1 asked only for a slot difference of 3, the problem would be a different one, with optimum 6 (computer search, not part of the certificate or the Lean proof). An independent [Opus referee](audit-opus/AUDIT.md) re-scored the solution with its own checker (0 hard violations, penalty 10). Its own CP-SAT model returns infeasible for penalty ≤ 9 and optimal 10; that is a solver status, consistent with the exact certificate, which Python and Lean both re-check (standard axioms only). Before submitting to RobinX, run the official validator on the solution and re-fetch the instance online. A second AI reader (Claude) checked the page again on 23 December 2026: it rescored the schedule and repeated the lower bound with its own programs, finding the same 2,474 pattern matrices and no completion below 10. Its corrections are included.

**Verdict — DONE, under the strict reading of SE1 (three slots strictly between the two meetings).** The minimum soft penalty over all hard-feasible schedules for [RobinX SoftConstraintOptimization/B8K2P30.xml](https://robinxval.ugent.be/validator/Repository/SoftConstraintOptimization/Instances/B8K2P30.xml) is **10**. The [solution XML](certs/B8K2P30_Sol10.xml) has 16 breaks, no constant three-game windows and no separation deficit. Six breaks are free. The [lower-bound XML](certs/B8K2P30_Bound.xml) records the matching bound. Its mathematical certificate is [lower.txt](certs/lower.txt), verified independently and also used as hints in a Lean kernel proof.

## Exact target and scope

The question is the smallest penalty for B8K2P30, where the best listed value was 11. The [RobinX table](https://robinxval.ugent.be/RobinX/softConRepo.php) displayed the following row, with cell whitespace normalized.

> B8K2P30  8  14  2RR, C, NULL | BR2, CA1, CA3, SE1 | SC  (/, /)  (0, 11)  David Van Bulck  history

The [RobinX paper, §3.3](https://biblio.ugent.be/publication/8623970/file/8624025.pdf) says the SC objective “minimizes the total penalty resulting from violated soft constraints while still respecting all hard constraints.” This benchmark question comes from the live instance and record. I used the original papers and the RobinX sources listed below.

In particular this answers the converted SC question only. Kyngäs and Nurmi and later Nurmi et al. reported 12 **breaks** with a different separation requirement and hardness conventions. The adjacent 10-break row is B8K0P30. I draw no optimality conclusion about those historical problems. David Van Bulck's 2021 ALNS file scores 11 here. I found no earlier public settlement of the converted row in the sources checked. Priority is uncertain. Nothing has been submitted to RobinX.

The two-stage method (home-away patterns first, then showing that the games cannot be assigned) is standard. Rasmussen and Trick used it to solve the constrained minimum break problem exactly, with place constraints and a minimum separation: R. V. Rasmussen and M. A. Trick, "A Benders approach for the constrained minimum break problem", European Journal of Operational Research 177 (2007), 198–213, [doi:10.1016/j.ejor.2005.10.063](https://doi.org/10.1016/j.ejor.2005.10.063). What is specific here is the converted objective, the complete certificate and the formal proof.

## Checks

From this directory on Linux, the short offline check requires only Python 3 and the certificates in this folder, with the resource wrapper `scoped`.

```sh
./scoped python3 check.py
./scoped python3 mutate.py
```

The checker reads no search output beyond the two XML certificates and the forest. It verifies the schedule, regenerates all candidate pattern matrices by joining two groups of four teams, and checks all branches. Expected totals are 2,474 matrices and 4,822 nodes. The ten mutations include changing the score, slot, venues, rounds and bound, omitting or duplicating a matrix, truncating a branch, reusing a pair and leaving an extra node. The [proof](proof.md) gives the certificate grammar, complete counting argument and score breakdown.

For the formal check with the Lean 4.33.1 toolchain, run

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
* `rebuild` needs g++ with C++17. It reruns both searches and regenerates `certs/lower.txt`, `rounds.txt` and the solution XML in place before checking them. The bound XML is a static summary. I confirmed byte-identical regeneration of the certificates and Lean sources. The Contributor field of the solution XML was edited by hand afterwards, so `rebuild` now writes a different name in that one line. The C++ solver is unnecessary for verification.

`scoped` runs under `systemd-run --user --scope -q -p MemoryMax=6G` on CPUs 0–3. The scripts assume a user systemd session and these CPU IDs.

## Trust and limits

The theorem has a **kernel-checked exact proof** plus a separate exact integer verifier. The search uses team-by-team masks. The standalone checker uses decimal column sums, and Lean branches by slot. The game splits are shared suggestions, with their completeness checked independently. No floating point or optimization-solver status is needed.

Mapping the external rules to the mathematical model, parsing XML, and the status of the public record lie outside the kernel. The live audit and independent verifier help check that boundary. The files follow the repository examples. The maintainer's online validator was not run and no acceptance or repository update is claimed. No uniqueness or enumeration of all optimal schedules is claimed.

## Sources

* D. Van Bulck, D. Goossens, J. Schönberger and M. Guajardo, "RobinX: A three-field classification and unified data format for round-robin sports timetabling", European Journal of Operational Research 280 (2020), 568–580, [doi:10.1016/j.ejor.2019.07.023](https://doi.org/10.1016/j.ejor.2019.07.023).
* K. Nurmi, D. Goossens, T. Bartsch, F. Bonomo, D. Briskorn, G. Duran, J. Kyngäs, J. Marenco, C. C. Ribeiro, F. Spieksma, S. Urrutia and R. Wolf, "A Framework for a Highly Constrained Sports Scheduling Problem", IMECS 2010, Table II, ID 6 (the source named in the instance file).
* J. Kyngäs and K. Nurmi, "Scheduling the Finnish 1st Division Ice Hockey League", Proceedings of the 22nd International FLAIRS Conference, 2009.
