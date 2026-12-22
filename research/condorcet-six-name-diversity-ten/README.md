# The six-name optimum on ten alternatives

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, plus a web prior-work audit. **Re-checked on our other machine** by a separate AI session: its own enumeration reproduces the 13,704 ten-name rule systems byte for byte and finds none at eleven names, and it re-derived uniqueness and the maximum size by a different exclusion argument. Not checked by any human.

**Prior work and verification (20 December 2026).** This extends our [nine-name result](../condorcet-six-way-diversity/README.md) (copy in `base/`). Published domains give only lower bounds. [Zhou and Riis (4OR), Table 9](https://d-nb.info/1362689041/34#page=20): their 1,082-order ten-name domain has six-subset minimum 36, so M₆(10) ≥ 36. The 492-order nine-name domains of Fathi and of Jung give M₆(9) ≥ 37. [Karpov, Markström, Riis and Zhou](https://arxiv.org/abs/2401.11912) pose the abundance question. We found no exact value of M₆(10). An independent [Opus referee](audit-opus/AUDIT.md) checked with its own code that the 1,100-order witness is a Condorcet domain with six-subset minimum 39 (histogram reproduced exactly), and confirmed the restriction upper bound M₆(10) ≤ M₆(9) = 39. These side claims (uniqueness up to relabeling, maximum size 1,100, and M₆(n) ≤ 38 for n ≥ 11) were re-derived on a second machine with independently written code: its enumeration reproduced all 13,704 rule systems byte for byte, found none at eleven names, and excluded every non-optimal system by computing its full domain directly. Unpublished.

**DONE. The exact value is $`M_6(10)=39`$.** A [domain with 1,100 rankings](cert/orders.txt) attains it. Of its 210 six-name restrictions, 32 have exactly 39 distinct orders. A [140-ranking subdomain](cert/core.txt) also attains it. Each row ranks the names `0` through `9` from best to worst.

For the definition in [the base result](base/RESULT.md), $M_6(n)$ is the maximum over Condorcet domains on $n$ names of the minimum, over all six-name subsets, of the number of distinct restricted orders. Voters may repeat any of the rankings, and majority must be transitive for every odd electorate.

| Orders on the six names | 39 | 40 | 41 | 42 | 43 | 44 | 45 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Six-sets in the full witness | 32 | 18 | 24 | 99 | 24 | 12 | 1 |
| Six-sets in the smaller witness | 91 | 57 | 40 | 13 | 9 | 0 | 0 |

## What is proved

The [proof](proof.md) checks both domains directly for forbidden triple cycles and counts the distinct projections. Restriction to nine names and $M_6(9)=39$ give the matching upper bound. An exhaustive ten-name search also proves the upper bound directly and yields the following stronger conclusions.

* **Unique maximal optimum up to relabeling.** Every optimal ten-name domain has four orders on every triple and lies in a unique inclusion-maximal Condorcet domain on the same labels. This extension is a relabeling of the 1,100-order witness. In particular 1,100 is the largest size under the minimum-39 requirement.
* **Sharp cutoff for 39.** Among $n\ge6$, threshold 39 is possible exactly for $6\le n\le10$. Every optimal choice of triple rules on ten names has 60 first-place bans and 60 last-place bans. On eleven names, counting first-place bans across all ten-name deletions would require $8q=660$ for an integer $q$. Consequently $M_6(n)\le38$ for $n\ge11$.

The result does not determine $M_6(11)$, the largest unrestricted size of a ten-name Condorcet domain, or the smallest size of a ten-name optimum. It does not enumerate all optimal subdomains. No hypothesis on maximality of projections is assumed.

## Certified computation

After normalization by an order of the domain, choose one of six possible bans per triple. Each six-set must allow at least as many local orders as actually occur. Two enumeration methods agree on [all 13,704 assignments](cert/systems.txt) passing the local threshold 39. None passes 40.

Each line of [extensions.txt](cert/extensions.txt) certifies the corresponding assignment. For 12,604 assignments, imposing just one additional name leaves only 38 orders on a specified six-set. The other 1,100 carry explicit relabelings to [the winning rules](cert/rules.txt). The [verifier](verify.cpp) checks each line directly, and compares all ten-name permutations satisfying those rules to the full witness. The certificate avoids any dependence on the symmetry analysis used to discover it.

## Reproduce

From this directory run

```bash
bash check.sh
```

This verifies the witnesses and finite lemmas, regenerates and compares the certificates, and runs six negative tests. It uses Bash, g++ with C++17, Python 3 with its standard library, and Linux utilities including `systemd-run --user` and `taskset`. The scripts impose the 8 GB scope and restrict execution to cores 0–3. Scratch files go under `work/`. No network is needed.

For the complete run including the independent base replay, the second ten-name enumeration and the Lean proofs, use

```bash
FC="$HOME/lean/formal-conjectures" bash check.sh all
```

The extra checks can also run separately as `bash check.sh cross` and `bash check.sh lean`. The Lean check uses Lean 4.33.1 and the prebuilt Mathlib tree in FC. See the [combined log](logs/replay.txt).

## Trust boundary

[Lean](lean/Ten.lean) checks both existence theorems unconditionally using kernel reduction. It proves optimality given either finite upper statement, `EmptyTable 10 40` or `EmptyTable 9 40`. The C++ searches verify these statements externally. The classification, exact histograms and cutoff at eleven are also outside Lean. The result is a computer-assisted proof with partial formalization.

The [prior-work check](PRIOR_WORK.md) found no earlier determination of the ten-name value. OpenAlex rate-limited its citing list, so citation coverage is incomplete. No priority claim is made.
