# RobinX MinCost26 — strict improvement proved

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **Schedule CONFIRMED.** An independent scorer finds a valid compact single round robin of cost 11,712, and rescores the previous best to 15,521. The 10,850 lower bound was also confirmed for the compact, priced-round model: an independent checker read the full tree (SHA-256 matches): 25,909 nodes, 12,955 leaves, weakest leaf 108490691/10000. Mathematics only; Lean and prior work were not re-checked there.


> **Large files:** some generated or very large files are not in this repository. See [LARGE-FILES.md](LARGE-FILES.md) for what was left out, how to regenerate it, and SHA-256 hashes.


**Yes.** The [325-game schedule](cert/schedule.xml) costs **11,712**, saving **3,809 (24.54%)** against the independently rescored [15,521 incumbent](data/MinCost26_SolALNS.xml). A separate integer proof raises the lower bound from the listed 10,724 to **10,850** for the compact, priced-round model.

**10,850 ≤ OPT ≤ 11,712.** The gap is 862. For the compact, priced-round model the witness is less than 8% above the minimum. **Global optimality remains open.**

**Prior work and verification (audited 20 December 2026).** RobinX lists 10,724 / 15,521 for MinCost26, and we found no earlier submission or claim improving either. An independent [Opus referee](audit-opus/AUDIT.md) wrote its own scorer from the instance XML: the schedule is a valid compact single round robin scoring exactly 11,712, and the incumbent rescores to exactly 15,521. Its own tree checker confirms the 10,850 bound (25,909 nodes), and negative tests show the bound is tight. The lower bound covers the compact, priced-round model only. The official RobinX validator has not been run. Unpublished.

## Exact question and scope

The exact heading of shortlist item 4 (unpublished scout note) is “MinCost26 — improve the 26-team cost record”. The [RobinX row](https://robinxval.ugent.be/RobinX/costRepo.php) reads `MinCost26`, `(0, 10724)`, `(0, 15521)` in the instance, best LB and best UB columns. We settle the existence of a feasible schedule strictly cheaper than 15,521 for that instance. The [proof](proof.md) quotes the general SRR condition from [arXiv:2210.08292, Problem 1](https://arxiv.org/pdf/2210.08292#page=2) and the CR objective from the [repository paper, §4.4](https://biblio.ugent.be/publication/8660937/file/8660938.pdf#page=7). Neither paper poses a numbered MinCost26 conjecture. The specific question comes from the benchmark.

I used a single round robin on teams 0–25 with every team playing once in each round 0–24. The XML declares **50** slots despite specifying compactness and supplying prices only for the first **25**. Both schedules use exactly those 25. Each price is read with home team first. The upper comparison never needs an unpriced game. The lower bound does not cover hypothetical extensions to games at missing prices. See [data and source links](data/README.md).

## Trust and replication

From this directory, run the following offline. The first command needs Python 3 with the standard library, Bash, GNU coreutils, xz and a C++17 compiler. The second also checks the formal proof and its negative test.

```sh
bash check.sh
FC=~/lean/formal-conjectures bash check.sh --lean
```

| Result | Independent checks |
|---|---|
| Feasibility and both exact scores | [Python](check.py) parses XML, removes required pairs and round appearances, and sums directed prices. [C++](verify.cpp) uses a different scanner and incidence checks. [Lean](lean/Model.lean) proves the permutation conditions and costs by kernel reduction. |
| Lower bound 10,850 | [Python](check_tree.py) and [C++](verify.cpp) independently traverse [the compressed proof](cert/tree.txt.xz), with exact integer arithmetic. Both report 12,955 leaves and weakest finite bound 108,490,691 / 10,000, strictly above 10,849. |
| Rejection of corrupted evidence | [Mutation tests](mutate.py) exercise the numerical, combinatorial and proof-structure checks. [The Lean script](lean/check.sh) separately substitutes a self-match and requires rejection. |

The lower-bound proof branches on whether a specific pair meets in a given round. At each leaf, prices on team appearances and odd sets of teams reduce the verification to taking a minimum for each pair. [proof.md](proof.md) gives the derivation and file formats. The additional [unbranched certificate](cert/lower.txt) only gives 10,571 by itself. Its odd sets are reused in the stronger tree. No floating-point result, search heuristic, LP solver or stated public lower bound is trusted for either final endpoint.

The Lean 4.33.1 theorem `MinCost26.improvement` uses only `propext` and `Quot.sound`. The full cost table and schedules are explicit Lean literals. The [translation to Lean](lean/faithfulness.md) is outside the kernel. Its script independently regenerates those literals from the XML and checks byte equality. The branch proof is outside Lean. I did not run the external RobinX validator or submit a record.

### Individual commands

```sh
mkdir -p .tmp
python3 check.py
python3 check_tree.py
g++ -std=c++17 -O2 verify.cpp -o .tmp/verify
xz --threads=1 -dc cert/tree.txt.xz | .tmp/verify 10850 cert/schedule.xml
python3 mutate.py --cpp .tmp/verify
FC=~/lean/formal-conjectures bash lean/check.sh --mutate
```

[Search notes and replay commands](search/README.md) cover both discovery algorithms. The [check log](logs/all) records a full run. The saved intermediate schedule and prices suffice to reproduce the final stochastic walk here with `bash search/replay.sh`. [NOTES.md](NOTES.md) records failed approaches as well. [PRIOR.md](PRIOR.md) records a fresh literature, benchmark and AI-site review, with no competing solution located. This does not establish priority. No scout schedule was present to recheck, and neither theorem relies on its reported score.
