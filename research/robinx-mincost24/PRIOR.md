# Prior-work check

Checked 19 December 2026 in Denver (20 December UTC). These are search findings with incomplete coverage. They do not establish priority.

## Source and target

* I read [Integer Programming Models for Round Robin Tournaments](https://arxiv.org/pdf/2210.08292), in particular Problem 1, the matching formulation, §§6.1 and 7. The [arXiv history](https://arxiv.org/abs/2210.08292) still showed only v1 on recheck. The authors generate binary cost tables, including some with 24 teams. There is no arXiv question there about this XML file. The other arXiv identifiers next to the shortlist concern travel. Targeted searches on arXiv for the title, RobinX, MinCost24 and minimum-cost round robins yielded no later version or specific solution.
* The [repository manuscript](https://biblio.ugent.be/publication/8660937/file/8660938.pdf), particularly §2 and §4.4, defines the model and only describes Uthus examples through 16 teams. The [RobinX classification paper](https://doi.org/10.1016/j.ejor.2019.07.023) is another provenance and citation lead. The name, scores and concrete file come from the [cost repository](https://robinxval.ugent.be/RobinX/costRepo.php) and [row history](https://robinxval.ugent.be/RobinX/history.php?instanceFileName=CostOptimization/Instances/MinCost24.xml&repositoryName=CostOptimization). Both were refetched. I also compared the re-downloaded [instance](https://robinxval.ugent.be/validator/Repository/CostOptimization/Instances/MinCost24.xml) and [incumbent](https://robinxval.ugent.be/validator/Repository/CostOptimization/Solutions/MinCost24_SolALNS.xml) byte for byte with the copies used for verification. History still listed the 28 September 2020 solution by David Van Bulck and the 11 October 2020 lower bound by Trick. The [bound file](https://robinxval.ugent.be/validator/Repository/CostOptimization/Bounds/MinCost24_Bound.xml) supplies no proof tree or explicit dual. The [RobinX XML page](https://robinxval.ugent.be/RobinX/validator.php) lists H for the heuristic method. I did not submit a solution.
* The [Uthus site](http://daviduthus.org/) links the [original data](http://daviduthus.org/srrmvp.zip). Its HTTP copy was available when HTTPS certificate verification failed. The independent data comparison is reproducible offline. The [2008 publisher abstract](https://link.springer.com/chapter/10.1007/978-3-540-87527-7_23) describes maximization. I could not check a full numerical table from that chapter or the [dissertation](https://hdl.handle.net/2292/5839). Maximizing these positive data and minimizing them are different tests. The RobinX negative row is a separate benchmark.
* I checked the [complexity paper](https://biblio.ugent.be/publication/8662985/file/8662987.pdf), [Van Bulck thesis](https://biblio.ugent.be/publication/8673962/file/8673971.pdf), [Lagrangian study](https://www.econstor.eu/bitstream/10419/147565/1/manuskript_647.pdf) and [Reprobate description](https://zenodo.org/records/5084254) for matching results. The Lagrangian experiments generate costs in 0–20. Reprobate specifies double round robins. No stronger solution of this positive instance surfaced.

## Citations and other searches

The four DOI seed queries in [prior/urls](prior/urls) retrieved Semantic Scholar citing records for the two RobinX papers, [the IP study](https://doi.org/10.1016/j.ejor.2023.02.017) and the Uthus chapter. See the saved JSON files, [screen](prior/screen.py) and [selected titles](prior/citers.txt). I screened titles and available abstract text, including checks for Uthus, single round robins, RobinX, costs and scores. The recent [decision-diagram paper](https://arxiv.org/pdf/2612.25959) cites RobinX as an application area in the introduction. I found no MinCost24 result there. A second query via the arXiv identifier returned HTTP 429. The DOI lookup succeeded. Citation lists have missing abstracts, may combine versions and are incomplete.

I searched indexed web results for MinCost24, cost24, Uthus, RobinX, single round robin, sports scheduling and variants with 12494, 12414, 9840 and 9837. Additional checks included the following resources.

* Direct [OEIS](https://oeis.org/search?q=MinCost24&fmt=json) and [MathOverflow](https://mathoverflow.net/search?q=MinCost24) searches by benchmark and repository name, plus broader single-round-robin queries. These turned up general counting or competition questions, no matching score.
* [isitsolved.com](https://isitsolved.com/posed?status=claimed) claimed and posed pages, [Left to Solve](https://lefttosolve.com/sitemap.xml) including its seven problem sitemaps and indexed searches, [armchair-mathematics](https://raw.githubusercontent.com/incrediblecrab/armchair-mathematics/main/results/arxiv-sweeps/all_conjectures.json) public conjecture file, [TrureTuring](https://www.trureturing.org/conjectures), [AI Proof Watch](https://aiproofwatch.com/) and [itsdavis](https://itsdavis.com/solved-conjectures/). Text and URL searches included MinCost24, RobinX, 2210.08292, Uthus and round-robin formulations. Additional indexed GitHub and Hugging Face searches gave no matching claim. Pages and sitemaps may omit dynamic, unindexed and in-progress work. I did not inspect every individual problem text.

## Rechecking

The four URL lists in `prior/` and the fetch logs record the endpoints used. To refresh available public sources, run the following from the project root. These requests are optional for the proof. Results, service access and HTTP codes may change.

```sh
for list in urls more papers recheck; do bash prior/read.sh "prior/$list"; done
python3 prior/screen.py
grep -Eio 'MinCost24|RobinX|2210[.]08292|Uthus|single[- ]round[- ]robin' prior/left? prior/armchair prior/isitsolved* prior/ai prior/trure prior/watch
cmp sources/MinCost24.xml prior/final-instance
cmp sources/incumbent.xml prior/final-incumbent
```

**Finding.** I found no earlier public improvement settling the positive MinCost24 target. A solution with less than 12494 could have been obtained or published elsewhere. The mathematical comparison is to the supplied baseline independently of any priority claim.

The large reading copies under `prior/` were removed after screening. [Reading hashes](prior/reading.sha256) identify the retrieved content for comparison if available. The paper for the decision-diagram check was downloaded from [arXiv](https://arxiv.org/pdf/2612.25959). The XML form was read at the [RobinX validator page](https://robinxval.ugent.be/RobinX/validator.php).
