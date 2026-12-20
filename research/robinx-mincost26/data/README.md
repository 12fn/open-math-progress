# Source snapshots

Read from Ghent University's RobinX repository on 19 December 2026 (Denver). These are the sources for the specific numerical question.

* [Cost table](https://robinxval.ugent.be/RobinX/costRepo.php) saved as `costs.html`
* [MinCost26 history](https://robinxval.ugent.be/RobinX/history.php?instanceFileName=CostOptimization/Instances/MinCost26.xml&repositoryName=CostOptimization) saved as `history.html`
* [Instance](https://robinxval.ugent.be/validator/Repository/CostOptimization/Instances/MinCost26.xml)
* [Van Bulck's ALNS schedule](https://robinxval.ugent.be/validator/Repository/CostOptimization/Solutions/MinCost26_SolALNS.xml)
* [Trick's reported bound](https://robinxval.ugent.be/validator/Repository/CostOptimization/Bounds/MinCost26_Bound.xml)

Use the HTML as text. To see the exact positive-cost row and its history offline, run the following in the project root.

```sh
grep -A8 '>MinCost26 ' data/costs.html
grep -B2 -E '15521|10724' data/history.html
(cd data && sha256sum -c SHA256SUMS)
```

The source XML uses zero-based team and slot labels. No costs were repaired or shifted. The lower-bound XML gives a number and a method description only.
