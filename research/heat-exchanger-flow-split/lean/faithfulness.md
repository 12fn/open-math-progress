# What the Lean statements mean

The source is Jäschke and Skogestad (2014), [pp. 38–39](https://skoge.folk.ntnu.no/publications/2014/jaschke-hen-paper-cce-morari-issue/impress.pdf#page=4). All quantities are real numbers. The cold feed is shifted to zero, as in (15). A branch is a list with the **last** exchanger at its head, so the tail of the list is everything upstream. The list stays fixed while the cold capacity rate $`w`$ varies.

| Lean | Meaning |
|---|---|
| `Stage` | Shifted hot inlet H, positive number c = 2/UA + 1/b, net price p of (14). |
| `D`, `rise`, `model` | The cold temperature increase, and its equivalence to the arithmetic-mean law (12) with both heat balances put in. The hot outlet is H − wd/b, as in (A.2), with b finite and positive. |
| `model_fixed_hot` | The same when the hot stream keeps its inlet temperature, with c = 2/UA. |
| `temp`, `cost` | Cold outlet of a branch, and the sum of −p times the duty. |
| `last`, `printed` | The printed rule (18) and (20). All prices in the examples are one, which gives (17). Lean gives division by zero a value, so physical use needs nonzero gaps. |
| `coeff`, `measured` | The corrected term with the upstream sum as argument s. The form with temperature readings needs a nonzero inlet gap. |
| `total`, `score` | Sum of corrected terms without prices, and the sum with prices. |
| `duty`, `branch` | Real derivatives (`HasDerivAt`) of one duty and, by induction, of heat and cost of the whole branch, at every positive w. |
| `counterexample` | Four against one: both printed sums are 31, and the cost has derivative 7/2 at x = 0 along the flows 1+x and 1−x. |
| `counterexample_three` | Three against one: both printed sums are 21, and the cost has derivative 1. |
| `feasible`, `interior` | Four against one: both end differences are positive in every exchanger for −2/3 < x < 2/3, with b = UA = 1. |
| `feasibleHot`, `interior_three` | Three against one: the same with constant hot temperatures. |
| `heating`, `bounds`, `bias` | With positive inlet gaps and D > 2 at each exchanger, the last printed term is larger than the corrected one on every branch of length at least three. |
| `third`, `patent_three` | The corrected third term, and the closed formula on p. 15 of [WO 2013/164472 A1](https://patents.google.com/patent/WO2013164472A1/en) as the sum of the three corrected terms. |
| `a12_first`, `a12_second` | The first line of (A.12) is the corrected third term. The second line is larger by (z−y)x²/((l−y)h). |

In the last two rows x, y, z are the shifted cold outlets and h, k, l the shifted hot inlets.

**One number, two models.** `unitStage` has c = 3. This is UA = 2/3 with constant hot temperature, and also UA = b = 1 with finite hot capacity. So `counterexample_three` has both readings. The first is the case that the paper reports as proved, the second the extension it conjectures on p. 47.

**Who wrote what.** `model_fixed_hot`, `A3`, `B3` and `counterexample_three` were written by the AI referee and checked line by line by the AI session that built this page. That session wrote `feasibleHot`, `interior_three`, `third`, `patent_three`, `a12_first` and `a12_second`, and no one else has read them. The rest is by the first AI agent and was read by the referee.

**Not in Lean.** That these definitions match the paper and the patent application was checked by reading. The step from a nonzero derivative to a better split, uniqueness of the best split, equal branch lengths, Table B.6 and other means are proved on paper in [proof.md](../proof.md) and [logarithmic-mean.md](../logarithmic-mean.md). The file has no `sorry` and uses only the three standard axioms.

To run it, build the [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) repository, set `FC` to its folder, and call `bash lean/run.sh`. The Lean version is in `lean-toolchain`.
