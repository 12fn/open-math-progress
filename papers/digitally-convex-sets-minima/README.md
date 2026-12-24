# The fewest digitally convex sets in k-trees and block graphs

## In short

Take a network of points joined by links. Pick some points. A point is *covered* if it is picked or linked to a picked point. The picked set is *digitally convex* if nothing more could be added for free: every point left out would cover something new.

How few such sets can a network have? In a 2020 master's thesis, MacKenzie Carr conjectured exact answers for two families of networks. **Both conjectures are true, and the first has a proof that fits in one paragraph.** Three smaller statements proposed there as steps towards a proof are false as stated, but they turn out not to be needed.

- **Source:** M. Carr, "Enumerating Digitally Convex Sets in Graphs", [University of Victoria, 2020](https://dspace.library.uvic.ca/items/e38136c4-f854-4103-b22e-1a3e78a1925f). The thesis supplies the conjectures, the extremal examples, and the counts of those examples in the main special cases.
- **Already known:** the answer for trees, by P. Lafrance, O. R. Oellermann and T. Pressey ([Graphs and Combinatorics 32 (2016)](https://doi.org/10.1007/s00373-015-1604-8)).
- **Settled here:** Conjecture 3.23 (k-trees) with its special case 3.6 (2-trees), and Conjecture 5.5 (block graphs), with a description of every block graph that reaches the minimum. We found no earlier proof in the searches described below.
- **False as stated:** Conjectures 3.12, 3.13 and 3.14, by small counterexamples. One part of 3.12 is true, and we prove it.
- **Status:** hand proofs, checked by an AI referee from a different model family that wrote its own programs. Not checked in Lean, not peer reviewed. No human expert has reviewed them. The referee read an earlier write-up. A further AI session then read the text of this paper and found no error.

## The result

A **k-tree** starts as k+1 points that are all linked to each other. Points are then added one at a time, each linked to k existing points that are all linked to each other. The 1-trees are ordinary trees. A **block graph** is made of groups of mutually linked points (blocks), glued together at single points in a tree-like way. It may have several separate pieces, and a lone point counts as a block.

| Family | Fewest digitally convex sets |
|---|---|
| k-trees on n = (k+1)ℓ + p points, with 0 ≤ p ≤ k | (k+1+p)·2^ℓ − 2k |
| Block graphs with b blocks, b odd | 2·2^((b+1)/2) − 2 |
| Block graphs with b blocks, b even | 3·2^(b/2) − 2 |

For example, a 2-tree on 8 points has at least 16.

The k-tree argument works for any network whose points can be coloured so that linked points differ and any two colours together form a connected network. With colour classes of sizes a₁, …, a_q, there are at least 2 + Σ(2^(aᵢ) − 2) digitally convex sets. This is exact for every choice of sizes.

## Why it works

Counting digitally convex sets is the same as counting the different regions that a set of points can cover.

Colour a k-tree with k+1 colours. If you pick points of one colour only, the covered region tells you exactly which ones you picked, so a class of size a gives 2^a regions. If two picks of different colours cover the same region, the overlap spreads along the links between the two colours until it takes in everything or nothing. So different colours share only the empty region and the whole network. Add up, and note that the total is smallest when the colours are used as evenly as possible.

For block graphs we cut off an outermost cluster of blocks and count what is lost.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 10 pages. **Start here**: the proof for k-trees is in section 1 |
| [check/check.py](check/check.py), [check/checks.log](check/checks.log) | Our program and its output: the counterexamples, and small cases of every theorem |
| [check/referee/ref.cpp](check/referee/ref.cpp), [check/referee/ref.log](check/referee/ref.log) | The referee's own program and its output, over larger ranges |
| [check/run.sh](check/run.sh) | Runs both and compares the output with the logs |

## Check it yourself

```sh
sh check/run.sh         # a few minutes on one core, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.10 or later and a C++20 compiler. Both programs try every set of points and apply the definition directly.

The two bounds are proved by hand and do not depend on the programs. The counterexamples to 3.12, 3.13 and 3.14 do. Each is a count on two networks with at most 14 points.

## Prior work

**Second audit, 22 December 2026.** A separate search confirmed what was already known: the answer for trees (Lafrance, Oellermann and Pressey), and in Carr's thesis the counts of the 2-spiderstars (Proposition 3.17), a bound for 2-paths (Theorem 3.31) and block graphs that reach the conjectured count (pp. 112–113). It did not find the lower bound for all 2-trees or for larger k, the count of the spiderstars for k ≥ 3, the general inequality for block graphs, the full list of block graphs that reach it, or the counterexamples.

Searches on 22 December 2026 covered DataCite, Zenodo and zbMATH Open, together with web searches that included arXiv, OEIS, MathWorld and Left to Solve. They found no earlier proof of Conjectures 3.6, 3.23 or 5.5, and no earlier treatment of 3.12 to 3.14. **The searches have gaps.** They can miss work that is not indexed or that mentions the subject only inside the text, and they did not include a citation index. If you know of earlier work, please open an issue.

Related papers: Carr, Mynhardt and Oellermann, [arXiv:2008.02781](https://arxiv.org/abs/2008.02781), on powers of cycles and Cartesian products, and Borgwardt et al., [arXiv:2510.21195](https://arxiv.org/abs/2510.21195), on reconstructing a graph from this kind of data. Proposition 1.4 of the second paper already states the link between digitally convex sets and unions of closed neighbourhoods that our proofs start from.

## What is still open

- A description of all k-trees that reach the minimum, for k ≥ 2. The paper gives a test, but no list. The minimum is often reached by several different k-trees.
- Carr's questions about sharp bounds for simple clique 2-trees, 2-paths and simple clique k-trees.
- Conjecture 3.14 has two readings, because its text and its figure differ. Both are false. In our counterexample to the text reading, two of the marked points are not linked. We do not know whether that reading holds when they are.
- A Lean formalisation.

## Use of AI

The target was found, and the proofs, programs and text were written, by AI systems (Anthropic's Claude models and OpenAI's GPT-6.3 Astra) under the direction of Finnegan Norris.

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Carr's thesis for the conjectures and the extremal examples, and Lafrance, Oellermann and Pressey for trees.

## Licence

Code and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
