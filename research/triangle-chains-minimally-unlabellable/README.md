# Triangle chains: another infinite family of minimally unlabellable graphs

**In short.** Try to give the points of a graph different sets, all with the same number of elements, so that two points are joined exactly if their sets differ by the exchange of one element. For example 12 and 13 may be joined, and 12 and 34 may not. A graph for which this is possible is called *labellable*. (Other words for the same thing: the graph is an induced subgraph of a Johnson graph.) A graph is *minimally unlabellable* if it is not labellable, but becomes labellable as soon as any point is removed. These are the smallest obstacles.

In 2020 Matt DeVos, Adam Dyck, Jonathan Jedwab and Samuel Simon found an infinite family of such graphs, the wheels with an even number n ≥ 6 of points, and wrote that one might hope for further families. **This page gives one.** It consists of graphs that Ramin Naimi and Jeffrey Shaw introduced in 2012: a chain of i triangles whose two ends are tied together by one more point w. They are called $`\Delta_i`$. This is $`\Delta_6`$:

```
    v1 ------ v3 ------ v5 ------ v7
      \      /  \      /  \      /  \
       \    /    \    /    \    /    \
        \  /      \  /      \  /      \
         v2 ------ v4 ------ v6 ------ v8        and w, joined to v1 and v8 only
```

**Theorem.** $`\Delta_i`$ is minimally unlabellable **for i = 2 and for every even i ≥ 6,** and for no other i.

- For odd i the graph is labellable (Malik and Ali, 2012).
- For even i it is not labellable. **This was proved before us** in the public repository EDGE-Public in 2026, by the same argument.
- **$`\Delta_4`$ is an exception.** It is not labellable, but it is not minimal: without v5 it is still not labellable.
- What we add is the minimality for even i ≥ 6. For i = 2 it was known.

**An example you can check by hand.** Remove v3 from $`\Delta_6`$. The rest is labellable by sets of three elements from the symbols 0, 1, 2, 3, 4, b, c:

| v1 | v2 | v4 | v5 | v6 | v7 | v8 | w |
|---|---|---|---|---|---|---|---|
| 012 | 12b | 23b | 23c | 234 | 34c | 340 | 401 |

The joined pairs must share two elements: v1v2, v2v4, v4v5, v4v6, v5v6, v5v7, v6v7, v6v8, v7v8, v8w, wv1. All other pairs share at most one. For example v2 = 12b and v5 = 23c share only 2.

**The idea.** Think of the sets 012, 123, 234, 340, 401 as five arcs on a circle, and put the sets 12b, 23b, … between them. Two of these sets are joined exactly if they are next to each other on the circle or next but one. This gives chains that close up only if their length has the right parity, and for even i the parity is wrong. If a point in the middle is missing, one can change the extra symbol from b to c at the gap. The sets 23b and 23c then sit at the same place of the circle. This shifts the count by one, and the circle closes.

> **Checking status (23 December 2026):** short hand proof, with an exact computer test for all even i up to 98. The minimality theorem was found while this page was written. **It was then refereed once, by a separate AI session,** which read the proof line by line and tested the theorem from the definition for all i ≤ 16 with its own program. The verdict was "sound". The proof that $`\Delta_i`$ is not labellable for even i was refereed by two sessions. The text of this page was refereed once, and the corrections are made here. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** the statement about even and odd i is known, see below. For the minimality we found nothing earlier, but it was written down after the main literature search. Two more papers on Johnson graphs in the repository EDGE-Public were read in part and searched for this question: they treat other questions (the size of the sets, and distances). See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source, and what exactly it asks

Matt DeVos, Adam Dyck, Jonathan Jedwab and Samuel Simon, *Which graphs occur as γ-graphs?*, Graphs and Combinatorics 36 (2020), 1219–1246 ([arXiv:1810.01583](https://arxiv.org/abs/1810.01583)). Page numbers are those of the authors' manuscript. On p. 4 they state as their aim:

> Determine which graphs are labellable and which are minimally unlabellable.

And in the conclusion, p. 19:

> We have exhibited an infinite family of minimally unlabellable graphs in Theorem 5.1 (ii). One might hope to uncover further such families by examining the minimally unlabellable graphs on at most six (and, in future, seven or eight) vertices. At first sight, the form of graph (i) in Theorem 3.3 and graph (i) in Claim 3.6 suggests such a family, but the next member of this presumed family is in fact labellable (as are all subsequent members)

**This is a hope, not a numbered question or a conjecture.** The theorem fulfils it in the plain sense: here is a further infinite family. It does not settle their aim of a full description. The family also fits their remark in part. It starts with a graph from their list, since $`\Delta_2`$ is graph (iii) in their Theorem 3.3. But the small graphs alone would be misleading, because the next member $`\Delta_4`$ drops out, and the family goes on only with $`\Delta_6`$, which has nine points.

The new family is different from theirs. In a wheel one point is joined to all others, while in $`\Delta_i`$ every point has at most four neighbours.

## Why the fourth graph is not minimal

Remove v5 from $`\Delta_4`$. What is left are the two triangles v1v2v3 and v2v3v4 with a common side, and a path v4, v6, w, v1 that ties the two free corners together. This is graph (ii) in Claim 3.6 of DeVos, Dyck, Jedwab and Simon, who prove that it is not labellable. A short proof is in [PROOF.md, Section 5](PROOF.md#5-the-exception-i--4). For i ≥ 6 the circle has at least ten places, and there is enough room. For i = 4 it would have only eight, and then the arcs overlap too much.

## What was known, and by whom

- **Ramin Naimi and Jeffrey Shaw,** [*Induced subgraphs of Johnson graphs*](https://doi.org/10.2140/involve.2012.5.25), Involve 5 (2012), 25–37 ([arXiv:1008.0595](https://arxiv.org/abs/1008.0595)): the graphs $`\Delta_i`$, the cases i ≤ 6, and the conjecture (p. 31) "$`\Delta_i`$ is JIS if and only if i is odd", where JIS means labellable.
- **M. Aslam Malik and Akbar Ali,** *The graph Δ₂ₙ₋₁ is an induced subgraph of a Johnson graph*, Int. J. Contemp. Math. Sciences 7 (2012), no. 8, 369–376: **the odd half** (Theorem 2.1).
- **The repository [LUOLINGc325/EDGE-Public](https://github.com/LUOLINGc325/EDGE-Public),** folder `papers/johnson-triangle-chain-parity` (in Chinese, first public on 25 November 2026): **the even half,** by following one element along the chain, and so the whole conjecture. It also gives the least size of the sets for odd i: 2 for i = 1 and i = 3, and 3 for every odd i ≥ 5. We found the same argument for the even half later, without knowing of this paper, and claim nothing for it.
- **DeVos, Dyck, Jedwab and Simon (2020):** the term *minimally unlabellable*, proofs for the list of the four such graphs with six points, and the theorem on the even wheels. For the four such graphs with at most five points, among them $`\Delta_2`$, they name several earlier sources (their Theorem 3.3).
- **M. Aslam Malik and Akbar Ali,** *Some results on induced subgraphs of Johnson graphs*, Int. Math. Forum 7 (2012), 445–454: the list of the four graphs with six points (p. 452), and that the even wheels are not labellable (p. 453), both without a written proof.

**What we add:** the labellings of $`\Delta_i`$ with one point removed for even i ≥ 6, and so the theorem.

## What is not proved

- A description of all minimally unlabellable graphs. This is a much larger question.
- Which other graphs of a similar form are minimally unlabellable, for example with longer paths in place of w. One such graph is known and occurs above: two triangles with a path of two points in place of w. It is graph (ii) in Claim 3.6 of DeVos and others.

## Check it yourself

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

Set `PYTHON` to choose an interpreter.

[check.py](check.py) checks the example, and for every even i from 6 to 98 a labelling of each graph that arises from $`\Delta_i`$ by removing one point. For i ≤ 8 it decides by a complete search whether $`\Delta_i`$ is labellable. For i = 2, 4, 6 it does the same for every graph with one point removed. It also compares $`\Delta_2`$ and $`\Delta_4`$ without v5 with the graphs in the paper of DeVos and others ([check.out](check.out)). The general statement rests on the proof in [PROOF.md](PROOF.md).

## Not checked

- The proofs in the paper in EDGE-Public. We read its statements and its proof for even i, in Chinese, but did not check its part on the least set sizes.
- The proofs in the paper of Malik and Ali. Our proof does not use them.
- The quotation from Naimi and Shaw was compared with the text extracted from the PDF, where the letter Δ is lost. The quotation from p. 19 of DeVos and others was compared with the page image.

## Use of AI

The proofs, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Naimi and Shaw for the graphs, Malik and Ali and the repository EDGE-Public for the parity theorem, and DeVos, Dyck, Jedwab and Simon for minimally unlabellable graphs.
