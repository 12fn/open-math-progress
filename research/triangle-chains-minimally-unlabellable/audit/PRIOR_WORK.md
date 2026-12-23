# Prior work: triangle chains and minimally unlabellable graphs

Search date: 23 December 2026. Done by separate AI sessions (Claude, Anthropic).

## The parity theorem: Δ_i is labellable exactly for odd i. Known.

| Source | What it has |
|---|---|
| R. Naimi and J. Shaw, Involve 5 (2012), 25–37 | the conjecture, p. 31, the cases i ≤ 6, and the alternation of the two types of triangles |
| M. Aslam Malik and Akbar Ali, Int. J. Contemp. Math. Sciences 7 (2012), no. 8, 369–376 | odd i (Theorem 2.1) |
| [LUOLINGc325/EDGE-Public](https://github.com/LUOLINGc325/EDGE-Public), `papers/johnson-triangle-chain-parity`, `paper.zh.md`, first public commit 25 November 2026 | even i, by the same argument as in PROOF.md, Section 3, and the least set size for odd i: 2 for i = 1, 3 and 3 for odd i ≥ 5 |

The repository was found by a search of GitHub on 23 December 2026, after our own proof had been written. The earlier search in the literature had not found it. This page was then rewritten, and only the minimality is offered as an addition.

## Minimality. Known for i = 2. For even i ≥ 6 not found, but the search is weak.

| Source | Result |
|---|---|
| M. DeVos, A. Dyck, J. Jedwab and S. Simon, *Which graphs occur as γ-graphs?*, Graphs Combin. 36 (2020), 1219–1246, manuscript read | one infinite family (the wheels with an even number n ≥ 6 of vertices, Theorem 5.1 (ii)), all minimally unlabellable graphs with at most six vertices, one graph with seven vertices. Δ_2 is graph (iii) of Theorem 3.3. The graphs Δ_i are not mentioned as a family |
| M. A. Malik and A. Ali, *Some results on induced subgraphs of Johnson graphs*, Int. Math. Forum 7 (2012), 445–454 | the family Δ_i does not occur. The four minimally unlabellable graphs with six vertices are listed on p. 452, among them Δ_4 without v5, and p. 453 says that the even wheels are not labellable, both without a written proof |
| Papers citing Naimi and Shaw (OpenCitations: four), and D. Pálvölgyi, DMTCS 20:1 (2018) | by title or in part: none treats Δ_i |
| zbMATH, and DataCite for 2025 and 2026 | nothing |

**Not read, and worth a look by a person.**

- The folders `johnson-representation-size` and `johnson-induced-diameter` in the same repository EDGE-Public. Read in part and searched for minimal or unlabellable graphs on 23 December 2026: the first is on the least size of the sets, the second on distances. Neither treats the question of this page.
- A booklet by A. Ali and M. A. Malik, *Some Results on Induced Subgraphs of Johnson Graphs* (Lambert, 2018). By its description it contains the odd half.
- The papers that cite DeVos, Dyck, Jedwab and Simon were not searched for this question.

**Limits.** The minimality theorem was written down after the literature search and before the search of GitHub was evaluated. No search was made for it under the words "minimally unlabellable" beyond the sources above.
