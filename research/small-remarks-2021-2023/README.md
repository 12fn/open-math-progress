# Small remarks on two published conjectures

Two short, separate remarks. Each one shows that a conjecture in a published paper is true, with a proof of a few lines.

1. [Bets on the directions of arrows](#1-bets-on-the-directions-of-arrows) (E. Kummerfeld, 2021). This is an instance of de Finetti's coherence theorem.
2. [Twisted grids on the Klein bottle](#2-twisted-grids-on-the-klein-bottle) (J. Đokić, K. Doroslovački and O. Bodroža-Pantić, 2023). Turning the picture gives the proof.

> **Checking status (23 December 2026):** short hand proofs, with computer tests. The notes behind both remarks were refereed once, by separate AI sessions. They found the proofs right and corrected details of the statements. These corrections were proved again when this page was written. Another separate AI session then read this page and both proofs line by line, compared the quotations with the papers, and counted the numbers for m = 4 with its own program. It found no error. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier proof of either conjecture in the places where we looked. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md). The longer preprint [arXiv 2210.11527](https://arxiv.org/abs/2210.11527) of the second paper was searched for key words, not read in full.

---

## 1. Bets on the directions of arrows

**In short. The conjecture is true, and it is an instance of a classical theorem of B. de Finetti:** whoever has beliefs that do not fit together can be led into a collection of bets that loses money in every case. Here the beliefs are about the directions of arrows in a diagram of causes and effects. Often the data do not decide between several such diagrams. Then the common picture has some edges without a direction. E. Kummerfeld asked: if somebody's beliefs about the single edges do not come from any probabilities for the whole diagrams, can we always find bets that look fair to this person, but lose for every diagram? Yes, always.

**Source.** E. Kummerfeld, *A simple interpretation of undirected edges in essential graphs is wrong*, PLOS ONE 16 (2021), e0249415, [doi 10.1371/journal.pone.0249415](https://doi.org/10.1371/journal.pone.0249415), section "Conjecture":

> **Conjecture 1.** Given an essential graph *G*, if an agent *α* has beliefs *P<sub>α</sub>*(*A*, *B*) that are not consistent with any *P<sub>G</sub>* over all DAGs *D* ∈ *G*, i.e. if
>
> ¬∃*P<sub>G</sub>* ∀*A*,*B* *P<sub>α</sub>*(*A*, *B*) = ∑<sub>*D*∈*G*</sub> *P<sub>G</sub>*(*D*) · *I<sub>O</sub>*(*A*, *B*, *D*)
>
> then they can be Dutch booked with a CEOB, i.e. there exists a CEOB *E* s.t.
>
> ∀*D* ∈ *G* ∑<sub>*C*∈*E*</sub> *δ<sub>C</sub>*(*D*) < 0 and ∑<sub>*C*∈*E*</sub> [*P<sub>α</sub>*(*A*, *B*) · *δ<sub>C</sub>*(*A*, *B*) + (1 − *P<sub>α</sub>*(*A*, *B*)) · *δ<sub>C</sub>*(*B*, *A*)] ≥ 0

**The words.** A *DAG* is a diagram of arrows without a directed cycle. An *essential graph* G stands for a finite set of DAGs that differ in the directions of some edges. These edges are drawn without a direction. P<sub>α</sub>(A, B) is the agent's probability for the arrow A → B, and I<sub>O</sub>(A, B, D) is 1 if this arrow is in D, and 0 if not. A *bet* on an undirected edge pays R if the arrow is A → B in the true diagram, and L if it is B → A. R and L are any real numbers. A *CEOB* is a nonempty collection of bets, and δ<sub>C</sub> is what the bet C pays.

We read "∀A, B" as "for all A and B that are joined by an undirected edge of G", because bets are defined only for these. Without this the statement would fail for a trivial reason: if G is A → C ← B, a belief 1/2 for A → C does not fit, but there is no edge to bet on.

**Example by hand.** G is the path A − B − C, where A → B ← C is excluded. So there are three diagrams: A → B → C, A ← B ← C and A ← B → C. Somebody believes A → B with probability 0.9 and B → C with probability 0.2. This does not fit together, because A → B forces B → C. Offer these two bets:

| | if the arrow goes to the right | if it goes to the left | expected value for the agent |
|---|---|---|---|
| on A − B | +1 | −9 | 0.9 · 1 − 0.1 · 9 = 0 |
| on B − C | −8 | +2 | −0.2 · 8 + 0.8 · 2 = 0 |

Both look fair to the agent. But the total is 1 − 8 = −7 for A → B → C, −9 + 2 = −7 for A ← B ← C, and −9 − 8 = −17 for A ← B → C.

**What is proved.** *Conjecture 1 is true. The beliefs P<sub>α</sub>(A, B) and P<sub>α</sub>(B, A) need not add up to 1.*

*Proof.* Let U be the set of the ordered pairs (A, B) that are joined by an undirected edge. The beliefs are a point q in the space **R**<sup>U</sup>. For each D in G let u(D) be the point with the coordinate 1 at (A, B) if A → B is in D, and 0 if not. The beliefs are consistent if and only if q lies in the convex hull K of the finitely many points u(D). This hull is compact.

Let q be outside K. Let z be the point of K nearest to q, and w = q − z ≠ 0. Then w · y ≤ w · z for all y in K, and w · z = w · q − |w|². So

```math
w\cdot u(D)<w\cdot q\qquad\text{for every } D\in G .
```

For each pair e = (A, B) with w<sub>e</sub> ≠ 0 take the bet with

```math
R=w_e(1-q_e),\qquad L=-w_e\,q_e .
```

There is at least one such pair. The expected value of this bet for the agent is q<sub>e</sub>w<sub>e</sub>(1 − q<sub>e</sub>) − (1 − q<sub>e</sub>)w<sub>e</sub>q<sub>e</sub> = 0. For the diagram D it pays w<sub>e</sub>(u(D)<sub>e</sub> − q<sub>e</sub>). So all bets together have the expected value 0 and pay w · u(D) − w · q < 0 for every D. ∎

**Two additions.**

- The agent may want a positive expected value. Add the same small ε > 0 to every R and every L. Then the expected value is positive, and the total is still negative for each of the finitely many D.
- Theorem 2 of the paper says that beliefs which come from probabilities for the DAGs are safe. Together: *if an agent accepts every collection of bets with an expected value of at least 0, then there is no Dutch book of this kind if and only if the beliefs come from a probability distribution over the DAGs of G.* The one direction is the conjecture. For the other one, the expected value is then the mean of the totals over the DAGs, so not all totals can be negative.

**What was known, and by whom.** De Finetti's theorem says: beliefs about finitely many events avoid a sure loss if and only if they lie in the convex hull of the 0/1-points of the possible cases. Here the events are "this edge points this way". So the mathematics is old, and only the application to Kummerfeld's question is written down here. We know the theorem in this form from quotations and did not read the original works. The proof above is complete without them.

**What is not proved.** We say nothing about how large the sure loss can be, or how few bets are enough. Nothing in the paper's other results changes.

---

## 2. Twisted grids on the Klein bottle

**In short.** Take a sheet of squared paper with m rows, and glue the upper to the lower edge, so that you get a tube. Now join the two ends of the tube, but with a reflection. The result is a grid on a *Klein bottle*. Before gluing, one end can be turned by p rows, so there are m ways to do it. In how many ways can the grid be covered by separate closed paths, such that every crossing lies on exactly one path? J. Đokić, K. Doroslovački and O. Bodroža-Pantić noticed in their computed numbers that the twist p seems to matter very little: not at all if m is odd, and only through "even or odd" if m is even. They posed this as a conjecture. It is true for a simple reason: turning the whole tube by one row changes the twist by 2. So the grids themselves are the same, and not only the numbers.

**Source.** J. Đokić, K. Doroslovački, O. Bodroža-Pantić, *A Spanning Union of Cycles in Thin Cylinder, Torus and Klein Bottle Grid Graphs*, Mathematics 11 (2023), 846, [doi 10.3390/math11040846](https://doi.org/10.3390/math11040846), page 16:

> **Conjecture 1.** If *m* is odd, then the generating function 𝓕<sup>KB</sup><sub>*m*,*p*</sub>(*x*) ≝ ∑<sub>*n*≥1</sub> *f*<sup>KB</sup><sub>*m*,*p*</sub>(*n*)*x*<sup>*n*</sup> is invariant under a change in the value *p* (0 ≤ *p* ≤ *m* − 1). If *m* is even, then the values *f*<sup>KB</sup><sub>*m*,*p*</sub>(*n*) depend only on the parity of *p*.

**The words.** The tube is the grid C<sub>m</sub> × P<sub>n+1</sub> with m rows (counted mod m) and n + 1 columns. Its first column has the points B₁, …, B<sub>m</sub>, its last column D₁, …, D<sub>m</sub>. The graph KB<sub>m</sub><sup>(p)</sup>(n) arises by identifying B<sub>i</sub> with D<sub>m−i+p+1</sub> for every i, "without duplicating edges" (pages 2 and 3). So the edges of the glued column are taken once. For n ≤ 2 there can be loops and parallel edges along the rows. They are kept, as in the paper. A *2-factor* is a set of edges with exactly two edge ends at every point, and f<sup>KB</sup><sub>m,p</sub>(n) is the number of 2-factors.

**Example by hand.** Let m = 3. With the twist p = 0 the pairs are B₁D₃, B₂D₂, B₃D₁. Call row 1 now row 2, row 2 row 3 and row 3 row 1, in all columns. The tube looks the same as before, but the pairs are now B₂D₁, B₃D₃, B₁D₂. This is the rule for the twist p = 2, B<sub>i</sub> with D<sub>3−i</sub>. Once more, and we get the twist p = 4, which is the same as p = 1. So all three grids are the same.

**What is proved.** *For all integers s the graphs KB<sub>m</sub><sup>(p)</sup>(n) and KB<sub>m</sub><sup>(p+2s)</sup>(n) are isomorphic. So every number that depends only on the graph is the same for all p if m is odd, and depends only on the parity of p if m is even. In particular Conjecture 1 is true.*

*Proof.* Turn the tube by s rows, so that row i goes to row i + s in every column. This maps the tube to itself. The pair B<sub>i</sub>, D<sub>p+1−i</sub> goes to B<sub>i+s</sub>, D<sub>p+1−i+s</sub>. With i′ = i + s the second index is (p + 2s) + 1 − i′. This is the rule for the twist p + 2s. So the turned tube is glued by the rule for p + 2s, and the turn gives an isomorphism of the glued graphs, with loops and parallel edges. If m is odd, every number mod m is of the form 2s, so all twists are reached from one. If m is even, all twists with the same parity are reached. ∎

The same proof in the language of the paper: there the number is the trace of R<sup>p</sup>HT<sup>n</sup>, where R turns the rows, H reflects them, and T is the transfer matrix. Since T commutes with R, and HR = R<sup>−1</sup>H, the matrix R<sup>s</sup>(R<sup>p</sup>HT<sup>n</sup>)R<sup>−s</sup> is R<sup>p+2s</sup>HT<sup>n</sup>, and it has the same trace.

**The two parities.** The conjecture does not say that even and odd twists give different numbers. In all cases that we computed with even m ≥ 4 they do (m = 4, 6, 8 and n ≤ 5). For example, for m = 4:

| n | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| p even | 18 | 42 | 522 | 1650 | 16818 |
| p odd | 6 | 102 | 258 | 2934 | 10506 |

The second line agrees with page 15 of the paper, also in the next three values given there.

**What was known, and by whom.** The question, the numbers and the method of transfer matrices are due to Đokić, Doroslovački and Bodroža-Pantić. For the torus they proved a similar statement with a trace argument (Theorem 7 of the paper).

**What is not proved.** We did not show that the two parities differ for every even m and every n. **We did not read the longer version of the paper, arXiv 2210.11527, in full.** It states the same conjecture as its Conjecture 1. A search for key words found no proof for the Klein bottle, but it may still contain this remark.

---

## Check it yourself

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

Set `PYTHON` to choose an interpreter. [check.py](check.py) uses exact arithmetic. For Remark 1 it tests the example and builds bets for random beliefs on seven small graphs. For Remark 2 it tests the isomorphism for 3 ≤ m ≤ 10 and n ≤ 6, and counts the 2-factors for 3 ≤ m ≤ 8 and n ≤ 5 ([check.out](check.out)).

## Use of AI

The notes, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Kummerfeld, and Đokić, Doroslovački and Bodroža-Pantić, for the questions.
