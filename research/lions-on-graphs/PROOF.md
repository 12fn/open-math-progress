# Two lions that must move together: the proof

This page belongs to [README.md](README.md), which also has the references and the status. Section 1 has the rules and the theorem, Section 2 the clearing, Section 3 the proof that no polite clearing exists, Section 4 remarks.

## 1. Rules and theorem

We use the rules of Bertschinger, Reddy and Mann (page 17:1 to 17:2). A state is given by the places of the k lions and by the set of clean vertices. All other vertices are *dirty*. At the start exactly the vertices with a lion are clean. In one step every lion stays or goes to a neighbour, all at the same time. After the step a vertex z is clean if

- a lion is on z after the step, or
- z was clean before the step, and every edge from z to a vertex that was dirty before the step is used by a lion in this step.

The lions win if at some time all vertices are clean. This is a *clearing*. It is *polite* if at most one lion moves in each step. It is *non-stacked* if there are never two lions on the same vertex.

**The graph G_k** (k ≥ 2) has the vertices x, y, 1, 2, 3 and k − 2 more vertices, which form the set W. All pairs are joined by an edge, except the pair x, y and the three pairs among 1, 2, 3. So G_k has k + 3 vertices. G_2 is the complete bipartite graph K_{2,3}.

**Theorem.** For every k ≥ 2 the graph G_k has a non-stacked clearing with k lions, but no polite clearing with k lions, not even with stacking. With k + 1 lions it has a polite clearing.

## 2. The clearings

**k lions, non-stacked.** One lion stays on each vertex of W all the time. So W stays clean and never makes anything dirty. The other two lions go

x, 1 → 2, y → x, 3 → 1, y.

(The first lion goes x → 2 → x → 1, the second one 1 → y → 3 → y.)

- *Step 1.* The edges x2 and 1y are used. Before the step 2, 3 and y are dirty. The vertex 1 stays clean: its only dirty neighbour is y, and the edge 1y is used. The vertex x becomes dirty again, because of 3. Now 1, 2, y are clean.
- *Step 2.* The edges 2x and y3 are used. Before the step x and 3 are dirty. The vertex 2 stays clean: its only dirty neighbour is x, and 2x is used. The vertex y stays clean: its only dirty neighbour is 3, and y3 is used. The vertex 1 becomes dirty again, because of x. Now 2, 3, x, y are clean.
- *Step 3.* The edges x1 and 3y are used. Before the step only 1 is dirty. The vertex x stays clean, as x1 is used. The vertices 2 and 3 are not neighbours of 1. A lion comes to 1. Now everything is clean.

**k + 1 lions, polite.** Put lions on W, x, y and 1. The last lion goes 1 → x → 2 → x → 3. The vertices 1, 2, 3 have all their neighbours in W ∪ {x, y}, where a lion stands all the time. So they stay clean after the visit. (On x there are two lions for a moment. By Theorem 3.6 of the paper there is then also a non-stacked clearing with k + 1 lions. The program finds one that is polite and non-stacked for k = 2, …, 5.) ∎

## 3. No polite clearing with k lions

Suppose there is one. We go backwards from the end. We write Q = W ∪ {x, y}. This set has k vertices, and each of 1, 2, 3 is joined exactly to the vertices of Q. The letters i, j stand for two different numbers among 1, 2, 3, and q for x or y.

**The rules for a polite step.** In a step let one lion go from u to v. (If nobody moves, there is no u and no v.) If a vertex z is clean and has no lion after the step, then z was clean before, and

- (R1) z had no dirty neighbour before the step, or
- (R2) z = u, and v was the only dirty neighbour of z before the step.

If z is dirty after the step, then

- (R3) z was dirty before the step, or it had a dirty neighbour then. And no lion is on z after the step.

**The last step.** Take the first time at which everything is clean. This is not the start, as there are fewer lions than vertices. Before the last step some vertex was dirty. A dirty vertex has no lion on it, and it becomes clean only if a lion comes. Only one lion moved, so v was the only dirty vertex. After the step at least 3 vertices have no lion. By (R1) and (R2) each of them is u or is not joined to v. But a vertex has at most two others that it is not joined to, and only 1, 2, 3 have two. So v is one of 1, 2, 3. Exactly 3 vertices have no lion after the step, namely u and the other two numbers. And u is joined to v, so u is in Q. Hence before the last step we had the state

> **S:** one lion on each vertex of Q, exactly one dirty vertex, and this is a number j.

**Before S.** Take the first time at which a state of the kind S occurs. It is not the start, as two numbers are clean without a lion. Call them i and i′. In the step before, somebody moved: otherwise i and i′ had no dirty neighbour by (R1), so Q was clean, j was the only dirty vertex, and the state S occurred earlier. So a lion went from u to v, and v is in Q, as after the step all lions are in Q. At least one of i, i′ is not u. By (R1) all its neighbours were clean, so Q was clean. Now i and i′ are clean before the step too. As not everything was clean yet, the only dirty vertex was j. So u ≠ j, and before the step we had the state

> **T:** lions on all vertices of Q except v, where v is a vertex of Q; one more lion on a vertex u that is in Q − v or is a number different from j; exactly one dirty vertex, the number j.

So v is clean and has no lion. At least one number i is clean and has no lion.

**Before T.** The state T is not the start, as v is clean without a lion. In the step that led to T let a lion go from u′ to v′, if somebody moved. Note that v is joined to j.

- *Suppose that v = u′.* Let i be a number that is clean and has no lion in T. Then i ≠ u′. By (R1) for i, all of Q was clean before the step. By (R3) for j, j was dirty before the step, as its neighbours are the vertices of Q. By (R2) for v, v′ = j. But then a lion is on j in T. This is false.
- *So v is not u′.* By (R1) for v, all neighbours of v were clean, and in particular j. By (R3) for j, some vertex of Q was dirty. So a number that is clean and has no lion in T must be u′, by (R1). Hence there is only one such number, i = u′. The third number i′ has a lion in T, so u = i′. By (R2) for i, v′ was the only dirty vertex of Q. The vertex v′ was dirty and v had no dirty neighbour, so v and v′ are not joined. They are different, as T has no lion on v. Two different vertices of Q that are not joined are x and y.

So T was of the following kind, with q = v′:

> **A:** lions on W, on one vertex q of x, y, and on one number i′; exactly one dirty vertex, and this is a number j ≠ i′.

And what was before A? The lion on q has come from the third number i. The other lions did not move. All neighbours of v were clean, that is, W and 1, 2, 3. Also v was clean, and q was dirty. So this was the state

> **B:** lions on W and on two numbers i, i′; exactly one dirty vertex, and this is q, one of x, y.

**Before B.** Let p be the other one of x, y, and j the third number. Both are clean without a lion. So B is not the start. In the step that led to B let a lion go from u″ to v″, if somebody moved. Note that j is joined to q.

- *Suppose that j = u″.* Then p ≠ u″. By (R1) for p, the vertices of W and 1, 2, 3 were clean before the step. These are all neighbours of q, so q was dirty by (R3). By (R2) for j, v″ = q. But then a lion is on q in B. This is false.
- *So j is not u″.* By (R1) for j, all of Q was clean. By (R3) for q, q had a dirty neighbour, and this was one of 1, 2, 3. It is a neighbour of p too. So p = u″ by (R1), and v″ was the only dirty neighbour of p by (R2). So v″ was the only dirty vertex. As a lion is on v″ in B, v″ is i or i′. The other lions did not move. So before the step there were lions on W, on p and on the other one of i, i′, and the only dirty vertex was the number v″. This is a state of the kind A.

**The end.** Before a state of the kind A there was always one of the kind B, and before B always one of the kind A. None of them is a start. So we could go back for ever. But the clearing has a first moment. This is a contradiction. ∎

We never used that lions avoid each other. So stacking does not help polite lions here.

## 4. Remarks

**K_{2,3} has the smallest possible number of vertices.** The program tries all connected graphs with at most 5 vertices. With at most 4 vertices, polite lions and non-stacked lions are always equally strong. With 5 vertices there are exactly two exceptions: K_{2,3}, and K_{2,3} with one more edge between two of the vertices 1, 2, 3. This is a computation, not a hand proof. Graphs that are not connected give no smaller example: the lions of each component play on their own, and polite lions can clear one component after the other, while the others wait at their start.

**The converse direction.** By Theorem 3.6 of the paper, a polite clearing with k lions gives a non-stacked clearing with k lions. So the graphs with a polite clearing with k lions are a proper part of the graphs with a non-stacked clearing with k lions, for every k ≥ 2. For k = 1 both notions are the same, as one lion is always polite and never stacked.
