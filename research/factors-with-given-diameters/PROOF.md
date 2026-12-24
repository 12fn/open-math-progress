# Three factors with given diameters: the proof

This page belongs to [README.md](README.md), which has the question, the references and the status. No human expert has read it. Section 1 has the statement, Section 2 the constructions, Section 3 the translation into point sets, Sections 4 to 6 the proof by hand, Section 7 the 14 finite cases that a computer has checked, and Section 8 the smallest triples.

## 1. The statement

A *factor* of the complete graph K_n is a subgraph with all n vertices. A *decomposition* of K_n into three factors puts every edge into exactly one of them. F(a, b, c) is the least n for which K_n has a decomposition into three factors with the diameters a, b, c. All diameters here are finite, so all factors are connected.

**Theorem.** Let 3 ≤ a ≤ b ≤ c. Then F(a, b, c) is

| diameters | F(a, b, c) | exceptions |
|---|---|---|
| a ≥ 6 | a + b + c − 8 | F(6, 6, 6) = 9 |
| a = 5, b ≥ 7 | b + c − 3 = a + b + c − 8 | |
| a = 5, b = 5 or 6 | b + c − 4 = a + b + c − 9 | |
| a = 4 | the larger one of c + 1 and b + c − 5 | F(4, 4, 4) = 6 |
| a = 3 | the larger one of c + 1 and b + c − 6 | F(3, 3, 3) = F(3, 4, 4) = 6, F(3, 3, 4) = F(3, 3, 5) = F(3, 4, 5) = 7 |

**Corollary.** Let f(d) = F(d, d, d). Then f(3) = f(4) = f(5) = 6, f(6) = 9, and f(d) = 3d − 8 for every d ≥ 7. So f(d) = 3d − 10 holds for no d. The only d with f(d) = 3d − 8 and f(d − 1) < 3(d − 1) − 8 is d = 7.

For the corollary: 3d − 10 is 8 for d = 6 and 5 for d = 5, and for d ≤ 4 it is at most 2, but K_n with n ≤ 2 has no such decomposition. (For d = 1 there is no decomposition at all, and for d = 2 clearly f(2) ≥ 3.) Next, f(d) = 3d − 8 fails for d = 3, 4, 5, 6, because 3d − 8 is 1, 4, 7, 10. For d ≤ 2 the number 3d − 8 is negative. For d = 7 we have f(7) = 13 and f(6) = 9 < 10. For d ≥ 8 we have f(d − 1) = 3(d − 1) − 8.

## 2. The constructions

Let F_1, F_2, F_3 be a decomposition of K_n with diameters d_1, d_2, d_3 ≥ 2. Let I be a set of indices, and choose a vertex v_i for each i in I. We say that the v_i are *ends* if

- (E1) v_i has exactly one neighbour u_i in F_i, and some vertex has distance d_i from v_i in F_i;
- (E2) the v_i are different from each other, and no u_i is one of the v_j (i, j in I);
- (E3) for each i in I there is an index c = c(i) ≠ i such that in F_c the vertex u_i has distance at most 2 from every neighbour of v_i.

**Lemma 1.** If the v_i are ends and i is in I, then K_{n+1} has a decomposition with d_i + 1 in place of d_i and the other two diameters unchanged, again with ends for the same set I.

*Proof.* Add a vertex w. Put the edge wv_i into F_i and the edge wu_i into F_c, c = c(i). For each other vertex t put wt into the factor that contains v_i t. This is never F_i, because u_i is the only neighbour of v_i in F_i. Let e be the third index.

*F_i.* Here w hangs on v_i and has no other neighbour. So old distances stay, and w has distance 1 + dist(v_i, t) from each old t. By (E1) the diameter is now d_i + 1, and w is at this distance from some vertex.

*F_e.* Here w has the same neighbours as v_i. So a path through w can use v_i instead, and old distances stay. The distance from w to t ≠ v_i is the one from v_i to t. The distance from w to v_i is 2, because v_i has a neighbour in the connected graph F_e. So the diameter stays.

*F_c.* Here w has the neighbours of v_i, and u_i. A shortest path between old vertices that uses w between two neighbours of v_i can use v_i instead. If it goes from u_i through w to a neighbour t of v_i, then by (E3) there was a way of length at most 2 from u_i to t before. So old distances stay. The distances from w are at most those from v_i, and w has distance 2 from v_i. So the diameter stays.

*The new ends.* Take w for index i, with the only neighbour v_i in F_i, and keep v_j for j ≠ i. (E1) holds for w. For j ≠ i, the vertex v_j gets a further neighbour in F_j only if it is u_i, or if v_i is a neighbour of v_j in F_j, that is v_i = u_j. Both are excluded by (E2). Distances between old vertices are the same in F_j and the diameter is the same, so (E1) holds for v_j. (E2) is clear: the new neighbour is v_i, which is no longer an end. (E3) for w holds with the index e: the neighbours of w in F_e are the neighbours of v_i, at distance 1 from v_i. (E3) for v_j with the old index c(j): if v_j has no new neighbour in F_{c(j)}, nothing changes. If w is a new neighbour, then c(j) ≠ i, because in F_i the only neighbour of w is v_i. As v_j ≠ u_i, v_i was a neighbour of v_j in this factor, so dist(u_j, v_i) ≤ 2. In the factors other than F_i, each neighbour of v_i is a neighbour of w. As u_j ≠ v_i by (E2), dist(u_j, w) ≤ dist(u_j, v_i) ≤ 2. ∎

**The decomposition of K_7.** Take the vertices 0, …, 6 and three copies of one graph, a 4-cycle with a tail of three edges:

- F_1: tail 0 – 1 – 2 – 3, cycle 3 – 4 – 5 – 6 – 3;
- F_2: tail 3 – 5 – 2 – 6, cycle 6 – 0 – 4 – 1 – 6;
- F_3: tail 6 – 4 – 2 – 0, cycle 0 – 3 – 1 – 5 – 0.

These are 21 different edges, so they are all edges of K_7. Each diameter is 5. The vertices 0, 3, 6 are ends: v_1 = 0 and u_1 = 1 are opposite corners of the cycle of F_2, so they have the same neighbours there. In the same way v_2 = 3 and u_2 = 5 are opposite in F_3, and v_3 = 6 and u_3 = 4 are opposite in F_1. This is (E3). So by Lemma 1

**F(a, b, c) ≤ a + b + c − 8 for all a, b, c ≥ 5.** (1)

This is a part of Theorem 6 in the paper of Bosák, Rosa and Znám, as quoted by Hrnčiar. The proof here does not use that paper.

**The other upper bounds** come from 19 more tables in [check.py](check.py), with 6 to 9 vertices. The last column says which diameters can be made longer by Lemma 1; each step costs one vertex.

| start | n | can grow | gives |
|---|---|---|---|
| (3, 3, 6), (3, 4, 6), (3, 6, 6) | 7 | c | F(3, b, c) ≤ c + 1 for b = 3, 4, 6 and c ≥ 6 |
| (3, 5, 5) | 6 | c | F(3, 5, c) ≤ c + 1 for c ≥ 5 |
| (3, 7, 7) | 8 | b, c | F(3, b, c) ≤ b + c − 6 for b, c ≥ 7 |
| (4, 4, 5), (4, 5, 5) | 6 | c | F(4, b, c) ≤ c + 1 for b = 4, 5 and c ≥ 5 |
| (4, 6, 7) | 8 | b, c | F(4, b, c) ≤ b + c − 5 for b ≥ 6, c ≥ 7 |
| (5, 5, 6) | 7 | c | F(5, 5, c) ≤ c + 1 for c ≥ 6 |
| (5, 6, 6) | 8 | c | F(5, 6, c) ≤ c + 2 for c ≥ 6 |
| (3, 3, 3), (3, 4, 4), (4, 4, 4), (5, 5, 5) | 6 | – | single values |
| (3, 3, 4), (3, 3, 5), (3, 4, 5), (4, 6, 6) | 7 | – | single values |
| (6, 6, 6) | 9 | – | single value |

Together with (1) this gives all upper bounds of the theorem.

## 3. Lower bounds: points in a box

Take a decomposition of K_n with diameters a, b, c. In F_1 choose a vertex from which some vertex has distance a, and let x(v) be the distance from it in F_1. Define y(v) and z(v) in the same way with F_2 and F_3. So each vertex becomes a point (x, y, z) with integer coordinates, and different vertices may give the same point. The n points satisfy

- (P1) x takes all values 0, …, a, y all values 0, …, b, and z all values 0, …, c;
- (P2) any two points differ by at most 1 in at least one coordinate. (The edge between the two vertices lies in one of the factors.)

Call a finite family of points with (P1) and (P2) a *configuration* for (a, b, c). From now on we forget the graphs. The *savings* are s = a + b + c + 3 − n. If no configuration for (a, b, c) has s ≥ S, then F(a, b, c) ≥ a + b + c + 4 − S.

**Theorem 2.** Let a ≤ b ≤ c.

- Class I: if a ≥ 6 and (a, b, c) ≠ (6, 6, 6), or if a = 5 and b ≥ 7, then no configuration has s ≥ 12.
- Class II: if (a, b) = (5, 6), or a = 4 and b ≥ 7, or a = 3 and b ≥ 8, then no configuration has s ≥ 13.

So F ≥ a + b + c − 8 in class I and F ≥ a + b + c − 9 in class II. These are the lower bounds c + 2, b + c − 5 and b + c − 6 of the theorem. Clearly F(a, b, c) ≥ c + 1. The rest is F(6, 6, 6) ≥ 9 and the small values for a = 3 and 4; see Section 8.

**Words.** A *level* is a value of one coordinate, together with the points that have this value. Two points are x-*close* if their x differs by at most 1, and x-*far* otherwise; the same for y and z. A point is x-*alone* if no other point has the same x.

**Three ways to make a configuration smaller.** They keep (P1) and (P2).

- (R1) Remove a point that is not alone in any coordinate. Then s grows by 1.
- (R2) Suppose that one coordinate has a level k with m ≥ 1 points, and that no level of another coordinate has all its points on level k. Remove these m points and lower all values above k by 1. No difference of two values grows. The range of this coordinate is now shorter by 1, and the savings are s − 1 + m ≥ s.
- (R3) Merge the levels k and k + 1 of one coordinate, by lowering all values above k by 1. The range is shorter by 1, and the savings are s − 1.

## 4. A smallest counterexample

Suppose that Theorem 2 is false for one of the two classes, and let S = 12 if this is class I and S = 13 if it is class II. Take a counterexample in this class with the smallest a + b + c, and among these one with the smallest n. Call a coordinate *movable* if the triple stays in its class when the range of this coordinate is shortened by 1 (and the triple is sorted again). Then

- (M1) every point is alone in some coordinate, by (R1);
- (M2) if a coordinate is movable, then each of its levels contains all points of some level of another coordinate, by (R2). In particular, a point that is alone in a movable coordinate is also alone in another one;
- (M3) if some coordinate is movable, then s = S exactly, by (R3).

These are all triples of the two classes:

| triple | movable | where |
|---|---|---|
| a ≥ 6, b ≥ 7; a = 5, b ≥ 8; a = 4, b ≥ 8; a = 3, b ≥ 9 | y and z | Section 5 |
| (5, 7, c), (6, 6, c) with c ≥ 8 | z | Section 6 |
| (5, 6, c) with c ≥ 7, (4, 7, c) with c ≥ 8, (3, 8, c) with c ≥ 9 | z | Section 6, then 7 |
| (6, 6, 7), (5, 7, 7), (5, 6, 6), (4, 7, 7), (3, 8, 8) | none used | Section 7 |

(For a ≥ 6 and b ≥ 7: after shortening y or z all ranges are at least 6 and one of them is at least 7.)

## 5. Two movable coordinates

Let y and z be movable. Let A be the set of points that are not x-alone. By (M1) such a point is alone in y or z, and then by (M2) in both. So **the points of A are alone in y and in z.** Let j be the number of x-levels with at least two points. There are a + 1 levels, so |A| = n − (a + 1) + j. In all cases below n > a + 1, so j ≥ 1. By (M3) we know n, and we get

- a ≥ 6, b ≥ 7: |A| = b + c − 10 + j ≥ 4 + j;
- a = 5, b ≥ 8: |A| = b + c − 10 + j ≥ 6 + j;
- a = 4, b ≥ 8: |A| = b + c − 11 + j ≥ 5 + j;
- a = 3, b ≥ 9: |A| = b + c − 11 + j ≥ 7 + j.

**(2) Each point p is x-far from at most 4 points of A.** Such a point q ≠ p must be y-close or z-close to p. As q is y-alone, its y is not that of p, so it is one less or one more. Only one point of A can have each of these two values. So there are at most two such q, and at most two for z.

There is a point on every x-level k. So **at least |A| − 4 points of A lie on the levels k − 1, k, k + 1.** (3)

**(4) There are no two sets of four points of A such that each point of the first set is x-far from each point of the second.** Otherwise 16 pairs would have to be y-close or z-close. But eight points with different y have at most 7 pairs of neighbouring values, and the same for z. That is at most 14.

*a ≥ 6.* Here |A| ≥ 5. By (3) for the levels 0, 3 and a, each of the disjoint sets of levels {0, 1}, {2, 3, 4}, {a − 1, a} has at least |A| − 4 ≥ 1 points of A. So j ≥ 3 and |A| ≥ 7. But also 3(|A| − 4) ≤ |A|, so |A| ≤ 6. Contradiction.

*a = 5.* Here |A| ≥ 7. By (3) each of {0, 1} and {4, 5} has at least |A| − 4 points of A. So j ≥ 2 and |A| ≥ 8. From 2(|A| − 4) ≤ |A| we get |A| = 8, with four points on {0, 1} and four on {4, 5}. This contradicts (4).

*a = 4.* Here |A| ≥ 6. By (3) each of {0, 1} and {3, 4} has at least |A| − 4 points of A. So j ≥ 2, |A| ≥ 7, and again |A| ≤ 8. If |A| = 8, there are four points on {0, 1} and four on {3, 4}, against (4). If |A| = 7, then j = 2. So A lies on one level u in {0, 1} and one level v in {3, 4}, with 3 points on one of them and 4 on the other. The 12 pairs between them are x-far. Seven points have at most 6 pairs with neighbouring values in y, and at most 6 in z. So both numbers are 6, and the y of the points of A are seven consecutive integers, and the z too. Let p be the point on the other level of {0, 1}. It is not in A, so its y is outside these seven integers, and it is y-close to at most one point of A. The same holds for z. But p is x-far from the at least 3 points on level v. Contradiction.

*a = 3.* Here |A| ≥ 8. A point on level 0 is x-far from the levels 2 and 3, so by (2) at most 4 points of A are there. A point on level 3 shows that at most 4 points of A are on the levels 0 and 1. So |A| = 8 and there are four on each side. Then j ≥ 2, so |A| ≥ 9. Contradiction.

## 6. One movable coordinate

Let z be movable. By (M1) and (M2) **every point is alone in x or in y.** Let N_1 = a + 1 and N_2 = b + 1 be the numbers of levels in x and y. In all cases below n is larger than N_1 and N_2, so at most N_1 − 1 = a points are x-alone and at most b are y-alone. Hence n ≤ a + b.

*(5, 6, c), (4, 7, c), (3, 8, c).* Here a + b = 11 and s = 13, so n = c + 1. As c > b, n is larger than N_1 and N_2. So c + 1 ≤ 11. This leaves c = 7, …, 10, then c = 8, 9, 10, and c = 9, 10, for Section 7.

*(5, 7, c), (6, 6, c) with c ≥ 8.* Here N_1 + N_2 = 14, a + b = 12 and s = 12, so n = c + 3. So n = 11 or 12, and z has n − 2 levels. Let A be the points that are not x-alone, and B those that are not y-alone. The points of A are y-alone, those of B are x-alone, and A and B are disjoint. Let j_1 ≥ 1 and j_2 ≥ 1 be the numbers of levels with at least two points in x and in y. Then |A| = n − N_1 + j_1 and |B| = n − N_2 + j_2. The sum is 2n − 14 + j_1 + j_2 ≤ n, so j_1 + j_2 ≤ 14 − n.

We use a simple remark. **(5) If U and V are not empty and every point of U is z-close to every point of V, then U ∪ V has at most 3 different values of z.** If U has values that differ by 2, then all V is at the middle value and U within 1 of it. If all differences in U are at most 1, and U has two values, then V has only these two values. If U has one value, V is within 1 of it.

*Case j_1 = j_2 = 1.* A lies on one level x = x_0 and B on one level y = y_0. Let A′ be the points of A that are y-far from y_0, and B′ the points of B that are x-far from x_0. The points of A have different y, all different from y_0. So |A′| ≥ |A| − 2, and in the same way |B′| ≥ |B| − 2. These sets are not empty, because |A| = n − N_1 + 1 ≥ 11 − 8 + 1 = 4 and the same for B. A point of A′ and a point of B′ are x-far and y-far, so they are z-close. By (5) A′ ∪ B′ has at most 3 values of z. There are at most n − (|A| + |B| − 4) = 16 − n other points, because |A| + |B| = 2n − 12. So there are at most 19 − n values of z. This is less than n − 2, because n ≥ 11. Contradiction.

*Case j_1 + j_2 = 3.* Then n = 11, z has 9 levels, and A ∪ B is everything. By symmetry let j_1 = 1 and j_2 = 2. (We only use that N_1 and N_2 are 6 and 8, or 7 and 7, or 8 and 6.) So A lies on one level x = x_0 and |A| = 12 − N_1 ≥ 4. B is the union of B_1 on the level y_1 and B_2 on the level y_2, with at least two points each, and |B| = 13 − N_2 ≥ 5. Let B′ be the points of B that are x-far from x_0. At most two points of B are not in B′. Let A_i be the points of A that are y-close to y_i. Points of A have different y, and never y_1 or y_2. So |A_1| ≤ 2 and |A_2| ≤ 2, and A_1 ∩ A_2 has at most one point. Every point of A outside A_i is z-close to every point of B′ ∩ B_i.

- *Both B′ ∩ B_1 and B′ ∩ B_2 are not empty, and some point p of A is in neither A_1 nor A_2.* Let ζ be its z. All points of B′ are z-close to p, so they are within 1 of ζ. All points of A outside A_1 ∩ A_2 are z-close to some point of B′, so they are within 2 of ζ. The remaining points are at most two of B and at most one of A. So there are at most 5 + 3 = 8 values of z. Contradiction.
- *Both are not empty, and A = A_1 ∪ A_2.* As |A| ≥ 4, A_1 and A_2 are disjoint with two points each. By (5) A_1 ∪ (B′ ∩ B_2) has at most 3 values of z, and A_2 ∪ (B′ ∩ B_1) too. With at most two more points of B there are at most 8 values. Contradiction.
- *One of them is empty,* say B′ ∩ B_2. Then the two or more points of B_2 are exactly the at most two points outside B′. So |B_2| = 2 and B_1 = B′ has at least 3 points. A without A_1 has at least 2 points. By (5) these points and B_1 have at most 3 values of z. The other points are at most 2 of A_1 and 2 of B_2. So there are at most 7 values. Contradiction.

## 7. The finite cases

If a configuration has fewer than n points, we can repeat a point until there are n. So these cases remain, each with one number n of points:

| triple | n | cases |
|---|---|---|
| (6, 6, 7) and (5, 7, 7), s = 12 | 10 | 2 |
| (5, 6, c) with c = 6, …, 10, s = 13 | c + 1 | 5 |
| (4, 7, c) with c = 7, …, 10, s = 13 | c + 1 | 4 |
| (3, 8, c) with c = 8, 9, 10, s = 13 | c + 1 | 3 |

In these 14 cases there is no configuration. **This is the part of the proof that rests on a computer.** It was checked in two different ways.

1. [search.cpp](search.cpp) goes through all possibilities, without a solver. It takes a level that has no point yet and for which the fewest points are still allowed, and tries each of these points. A point that has been tried is forbidden in the later branches. It stops a branch if some coordinate has more empty levels than points left. The 14 cases take about 15 seconds together, and the largest one has 113,743,461 nodes.
2. [cnf.py](cnf.py) writes the conditions (P1) and (P2) as a formula of propositional logic. The SAT solver CaDiCaL 2.1.2 finds that it cannot be satisfied and writes a proof in the LRAT format. [lrat.py](lrat.py) checks each step of this proof. The proofs have between 3,870 and 146,025 steps and between 0.5 and 31 MB. They are not in this folder; [full.sh](full.sh) makes and checks them again ([full.out](full.out)).

With one point more, the same programs do find configurations for (5, 6, 6), (4, 7, 7), (3, 8, 8), (5, 7, 7) and (6, 6, 7). This finishes the proof of Theorem 2. ∎

## 8. The smallest triples

*(6, 6, 6).* A configuration with 8 points on the 7 values 0, …, 6 of one coordinate has exactly one value twice. So there is 1 pair with equal values and there are at most 2 + 2 + 4 = 8 pairs with neighbouring values. In three coordinates this gives at most 27 close pairs, but there are 28 pairs. With fewer than 8 points one could repeat a point until there are 8. So F(6, 6, 6) ≥ 9.

*At least 6 vertices.* A connected factor of K_n has at least n − 1 edges, so 3(n − 1) ≤ n(n − 1)/2 and n ≥ 6. This gives the values for (3, 3, 3), (3, 4, 4) and (4, 4, 4).

*(3, 3, 4), (3, 3, 5) and (3, 4, 5) need 7 vertices.* Suppose n = 6. Then there are 15 edges, and each factor is a tree with 5 edges. At each vertex the three degrees have the sum 5, and each is at least 1. So each is at most 3. A tree of diameter 3 consists of two neighbouring centres and leaves; the degrees of the centres have the sum 6, so both are 3. At a centre of one tree the other two trees have degree 1.

- Let F_1 and F_2 have diameter 3. Their centres are four different vertices, and F_3 has degree 1 there. At the other two vertices F_3 has degree 5 − 1 − 1 = 3. So F_3 has two centres and four leaves, and its diameter is 3, not 4 or 5.
- Let F_1 have diameter 3 and F_3 diameter 5. Then F_3 is a path. At the two centres of F_1 the other trees have degree 1, so these are the ends of the path. At the other four vertices F_1 has degree 1 and F_3 degree 2, so F_2 has degree 2. So F_2 is also a path, with diameter 5, not 4.

This completes the proof of the theorem. ∎

## 9. Remarks

- *What the source had.* Hrnčiar proved the formula if all diameters are larger than 65. That proof works with the vertex sets of three longest shortest paths. The points (x, y, z) use all vertices, and this makes the argument work for small diameters.
- *The conditions (P1) and (P2) lose nothing for larger triples.* For 3 ≤ a ≤ b ≤ c the least number of points of a configuration is F(a, b, c), except for the six triples (3, 3, 3), (3, 3, 4), (3, 3, 5), (3, 4, 4), (3, 4, 5) and (4, 4, 4), where c + 1 points are enough. For all others this follows from Theorem 2 and from the decompositions, which give configurations.
- *Diameter 2* is not treated here. It is a different problem, because the factors then have many edges. The literature on it is named in [README.md](README.md).
