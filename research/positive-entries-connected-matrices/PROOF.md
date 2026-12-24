# Proofs

## 1. Setting

A is a nonnegative M × M matrix and S = {1, …, M}. Only the places of the positive entries matter. So we write F(i) for the set of columns j with a_ij > 0, and F(I) for the union of the sets F(i) with i in I. We write Fⁿ(i) for the set of columns with a positive entry in row i of Aⁿ. Then

- F¹(i) = F(i), and Fⁿ⁺¹(i) = F(Fⁿ(i)) is also the union of the sets Fⁿ(z) over all z in F(i). **(1)**
- k(Aⁿ) = |Fⁿ(1)| + … + |Fⁿ(M)|.

A is *connected* if

- (i) it is irreducible: for M ≥ 2 this means that no nonempty set I ≠ S has F(I) ⊆ I;
- (ii) F(I) ∩ F(S∖I) ≠ ∅ for every nonempty I ≠ S.

For M = 1 we take irreducible to mean a₁₁ > 0. An irreducible matrix has no zero row and no zero column. So F(S) = S, and a full row stays full: if Fⁿ(i) = S, then Fⁿ⁺¹(i) = S. **(2)**

**Transposing.** The transposed matrix Aᵀ is connected if A is, and k((Aᵀ)ⁿ) = k(Aⁿ). For (i) this is clear. For (ii), suppose that some nonempty set I ≠ S of columns has no row that meets both I and S∖I. Then every row lies inside I or inside S∖I. Let J be the set of rows inside I. Both J and S∖J are nonempty, because there is no zero column. And F(J) and F(S∖J) are disjoint, against (ii).

## 2. The example

**Theorem 1.** For M ≥ 3 let F(1) = {2, …, M}, F(2) = {1, 2} and F(i) = {1} for i = 3, …, M. This matrix is connected and symmetric, and

k(A) = 2M − 1,  k(A²) = M² − 2M + 4,  k(A³) = 4M − 4.

So k(A²) − k(A³) = (M − 2)(M − 4), which is positive for M ≥ 5.

*Proof.* Irreducible: from 1 we reach every i ≥ 2 in one step, and from every i ≥ 2 we reach 1. Condition (ii): column 1 meets the rows 2, …, M, and column 2 meets the rows 1 and 2. If I and S∖I both contain a row from 2, …, M, then column 1 is in F(I) ∩ F(S∖I). Otherwise one of them is {1} and the other contains row 2, and then column 2 is in both. For the powers use (1):

| row | A | A² | A³ |
|---|---|---|---|
| 1 | {2, …, M} | F({2, …, M}) = {1, 2} | F({1, 2}) = S |
| 2 | {1, 2} | F({1, 2}) = S | S |
| i ≥ 3 | {1} | F(1) = {2, …, M} | {1, 2} |

The sums are (M − 1) + 2 + (M − 2), then 2 + M + (M − 2)(M − 1), then M + M + 2(M − 2). ∎

## 3. The largest fall

**Theorem 2.** Let A be connected of order M ≥ 4. Then k(Aⁿ) − k(Aⁿ⁺¹) ≤ (M − 2)(M − 4) for every n ≥ 1. Theorem 1 shows that this is the best possible bound.

For M = 4 the bound is 0, so the conjecture is true for M = 4. Section 5 has the orders 1 to 3.

Let t be the largest number of positive entries of A that lie in different rows and different columns.

**Lemma 2.** Let A be a nonnegative matrix of order M ≥ 2 without a zero row or zero column. Then k(Aⁿ) − k(Aⁿ⁺¹) ≤ (M − t)(M − 2) for every n ≥ 1.

For t = M this is a theorem of A. Vrba (1973).

*Proof.* We count zeros. Let c(v) and c′(v) be the numbers of zeros in row v of Aⁿ and of Aⁿ⁺¹. Choose t positive entries in different rows and columns. This gives t *matched* rows v, each with a column σ(v) in F(v), and the columns σ(v) are different. We have:

- c′(v) ≤ c(σ(v)) for a matched row v, because Fⁿ(σ(v)) ⊆ Fⁿ⁺¹(v) by (1);
- c′(v) ≤ M − 1 for every row, because no row of Aⁿ⁺¹ is zero;
- c′(v) = 0 if c(v) = 0, by (2).

Let P be the set of rows with c(v) ≥ 1, and write x⁺ for the larger one of x and 0. The third point says that only the rows in P count. So

Σ c′(v) ≤ |P| + Σ_{v∈P} (c′(v) − 1)⁺ ≤ |P| + Σ_{v matched} (c(σ(v)) − 1)⁺ + (M − t)(M − 2).

The columns σ(v) are different. So the middle sum is at most Σ_z (c(z) − 1)⁺ over all z in S. And |P| + Σ_z (c(z) − 1)⁺ = Σ_z c(z). So the number of zeros grows by at most (M − t)(M − 2). ∎

If t ≥ 4, then Lemma 2 gives Theorem 2, because (M − t)(M − 2) ≤ (M − 4)(M − 2). The rest of the section treats t ≤ 3.

**Lemma 3.** Let A be connected of order M ≥ 4 with t ≤ 3. Then A or Aᵀ has the *hub form*: there is a row h such that all other rows have their positive entries in the same two columns.

*Proof.* By Kőnig's theorem, all positive entries lie in r rows and s columns with r + s = t ≤ 3. Every row outside the r rows is nonzero, and there are such rows because M > 3. So s ≥ 1. In the same way r ≥ 1. If r = 1 and s ≤ 2, then A has the hub form. If r ≤ 2 and s = 1, then Aᵀ has it. ∎

**Lemma 4.** Let A be connected of order M ≥ 3 and of the hub form. Then k(Aⁿ) − k(Aⁿ⁺¹) is at most the larger one of 0 and (M − 2)(M − 4), for every n ≥ 1.

*Proof.* Let C be a set of two columns that contains F(v) for all rows v ≠ h. If h were not in C, then F(C) ⊆ C, against (i). So C = {h, b} with some b ≠ h. We have

F(v) = {h} or {b} or {h, b} for all v ≠ h, and h ∈ F(b), **(3)**

the second because F(b) = {b} is against (i).

**Case 1: h ∈ F(h).** We show that no row loses entries, |Fⁿ(v)| ≤ |Fⁿ⁺¹(v)|.

- By (1), Fⁿ(h) ⊆ Fⁿ⁺¹(h) for all n ≥ 0, with F⁰(h) = {h}.
- Fⁿ(b) ⊆ Fⁿ⁺¹(b) for all n ≥ 1. If b ∈ F(b), this is (1) again. Otherwise F(b) = {h}, and then Fⁿ(b) = Fⁿ⁻¹(h).
- Let v ≠ h and n ≥ 2. Then Fⁿ(v) is the union of the sets Fⁿ⁻¹(z) with z in F(v) ⊆ {h, b}, and these can only grow.
- Let v ≠ h and n = 1. If |F(v)| = 1, there is nothing to show. If F(v) = {h, b}, then F²(v) contains F(h). This set contains h, and it contains another state because of (i). So it has at least 2 elements.

**Case 2: h ∉ F(h).** First we find the whole form of A.

- For j ≠ h, b, column j is not zero and only row h can have an entry in it. So F(h) contains every j ≠ h, b.
- By the transposed form of (ii) for the set F(h) of columns, some row u meets both F(h) and its complement. Then u ≠ h, so F(u) ⊆ {h, b}. Since h ∉ F(h), this means b ∈ F(h) and F(u) = {h, b}.

So **F(h) = S∖{h}**, and some row u has **F(u) = {h, b}** (u = b is possible). By (3), F({h, b}) = S. The powers of row h are

Fⁿ(h) = S∖{h}, {h, b}, S, S, … with M − 1, 2, M, M, … elements.

Let δ(v) = |Fⁿ(v)| − |Fⁿ⁺¹(v)| be the loss of row v. If F(v) = {h, b}, then Fⁿ(v) = S for all n ≥ 2. We need the sum of all δ(v).

*n = 1.* Row h loses M − 3. Row b has at most 2 elements in A, and F²(b) ⊇ F(h) has at least M − 1. So row b gains at least M − 3. A row with F(v) = {h} or {b} has one element and cannot lose. A row with F(v) = {h, b} goes to S. The sum is at most 0.

*n = 2.* Row h gains M − 2. Row u stays full. Every other row v loses at most M − 3:

- if F(v) = {h}, it goes from F(h) to {h, b}, a loss of M − 3;
- if F(v) = {b}, it goes from F(b) with at most 2 elements to F²(b) with at least M − 1, no loss;
- if F(v) = {h, b}, it stays full.

There are M − 2 such rows. The sum is at most (M − 2)(M − 3) − (M − 2) = (M − 2)(M − 4).

*n = 3.* Rows with F(v) = {h} go from {h, b} to S, and rows with F(v) = {h, b} stay full, as row h does. Rows with F(v) = {b} go from F²(b) to F³(b). If F(b) = {h, b}, both are S, and there is no loss. If F(b) = {h}, the row goes from F(h) to {h, b} and loses M − 3. But then b is neither h nor u, and row b itself gains M − 2. So the sum is at most (M − 3)(M − 3) − (M − 2) = (M − 2)(M − 4) − (M − 3).

*n ≥ 4.* Now Fⁿ⁺¹(v) = S for every v. This is clear if h ∈ F(v). If F(v) = {b}, then Fⁿ⁺¹(v) = Fⁿ(b) ⊇ Fⁿ⁻¹(h) = S. So there is no loss. ∎

The Lemmas 2, 3 and 4 give Theorem 2. ∎

## 4. When is the bound attained?

In the case n = 2 of Lemma 4 there is equality exactly if each of the M − 2 rows other than h and u has F(v) = {h} (for M ≥ 5). So up to the names of the states (the same new numbers for rows and columns) there are two matrices of the hub form with the largest fall: the example (u = b), and the matrix with F(1) = S∖{1}, F(3) = {1, 2} and F(i) = {1} for all other i (u ≠ b). The second one is a star with an arrow from 3 to 2 in place of the loop at 2. Its transposed matrix is the same up to names. For M = 5 there are 5 · 4 = 20 matrices of the first kind and 5 · 4 · 3 = 60 of the second kind, and [order5.cpp](order5.cpp) finds exactly 80 matrices with a fall by 3. For larger M we have not examined whether there are further matrices with t ≥ 4 that attain the bound.

## 5. Orders 1 to 3

**Theorem 3.** For connected matrices of order M ≤ 4, k(Aⁿ) is a non-decreasing function of n.

*Proof.* M = 4 is in Theorem 2, and M = 1 is clear. Let M = 2 or 3. If t = M, use Lemma 2. Let t < M. By Kőnig's theorem all positive entries lie in r rows and s columns with r + s = t ≤ M − 1. As in Lemma 3, r ≥ 1 and s ≥ 1, because M > t. So M = 3 and r = s = 1, and A has the hub form. Then Lemma 4 gives the bound 0, because (M − 2)(M − 4) = −1 for M = 3. ∎

The programs also go through all matrices of these orders: 3, 121 and 23,607 connected patterns for M = 2, 3, 4.

## 6. Two simple cases

**Positive diagonal.** If all a_ii > 0, then i ∈ F(i), and (1) gives Fⁿ(i) ⊆ Fⁿ⁺¹(i). No entry is ever lost. More generally Lemma 2 with t = M (Vrba) covers every matrix with M positive entries in different rows and columns. So every counterexample to the conjecture has t < M.

**Symmetric matrices.** Let A be symmetric without a zero row. If a_ij > 0, then a_ji > 0, and so (A²)_ii > 0. So Fⁿ(i) ⊆ Fⁿ⁺²(i): over two steps nothing is lost. From one step to the next something can be lost, as the example shows. With zero diagonal, take a triangle 1, 2, 3 and M − 3 more states that are joined only to 1. For M ≥ 4:

- in A² the only zeros are between 1 and the M − 3 leaves, so k(A²) = M² − 2(M − 3);
- in A³ the only zeros are between two leaves (or a leaf and itself), so k(A³) = M² − (M − 3)².

The fall is (M − 3)(M − 5), which is positive for M ≥ 6.
