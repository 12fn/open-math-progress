# Lower bounds for the multi-label radio number of long paths (k = 3, 4, 6; all m)

Reference: O. Togni, *On Multi-label radio Labelings of Graphs*, arXiv:2610.25863v2, Definition 1.1, Prop. 4.1, 4.2,
4.4 and Conjecture 1. All statements below are about the path P_n with vertices v_0, ..., v_{n-1}.

Status labels: **[human]** = argued on paper here, not machine-checked. **[computer]** = finite check, done by the
two independent programs `check/check1.py` and `check/check2.c` on a certificate in `cert/`.

## 0. Reformulation [human, elementary]

An (m,k)-radio labelling l of P_n with labels in {0,...,H-1} (span <= H-1) is the same thing as a point set

    P = { (i, y) : y in l(v_i) }  inside  {0..n-1} x {0..H-1},

with exactly m points in every column i (l(v) is read as a set of m distinct labels, as the sentence after
Definition 1.1 intends), such that any two distinct points are at L1 distance >= k+1
(|i-j| + |y-y'| >= k+1; for i = j this is the "same vertex" condition). Write s = ceil((k+1)^2/2).
Subtracting the least label puts every labelling of span AT MOST H-1 inside these H rows, so excluding all such P
excludes every smaller span too. Conjecture 1 says: for H = s*m - 1 (span at most s*m - 2) no such P exists when n is large, and for H = s*m it does.

A *column* below is a subset of a set of rows; a *window* is a finite sequence of consecutive columns whose points
are pairwise at L1 distance >= k+1.

## 1. The boundary-potential certificate [computer]

Fix k, a number of rows R, integer row weights w_0..w_{R-1}, and integers p and q with q > 0. A certificate is an integer
function phi on the set of all valid windows of k columns (rows 0..R-1) such that for every valid window
(c_0, ..., c_k) of k+1 columns

    q * wt(c_k) - p + phi(c_0..c_{k-1}) <= phi(c_1..c_k),        wt(c) = sum of w_y over y in c.      (1)

**Lemma 1 [human].** If phi satisfies (1), then for every valid window c_0, ..., c_{n-1} (n >= k)

    sum_i wt(c_i) <= (p/q) n + C_b - (1/q) * sum_{i=k}^{n-1} slack_i,   C_b = k (wmax - p/q) + Phi/q,

where slack_i >= 0 is the integer slack of (1) for the window ending at column i, wmax = max of wt over valid columns, Phi = max phi - min phi.
*Proof.* Sum (1) over i = k..n-1; the phi terms telescope to phi(last) - phi(first) <= Phi; the first k columns
contribute at most k*wmax. []

Because constraints between columns only reach distance k, the restriction of any P to a set of rows is a valid window
(dropping points keeps validity), so Lemma 1 applies to the rows 0..R-1 of P, and (by the reflection y -> H-1-y) to
its top R rows.

Certificates used (all checked by both checkers; weights are recomputed by the checkers from the geometry):

| file | k | R | weights | p/q | "waste" R - p/q | Phi | wmax | windows of k+1 columns |
|---|---|---|---|---|---|---|---|---|
| cert/k2_bottom.cert | 2 | 4 | 5 5 4 1 | 10/3 | 2/3 | 8 | 6 | 48 |
| cert/k3_bottom.cert | 3 | 4 | 8 7 4 1 | 3 | 1 | 5 | 8 | 51 |
| cert/k4_bottom.cert | 4 | 10 | 13 x6, 12 9 4 1 | 33/4 | 7/4 | 74 | 26 | 4680 |
| cert/k6_bottom.cert | 6 | 19 | 25 x13, 24 21 16 9 4 1 | 131/8 | 21/8 | 437 | 71 | 1118097 |

## 2. Even k: Theorem B (k = 4 and k = 6, all m) 

Let k = 2r, so s = 2r^2 + 2r + 1 = number of lattice points of the L1 ball of radius r.

**Theorem B [human + computer].** Let k = 2r. Suppose a certificate as in Section 1 exists with R = c + r rows,
weights w_y = #{cells (x', y') of the radius-r L1 ball centred (0,y) with y' <= c-1}, and omega := R - p/q > r - 1/2.
Then for every m with s*m - 1 >= 2c and every n >= k with n > E / (2 omega - 2r + 1), where
E = 2r(sm - 1 + 2r) - 4rR + 2 C_b, there is no (m,k)-radio labelling of P_n of span at most s*m - 2. Hence
lambda^m_k(P_n) >= s*m - 1 for these n.

*Proof.* Let H = sm - 1 and P as in Section 0. The balls B(p) = {z in Z^2 : |z - p|_1 <= r}, p in P, are pairwise
disjoint (a common cell would give distance <= 2r) and have s cells each. They lie in the box
X = {-r..n-1+r} x {-r..H-1+r}, which has (n+2r)(H+2r) cells. Let Bot = {-r..n-1+r} x {-r..c-1} and
Top = {-r..n-1+r} x {H-c..H-1+r}; they are disjoint because c-1 < H-c. Each has (n+2r) R cells.
The number of cells of Bot covered by balls is sum over p = (i,y) in P with y <= R-1 of w_y, i.e. sum_i wt(c_i) for the
window formed by rows 0..R-1 of P; by Lemma 1 it is at most (p/q) n + C_b. The same holds for Top by reflection.
Therefore

    s m n = #covered cells <= (n+2r)(H+2r) - 2[(n+2r)R - (p/q)n - C_b] = n (H + 2r - 2 omega) + E.

With H = sm - 1 this reads n (2 omega - 2r + 1) <= E. []

**Corollary B4 [human + computer].** k = 4 (r = 2, s = 13, c = 8, omega = 7/4): for every m >= 2 and every
n >= 104 m + 223, lambda^m_4(P_n) >= 13 m - 1.
(E = 4(13m+3) - 80 + 2(4(26 - 33/4) + 74/4) = 52m + 111; 2 omega - 2r + 1 = 1/2; 13m - 1 >= 16 iff m >= 2.)

**Corollary B6 [human + computer].** k = 6 (r = 3, s = 25, c = 16, omega = 21/8): for every m >= 2 and every
n >= 600 m + 2268, lambda^m_6(P_n) >= 25 m - 1.
(E = 6(25m+5) - 228 + 2(6(71 - 131/8) + 437/8) = 150m + 566.75; 2 omega - 2r + 1 = 1/4; 25m - 1 >= 32 iff m >= 2.)

**m = 1 for k = 4, 6 [Lean].** `lean/RadioPath.lean`: no radio 4-labelling of P_n of span <= 11 for n >= 13, and
no radio 6-labelling of P_n of span <= 23 for n >= 25 (kernel-checked exhaustive search with a verified soundness
proof). Also re-derived by the window automaton (`comp/strip.c` exact mode and an earlier script, `mkradio.py`).

**Upper bounds for even k [human, + script `check/upper.py`].** For k = 4 (s = 13, d = 5) and k = 6 (s = 25, d = 7)
the labelling f(v_i) = { s j + (d i mod s) : 0 <= j < m } is an (m,k)-radio labelling of every P_n with span at most sm - 1.
Proof: two labels at vertices at distance a <= k differ by d a + s b for some integer b (not both zero when a = 0), and
one checks |d a + s b| >= k + 1 - a for a = 0..k and all b:
k = 4: residues of 5a mod 13 for a = 1..4 are 5, 10, 2, 7, so the minimum of |5a + 13b| is 5, 3, 2, 6 >= 4, 3, 2, 1.
k = 6: residues of 7a mod 25 for a = 1..6 are 7, 14, 21, 3, 10, 17, minima 7, 11, 4, 3, 10, 8 >= 6, 5, 4, 3, 2, 1.
(For k = 4 this is the labelling Togni says "seems" to work, Section 5; it is the classical perfect Lee code.)

**Consequence.** Conjecture 1 of arXiv:2610.25863 holds for k = 4 and for k = 6, for every m >= 1:
lambda^m_4(P_n) = 13m - 1 and lambda^m_6(P_n) = 25m - 1 for all sufficiently large n
(explicitly n >= 104m + 223, resp. n >= 600m + 2268, for m >= 2; n >= 13, resp. n >= 25, for m = 1).

The same argument with cert/k2_bottom.cert (r = 1, c = 3, omega = 2/3 > 1/2) re-proves Togni's Prop. 4.2 (k = 2)
for m >= 2 — a consistency check of the method, not a new result.

## 3. k = 3: Theorem A (all m)

Here k + 1 = 4 is even, there is no perfect discrete ball, and the simple density argument cannot work: there are
point sets with pairwise L1 distance >= 4 in a strip of 8m - 1 rows with *average* m points per column (the lattice
generated by (4,0) and (2,2): 2m points in even columns, none in odd columns). The proof must use that every column
is non-empty. (Computed: `comp/strip 3 15 dens 2 1` converges and `... dens 199 100` does not.)

**Theorem A [human + computer].** For every m >= 1 and every n >= (16m + 18)(96m + 90) there is no (m,3)-radio
labelling of P_n of span 8m - 2. Hence lambda^m_3(P_n) >= 8m - 1, and with Togni's Prop. 4.4,
lambda^m_3(P_n) = 8m - 1 for these n: Conjecture 1 holds for k = 3.

In fact the proof shows more: if P in {0..n-1} x {0..8m-2} has pairwise L1 distance >= 4 and |P| >= mn, with n as
above, then some column of P is empty.

*Proof.* Let H = 8m - 1 >= 7, P as in Section 0 with |P| = mn (exactly m per column is only used at the very end).

*Step 1 (diamonds).* For p in P let D(p) = {z in R^2 : |z - p|_1 < 2}, an open square of area 8. These are pairwise
disjoint (triangle inequality) and lie in the rectangle X = (-2, n+1) x (-2, H+1) of area (n+3)(8m+2). So the
uncovered area ("waste") of X is exactly

    W = (n+3)(8m+2) - 8mn = 2n + 24m + 6.                                                             (2)

Split X into Bot = {y < 2}, Mid = {2 <= y <= H-3}, Top = {y > H-3} (H - 3 >= 4, so these are disjoint).

*Step 2 (bottom and top).* The area of D((i,y)) inside {y' < 2} is 8, 7, 4, 1, 0 for y = 0, 1, 2, 3, >= 4. So the
covered area of Bot is sum_i wt(c_i) for the window formed by rows 0..3 of P with weights (8,7,4,1). By
cert/k3_bottom.cert (p/q = 3, Phi = 5, wmax = 8, C_b = 3(8-3) + 5 = 20) and Lemma 1,

    waste(Bot) >= 4(n+3) - 3n - 20 + S = n - 8 + S,       S := sum_{i=3}^{n-1} slack_i  (integers >= 0).

By reflection waste(Top) >= n - 8. With (2):

    S + waste(Mid) <= 24m + 22.                                                                        (3)

*Step 3 (a good block).* All boundaries of the D(p), and all lines x = integer, y = integer, are unions of edges of
the triangulation of the plane by the lines x in Z, y in Z, x+y in Z, x-y in Z, whose cells are triangles of area
1/4. Hence for integers a < b the waste inside [a,b] x [2,H-3] is a multiple of 1/4. Let L = 16m + 18 and cut the
columns into blocks [jL, jL+L-1], j = 1, ..., floor(n/L) - 1. Call a block bad if slack_i > 0 for some column i in it,
or if the waste of [jL, jL+L-1] x [2,H-3] is positive (hence >= 1/4). By (3) there are at most 4(24m+22) = 96m + 88
bad blocks. As floor(n/L) - 1 >= 96m + 89, there is a good block, with columns a..a+L-1, a >= L >= 3.

*Step 4 (tight structure) [computer].* In the good block all windows ending at columns a..a+L-1 are tight (slack 0).
The states s_i = (c_{i-2}, c_{i-1}, c_i) (rows 0..3 only), i = a-1..a+L-1, form a walk of L+1 states in the "tight
graph". The checkers verify for cert/k3_bottom.cert: the four states

    Lat = { ({},{0},{}), ({0},{},{2}), ({},{2},{}), ({2},{},{0}) }

carry exactly the tight 4-cycle; the tight graph on the other 19 states is acyclic; and no tight walk leaves Lat and
returns. So a tight walk visits each non-Lat state at most once (a revisit would be a tight cycle, which either avoids
Lat, contradicting acyclicity, or leaves Lat and returns) and its visits to Lat are contiguous (same reason): the walk
contains a run of >= L + 1 - 19 = L - 18 consecutive Lat states s_i, i in [i0, i1], with i0 >= a - 1. The columns
i0-2..i1 then follow the 4-cycle. Put J = [alpha, beta] = [max(i0 - 2, a), i1], an interval of columns inside the block;
since i1 >= i0 + L - 19 and alpha <= i0 + 1, beta - alpha >= L - 20. There is a residue x0 mod 4 such that for all x in J the points of P in column x
and rows 0..3 are: exactly (x,2) if x = x0 mod 4; exactly (x,0) if x = x0 + 2 mod 4; none if x is odd relative to x0.

*Step 5 (rigidity).* The set U of points of the open rectangle (a, a+L-1) x (2, H-3) lying in no closed diamond is
open and has area 0 (good block), so it is empty.
Claim: if (x,y) and (x+4,y) are in P, 2 <= y < H-3 and a < x+2 < a+L-1, then (x+2, y+2) is in P.
Indeed let v = (x+2, y) and A, B the closed diamonds at (x,y), (x+4,y); v is the right corner of A and the left
corner of B. Points of the open wedge {|x' - (x+2)| < y' - y} close to v are in the rectangle, not in A or B, and
covered; finitely many diamonds meet a neighbourhood of v, so one closed diamond D contains points of the wedge
arbitrarily close to v, hence v in D. The interior of D is disjoint from the interiors of A and B. If v were an
interior point of D, or a relative interior point of an edge of D (a line of slope +-1 through v, with D locally a
half-plane), the interior of D would meet the interior of A or of B. So v is a corner of D and D is locally one of the
four quadrant wedges at v; the left and right ones are A's and B's, the lower one misses the upper wedge. Thus v is
the bottom corner of D, i.e. D is centred at (x+2, y+2).

Let alpha0 <= alpha + 3 and beta0 >= beta - 3 be the first and last x in J with x = x0 mod 4. By induction on t the
claim gives: (x, 2+2t) in P for all x = x0 + 2t mod 4 with alpha0 + 2t <= x <= beta0 - 2t, for every t with
2 + 2t <= H - 3 = 8m - 4, i.e. t <= 4m - 3 (step t -> t+1 uses the claim with y = 2+2t < H-3).

*Step 6 (an empty column).* beta - alpha >= L - 20 = 16m - 2 >= 16m - 3, so there is an integer x1, odd relative to x0, with
alpha + 8m - 2 <= x1 <= beta - 8m + 2. Then for every even y in [2, H-3] exactly one of (x1 - 1, y), (x1 + 1, y) is
in the family of Step 5 (alpha0 + 2t <= alpha + 3 + 8m - 6 <= x1 - 1 and x1 + 1 <= beta0 - 2t similarly), hence in P.
A point (x1, y') of P would be at distance 1 from it if y' = y is even in [2,H-3], distance 2 if y' = y + 1 is odd in
[3, H-2], and distance 3 if y' = H - 1 = (H-3) + 2; and rows 0..3 of column x1 are empty by Step 4. So column x1
contains no point of P, contradicting m >= 1. []

Remarks.
- For m = 1 this re-proves lambda_3(P_n) >= 7 for large n (true already for n >= 8: `lean/RadioPath.lean`).
- Consistency checks of Theorem A by exhaustive window automata: span 8m-2 is infeasible on long paths for m = 1..5
  (`comp/strip 3 <8m-1> exact m`), and with all columns merely non-empty the maximum density in 15 rows is
  <= 39/20 < 2 (`NONEMPTY=1 comp/strip 3 15 dens 39 20`).
- The bound on n is far from optimal.

## 4. What is not proved

- k = 5 and odd k >= 5: the diamond accounting is not tight (the lattice generated by (6,0),(3,3) wastes only 3/2 per
  boundary column, while 2 would be needed), so the k = 3 argument does not transfer as is.
- Even k >= 8: needs a certificate with waste > r - 1/2 = 7/2 for k = 8; see REPORT.md for the state of the search.
- No general argument for all even k.
