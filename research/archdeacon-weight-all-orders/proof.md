# Minority-dependent parity corrections for abstract rotation systems

## Statement and dependencies

Let \(P\) assign an arbitrary cyclic order of the other vertices to each vertex of \(K_n\). Write \(C\) for the number of four-sets whose induced rotation system is realizable by a simple drawing with one crossing, and \(U\) for the number admitting no simple drawing. Define
\[
 Z(n)=\tfrac14\lfloor n/2\rfloor\lfloor(n-1)/2\rfloor
                  \lfloor(n-2)/2\rfloor\lfloor(n-3)/2\rfloor .
\]

**Theorem.** For every such system with \(n\ge 4\),
\[
 8050n (Z(n)-C) \le (22107n-32970)U. \tag{1}
\]
In particular \(C+(22107/8050)U\ge Z(n)\) for all orders, including the trivial smaller orders.

We use [Schaefer and Štefankovič, Theorem 1](https://arxiv.org/abs/2611.21516). In any drawing of \(K_n\), at least \(Z(n)\) unordered pairs of independent edges cross an odd number of times, allowing adjacent crossings and ignoring them in the count. This is a recent preprint (v1, 16 November 2026) whose authors report significant help from ChatGPT. The theorem below is conditional on it. The drawings we use need not have the prescribed rotations. We also use the usual classification of rotations on four vertices, as in [Salazar, Observation 5](https://arxiv.org/abs/2611.03515).

The reduction to crossing parity and the use of a random root with independent random edge signs are due to [Sniper, parity switches](https://github.com/FlareZ123/sniper/blob/main/problems/archdeacon-rotation-systems/im-results/parity-switch-repair-agent118.md) and [Sniper, oriented edges](https://github.com/FlareZ123/sniper/blob/main/problems/archdeacon-rotation-systems/im-results/oriented-edge-root-agent118.md). We give the reduction below for clarity. We change the correcting signs using the minority vertex in a four-set, then certify a mixture of the resulting bounds by a new inequality on five vertices. The averaging uses the same general flag principle as [Chikkatur and Zeng, §3](https://arxiv.org/abs/2609.11599). See PRIOR.md (unpublished note) for additional context.

## 1. Local signs

For distinct \(a,b,c,d\), let \(\alpha_a(b,c,d)\) equal 1 when the rotation at \(a\) induces the cyclic order \((b,c,d)\), and \(-1\) otherwise. For the ordered four-set \((a,b,c,d)\) put
\[
 (A,B,F,D)=(\alpha_a(b,c,d),-\alpha_b(a,c,d),\alpha_c(a,b,d),-\alpha_d(a,b,c)).
\]
These are called the adjusted signs. A permutation permutes the entries and multiplies all four by the sign of the permutation. Indeed an adjacent swap reverses the triple orientation at both unmoved positions and exchanges the adjustment factors of the two moved positions.

All equal means planar. Two of each sign means a crossing, with the two equal-sign pairs the crossing edges. A three-to-one split means an unrealizable four-set, also called **odd**. For an odd four-set write \(m=(A+B+F+D)/2\) for the majority sign and \(j\) for the unique vertex with adjusted sign \(-m\). The vertex \(j\) is intrinsic. Define
\[
 L(ab,cd)=A+B-F-D .
\]
Reversing either edge or interchanging the edges negates \(L\). In the order \(ab|cd, ac|bd, ad|bc\) the three values are
\[
 (A+B-F-D,-A+B-F+D,A-B-F+D).
\]
The middle sign here uses the literal order \((a,c,b,d)\). In the following table the first column gives the four **raw** orientations, before adjustment, on increasing vertices. The entries of the middle column are \(L/2\). For [Salazar, equation (1)](https://arxiv.org/pdf/2611.03515#page=13), multiply this column by \(-1/2\). The last column counts nonzero unordered pairing coordinates.

|Raw|\(L/2\)|Type|Cost|
|---|---|---|---:|
|\(+-+-\)|0,0,0|planar|0|
|\(+-++\)|1,−1,−1|odd|3|
|\(+---\)|1,1,1|odd|3|
|\(+--+\)|2,0,0|crossing|1|
|\(+++-\)|−1,−1,1|odd|3|
|\(++++\)|0,−2,0|crossing|1|
|\(++--\)|0,0,2|crossing|1|
|\(++-+\)|1,−1,1|odd|3|
|\(--+-\)|−1,1,−1|odd|3|
|\(--++\)|0,0,−2|crossing|1|
|\(----\)|0,2,0|crossing|1|
|\(---+\)|1,1,−1|odd|3|
|\(-++-\)|−2,0,0|crossing|1|
|\(-+++\)|−1,−1,−1|odd|3|
|\(-+--\)|−1,1,1|odd|3|
|\(-+-+\)|0,0,0|planar|0|

Thus direct support counting charges every odd four-set three times. We will replace the half-integral values \(L/4\) by integral values and count only their odd entries.

## 2. Parity correction lemma

Write \(O(Q)\) for the indicator that \(Q\) is odd. For each unordered triple \(T\) choose a bit \(t_T\) such that
\[
 \sum_{T\subset Q,\ |T|=3}t_T\equiv O(Q)\pmod 2. \tag{2}
\]
For every edge \(ab\) of \(T=abc\) take \(w_{ab,c}=0\) if \(t_T=0\), and otherwise choose any sign \(w_{ab,c}\in\{-1,1\}\), subject only to \(w_{ba,c}=-w_{ab,c}\). Define
\[
 L'(ab,cd)=L(ab,cd)+2(w_{ab,c}-w_{ab,d}-w_{cd,a}+w_{cd,b}). \tag{3}
\]
Then \(L'/4\) is integral by (2) and the table. Its parity is independent of edge directions and order.

**Lemma.** The sum of the parities of \(L'/4\) over all three pairings of all four-sets is at least \(Z(n)\). Also, the sum of \(O\) over the four-sets of any five-set is even.

**Proof.** Cut each cyclic order arbitrarily and let \(\rho_a(b,c)\) be 1 if \(b\) is before \(c\), and \(-1\) otherwise. Then
\[
 \alpha_a(b,c,d)=\rho_a(b,c)+\rho_a(c,d)+\rho_a(d,b)
\]
by the two cyclic orders on a triple. Compare with the reference where each row is increasing. For that reference every sorted four-set has adjusted signs \((+,-,+,-)\), so \(L^0/4\) modulo two records the crossing pairs of a convex drawing in label order. The points can be chosen in general position to avoid triple crossings.

Set \(u_a(b,c)=(\rho_a(b,c)-\rho^0_a(b,c))/2\), a skew integer in the last two arguments, and
\[
 k_{ab,c}=u_a(b,c)-u_b(a,c)-u_c(a,b).
\]
Expanding the four adjusted signs gives
\[
 (L-L^0)(ab,cd)/2=k_{ab,c}-k_{ab,d}-k_{cd,a}+k_{cd,b}.
\]
For instance the terms involving exactly \(a,b,c\) are \(k_{ab,c}\), and the other triples follow by edge reversals and exchange. Modulo two, \(k_{ab,c}\) is independent of which two vertices of the triple form the edge. Denote the bit by \(s_{abc}\). It follows that \(O(Q)\equiv\sum_{T\subset Q}s_T\) with triples understood. Each triple occurs twice in the five-set sum, proving the second claim.

The bits \(s+t\) now sum to zero on every four-set. Fix a vertex \(v\) and put \(g_{ab}=s_{vab}+t_{vab}\pmod 2\) off \(v\), with \(g_{va}=0\). Then \(g_{ab}+g_{ac}+g_{bc}=s_{abc}+t_{abc}\pmod2\), by definition on triples through \(v\) and by the four-set identity otherwise. Choose integers \(h_{ab}\) on ordered pairs with \(h_{ab}+h_{ba}=g_{ab}\), for instance by putting zero on decreasing pairs. Replace
\[
 u_a(b,c)\longmapsto u_a(b,c)+h_{ab}-h_{ac}.
\]
All cyclic three-term sums of the added differences vanish. Thus the expansion of \((L-L^0)/2\) still holds for the modified \(k\). Each \(s_{abc}\) changes by \(g_{ab}+g_{ac}+g_{bc}\), so the modified \(k_{ab,c}\) has parity \(t_{abc}\). Consequently \(x_{ab,c}=(k_{ab,c}+w_{ab,c})/2\pmod 2\) is well defined and symmetric in \(a,b\). By (3), the difference from the convex crossing parity is
\[
 (L'-L^0)(ab,cd)/4\equiv x_{ab,c}+x_{ab,d}+x_{cd,a}+x_{cd,b}\pmod2.
\]

For every bit \(x_{ab,c}=1\), route a short portion of edge \(ab\) along a thin detour around vertex \(c\) and back. A simple arc to a small disk at \(c\) can be chosen disjoint from the remainder of \(ab\) and avoiding all vertices, since a simple plane arc does not separate the plane. Choose the approach transverse to other edges and away from existing crossings. Two close parallel tracks add crossings in pairs along the approach, and a loop in the disk, with a gap for the tracks between spokes, meets each edge incident to \(c\) once. This preserves a simple arc for the changed edge. All choices can be made polygonally in general position at each of finitely many steps. Thus exactly the independent pairs consisting of \(ab\) and an edge incident to \(c\) change parity. The displayed sum is precisely the net change. Apply the independent odd crossing theorem to this drawing. \(\square\)

## 3. Four choices of signs

Fix a vertex \(r\), called the root. Set \(t_{abc}=O(abcr)\) for triples off \(r\), and zero for triples meeting \(r\). This satisfies (2), immediately for sets through \(r\) and by the five-set parity in the lemma otherwise.

Assign independent fair signs \(e_{ab}\) to the unordered edges, using the convention \(e_{ba}=-e_{ab}\). For each selected triple \(abc\) with \(t_{abc}=1\), compute \(m,j\) on the ordered four-set \((a,b,c,r)\). Use the following rules for \(w_{ab,c}\). The number in the second column is the probability numerator with denominator 115. One rule is drawn for the entire system. In each random entry, the same \(e_{ab}\) is used for every third vertex.

|Rule|Weight|\(j\in\{a,b\}\)|\(j=c\)|\(j=r\)|
|---|---:|---:|---:|---:|
|0|106|\(e_{ab}\)|\(e_{ab}\)|\(e_{ab}\)|
|1|2|\(m\)|\(-m\)|\(-m\)|
|2|6|\(e_{ab}\)|\(-m\)|\(-m\)|
|3|1|\(e_{ab}\)|\(-m\)|\(e_{ab}\)|

Every rule is skew in \(a,b\). The deterministic entries are chosen to cancel the original value at the root. Indeed for an odd \((a,b,c,r)\) one has \(L(ab,cr)/2=-m\) if \(j\in\{a,b\}\), and \(+m\) otherwise. The only correction in (3) on that ordered pairing is \(2w_{ab,c}\).

For a four-set \(Q\), let \(W_r(Q)\) be the expected number of odd integers \(L'/4\) among its pairings under this mixture. Put \(C_Q=1\) if \(Q\) is crossing and 0 otherwise. The lemma gives
\[
 n(Z(n)-C)\le\sum_r\sum_Q (W_r(Q)-C_Q). \tag{4}
\]
We first account for \(r\in Q\). If \(Q\) is even, no correction occurs. If it is odd, across its four possible roots there are 12 coordinates. Write each pairing with the root last. The minority vertex belongs to the first pair six times, is the third vertex three times and is the root three times. A deterministic entry gives zero, while a random one gives expected parity \(1/2\). Hence the numbers of random entries by rule are \(12,0,6,9\), and
\[
 \sum_Q\sum_{r\in Q}(W_r(Q)-C_Q)
 =\frac{106\cdot12+2\cdot0+6\cdot6+9}{230}U
 =\frac{1317}{230}U. \tag{5}
\]

## 4. Local five-set certificate

For a triple \(T\), fix an order of its three vertices. If \(Tx=T\cup\{x\}\) is odd, let \(j_x\) be its minority vertex and \(b_x=\alpha_x(T)\) the raw cyclic sign at \(x\). For this triple define three features on the extension vertices. Set all three to zero on even extensions. On odd extensions use

|Condition|\(f_x\)|\(g_x\)|\(h_x\in\mathbb R^T\)|
|---|---:|---:|---|
|\(j_x=x\)|−18|\(4b_x\)|0|
|\(j_x\in T\)|17|\(3b_x\)|\(\sqrt3(\mathbf e_{j_x}-\mathbf 1/3)\)|

Here \(\mathbf e_i\) denotes a standard unit vector. Form
\[
 B_T(x,y)=f_x f_y+315g_xg_y+665\langle h_x,h_y\rangle .
\]
When both minority vertices are in \(T\), the last inner product is \(3[ j_x=j_y ]-1\). Changing the order of \(T\) preserves all these products. For a five-set \(Y\), put
\[
 B(Y)=\sum_{\{x,y\}\subset Y}B_{Y\setminus\{x,y\}}(x,y),\qquad
 U_Y=\sum_{Q\subset Y,\ |Q|=4}O(Q).
\]

**Local inequality.** For every rotation system on \(Y\),
\[
 8050\sum_{r\in Y}\big(W_r(Y\setminus\{r\})-C_{Y\setminus\{r\}}\big)+B(Y)
 \ \le\ 22107 U_Y. \tag{6}
\]

**Proof by finite enumeration.** The entire left side depends only on the induced five-set rotations. For each vertex place its smallest neighbor first and permute the three remaining neighbors. This enumerates exactly \(6^5=7776\) independent assignments. All expressions are invariant under relabelling, since the reversal of an edge sign only changes the convention for a fair bit. For every assignment run the following integer calculation, implemented in [certify.py](certify.py).

1. Compute the adjusted signs of the five four-sets. Use the two minority vertices of each pair of odd extensions to compute \(B(Y)\) by the table.
2. For each rule \(i\) compute \(V_i\), twice the expected count without the mixture. For each root, pair the smallest of the four remaining labels with each of the other three, ordering the last two increasingly. On each such \((a,b,c,d)\) evaluate (3) with \((e_{ab},e_{cd})\) ranging over the four sign choices. No other random signs enter this coordinate. Add half the number of outcomes with \(L'\equiv4\pmod 8\) to \(V_i\). This is integral since each edge sign has coefficient 0 or \(\pm2\) in (3), so either the parity is constant or it is fair.
3. Write \(C_Y=\sum_{Q\subset Y,\ |Q|=4}C_Q\) and \(p=(106,2,6,1)\). Compute the right side of (6) minus the left as
\[
 22107U_Y-B(Y)-35\sum_{i=0}^3 p_i(V_i-2C_Y).
\]
The factor 35 is \(8050/(2\cdot115)\). The exhaustive results are

|\(U_Y\)|Assignments|Minimum difference|Zero differences|
|---:|---:|---:|---:|
|0|486|0|486|
|2|4860|0|1500|
|4|2430|16554|0|

This proves (6). \(\square\)

## 5. Global averaging

For each fixed triple, adding the diagonal and both orders of all off-diagonal entries gives
\[
 \sum_{x,y\notin T} B_T(x,y)
 =(\textstyle\sum_x f_x)^2+315(\textstyle\sum_x g_x)^2+
 665\|\textstyle\sum_x h_x\|^2\ge0.
\]
Every pair of distinct extensions occurs on a unique five-set. Each odd four-set contributes four diagonal terms, with minority outside the triple once and inside three times. The total per odd four-set is
\[
 18^2+3\cdot17^2+315(4^2+3\cdot3^2)+665\cdot3\cdot2=18726.
\]
It follows that \(\sum_Y B(Y)\ge-9363U\). Every odd four-set occurs on \(n-4\) five-sets. Every pair \((r,Q)\) with \(r\notin Q\) occurs precisely once in (6). Sum (6) and use (4) and (5) to obtain
\[
 \begin{aligned}
 8050n (Z(n)-C)
 &\le \left(35\cdot1317+22107(n-4)+9363\right)U\\
 &= (22107n-32970)U .
 \end{aligned}
\]
This proves (1), including \(n=4\) with empty five-set sums. Finally \(11/4-22107/8050=61/16100>0\). \(\square\)

**Scope.** The calculation also allows retaining half the three squared norms for every triple and every local difference from (6) as subtractions on the right of (1). For example, \(\sum_{T,x} f_x=(3\cdot17-18)U=33U\). Cauchy–Schwarz alone therefore improves that right side by at least \(1089 U^2/(2\binom n3)\). No claim of optimality of the coefficient is needed.

## Further results and limitations

[OPTIMUM.md](OPTIMUM.md) optimizes the leading coefficient in this four-rule method and proves a universal weight below 2.74621001901. [CHECKS.md](CHECKS.md) explains the independent Lean kernel verification of (6) and how to rerun all certificates. [DIAGNOSTICS.md](DIAGNOSTICS.md) analyzes the failed shortcut of discarding two pairings of each odd four-set. The present argument does not establish the conjectured weight one.
