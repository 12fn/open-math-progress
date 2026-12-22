SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Every mathematical claim in RESULT.md survived. The fixes are to scope wording and one stale list; no proof step needs repair.

## Source comparison

Fetched tracemin.pdf (v.115) and Doptimal.pdf (v.23), read §§1.2-1.3, Theorems 1.1-1.5, 5.21, and Lemmas 19, 20, 29.

* The three formulas for P quoted in proof.md (r=4d+1 for 0<=d<p; r=4d for d<=p/2 and for p/2<d<p) match Theorems 1.2 and 1.5, equations (3), (7), (8). The endpoint d=p/2, which the t=1 argument uses whenever p is a power of two, is in the range of (7), and Lemma 19 of the earlier paper confirms both candidate families have equal spectrum there.
* P is the polynomial for large t, evaluated at small t. The authors never define "anomaly" formally. They say "anomalies occur for small values of m", assume only m>=n, and give t=2, r=4, n=7. So t=1 (n<=m<2n) is inside their wording, and it is the smallest t allowed.
* "We suspect that there are anomalies for all n>=7" is on manuscript p. 4, in a paragraph about n = -1 mod 4.
  * Reading A (n=4p-1, any t>=1): settled, yes, for every such n.
  * Reading B (all integers n>=7): not addressed. P is not defined for other classes.
  * Reading C (an anomaly with t>=2, like their example): settled only for n=7, n=11 and n=10*2^k-1 with k>=16. Open otherwise.

## Proof steps checked by hand

* t=1: truncation, order 4u, d<=p/2, Gram u(I+J), the two-trace bound and f(x)>0. Correct for all p>=2.
* Two residues and the (log p)^L count: rank-one multiplier 1+p/u, derivative numerator 1-9x-7x^2-x^3, 542980/531441, all seed orders, coprimality of (3^l+1)/4, recovery of exponents. Correct.
* Bipartiteness of D for d=2h+1; F traces 15h^2 and <=30h^4+20h^3+60h^2+5h; inequality (2) at t=h/32 for all k>=16 with the stated constants; the limit c<1/25, hence 1/250. Correct, not merely asymptotic.
* Realization: (3), (4), the 27-row seed, Hadamard inflation, matching layer (5), the 2-adic length correction and s_0<9(k-2)+7. Row count m=nt+r follows from the diagonal of (3). Correct.
* Intermediate t: choice of H, the regime H>=h, the clique layer, orders 164024 and 294732 (both prime plus one, 3 mod 4, sum 28*16384+4), the 18H padding, U_3 to U_6, final margins (at least 0.10 and 0.029). Correct for every 2<=t<=h/32.
* Upper bound: (6)-(8), generation of remainders by balanced outer products, V<=2N^2 for all four residue classes, log bounds, the variance step of 8, integrality with denominator N, coefficient bound C_n. Correct.
* Moment bound (9), the pruning rules and the tail test by forward differences. Correct.

## Own computations (programs in [programs](programs))

* Explicit t=1 designs, exact integer determinants, p = 3,5,6,7,9,11,12,13 (design.py). For p=5: 23x19, r=4, determinant 12187194800209920 against P=11034189414062500, the value of Theorem 5.21 (ratio 1.1045). For p=7: 31x27, ratio 1.0908. For p=11: 47x43, ratio 1.0685.
* Pentagon family (pent.py). With only tr D^(2j) >= 2d^(2j) for the reference graph, no t works for h=2^k<=64. The first success is h=128, t=1,2,3 (t=4=h/32 is not shown). For h=256,...,8192 the comparison holds for every t<=h/32. At h=65536, t=2048 the scaled margin is 0.109, so the inequality is not vacuous.
* One full design from the matching construction (full.py): h=128, t=3, n=1279, m=4866, r=1029. The sign Gram equals (3) exactly in integers. The numerical log determinant is 9093.7667078 and equals (4). It exceeds an analytic upper bound for log P by 7.96e-6, which is twice the 60-digit value 3.980675e-6. The clique realization was checked exactly for (H,q)=(1,4),(4,4),(4,8) at t=2.
* Small cases (enum.cpp, enum2.cpp, verify.py, verify2.py). P was rebuilt from the graphs, cutoffs were recomputed, and remainders were enumerated by a separate C++ program with its own dynamic-programming row bound. The candidate counts agree with the author's in every nonzero case. At r=1 mine also keeps the one tie. No tail violation beyond the documented exceptions, and each exception (7,2,1), (7,5,2), (11,9,4) is infeasible even as a linear program over sign rows (real.py). So T(7)=2 with exactly (1,3),(1,4),(1,5),(2,4), T(11)=3, and residues 3,4,5,8,9 at t=2 are confirmed as exhaustive.
* The author's three checkers pass in a scratch copy, check_single.py in 22 s.

## Required fixes

1. RESULT.md, first bullet. Replace "This settles the authors' suspicion throughout its stated dimension class." with:

   "The authors do not define an anomaly formally and require only m >= n. Read as existence of some t >= 1, their suspicion is therefore true for every n = 4p-1 >= 7. All these anomalies have n < m < 2n. We do not claim one with t >= 2 for every n: that is shown here only for n = 7, n = 11 and n = 10*2^k-1 with k >= 16. Other congruence classes of n are not addressed."

2. proof.md, end of "One block of weighings". After "for every dimension in its setting" insert:

   ", with an anomaly allowed at any t >= 1 as in their only stated condition m >= n. The example they give has t=2, and existence at t >= 2 in every dimension remains open."

3. proof.md, "Extra fixed-budget checks". The certificates include (r,t)=(6,1), but the text does not. Replace "and exclusions at $`0,1,10`$" with "and exclusions at $`0,1,6,10`$. Residues 2 and 3 are undecided here". Replace "For $`t=1`$ and $`r=1,10`$ the counts are 0 and 1213." with "For $`t=1`$ and $`r=1,6,10`$ the counts are 0, 28764 and 1213." Also replace "with no exceptional cases needed" with "except that at $`(r,t)=(6,1)`$ three candidates exceed $`P`$ and are excluded because $`\bigl(\sum_{i\in I}g_i\bigr)^2\le 4a\,\|\sum_{i\in I}Y_i\|^2`$ fails for some set $`I`$ of columns (for odd $`|I|`$ the last factor may be reduced by $`m-a`$)".

   I confirmed those three are not Gram matrices of sign rows: each has a negative eigenvalue.

4. A progress file is stale (still says "in progress"). Update it or leave it out of any publication.

## Not checked

* The proofs of AFNW Theorems 1.2-1.5 beyond the lemmas named above. The results inherit them.
* No full matrix was built at k>=16 (n is at least 655359); that range rests on the hand-checked proof.
* Novelty. My web searches were refused for quota. In particular, compare the n=7 values at 10, 11, 12 rows with the tables in Hudelson-Klee-Larman, "Largest j-simplices in d-cubes", which may already list them.
* n=11, t=1, r=2 and 3. extra2.json and fourteen.* are not cited in the proof and were not audited.
* GitHub, as instructed. There are no Lean files.
