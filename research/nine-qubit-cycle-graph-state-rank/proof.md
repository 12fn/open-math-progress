# The tensor rank of the nine-cycle is 24

## 1. Setup

I prove \(r(C_9)=24\). Use nine separate complex two-dimensional factors and the sign tensor
\[
 T(x)=(-1)^{\sum_{i\bmod 9}x_i x_{i+1}} .
\]
Its squared norm is 512. A product means a nonzero simple tensor. Call the two eigenlines of each Pauli X, Y, Z its signed rays, and say a factor matches a letter when it belongs to one of its rays. These six rays are distinct. A word is a tensor product of single-site Pauli operators or identities. A position is active if the letter is nonidentity, idle otherwise. A check is a word fixing T up to a specified sign. A product satisfies the check if it has the same eigenvalue as T.

The proof groups terms by a common signed ray and compares several cuts of each group. Sections 2–5 give the lower bound 23 and minimum sizes of the groups at length 23. Sections 6–10 prove a trace constraint for groups of size four. These sections use the three finite support tests, each followed by an analytic argument. Sections 11–15 use the trace constraint to reach the final contradiction.

The upper bound is immediate. Expand the closing edge sign as \(1-2[x_0=x_8=1]\). On the remaining path fix the four odd bits, giving 16 products. In the correction fix the endpoints to 1 and the three bits 2, 4, 6 arbitrarily, giving 8 products. In each case the remaining sign factors over single sites. By splitting a term into two nonzero multiples, a decomposition of length below 23 could be extended to length 23. I include the shorter direct exclusion of length 22, which does not depend on the support enumerations.

Suppose henceforth \(r=22\) or 23 products sum to T, and put \(q=24-r\). The following are the cuts used at site 0. The second side B consists of the four sites outside A and 0. Each word acts on 0 and its side, with I the identity. Use also cyclic rotations and reflections. Every check in the table has eigenvalue \(+1\). At a fixed center we compare only words having the same letter there. Two such words conflict at another position if their letters there are both active and different. A side has a conflict if its word conflicts with any of these available words. The name of a cut can use either side. Swapping the designations A and B transposes the overlap matrix below.

| A | word on 0A | word on 0B |
|---|---|---|
|1358|XZIIIIIIZ|XIXIXIYYI|
|1368|XZIIIIIIZ|XIXIYYIXI|
|1458|XZIIIIIIZ|XIXZIIZXI|
|1468|XZIIIIIIZ|XIYYIXIXI|
|1367|XZIIIIZXI|XIXIXZIIZ|
|1467|XZIIIIZXI|XIXZIIIIZ|
|1457|XZIIZXIXI|XIXZIIIIZ|
|1357|YYIXIXIXI|YIXIXIXIY|
|1356|ZXIXIXZII|ZIIIIIIZX|
|1347|ZXIXZIIII|ZIIIIZXIX|
|1257|ZXZIIIIII|ZIIZXIXIX|
|1246|ZXZIIIIII|ZIIIIIIZX|
|1247|ZXZIIIIII|ZIIIIZXIX|
|1256|ZXZIIIIII|ZIIIIIIZX|
|1346|ZXIXZIIII|ZIIIIIIZX|

For every listed cut, both four-site flattenings have 16 orthogonal rows of squared norm 32. These finite facts are checked directly. They also follow from the generator rule in [the base proof](base/proof.md) §§1,4. All reasoning below applies to unrestricted complex products, with no discreteness assumption on the factors.

## 2. A slice and two projections

Fix a signed ray at 0 and let M be the set of indices using that ray, of size k. Consider any listed cut with its letter at 0 on that axis. For the duration of the analysis of this group, rescale the products so the factor at 0 is the same unit vector u on M, absorbing scalars in other sites. Let U,V be the \(16\times r\) matrices of products on A,B. Let \(e_A,e_B\) be the dimensions of the restrictions to coordinates M of \(\ker U,\ker V\). The **correct** projector on A selects the eigenspace of the A part of the word that, together with u, has T's eigenvalue. Write \(C_A,W_A\) for the matrices of correct and opposite (wrong) projections of the M columns of U, and \(d_A=\operatorname{rank}W_A\). Likewise on B. Call a term good on a side when its wrong projection vanishes, and bad otherwise. Relations and matrix transposes in the proof are over \(\mathbb C\), without conjugating the coefficients.

As in [the base proof](base/proof.md) §2,
\[
 e_A+e_B\le k-q,\qquad d_A\le e_B,\qquad d_B\le e_A.                 \tag{1}
\]
Indeed U,V have rank 16 because the respective full flattenings factor through them. Contracting at 0 to kill u leaves a matrix of rank at most 8 by the other parity on A. The nonzero functional killing u can be taken to be the adjoint of a vector on the opposite ray. Each side parity space has dimension eight by trace zero of its nonidentity Pauli word. It is the product of the surviving U, an invertible diagonal and the transpose of the surviving V. Deleting M leaves U of rank \(16-k+e_A\) by rank-nullity on its relations, and similarly V. Thus the product has rank at least \(32-k+e_A+e_B-r\). Also, contracting at 0 with \(u^*\) and projecting A to wrong parity gives zero. Each row of \(W_A\) is consequently a restriction of a relation on V. Similarly the rows of \(W_B\) are restrictions of relations on U.

Here is an additional constraint. Put
\[
 \alpha_j=\langle T,t_j\rangle/32,\qquad \beta_j=1-\alpha_j
\]
for the actual summands \(t_j\), with the first argument conjugated. The numbers can be complex. They are independent of the cut and \(\sum_j\alpha_j=16\).

For each cut define a matrix H on M with entries
\[
 H_{ij}=\langle T,u\otimes U_i\otimes V_j\rangle/32,
\]
where the subscripts denote columns and site order is understood. Then
\[
 D=I_k-H,\quad D_{jj}=\beta_j,\qquad
 \operatorname{rank}D\le\min(e_A,e_B),\quad
 \operatorname{rank} C_A,\operatorname{rank} C_B\ge k-\operatorname{rank}D.    \tag{2}
\]
In fact the columns of D are in the restricted relation space of V and the transposed rows in that of U. To see the latter, flatten T on A as \(F=U L^t\), where L collects the complementary products including site 0. Since T is real and \(FF^t=32 I\),
\(U(I_r-L^t F^t U/32)=0\).
The principal M block of the parenthesis is \(D^t\). Exchange A and B for the other assertion. For the rank bounds, each overlap defining H is unchanged when both columns are projected to correct parity, since the 0 factor is u. Thus H factors through both correct matrices. In particular **a relation among the correct A columns, written as a row, is fixed by right multiplication by D**.

In particular, if D has rank one, write \(D=vw^t\). The vector \(v\) belongs to the same restricted space as the transposed rows of \(W_A\), and \(w\) to that for \(W_B\). Thus if \(d_A=e_B=1\), the support of \(v\) consists exactly of the A-bad terms. For distinct i,j,
\[
                    H_{ij}H_{ji}=\beta_i\beta_j ,
\]
also valid when D is zero. Redistribution of nonzero scalars between the two sides of each product conjugates H and D by an invertible diagonal. It leaves their diagonals, zero patterns and these products of entries unchanged.

Two consequences will be useful.

* If a subset of M matches some one axis at p conflicting with the A word there, its correct and wrong A projections have equal ranks on that subset. Indeed the Pauli of the matched axis at p anticommutes with the A check, interchanges the projectors and acts by an invertible diagonal of signs on these columns. Thus the subset has size at most \(d_A+\operatorname{rank}D\le e_B+e_A\le k-q\), by (2), since removing columns cannot increase the nullity of the correct matrix. In particular, at any position where two available words conflict, **each of those letters is missed by at least q terms**, by using the other word. Neither side containing such a position can have zero wrong rank. Here a product in correct parity necessarily matches every active letter, by uniqueness of the rays of the factors in a nonzero product.
* Suppose \(d_A=e_B=1\), and two indices i,j match a common axis conflicting with the A word at a position. Their wrong projections are nonzero and proportional, and so are their correct projections by the same anticommutation. Let z be a row relation on these correct columns with support exactly \(\{i,j\}\). Then \(zD=z\). By (2) D has rank one, so its row space is spanned by z. Its column space is spanned by the transpose of a nonzero row of \(W_A\), since both lie in the same one-dimensional restricted relation space of V. In particular
\[
             \{h\in M:\beta_h\ne 0\}=\{i,j\}.                    \tag{3}
\]
More generally, the same conclusion holds for any two proportional nonzero correct projections if both wrong projections are nonzero. Whenever \(d_A=e_B=1\), any index with nonzero \(\beta\) must have nonzero wrong projection on A, even without the pair hypothesis.

## 3. A restriction from three conflicting positions

Call a side A light if \(d_A=e_B=1\). Suppose \(k=q+2\), with \(q\in\{1,2\}\). Suppose a light side A has three active positions at which other words conflict with it, and at least two of these positions have conflicting words on light sides. I claim exactly two terms have nonzero wrong projections on A, and they are exactly the indices in M with nonzero \(\beta\).

In the local eigenbases of the active letters, the positions unmatched by a product are free bits, meaning that both coordinates are nonzero. Its support on the active positions is a subcube. The idle factors are just tensored on. We use repeatedly that with a fixed free ray at one active site the projection to either parity is injective on the tensor of the remaining sites. Each coordinate on those sites appears with one of the two nonzero entries of the fixed ray, chosen by parity. All nonzero wrong projections are proportional, hence have identical support on active positions. If this support is a singleton, each term misses at most one active position, counting also the entirely correct terms. The three conflicts require at least \(3q\) misses. This is impossible for \(q=2,k=4\). For \(q=1,k=3\) each position has exactly one miss by a different term. At the two positions with light conflicting sides apply (3) on those sides to the two matching terms. The pairs differ, a contradiction.

Otherwise every nonzero wrong projection comes from a product with at least two free bits. The common support determines these bits, precisely the positions varying in it. They include all three conflicting positions because each is missed somewhere. For three or more free bits the corresponding correct projections are also proportional and nonzero. Indeed the idle factors are proportional by the wrong projections, and the fixed active bits agree. Normalize each free vector as \((1,z_i)\), \(z_i\ne0\). For two such products, the ratios of the second entries have constant product on subsets of a fixed parity. For even parity compare the empty set with all pairs, and for odd parity compare singletons and triples. The ratios are either all \(+1\) or all \(-1\), giving proportionality also on the opposite parity.

By (2) the correct rank is at least \(k-1\), so there are at most two products with nonzero wrong projection. There must be at least q. If there is just one, then \(q=1,k=3\) and the two entirely correct terms match at a position with a light conflicting side. By (3) both have nonzero \(\beta\), impossible on A. This proves there are two. Applying the generalized form of (3) on A proves the claim.

## 4. Counts

For either X or Z a cut exists where both sides contain conflicting positions, so (1) gives \(k\ge q+2\). For Y it gives \(k\ge q\).

For X, suppose \(k=q+2\). Consider the two words
\[
 P=\mathrm{XIXIXZIIZ},\qquad P'=\mathrm{XZIIZXIXI}.
\]
They are on the cuts with A equal to 1367 and 1457 respectively. Their partners also have conflicts (with the words containing YY). Hence all four sides are light by (1). P has conflicts at 2,4,5, the last two with P'. The reflected statement holds for P'. Apply §3 twice. The same two indices have nonzero wrong projections for both words. At least one remaining term must match both words, impossible at 4. Thus **each X ray occurs at least \(q+3\) times**.

For \(r=22\), each site now requires at least \(2(5+4+2)=22\) terms. Both Y groups have size exactly two everywhere. By (1) each term using a Y ray at 0 must match both Y words. It uses Y at 1 and X at 2. The same rule at 1 forces Y at 2, impossible. This excludes 22.

At \(r=23\), each signed X occurs at least four times, each Z at least three, each Y at least once. A further restriction holds for any Z group of size three. Write
\[
 F=\mathrm{ZXIXIXZII},\qquad F'=\mathrm{ZIIZXIXIX}.
\]
Each has three conflicting positions, with two conflicts against a side of the middle Z cut (1347), whose two sides are necessarily light by (1). If either F or F' is light, §3 gives a nonzero \(\beta\) in M. Then both must be light, since (2) forces both e's positive on every cut, and (1) bounds their sum by two. Applying §3 to both gives a common correct term despite their conflict at 3. Thus neither is light. Each has a conflict so the opposite e must be two, and its partner has zero wrong projection. Consequently every term in this group satisfies both neighboring generator checks (centered at 1 and 8) and has \(\beta=0\).

## 5. Excluding even the three-term Z case at length 23

Keep the notation F and F' from §4 and assume a group M of size three on a signed Z ray. We may take this to be Z positive. Applying the stabilizer \(X_0Z_1Z_8\) exchanges the signs while preserving T and the product structure. All the Z checks in the table have eigenvalue +1.

For every Z cut, D has rank at most one and zero diagonal, by §§2,4. Thus H is invertible (a rank-one matrix with zero trace squares to zero). Both correct matrices have rank three. For any two distinct terms at least one of the two overlaps obtained by swapping their A factors is zero, since opposite off-diagonal entries of D have product zero. For the two cuts involving F or F', both overlaps vanish because there D is zero by (1)–(2).

Write \(a,b\in\{+1,-1\}\) for the X eigenvalues on 1 and 8 of an individual term. They also describe its Z factors on 2 and 7 respectively, by §4. Use pairs L (sites 3,4) and R (sites 6,5, in that order). On either pair define
\[
             P=X\otimes Z.
\]
Call a term good on L if its L product has \(P=a\), and good on R if it has \(P=b\). This is precisely correct parity for the sides 1347 and 2568 of the middle Z cut. Each side is light. Each pair has at least one bad index, and both of its sites must have misses of their P letters by the conflict bound in §2.

### Exactly one bad index on each pair

Suppose two distinct terms i,j are bad on L. Their proportional wrong projections on 1347 imply their signs a and b agree (sites 1 and 7). There cannot be a third bad term, as then all three would have these same signs and their correct projections on 1347 would be confined to the two-dimensional P eigenspace. The site 3 rays of i,j must differ. A common matched ray would leave no miss at 3. A common unmatched ray gives an injective map on site 4 after projecting to wrong parity, since both of its entries at 3 are nonzero in the X basis. This would make the correct columns proportional too.

In the middle cut both swap overlaps between i and j vanish. Indeed if D is nonzero its column and transposed row lines are given by the two wrong matrices as in (3). Hence its nonzero entries have exactly the Cartesian product of the two bad sets as support. Zero diagonal forces the sets disjoint, giving the assertion. Since the signs agree, these swaps are equivalent up to nonzero scalars to swapping L alone. The cut involving F similarly says both swaps of site 4 alone vanish (swap 1356, or equivalently its complement, using the common rays).

Fix all factors of i outside L and contract T against them. As a functional on L the result is supported on \(P=a\), by the middle check. It annihilates the product of j on L and the product obtained by taking site 3 from i and site 4 from j. The two site 3 rays are independent, so this functional kills everything with site 4 from j. It is nonzero since \(\alpha_i=1\). Its only possible coefficients in the X,Z basis are on the two entries of parity a, in distinct rows and columns. Consequently the site 4 factor of j is a Z ray. Reversing i and j gives the same for i. There is then no miss at 4, a contradiction. Reflection proves the R assertion. The unique bad index on either pair therefore misses **both** P letters.

### Swapping on 1246

Choose two terms whose good/bad status differs on both L and R. If the two unique bad indices coincide, take that index and any other. Otherwise take the two bad indices.

Swap the 1246 factors between the two terms. In either resulting product the outer five sites still satisfy both neighboring checks, since 1 and 2 move together and 7 and 8 stay together. On L exactly one of the two factors is matched to the corresponding P letter and the other is free. This is also true on R. Indeed the swap moves precisely one site on each pair.

To see that each resulting overlap with T is nonzero, expand on L and R in the respective X,Z bases. Fixing the outer sites as just described, with signs a,b of the swapped product, leaves **all four** coefficients with \(P_L=a,P_R=b\) nonzero and every other coefficient zero. Directly, bit 0 is zero, bits 2 and 7 are fixed, and summing over 1 and 8 gives nonzero constants by the neighboring checks. For fixed bits 4 and 5, summing over 3 and 6 enforces exactly the two displayed parities. The middle edge contributes only a sign. On each pair of the swapped product one letter is fixed and the other free, so exactly one coefficient contributes to the overlap. This proves nonvanishing in both directions, contrary to the swap condition.

Thus **at 23 terms each signed X or Z ray occurs at least four times and each signed Y ray at least once**. No assumption of Pauli factors on the free sites was used.

## 6. A four-term X group with vanishing diagonal

This section treats a conditional case at length 23. Call a term regular if \(\beta=0\). Suppose a signed X group consists of four regular terms. I prove that all four satisfy the central check \(K=X_0Z_1Z_8\), and exactly three satisfy the check
\[
 L=X_0X_2 Z_3 Z_8,
\]
with the same conclusion for its reflection R. Here and below omitted sites are identities.

As in §5, D has rank at most one with zero diagonal on every applicable cut. Hence all correct columns on either side are independent and the swap condition holds. At any active position of a side A, the number matching a specified other axis is now at most \(d_A\) by anticommutation. In particular the number is at most three, and at least one term misses each letter at a conflicting position.

Use P and P' of §4. The wrong rank for P is at most two since its partner R has a conflict. The same holds for P'. Each of P's positions 4 and 5 is missed by at least two terms, by the preceding bound on P'. At position 2 at least one term misses. Thus P's wrong rank is two. Indeed if it were one, a singleton support could account for only four misses. Otherwise the common free set includes all three positions, so two correct columns would be proportional by §3. Reflection gives the same conclusion for P'. Consequently L and R are light on their respective cuts against P' and P. On the cut pairing them with each other their wrong ranks need not be one.

For clarity, the light instance of L has side 2368, with idle site 6. L also appears with idle site 5 on 2358, paired to R.

### The central check

Suppose K has a bad term, meaning a term with nonzero wrong projection. Then on the 1468 cut the side with YY at 2,3 has wrong rank at most two. Thus at most two terms match X at 2 and at most two match Z at 3. In the light instance of L, a singleton wrong support would require all four terms to miss one letter each. They would have identical rays on the idle site 6. This is impossible. On the reflected light side 1367 a common unmatched ray at 6 would make wrong projection injective on the remaining factors, inconsistent with rank one on wrong and rank four on correct. A common Z ray at 6 contradicts the required miss.

Thus the wrong support for L is larger than a singleton. Its common free set contains 2 and 3. It cannot also contain 8 since then at least two correct columns would be proportional. Hence all four match Z at 8. By reflection they all match Z at 1. Each term now has definite K parity, which must be correct since the correct projections never vanish. This proves the central check.

### The two shorter words

At least one and at most two terms are bad on L. Indeed, a singleton wrong support gives at most two possible correct coordinates among the bad terms (free at 2 or at 3), all with the same idle factor. For larger support the same bound holds because the only possible free set is 2,3. Here we used that the Z factor at 8 is fixed across the bad terms by the wrong support.

Suppose two terms i,j are bad on L. Their factors at 6 and 8 agree, as do their factors at 1 by K. The 1368 and 1468 correct ranks for K require distinct rays at 3 and distinct rays at 4. Their site 2 rays must differ too. A common unmatched ray would make wrong projection on 2368 injective on the other factors, and a common matched ray would leave no miss at 2. Their common site 6 ray matches Z. Otherwise both terms would be bad on R, which would force a common ray on its idle site 3.

Swapping sites 2,3 between i,j gives zero overlap in both directions. Indeed this is equivalent to swapping 2368. If D is nonzero, its column line on this cut is supplied by the wrong projection on 2368, hence nonzero at both indices. Zero diagonal therefore forces the row factor in a rank-one factorization to vanish at both indices, giving both off-diagonal zeros. Swapping site 3 alone gives zero in at least one direction by 1368. The same two-site argument as in §5 applies. With the outside of i fixed, the overlap functional on 2,3 has support on the parity prescribed by L. If it vanishes both with j's factors and with just j's site 3 substituted, it forces j's site 3 ray to be Z. A zero in the reverse direction gives the corresponding conclusion for i. Thus one term matches Z at 3, and the other must miss. The wrong supports must then be singletons. The two bad terms miss one letter apiece, one at 2 and the other at 3.

We have shown that whether there are one or two L-bad terms, exactly three terms match X at 2 and exactly three match Z at 3. In the one-bad case the same term must miss both letters. Reflection gives the corresponding counts at 6 and 7. Therefore the words with YY at 2,3 and at 6,7 each have wrong rank at least three. It follows that D vanishes for both cuts 1468 and 1358.

Return to the putative pair i,j. Label them so j matches Z at 3 and i matches X at 2. On either product one can ignore site 7 up to a nonzero scalar when swapping factors at 2 through 5. Indeed 6 and 8 are common Z rays and the contraction in bit 7 is then a scalar, nonzero since each original overlap is nonzero. Thus swapping 4,6,1,8 is equivalent to swapping 4 alone, or, in the other direction, 2,3,5. With i fixed outside 2,3,5, use j's 2,3. The resulting linear functional on site 5 is nonzero. To see this, fix bits 1 and 6 at the given Z values. Summing over 2 with 3 fixed gives a nonzero scalar as j misses X at 2. Summing over 4 against i's factor with 3 fixed gives a nonzero vector on 5, since the edge sign matrix is invertible and the other adjacent signs are invertible diagonals.

This functional kills i's factor at 5 by the 2368 swap, and j's factor by the 1468 swap. Their rays at 5 therefore agree. Now 1358 gives swaps of site 3 alone with both overlaps zero. This forces both terms to match Z at 3 by the same two-site argument, impossible. Thus exactly one term is bad on L, and by reflection exactly one on R.

## 7. Exclusion of four regular terms on an X ray

Here is a finite support argument for the case in §6. It allows arbitrary complex local vectors. The enumeration in [supports.py](supports.py) uses sets of nonzero coordinates and permits extra possibilities where cancellations are unknown.

### What is enumerated

Take X positive at 0 by applying the generator centered at 1 if needed. Such transformations preserve the individual overlaps. Use bits for signs, 0 positive, 1 negative, with addition modulo two. In one term the Z bits at 1 and 8 coincide, say s, by K. At 2,3,6,7 record the supports \(x,u,v,y\) in the bases X,Z,Z,X respectively. A support is a singleton or both bits (free). By §6 either the L check holds and \(x,u\) are singletons with \(u=x+s\), or both are free. Likewise \(v=y+s\). Thus these set equalities always hold on individual terms. Exactly one term has x free and exactly one has y free.

At 4 and 5 record separately the supports in X and Z. Each site has five possibilities (matched X of either sign, matched Z of either sign, or unmatched in both). Also record the support h on these two sites in the joint basis of
\[
           P_0=X_4 Z_5,\qquad Q_0=Z_4 X_5
\]
with eigenvalue bits p and q. These commuting real symmetric operators have one-dimensional simultaneous eigenspaces, by tracing their joint projectors. Each joint eigenvector has rank two across 4 and 5 since a product would have to match X and Z simultaneously.

If at least one of 4,5 is matched in X or Z, h is exactly the Cartesian product of the possible p bits and the possible q bits obtained by adding local bits in the indicated bases. For example, when 4 is X-fixed, the projection to each p uses just one Z bit of 5, and if nonzero the resulting product has both q components, since \(Q_0\) flips both fixed letters. The other cases follow by exchange of axes or sites. With both sites unmatched in both bases, each of p and q must vary (otherwise the product matches both letters of that operator). We allow **every** such h.

### Projections and overlaps

Use the following exact coordinate supports of the correct and wrong parts. Take all \(i\in x, j\in y,(p,q)\in h\). The last column is 0 for correct, 1 for wrong. It is the check parity given X positive at 0. For the third row use \(P_0Q_0=Y_4Y_5\).

| side | coordinates within each parity | parity |
|---|---|---|
|2458|\((s,i,q)\)|\(p+s+i\)|
|1457|\((s,j,p)\)|\(q+s+j\)|
|2457|\((i,j,p)\)|\(p+q+i+j\)|

All correct columns are independent. So the union of supports on any subset of them must have at least that subset's size. The wrong ranks are at most 2,2,3 respectively. For each subset of one more than the bound, some nonempty subfamily has a relation with all coefficients nonzero. No coordinate can occur exactly once in that subfamily. These are necessary tests only.

The overlap with T is a sum with one nonzero contribution for each possible pair
\[
            (p,q)\in h,\quad p\in u\cap(x+s),\quad q\in v\cap(y+s).
\]
This also applies to swapped terms with consistent outer Z bits s. To see this, fix 1 and 8, sum over 0, and fix 3,6 at p,q. Summing at 2 and 7 against the associated X eigenvectors gives factors nonzero exactly as displayed. The conditional sign matrix on 4,5 is \((-1)^{p b_4+b_4 b_5+q b_5}\), the joint eigenvector with those bits. Its pairing with the middle product is nonzero exactly on h. This calculation uses real basis vectors. We require a possible contribution in each original term. On a swap we infer nonzero only with exactly one contribution, treating different Z bits at 1,8 as zero. If 4 and 5 come from different products and neither middle factor is matched to X or Z, we make no inference of nonvanishing.

For each ordered pair a,b let A come from a and B from b in the swap. The test rejects simultaneous forced nonvanishing in both directions on any X cut. Moreover it rejects even one forced nonzero in the following cases.

* On 1358 and 1468 the whole D vanishes by §6.
* On 2458 the partner R is light. The row factor of any nonzero D is therefore supported on the R-bad index, so b must be R-bad for this overlap to be nonzero. On 1457, b must likewise be L-bad.
* On 1467 (R against L), at least one side is light by (1). Therefore a must be R-bad or b must be L-bad.

These rules are implemented by the functions forced and edge. There are 494 individual types after the one-column tests. In any candidate quadruple two terms a,b are good on both L and R. Choose these as an unordered pair. Of the remaining terms write d for the unique L-bad one, c for the other. Exactly one of c,d is R-bad. The pair and projection tests leave 64 possibilities in this ordering. No term can be repeated as a type good on both sides, since then two such terms would force both swaps on 1368 to be nonzero (the middle factors stay together and the transferred bits are identical). The other types are distinguished by where they are bad. Thus testing distinct indices suffices.

### Why all 64 fail

For every remaining possibility the checker verifies the following facts.

1. Term c is R-bad and matches X at sites 2 and 4. Term d misses Z at sites 3 and 5.
2. In the basis of X at 2,4, take the rectangle of possible bit pairs for each of a,b,d. Remove c's single bit pair from each rectangle. Every nonempty subfamily of these three remaining sets has a coordinate occurring exactly once.

Consider the 2467 side of the 1358 cut, with check on that side \(X_2X_4Y_6Y_7\). For a,b,d the support on X bits 2,4 after wrong projection is the entire rectangle, since matching Z at 6 and X at 7 gives both eigenvalues of \(Y_6Y_7\). Thus the three wrong columns stay independent even outside c's bit pair, by fact 2. The total wrong rank is at most three. This forces c's wrong column to vanish.

Contract T with c's factors at 2467 and its X positive factor at 0. The remaining functional on 1358 is nonzero because c is regular. It is supported on the Z strings with bits at 1,8 equal to s, at 3 equal to \(s+i\), and at 5 equal to \(s+i+t\), where i,t are c's X bits at 2,4. This follows from the checks centered at 0,2,4. Here s can take either value, so there are two such strings. Both coefficients are nonzero. Indeed c matches the check on 2467, hence has Y rays at 6,7. At fixed s, sites 0,2,4 each give a nonzero sum for the indicated string. The remaining sum on 6,7 is the pairing with the graph edge sign matrix with endpoint signs determined by bits 5,8. Flipping s toggles both endpoint signs, which leaves the magnitude unchanged for Y rays. Explicitly, up to a common nonzero scalar the sum is \(1+\epsilon i_{\mathbb C}+\delta i_{\mathbb C}+\epsilon\delta\) for signs \(\epsilon,\delta\) toggled together, with \(i_{\mathbb C}^2=-1\). Since the functional is nonzero, both coefficients are nonzero.

Taking d on 1358 fixes just one s and uses both Z bits at 3 and 5. The overlap is nonzero. This contradicts D vanishing on that cut. Hence **every four-term signed X group contains at least one term with \(\beta\ne0\)**.

## 8. A necessary trace and support at size four

In fact, in **any** signed X group of size four at length 23,
\[
       \sum_{j\in M}\beta_j=1,\qquad
       1\le |E|\le2,\qquad E=\{j\in M:\beta_j\ne0\}.
\]
By §7, E is nonempty. Every D has rank one, both e's are positive and both are at most two.

Suppose first the trace is different from one. Then every H is invertible since \(D^2=(\operatorname{tr}D)D\). All correct columns are independent. As in §6, P and P' have wrong rank two and their partners R and L are light. Also the wrong rank of the side with YY at 2,3 is at most two, now just by positivity of both e's. Thus at least two terms miss each of X at 2 and Z at 3. As in the central-check argument there, L's wrong support cannot be a singleton or have three free bits. It follows that **exactly two** terms are bad on L (their correct columns lie in dimension at most two), both miss 2 and 3 and they agree on 6,8. Similarly two are bad on R, both miss 6 and 7 and they agree on 1,3. The bad sets both contain E. Therefore the L-bad pair have the same non-Z ray at 6 and both must be R-bad. Hence they agree at 3 too. Since their site 3 factor is unmatched, proportional wrong projections on L now imply proportional full columns on 2368 by injectivity. This contradicts independence.

Thus \(\operatorname{tr}D=1\). To analyze the principal minors, write \(D=vw^t\). Then \(w^tv=1\), and for \(j\in E\) the corresponding sum without j is \(1-\beta_j\). So \(I-v_{\hat j}w_{\hat j}^t\) is invertible. In particular every relation on correct columns contains all of E in its support. At any conflicting position, a sole miss of one letter must be outside E. Indeed if the other three terms all match that letter, on the conflicting side their correct projections span dimension at most two by anticommutation.

Suppose \(|E|\ge3\). Neither P nor P' can be light. Otherwise there are at least three bad columns there, containing E. With nonsingleton wrong support the common free positions include the three conflicts and all those bad columns have proportional correct projections by §3. With singleton support at least two of the three conflicting positions have a sole miss, given at most four misses in total. Their two distinct missing indices must both lie outside E. Both alternatives are impossible. Consequently L on 2368 and R on 1367 are light. All indices of E are bad at both and agree at 3 by the idle factor on R. They must match Z at 3, else their correct columns on L are proportional by injectivity. At least one other index misses Z at 3. Thus all four terms are bad on L, with a singleton wrong support (one position is fixed for some but free for another). No correct column can vanish since a single index cannot support a relation. Each term therefore has precisely one free active site on L. Two terms have the same such site by pigeonhole, hence proportional correct projections, again impossible. This proves the restriction.

## 9. Exclusion of four regular terms on a Z ray

Suppose this time that four regular terms use a signed Z ray at 0, comprising its whole group. As in §5 we may assume positive sign. All correct columns are independent on every Z cut, opposite swap overlaps have product zero, and matching a conflicting axis costs one dimension of wrong rank per matching term. On a light side if a swap overlap is nonzero, the term contributing that side must be bad there and the other term must be good there. This follows from the column or row line of D and its zero diagonal.

Use bits for signs. In order from site 1 to 8 use the bases
\[
                     X,Z,X,Z,Z,X,Z,X .
\]
After contracting site 0 at bit 0, T has exactly the following support, with the indicated sign up to a common factor.
\[
      (a,a,x,a+x,b+y,y,b,b),\qquad (-1)^{(a+x)(b+y)}.                  \tag{4}
\]
This follows by summing over the X-basis sites. Denote the checks centered at 1 and 8 by \(K_1,K_8\), and now write L and R for the words on 0134 and 0568, as in the middle cut of §5. F and F' still denote the longer Z words from §4. By reflection take L on 1347 light, since at least one of the two middle sides is light. Thus R on 2568 has wrong rank at most two.

### Preliminary reductions

F has wrong rank at least two. Indeed sites 5 and 6 each have at least two misses on F by conflict with R, and site 3 at least one by conflict with F'. If the wrong rank were one, a singleton wrong support would allow at most four misses. A larger support would have at least three free bits and give proportional correct columns by §3. Consequently on 2478, \(K_8\) has wrong rank at most one and is light if any term fails it.

On 1347, L has at least one miss at 3 and at 4. When its wrong support is a singleton, each bad term misses just one active letter (zero correct projection is impossible). At most one term per such letter is possible by independence of correct projections, since the wrong support fixes the other letters and the idle ray. With larger support the common free set contains both 3 and 4. If it also contains 1, at most one term can be bad by §3. Otherwise the free set is exactly 3,4, allowing at most two bad terms.

We first exclude two L-bad terms with both 3 and 4 free. More generally, if two L-bad terms i,j agree in their X bit at 1 and are the only bad terms, then their site 7 rays agree by the idle factor. Their rays at 3 must differ, as must those at 4, by the injectivity argument of §5 and the required misses. At 7 the common ray is a Z ray. Otherwise both terms are bad on 2478, where proportional wrong projections force agreement at idle site 4.

Swapping 1347 between i,j gives both overlaps zero by lightness. This amounts to swapping 3,4. Swapping 1247 gives at least one zero and amounts to swapping 4, up to nonzero factors. Indeed either site 2 factor contributes just its entry at the common bit of site 1, nonzero by (4) and regularity. As in §5 the local functional on 3,4 is confined to a parity diagonal by the fixed bit at 1. These zeros force one of the site 4 factors to match Z. This excludes the two-bad case with 3,4 both free.

It follows there are at least three matches on L at each of 3,4. Thus F' has wrong rank three by conflict. Its partner \(K_1\) must hold on all four terms, and the 1257 swaps vanish in both directions. L now has either one bad term missing 3 and 4, or two bad terms each missing a different one of these two letters. In the latter case the common X bit at 1 follows from the singleton wrong support, hence the preceding argument applies, giving a fixed common Z ray at 7.

### Support enumeration

The checker [zsupports.py](zsupports.py) takes one of three supports per site in the indicated bases, with 1 and 2 fixed equally. It retains individual supports meeting (4). Exactly as in §7 it tests the union sizes for correct projections, and necessary dependence for wrong projections. These projections simply select bit strings by parity in the indicated bases. Here are the wrong rank bounds used, in the order of the checks in the code.

| sides | bounds |
|---|---|
|1246,1247,1256,1257|0 each|
|1346,1347,2568,3568|3,1,2,3|
|2478,2578,3578,3478|1,2,3,3|

For 2578 the partner on 1346 has a conflict. All other entries follow from the preceding arguments or (1). Require a miss at each of 5,6 on R. When any term fails \(K_8\), require at most two matches at each of these positions on R because F then has wrong rank at most two.

Test all seven Z cuts for each pair, inferring nonzero overlap only when a swap meets (4) in a single tuple. Impose the product-zero condition, the stronger zeros on 1257, and the light-side rule on 1347 and on 2478 when one of the terms fails \(K_8\). Enumerate two L-good indices first, then either another good and the single bad, or the two bad ordered by their missed sites. Repetitions are allowed. There are 714 individual support types. For each remaining ordered quadruple the code certifies one of the following cases. In the arguments write "free" for having both entries nonzero in the indicated basis.

**Repeat (664).** Two L-good terms have the same support and site 7 free. They agree on 1 through 4. Both are bad on 2478, a light side, so the swaps of 7,8 together vanish in both directions. The 8 rays must differ. A common fixed bit would make the correct projections on 2478 proportional, and a common free ray would make wrong projection injective on the remaining factors. The swap of 7 alone vanishes by the light side 1347. Holding one term fixed elsewhere, the resulting nonzero functional on 7,8 therefore kills the site 7 vector of the other term paired with either independent site 8 factor. Impossible by the diagonal on 7,8 in (4) and freedom at 7.

**I (288).** All four are free on 5,6, have a common fixed bit b at 8 and use both values of a. Some two L-good terms i,j have equal a and opposite fixed bits at 4. In the 2568 wrong projection each a contributes a nonzero space, so by the rank bound two, the projections for i,j are proportional. In coordinates on 5,6 with the site 6 bit relabeled by adding b, the two factors for term i can be written \((1,r_i),(1,s_i)\), and similarly for j, with all parameters nonzero. The wrong part is off-diagonal, so \(r_i s_j=r_j s_i\). The 1257 swaps give both overlaps zero. Swapping 1,2 makes no difference and each site 7 factor contributes only a nonzero scalar at bit b. Thus we have the two zeros obtained by swapping site 5. By (4) they say
\[
                    1+\epsilon r_j s_i=1-\epsilon r_i s_j=0
\]
for some sign \(\epsilon\), since the site 4 bits are opposite. This is impossible.

**II and III (96 each).** One term d is free on all sites 3 through 8. Either two (II) or one (III) of the other terms have the opposite bit at 1 from d. Those terms are fixed everywhere in the indicated bases. In II they have opposite b bits. In III the remaining two terms have the same a as d, a common fixed bit x at 3, are free on 5,6, and have fixed equal bits on 7,8 with one term for each b.

Write \(P=Z_5X_6,\ Q=X_5Z_6\). On 1356, F selects the parity of \(X_1X_3Q\). Its wrong rank is at most two since d fails \(K_8\). In II the two fully fixed terms give independent nonzero wrong projections, since they have different P bits and each has both Q components. The wrong projection of d is nonzero because site 3 is free, and independent of both by site 1. This excludes II.

In III consider the 1356 swap taking d on that side and either of the two remaining terms on 2478. It vanishes by lightness of 2478, since the latter term satisfies \(K_8\). In (4) the bit at 4 forces the site 3 bit x, available in d. Thus on 5,6 the product of d has zero component along the joint eigenvector with P bit b and Q bit \(a+x\). Indeed (4) pairs the two entries of P bit b with relative sign \((-1)^{a+x}\), precisely the Q projection. Both b values occur. Hence d is a Q eigenvector on that pair with bit opposite \(a+x\). It matches X at 5 and Z at 6.

Let t be one of the two remaining terms. Take d on 1257 and t elsewhere. This overlap vanishes. At 7 only d's nonzero entry at t's b bit is used. On 5,6 this says the X ray of d at 5 paired with the site 6 vector of t gives zero against the joint eigenvector with bits \(b,a+x\). Contracting that joint eigenvector with an X ray at 5 gives a nonzero Z ray at 6 (it has rank two and definite Q). So t matches Z at 6.

Finally the wrong projections of these two terms on 2568 are nonzero and independent by their different site 8 bits. The wrong projection of d must be in their span. Restrict to the site 8 bit of t. The projections on 5,6 to P bit opposite b for d and t must be proportional. That projection for d is a Q eigenvector with bit opposite \(a+x\), since P and Q commute. With a Z ray fixed at 6, projection to one P bit is injective on the site 5 vector and intertwines the Q action. Hence t itself has that same Q bit. This contradicts nonzero original overlap for t by (4), which requires a component at Q bit \(a+x\).

This finishes the exclusion. **Every four-term signed Z group contains an index with nonzero \(\beta\)**.

## 10. Trace for Z groups of size four

Adopt the notation of §9, but now with a possibly nonempty set E of nonregular indices in the four-term Z group. By §9 it is nonempty. I claim \(\sum_{j\in M}\beta_j=1\).

Suppose not. As in §8 the correct matrices all have rank four. Both e's are positive and at most two, so all wrong ranks are at most two. Every D has rank one. For two distinct terms i,j the product of the two swap entries of H is \(\beta_i\beta_j\). Again take L on 1347 light.

At least two terms miss the L letter at 3, and at least two at 4, by conflict with F'. A singleton wrong support would thus require all four terms to have one miss each at 3 or 4, giving correct rank at most two. A larger wrong support must have free bits at 3 and 4 and cannot also have 1 free, by proportionality of correct projections with three free bits. Thus exactly two terms are L-bad (at least two misses, at most two independent correct projections on the free pair). They agree at 1 and 7, and the bit at 1 is fixed. Each of them is free at both 3 and 4 and their factors differ at both sites by injectivity. All remaining terms satisfy L. By lightness \(E\) is contained in the two bad indices.

F and F' both have wrong rank two. Indeed each has three conflicting positions, each requiring at least two misses. Rank one is ruled out by the support argument in §9. Hence the partners \(K_8\) on 2478 and \(K_1\) on 1257 have wrong rank at most one and are light if missed. The common factor at 7 of the two L-bad terms must be Z as in §9 (otherwise 2478 forces equality at 4).

If \(K_1\) is missed its bad set contains E. All terms match X at 1, so all \(K_1\)-bad terms have a fixed common 1 factor, identical idle factors, and only one possible correct coordinate on 1,2. Thus there is only one, necessarily the sole member of E. If \(K_8\) is missed its bad set likewise contains E. A member of E has a fixed Z ray at 7 and is free at 4. A second \(K_8\)-bad index would share the idle factor at 4 and therefore be the other L-bad index. But then their site 4 rays would agree. Hence here too there is just one, the sole member of E. These arguments use that no correct column vanishes.

The support test in [ztrace.py](ztrace.py) uses the same bases and formula (4). It takes the two L-bad terms first, with the first in E. Their common bits at 1 and 7 can both be taken to be zero by the generators centered at 2 and 7 respectively. The other two terms satisfy L. Only the first can fail \(K_1\) or \(K_8\), and only when E is a singleton. Every term has support meeting (4). Indeed this is automatic for regular terms and for the sole nonregular term when the trace is different from one. With two nonregular terms both outer checks hold, both 3 and 4 are free on these terms, and each has nonzero correct projection on 2568.

Test all subset support bounds as in §9 using wrong-rank bounds two everywhere except 1257,1347,2478 where the bound is one. At most two terms can match each of R's letters at 5 and 6 by conflict with F. Require both swapped supports to meet (4) for pairs within E, and reject two forced nonzero swaps for other pairs. On the cut 1347 the column line of D has support precisely the two L-bad indices. Thus rows outside those indices vanish, and the columns indexed by these two indices are nonzero exactly for indices in E, by the diagonal. These tests leave two quadruples for one nonregular term and one for two nonregular terms, counting the two L-good terms unordered.

In every remaining pattern all terms have fixed bits 0 at 7 and 8 and are free at 5,6. The L-good pair have bit 1 at 1 and 2 and opposite bits at 4. Their wrong projections on 2568 are proportional. Indeed in that projection an L-bad term with bit 0 at site 2 supplies one independent direction outside their block, as the second L-bad term satisfies \(K_1\). The total rank is at most two.

Both 1257 swaps of this L-good pair vanish. To see this, rows of D indexed by E in this cut have zero entries in the columns of the L-good pair. Taking 1257 from E and 3468 from an L-good term violates the parity on 0134. Since D has rank one and a nonzero diagonal entry on E, those columns vanish altogether. Now case I of §9 applies to this pair verbatim by the proportionality and the two zero swaps. This contradiction proves the trace assertion.

## 11. Four-term groups cannot be avoided

Call a site large if all four signed X and Z groups have at least five terms each. At a large site there are at most three Y terms, so some signed Y group is a singleton. Its term must satisfy both Y checks by (1). The other Y group has size at most two, so on it at least one entire side of the Y cut must match.

Three consecutive sites cannot all be large. Put the middle one at 0 and take a singleton Y term from each neighbor 8 and 1. A singleton term centered at 8 has Y at 0 and X at 1. One centered at 1 has Y at 0 and X at 8. Neither can be a singleton Y term at 0 and they are distinct. They must therefore form the other signed Y group of size two at 0. But the first term misses the check requiring Y at 1, the second the one requiring Y at 8. This is impossible.

Thus **every three consecutive sites have a site with a signed X or Z group of size four**. In particular there are at least three such sites. By §§7 and 9 every such group contains a nonregular term. It remains to exclude the nonregular cases.

## 12. Sign balance and exclusion of size four on X

Suppose a signed X or Z group has size four. Sections 8 and 10 give
\(D=vw^t\) with \(w^tv=1\) on every relevant cut. By the principal-minor argument of §8, every relation on correct projections must contain E in its support. In fact each such row relation on A is a multiple of \(w^t\), since it is fixed by D. Both e's are at most two and at least one is one.

Whenever \(d_A=e_B\), the column \(v\) is in the transposed row space of \(W_A\), by (1)–(2) and equality of dimensions. Two consequences are important.

1. The **full products on A** in this group are linearly independent. A relation would also be a relation on correct projections, hence proportional to \(w^t\), but any relation annihilating the wrong projections pairs to zero with \(v\).
2. Suppose three terms match an axis conflicting with the check on A at a single site. The three correct columns have rank at least two, hence the wrong columns have rank at least two by anticommutation. Thus \(d_A=e_B=2\). The three correct columns have a relation, necessarily \(w^t\) up to scale, supported within those three. If the signs of the matched axis are \(\epsilon_i\), multiplying the relation coefficients by these signs gives a relation on the wrong projections, by the very same anticommutation. Pairing it with \(v\) gives
\[
                  \sum_{i\in E}\epsilon_i\beta_i=0 .
\]
Since the unweighted sum is one, both signs must occur in E. This applies to every triple matching a letter for which a conflicting check is available.

Consider a light side A with at least two conflicting positions. **Each such position is missed by at least two terms.** If only one misses, the preceding sign rule requires opposite signs in E among the others. Members of E are all A-bad. Their wrong projections are proportional, impossible with distinct eigenlines at a fixed active site.

The common wrong support cannot be a singleton. For three or more conflicts the required misses already exceed four. For two conflicts, exactly two terms would miss each, with all four terms missing one letter apiece. Each of the two disjoint pairs would have proportional nonzero correct projections and nonzero wrong projections, forcing each pair to be E by (3). Hence the common wrong support has at least two entries. Every bad term is free at each conflicting position. If there are at least three free positions then exactly two terms are bad, comprising E, by §3 and (3). Moreover **their rays differ at every free position**. A single common unmatched ray there would make wrong projection injective on the remaining tensor, contradicting full independence in point 1.

Now suppose the group is on X. On the cut 1467 at least one of L and R from §6 is light, since both have conflicts. The idle sites on these sides are 5 and 4 respectively. Thus the E terms agree in their ray at 4 or at 5. Neither P nor P' can be light, since each has three conflicts including 4 and 5, so the E terms would differ at both. Consequently L on 2368 and R on 1367 are both light, by (1). Every E term is free at 3 on L and they agree at 3 by the idle site on R.

The following argument also covers a singleton E. There are at least two bad terms on L, all with the same site 6 factor. Since a member of E is among them and is free at 6 on R, all these L-bad terms are R-bad. Hence they all share the same free site 3 ray by the idle site on R. Wrong projection on L is injective on the other factors with this ray fixed. Their full columns are proportional, contradicting point 1.

Thus **every signed X ray occurs at least five times at length 23**. By §11 every three consecutive sites contain a site with a signed Z group of size four.

## 13. The outer factors of a four-term Z group

Return to the notation and bases of §9 with a four-term Z group. Again by reflection take L on 1347 light. Its bad terms include E and are all free on 3,4 by §12. They share the idle ray at 7. Any two of them have different rays at 3 and different rays at 4, by injectivity and full independence. If site 1 is also free among these terms, there are exactly two bad terms, comprising E. Otherwise the bad terms share a fixed bit a at 1. There are then at most three bad terms, since the correct projections of the bad terms lie in dimension two. We first rule out one member of E.

### A single exceptional term

Suppose \(E=\{i\}\). Choose another L-bad index j. On 1347,
\[
 H_{ii}=H_{ij}=0,\qquad H_{ji}\ne0,\qquad H_{jj}=1.
\]
Indeed \(D=vw^t\) has column line supported on all the bad indices by lightness, and \(\beta_i=1,\beta_j=0\).

Up to rescaling, the swaps here just exchange 3,4, since sites 1 and 7 agree. The two functionals on 3,4 obtained by fixing the other factors to those of i or of j both vanish on i's pair, and are nonzero on j's pair. Both functionals are confined to the two parity entries with bit sum a. Since i has both sites free, both coefficients of either functional must be nonzero. Replacing just one of i's factors on the pair by the corresponding factor of j now gives a nonzero value for either functional, by independence at that site. Hence **both** overlaps swapping just 4 are nonzero. Swapping 1247 gives the same conclusion, as each site 2 factor contributes just a scalar at bit a, nonzero by the two nonzero entries in H. This contradicts the opposite-swap product \(\beta_i\beta_j=0\) on 1247.

### The neighboring checks

There are now at least two members of E. The word F' on 3468 cannot be light. If it were, §12 would force the two regular terms outside E to satisfy it. They would miss both L letters at 3,4. Since E is already L-bad, that gives four L-bad terms, impossible.

If any term fails \(K_1\), its side 1257 must therefore be light by (1). All members of E fail \(K_1\). On 1247 these terms give wrong rank at least two because their nonzero wrong projections have different idle rays at 4. Consequently the side 3568 is light, as it has conflicts. This forces agreement on E at its idle site 3, a contradiction. Thus \(K_1\) holds on all terms.

If any term fails \(K_8\), first consider its side 2478. This cannot be light since the E terms differ at 4. Hence F on 1356 is light. By §12 E is a pair whose two members differ at 5 and 6. On 1346 the L wrong projections of E now have rank two by the idle site 6. So \(K_8\) on 2578 is light, forcing agreement at 5, impossible. Thus both neighboring checks hold everywhere.

Every term now has some fixed pair of outer bits \((a,b)\) in (4), since it has the indicated matching bits at 1,2 and 7,8. The L-bad terms share the same pair by proportionality of their wrong projections on 1347. Call that pair the distinguished block.

## 14. Three L-bad terms are impossible

Suppose there are three L-bad terms, indexed by S. They include all of E.
These three terms share their rays on 0,1,2,7,8. Write \(a,b\) for the two fixed outer bits as in (4). Relabel the bits at 3 and 6 by adding a and b respectively. In order 3,4,6,5 the target functional after fixing these outer factors has support
\[
                    (x,x,y,y),\qquad (-1)^{xy}
\]
up to a common nonzero factor. Absorb that factor including the division by 32 into the three summands. Normalize the factors at 3 and 4 to \((1,z_i),(1,\lambda z_i)\) for \(i\in S\), where \(\lambda\ne0\) is common by proportionality of the off-diagonal projections. The \(z_i\) are nonzero and pairwise distinct. Write \(r_i,s_i\) for the vectors at 6,5 with all scalars absorbed. In the following all H matrices are restricted to S. Each is idempotent of rank two because \(\sum_{i\in S}\beta_i=1\).

For the cut 1347 let the \(3\times2\) matrix B have rows \((1,\lambda z_i^2)\) and let the \(2\times3\) matrix C have columns \((r_i(0)s_i(0),r_i(1)s_i(1))^t\). With \(J_{xy}=(-1)^{xy}\) the overlap matrix is \(BJC\). Thus B and C have rank two and \(CB=J^{-1}=J/2\) by idempotency. The column line of D on S is spanned by \(z=(z_i)_{i\in S}\) by lightness, since the 1347 wrong entries on each pair are \(z_i,\lambda z_i\), with common outer factors. Hence \(Dz=z\), so \(BJCz=0\) and \(Cz=0\).

Neither the \(r_i\) nor the \(s_i\) can be all proportional. For example, if the \(r_i\) are proportional, the common vector has both entries nonzero and the \(s_i\) span dimension two by the rank of C. Then on 2568 the wrong columns have rank two as well, by taking the two off-diagonal entries in place of the diagonal. By §12 the full columns must be independent, impossible with only site 5 varying. The same applies with the sites exchanged.

On 1246 the two sides now have, apart from the common outer factors, products \((1,\lambda z_i)\otimes r_i\) and \((1,z_i)\otimes s_i\). Let U,V be their \(4\times3\) column matrices respectively. Each has rank three. Indeed any dependent triple with pairwise distinct first rays must have proportional second factors, by using the first two first factors as a basis and expanding the third. Let Q be the diagonal matrix with entries \((-1)^{xy}\) indexed by the two-bit basis. Now
\[
            H=U^t Q V,\qquad N=V U^t Q .
\]
Consequently N has rank three, \(N^3=N^2\), and \(N^2\) has rank two, using the idempotency and rank of H.

Group rows and columns of N by the second bit y. Each \(2\times2\) diagonal block is \(I_2/2\). Indeed in \(VU^t\) the entries in this block are sums over i of \(r_i(y)s_i(y)\) times \(1,\lambda z_i,z_i,\lambda z_i^2\) respectively. The off-diagonal sums vanish by \(Cz=0\), and the other two sums come from row y of \(CB=J/2\). Multiplication by Q cancels the signs. Hence conjugating by \(\operatorname{diag}(I_2,-I_2)\) takes N to \(I_4-N\). But \(I_4-N\) has nullity at least two since it kills the image of \(N^2\), while N has nullity one. This contradiction excludes three.

Since at least two members of E are L-bad, there are now exactly two L-bad terms and they constitute E. The remaining two terms are regular and satisfy L. In particular both have nonzero original overlaps, since on the pair each \(\alpha\) equals the other \(\beta\).

## 15. The last pair on Z

Continue with the two L-bad terms \(i,j\) in the distinguished block \((a,b)\). Use the relabeled bases from §14 within this block, so target coordinates on 3,4,6,5 are \((x,x,y,y)\) with sign \((-1)^{xy}\). As there, on 3,4 the factors of each of i and j can be written \((1,z_h),(1,\lambda z_h)\) with \(z_i,z_j\) distinct and nonzero. On 6,5 write the factors as \(r_h,s_h\). Denote by
\[
    B_h=(1,\lambda z_h^2),\qquad
    C_h=(r_h(0)s_h(0),r_h(1)s_h(1))^t
\]
their respective correct coordinates. On the cut 1347 an overlap between such terms is \(B_h J C_\ell\), with the nonzero common scalar absorbed as before. Each regular term has fixed bits at 3,4 by L. There can be at most one regular term in the distinguished block, since otherwise the 1347 correct rank is at most two.

On side 3468 the check F' has wrong rank two, with its wrong space spanned by the two regular terms. Indeed they both match X at 3, which conflicts with F'. Their correct projections are independent by the principal-minor argument of §8, so their wrong projections are independent too.

For precision, decompose the 3468 space by the parity of the original bits at 3,4 and the original bit at 8. These labels are the eigenvalue bits of \(X_3 Z_4\) and \(X_8\). Both operators commute with the F' check \(Z_3 X_4 X_6 X_8\) on this side. Each regular term lies in the component labeled by its own outer pair, and its wrong projection does too. In the distinguished component, the check flips the two relabeled bits at 3,4 and multiplies by \((-1)^y\) for relabeled bit y at 6. This follows because \(Z_3\) flips the X basis, \(X_4\) flips the Z basis, and the signs at 6 and 8 multiply to \((-1)^y\). The 3,4 bits in this component are equal. In their two-dimensional coordinate space let \(J_0\) interchange the two coordinates. For a term h from the distinguished block the component of its wrong projection at bit y is, up to the common basis factors,
\[
                  r_h(y)\,\frac{I-(-1)^y J_0}{2}\,B_h^t.         \tag{5}
\]
This formula applies to a regular term in this block with \(B_h\) replaced by the corresponding coordinate vector.

### No regular term in the distinguished block

Then (5) must vanish for i and j, by the spanning assertion. For each, the 6 bit is fixed, say y, and \(B_h=(1,(-1)^y)\). Since its original overlap is nonzero, \(C_h\) is a nonzero multiple of the coordinate vector at y. The y bits must agree for i and j, since otherwise both 1347 swaps vanish, whereas their product must be \(\beta_i\beta_j\ne0\).

Thus \(z_j=-z_i\). The 1247 swap is just the transfer of 4 since the outer factors are common. Its 3,4 correct coordinate becomes \((1,-(-1)^y)\). Against the column of J at y this gives zero. This again contradicts the nonzero product of swaps.

### One regular term in the distinguished block

Call it k, with fixed relabeled bit x at both 3 and 4. On 1347 the row of D indexed by k is zero by lightness of L. Thus in the swaps taking 1347 from k and its complement from i or j the overlap vanishes. Equivalently
\[
            C_h(0)+(-1)^x C_h(1)=0 \qquad(h=i,j).
\]
Both coordinates are nonzero by nonzero original overlap. In particular the E terms are free on **all four** sites 3,4,5,6. Their 6 and 5 slopes have the same nonzero product. Their 5 rays differ if and only if their 6 rays differ.

They must in fact differ. If both rays were common, the terms would agree everywhere outside 3,4. Expand the sum of their two-site tensors in the X basis at 3, obtaining two products with X rays at 3. Both products are nonzero since the two original rays at each site are independent. This would be a length-23 decomposition with the same four indices on the central Z ray, all four now matching X at 3. That violates the conflict bound of §2.

Now consider 1246. The entry \(H_{hk}\), for \(h=i,j\), takes 4 and 6 from h, and 3 and 5 from k, with all the outer bits fixed. Site 3 forces x. The factor at 4 contributes a nonzero scalar. Thus this entry is a nonzero scalar times
\[
                  \sum_{y=0,1}(-1)^{xy} r_h(y)s_k(y).
\]
These entries cannot both vanish, since the \(r_i,r_j\) span and \(s_k\) is nonzero. Likewise \(H_{kh}\) is a nonzero scalar times
\[
                  \sum_{y=0,1}(-1)^{xy} r_k(y)s_h(y).
\]
These entries cannot both vanish either, since \(s_i,s_j\) span. Thus D has a nonzero row k and a nonzero column k. A rank-one matrix cannot have this property with zero diagonal entry at k. This contradicts regularity of k.

This rules out every four-term signed Z group. Sections 11 and 12 required one to exist. Hence length 23 is impossible, and the expansion of §1 proves
\[
                         \boxed{r_{\mathbb C}(C_9)=24}.
\]

## Clarifications (21 December 2026)

* **§6, "the other must miss".** This step uses the required miss at site 3, established earlier in §6.
* **§14, "must be independent".** This step uses that the rank on the site set {2, 5, 6, 8} is exactly two.
