# Prior work and credit

Checked 22 December 2026 by AI literature searches. **Parts of both questions were already answered in print, and one paper makes a statement that seems to conflict with Theorem B.** Both are explained below. For the rest we found no earlier answer. Not finding one is not proof that none exists, and we make no priority claim.

In this file $`H`$ is the distance between the two ring planes and $`g`$ the distance of each centre from its ring, both in units of the ring radius, as in the [README](README.md).

## The source

J. Y. Zhang, S. D. Guest, R. Connelly and M. Ohsaki, [*Dihedral ‘star’ tensegrity structures*](https://doi.org/10.1016/j.ijsolstr.2009.05.018), *International Journal of Solids and Structures* 47(1) (2010), 1–9. Our section and page numbers follow the [author preprint](https://www3.eng.cam.ac.uk/~sdg/preprint/Star.pdf) of 10 September 2008.

* It gives the structures, the balance of forces, the condition for a star to fall apart into separate pieces (§3), the test for prestress stability (§4.3, equation (36)) and numerical thresholds for the star without a centre member (Table 1).
* It proves that the star without a centre member is super stable for odd $`n`$ and $`v=(n-1)/2`$. This is the family with $`H_*=0`$. Rigidity at every height follows for it.
* It conjectures that every other indivisible star is prestress stable when it is tall enough.
* For the star with a centre member (§5, p. 14) it reports numerical calculations that support the same statements. It then says that "any proof of their stability properties is complicated by the existence of an additional parameter, the distance between the centre nodes". It does not claim a single threshold height, so our gaps do not contradict it.

## Overlap for the star with a centre member (Theorem A)

The closest earlier work is chapter 8 of Jingyao Zhang's thesis, [*Structural Morphology and Stability of Tensegrity Structures*](https://hdl.handle.net/2433/49132) (Kyoto University, 2007). It contains:

* **The forces.** §8.2, equations (8.9) to (8.13), pp. 204–208, treats both centres at the same signed offset. It gives the force in every member and shows that the force in the centre member changes sign with the offset.
* **The stars that fall apart.** Lemma 8.1, pp. 208–210, shows that a star is indivisible exactly when $`n`$ and $`v`$ have no common factor. The argument turns one piece about the axis and explicitly includes the centre member. So our statement that such stars are never prestress stable with a centre member is not new.
* **Numerical work for $`n=4`$, $`v=1`$ with a centre member.** §8.3.5 and Figure 8.11, pp. 219–221. One plot varies the height at offset zero, and the star is unstable when low and stable when tall. The other keeps the height fixed and varies the offset. The smallest eigenvalue goes down and up again but stays positive.
* **The conjecture** that these stars are prestress stable when tall enough.

The thesis does not vary the height at a fixed nonzero offset, which is where the gaps appear. It says that it seems unlikely that one can state explicitly when these stars are prestress stable (p. 220).

**A note on units.** The text of the thesis writes $`2H`$ for the distance between the planes. The thresholds read from its plots ("$`H/r>1.0`$" for $`n=7`$, $`v=1`$ and "$`H/r>0.3`$" for $`v=2`$) agree with the exact values 1.0131 and 0.3106 only if $`H`$ in the plots is the full distance. We therefore do not compare numbers from Figure 8.11 with ours.

What we did not find in earlier work is the exact set of stable heights at a fixed nonzero offset, the bound of three ranges (two for inward offsets), the examples that reach these bounds, and the statement about unequal offsets.

## Overlap for the star without a centre member (Theorem B)

* **The stars that fall apart** have a finite motion by the thesis (Lemma 8.1) and by §3 of the 2010 paper.
* **The critical height** $`H_*`$ and prestress stability above it are from our [earlier page](../dihedral-star-tensegrity-stability/README.md). Numerical thresholds were published by the authors of the 2010 paper.
* **Rigidity above it** then follows from general theory. R. Connelly and W. Whiteley, [*Second-Order Rigidity and Prestress Stability for Tensegrity Frameworks*](https://doi.org/10.1137/S0895480192229236), *SIAM Journal on Discrete Mathematics* 9(3) (1996), 453–491, prove that prestress stable structures are second-order rigid (Theorem 4.4.1) and that these are rigid (Theorem 4.3.1).
* **Loss of rigidity was known to be possible.** R. Connelly, [*Tensegrities and Global Rigidity*](https://doi.org/10.1007/978-0-387-92714-5_21), in *Shaping Space* (2012), p. 277, says that after replacing the ring cables of a prism with four or more points per ring by spokes, the result "may not be super stable or even rigid". No height and no motion is given there.
* **A general route to motions below $`H_*`$.** X. Li, M. Leonte, C. D. Santangelo and M. Holmes-Cerfon, [arXiv:2503.14807](https://arxiv.org/abs/2503.14807) (2025), Theorem 1, show that a bar framework at a nondegenerate saddle point of one length under the other constraints is flexible, if those constraints are independent. [additions.md](additions.md), section 3, uses this mechanism for stars with a centre member under force, and checks the conditions there. It needs only one positive and one negative direction, so it also covers heights where the saddle has a further zero direction. The theorem might also give the motions below $`H_*`$ without a centre member. It does not cover $`H_*`$ itself or the ends of the gaps, where the saddle is degenerate.

What we did not find in earlier work is a decision for every indivisible star at every height, and in particular the motion at $`H_*`$ itself.

## A statement that seems to conflict with Theorem B

K. Kawaguchi and T. Kawata, [*Group theory approach of a tensegrity model with mechanisms*](https://doi.org/10.3130/aijs.73.1561), *Journal of Structural and Construction Engineering* 73(631) (2008), 1561–1568 (in Japanese, with an English abstract), compare three kinds of prism: with ring cables at both ends, with spokes at both ends ("star-type", our stars with $`v=1`$), and with one end of each kind ("complex-type"). The abstract says "that only complex-type tensegrities have finite mechanisms". Theorem B says that a star with $`v=1`$ and $`n\ge4`$ has a finite motion when it is low enough. Read without qualification, the two cannot both be right.

We think the difference lies in what their test detects.

* A motion that keeps all lengths needs a first-order motion $`x'`$ with $`x'^{T}Sx'=0`$, where $`S`$ is the matrix that belongs to the tension (their equation (16)).
* They then look only for vectors with $`Sx'=0`$ (§5, Table 4, and §6). For the star they find only the 12 that every stable structure of this kind has, and conclude that no mechanism exists.
* A solution of $`x'^{T}Sx'=0`$ need not satisfy $`Sx'=0`$. Below $`H_*`$ the expression takes both signs on the first-order motions, so it is zero in some directions in between. The motions of Theorem B start in such directions, and there $`Sx'\ne0`$. The same holds for the critical direction at $`H_*`$. Above $`H_*`$ the expression is positive for every first-order motion that changes the shape, and neither condition finds anything.

Their count for the star does not depend on the height, and the example with coordinates that they print (four points per ring, Table 1) has planes 5 radii apart. A star of that shape is far above $`H_*\approx0.455`$, and there we agree that it does not move. Their result for the mixed kind is not affected.

[checks/null_vectors.py](checks/null_vectors.py) shows this in floating point for $`n=4`$ to 8. It finds their numbers for the star, $`2n+1`$ first-order motions and 12 null vectors, at half the critical height, at the critical height and above it. Only the smallest value of $`x'^{T}Sx'`$ on the motions changes sign there.

This explanation is ours, and the AI referee of the proof has not seen it. We read the Japanese text by machine and did not ask the authors. Besides the proof, there is a direct check: for (4,1), (5,1), (6,1), (8,1) and (8,3), [checks/closure.py](checks/closure.py) computes displaced shapes with interval arithmetic, at $`H_*`$ and at half of it.

## Related work on other questions

* J. Y. Zhang and M. Ohsaki, [*Star-Shaped Structures of Dihedral Symmetry*](https://doi.org/10.1007/978-4-431-54813-3_7), in *Tensegrity Structures* (2015), pp. 205–231, still states the case of tall stars as a conjecture, according to our AI literature search.
* A [2011 conference paper](https://www3.eng.cam.ac.uk/~sdg/preprint/multi-stable-star.pdf) by J. Y. Zhang, S. D. Guest, M. Ohsaki and R. Connelly, and a [2019 abstract](https://congress.cimne.com/Formandforce2019/admin/files/fileabstract/a201.pdf) by J. Y. Zhang, Okano and Ohsaki, study several stable shapes of one four-strut star with fixed members. That is a different question from separate ranges of heights.
* J. Cai, Y. Zhou, J. Feng, X. Deng and Y. Tu, [*Effects of the prestress levels on the stiffness of prismatic and star-shaped tensegrity structures*](https://doi.org/10.1177/1081286516649018), *Mathematics and Mechanics of Solids* 22(9) (2017), 1866–1875, vary the amount of tension, also for a star with a central strut. We saw only the abstract.
* A. Luo and H. Liu, [*Analysis for the Star-tensegrity Deployable Structure*](https://doi.org/10.11728/cjss2019.02.222), *Chinese Journal of Space Science* 39(2) (2019), study a star that folds by changing its central member.
* A. Luo, G. Xing, H. Liu, Z. Cao, J. Lu, Y. Feng and T. Liu, [*Stiffness properties of “star” tensegrity structures under the compressive loading*](https://doi.org/10.1108/EC-03-2025-0202), *Engineering Computations* 42(9) (2025), 3636–3655, study loaded stars.

The [prior-work page of the earlier result](../dihedral-star-tensegrity-stability/PRIOR_WORK.md) has more on the star without a centre member.

## Our own earlier work

The determinant behind Theorem A was first found by an AI referee of the earlier page, in an [extension](../dihedral-star-tensegrity-stability/audit-opus/EXTENSION.md) that nobody had reviewed. The [open questions](../dihedral-star-tensegrity-stability/CONJECTURES.md) of that page gave the example $`n=4`$, $`g=-0.21`$ from floating-point numbers and asked how many ranges are possible. [proof.md](proof.md) derives the determinant again and answers the question.

## Limits of the search

* We made no new literature search for section 3 of [additions.md](additions.md). For that section we read only arXiv:2503.14807, as far as its Theorem 1 and the conditions there.
* OpenAlex counts 45 works that cite the 2010 paper, but did not give us the list. We used the lists of Semantic Scholar and OpenCitations instead, which are not complete.
* Several papers were available only as abstracts.
* Searches were in English, Chinese and Japanese. Theses and reports that are not indexed, or that use other names for these structures, would be missed.
