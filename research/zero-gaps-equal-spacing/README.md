# The gaps between the zeros of f′ − kf: equal spacing is the worst case

**In short.** Take a polynomial f whose zeros are all real and different. The zeros of its derivative f′ are spread more widely than those of f: the smallest gap grows. The same is true for f′ − kf with any real number k. P. Walker (1995) conjectured that the smallest gap grows least when the zeros of f are equally spaced. **This is true**, for every degree and every k, and equal spacing is the only case with the smallest growth.

- **An example.** For the zeros 0, 1, 2, 3 the smallest gap between the zeros of f′ is √5/2 = 1.118. For the zeros 0, 1, 2, 4 it is 1.138, although the smallest gap of f is 1 again.
- **It gives the best constant.** The smallest gap of f′ − kf is at least as large as for equally spaced zeros with the same smallest gap and the same k.
- **The reason.** Move one zero and hold the others. Then each gap of f′ − kf can have a highest point on the way, but no lowest point. So the smallest value is at the end of the way, where the moving zero hits the limit of the allowed gaps.

![Top: the zeros of three polynomials of degree 4 and of their derivatives. The smallest gap for the derivative is 1.118 for the zeros 0, 1, 2, 3, then 1.138 for 0, 1, 2, 4 and 1.346 for 0, 1, 2.5, 3.5. Bottom: three zeros stay and a fourth one travels through infinity. The gap rises to one maximum and falls again.](picture.svg)

> **Status (24 December 2026):** settled, the conjecture is true. Proved by hand ([PROOF.md](PROOF.md)), and the theorem is also **proved in Lean 4** ([lean/](lean/)), with the case of equality. So a computer has checked every step of a proof. One AI session found the proof, wrote the Lean file and this page. A second AI session (also a Claude model) refereed the page on 24 December 2026. It derived every step of the proof by hand again and found no error, tested the statement with its own program, compiled the Lean file and compared its statement with the conjecture. No human expert has checked the page. We found no earlier answer in the places searched, see [prior work](#prior-work).

## Three zeros, by hand

Let f have the zeros 0, 1 and 1 + t with t ≥ 1. The smallest gap is 1. We have

f(x) = x(x − 1)(x − 1 − t), f′(x) = 3x² − 2(2 + t)x + (1 + t).

The two zeros of f′ have the distance

√(4(2 + t)² − 12(1 + t)) / 3 = (2/3) √(t² + t + 1).

This grows with t. So it is smallest for t = 1, where the zeros 0, 1, 2 are equally spaced. The smallest value is 2/√3 = 1.1547.

With more zeros there is no such simple formula, and there are several gaps to compare. It is not even true that each single gap is smallest for equal spacing. For the zeros 1, 2, 3, 4 + t and k = −1 the first gap of f′ + f falls from 3.296 (t = 0) to 2.803 (t = 50). The example is from Walker's paper (p. 333), the numbers are ours. The conjecture is about the smallest of all gaps.

## What was asked

**Peter Walker**, *Bounds for the separation of real zeros of polynomials*, Journal of the Australian Mathematical Society (Series A) 59 (1995), 330–342, [doi:10.1017/S144678870003723X](https://doi.org/10.1017/S144678870003723X), free PDF. For a polynomial f with n different real zeros, δ(f) is the smallest gap between them. The b_j are the zeros of f′ − kf. Page 338:

> "For the case of equal spacing and δ(f) = 1, we define c_n(k) = min_j r_j = min_j(b_{j+1} − b_j) for any k ∈ ℝ. It follows from δ(f′ − kf) > δ(f) that c_n(k) > 1 and we conjecture that c_n(kd) gives the best value of the ratio in Theorem 1; that is that equal separation always gives the configuration which minimises r_j."

Here d = δ(f), and Theorem 1 of the paper is a lower bound for the ratio δ(f′ − kf)/δ(f) for all polynomials of degree n.

*How we read it.* The number c_n(k) is the smallest of all gaps for equal spacing. So we compare the smallest gap for f with the smallest gap for equal spacing. The last words of the quotation would not be true for one gap r_j with a fixed number j, and the paper itself has the example above. The conjecture says nothing about the case of equality, or about how c_n(k) depends on n. We add both.

A paper of Walker of 1996 (*Upper bounds for the separation of real zeros of polynomials*, Proc. Edinburgh Math. Soc. (2) 39 (1996), 357–363, [doi:10.1017/S0013091500023075](https://doi.org/10.1017/S0013091500023075)) has a similar conjecture for the inverse operator. There Walker writes that it "is not proved but is supported by numerical evidence, as was the case for the operator D − kI" in the paper of 1995 (p. 362).

## The answer

**Theorem.** Let f have n different real zeros and let d = δ(f). Let k be real, with n ≥ 3 if k = 0 and n ≥ 2 otherwise. Then

δ(f′ − kf) ≥ d · c_n(kd),

with equality only if the zeros of f are equally spaced.

**Corollary.** c_n(k) gets strictly smaller when n grows.

Some values, computed and rounded:

| k | n = 3 | n = 4 | n = 5 | n = 6 | n = 8 | n = 10 |
|---|---|---|---|---|---|---|
| 0 | 1.15470 | 1.11803 | 1.08782 | 1.07370 | 1.05385 | 1.04247 |
| 0.5 | 1.14953 | 1.10891 | 1.08517 | 1.06924 | 1.05105 | 1.04050 |
| 1 | 1.13594 | 1.09619 | 1.07810 | 1.06208 | 1.04617 | 1.03656 |
| 2 | 1.10006 | 1.07019 | 1.05750 | 1.04604 | 1.03446 | 1.02698 |
| 5 | 1.03680 | 1.02784 | 1.02217 | 1.01797 | 1.01349 | 1.01082 |

**The idea of the proof.** The zeros of f′ − kf are the points b with Σ 1/(b − a_i) = k, where the a_i are the zeros of f. (Divide f′ − kf by f: the quotient f′/f is the sum of all 1/(x − a_i).) Take two neighbouring ones, b < b′. Exactly one zero m of f lies between them. Let another zero a travel along the line, also through infinity and back from the other side. At infinity it has no influence, so this is the same as leaving it out. If the distance b′ − b stands still for a moment, then its second derivative is negative: it has a highest point there and falls again. This follows from one short inequality between sums over the other zeros. So the distance has no local minimum on the way.

Now take the smallest distance that is possible with gaps of at least 1. No zero can be at infinity, and no zero can be free to move. This forces every gap to be exactly 1.

## What is known and what is added

- **Known since 1926:** if f has n ≥ 3 zeros, all real and different, then the smallest gap of f′ is strictly larger than that of f. The theorem is due to M. Riesz. It was published by A. Stoyanoff, with a second proof (*Sur un théorème de M. Marcel Riesz*, Nouvelles Annales de Mathématiques (6) 1 (1925–26), 97–99, [free scan](http://www.numdam.org/item/NAM_1925_6_1__97_0/)). On page 99 there is a letter of Riesz of 8 May 1924, which says that the theorem for f + kf′ is proved in the same way. This is the case f′ − kf with k ≠ 0, in other notation. The best factor is not mentioned there.
- **From Walker's papers:** another proof of δ(f′ − kf) > δ(f) for all k (1993; R. Gelca gave one more in the same year), the explicit lower bound and the conjecture (1995), and c_n(0) ≈ 1 + 4/(π²n) for large n (1995, p. 338). Lemma 1 of the paper of 1995 also comes close to the conjecture. For a fixed number j it shows that the smallest value belongs to equally spaced zeros, or to equally spaced zeros with one exception at the end of the row, where some zeros may have gone to infinity.
- **Added here:** the exceptions do not occur when one looks at the smallest of all gaps. What we add to Walker's argument is the sign of the second derivative, and the step through infinity.
- **Infinitely many zeros:** by its review in zbMATH, Walker's paper of 1997 extends the earlier results to entire functions of order less than 2. For entire functions of order 1, D. W. Farmer and R. C. Rhoades (Trans. Amer. Math. Soc. 357 (2005), 3789–3811, [doi:10.1090/S0002-9947-05-03721-9](https://doi.org/10.1090/S0002-9947-05-03721-9)) proved that the gaps of f′ + af lie between the smallest and the largest gap of f, with equality for equally spaced zeros.
- **Not answered:** a closed formula for c_n(k), and the related question of the 1996 paper for the inverse operator, that is, for which k the polynomial F with F′ − kF = f has only real zeros.

This is a small result on a question that has not had much attention.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- zbMATH: papers whose reference lists contain Walker's papers on this subject or the paper of Stoyanoff, papers with "separation", "zeros" and "polynomials" in the title, and P. Walker's own papers on zeros, by their reviews;
- OpenCitations: the seven papers listed as citing the source;
- the full texts of Stoyanoff's paper, of Walker's papers of 1996 and 2002 (the latter: J. Aust. Math. Soc. 72 (2002), 109–117, [doi:10.1017/S1446788700003621](https://doi.org/10.1017/S1446788700003621)), and of seven papers on neighbouring subjects, searched for the author's name and for equal spacing: O. Katkova, B. Shapiro and A. Vishnyakova ([1010.6052](https://arxiv.org/abs/1010.6052)) and Y. Gati and V. P. Kostov ([2512.07322](https://arxiv.org/abs/2512.07322)), which quote the theorem of Riesz without a better factor, Farmer and Rhoades ([math/0310252](https://arxiv.org/abs/math/0310252)), G. Csordas and M. Chasse ([1005.5186](https://arxiv.org/abs/1005.5186)), P. Brändén, I. Krasikov and B. Shapiro ([1204.2963](https://arxiv.org/abs/1204.2963)), A. Kiselev and C. Tan ([2012.09080](https://arxiv.org/abs/2012.09080)), and J. Garza-Vargas, N. Srivastava and Z. Stier ([2602.15822](https://arxiv.org/abs/2602.15822)). The last one, of 2026, quotes Walker's bound 1 + O(1/n) for the growth of the smallest gap;
- DataCite: about thirty searches in plain words and by names. The nearest record is a paper of L. Eriksson, *Finite free root-gap dynamics* (November 2026, not peer reviewed, [doi:10.5281/zenodo.24641774](https://doi.org/10.5281/zenodo.24641774)). It is about the smallest gap for another operator, exp(−(T/2)D²) with T ≥ 0, where D is the derivative. There, too, a best constant belongs to equally spaced zeros (in the limit T → 0). For f′ itself the paper has only the theorem of Riesz, and f′ − kf and Walker do not occur in it;
- one extended web search for the question and for papers that cite the source;
- public lists of recent proofs made with AI.

**Not read:** eleven papers and two books. *Walker and Gelca:* Walker's note and R. Gelca's note of 1993 (Amer. Math. Monthly 100, 272–273 and 936–937; we know them from the papers that quote them); Walker's papers of 1997 on entire functions (J. Math. Anal. Appl. 206, 270–279), of 2001 on operators that preserve real zeros (Rev. Roumaine Math. Pures Appl. 46, 145–148) and of 2007 on the zeros of Euler's psi function (J. Math. Anal. Appl. 332, 607–616), of which we know the reviews or summaries. The last one is close to a case with infinitely many equally spaced zeros. *Moving zeros, and critical points:* B. Anderson, *Polynomial root dragging* (Amer. Math. Monthly 100 (1993), 864–866); M. Boelkins, J. From and S. Kolins, *Polynomial root squeezing* (Math. Mag. 81 (2008), 39–44), and B. B. Anderson, *Where the inflection points of a polynomial may lie* (Math. Mag. 70 (1997), 32–39), which both cite the source; M. Boelkins and M. Wells, *On the ratio vectors of Chebyshev and equispaced polynomials* (Missouri J. Math. Sci. 19 (2007), 15–28); D. K. Dimitrov and V. P. Kostov, *Distances between critical points and midpoints of zeros of hyperbolic polynomials* (Bull. Sci. Math. 134 (2010), 196–206, [doi:10.1016/j.bulsci.2007.11.006](https://doi.org/10.1016/j.bulsci.2007.11.006)), which by its review and by the paper of Gati and Kostov compares gaps of f′ with gaps between midpoints. *Older:* J. v. Sz.-Nagy on polynomials with only real zeros (Acta Math. Acad. Sci. Hungar. 1 (1950), 225–228, [doi:10.1007/BF02021314](https://doi.org/10.1007/BF02021314)); N. Obreschkoff's book *Verteilung und Berechnung der Nullstellen reeller Polynome* (1963), of which we know only, from the paper of Csordas and Chasse, that Satz 5.3 on p. 13 is the inequality between f and f′; and a book by the same author in Bulgarian (1963, in English 2003 as *Zeros of Polynomials*).
**Not searched:** GitHub and Crossref.

## Checking

```sh
sh check.sh             # about ten seconds, needs Python 3.9
```

[check.py](check.py) tests the key inequality and the formula for the second derivative with exact fractions, on random cases. The other parts use floating-point numbers and prove nothing. They compare random and adversarial gaps with equal spacing for up to 8 zeros and 17 values of k. The random descents are short, and a few of them stop above the value for equal spacing. They let one zero travel through infinity and look for a local minimum, and they compute the table above ([check.out](check.out)). At the end, four false statements must be recognised as false ("planted errors" in the output). [picture.py](picture.py) draws the picture.

The folder [lean/](lean/) has the proof in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only. The corollary and the table are not in Lean.

## Use of AI

The proof, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite P. Walker for the question.
