# A random number of lifetimes against the first failure of n parts: only the exponential law fits

**In short.** Take parts with random lifetimes. Use one after the other, and after each one stop with probability p. Compare p times the total time with n times the first failure among n parts that run side by side. For exponential lifetimes both have the same law. A. V. Kakosyan, L. B. Klebanov and J. A. Melamed (1984) asked whether this happens only for exponential lifetimes, if the lifetimes behave regularly near zero. **Yes.** The regularity near zero is not even needed.

- **The theorem.** If the two sides have the same law for one p with 0 < p < 1 and one n ≥ 2, then the lifetime is exponential. No condition on moments, on ageing, or on the behaviour near zero is used. The only trivial exception is a lifetime that is always 0.
- **Why the condition was there.** For a similar identity without the random sum, other laws exist. They wobble around the exponential law. The random sum excludes them.
- **A random number of parts.** With a random number N in place of n the theorem is also true, but our proof then uses the condition near zero.

![Two panels with the probability that a part lives longer than x. Left, without the random sum: a wobbling curve around the exponential law falls everywhere, so it is a true law. Right, with the random sum: the curve that starts with a wobble of the same size rises between about 1.7 and 2.3 and is negative from about 3.6 to the right edge at 5, so it is not a law.](picture.svg)

> **Status (24 December 2026):** the answer is yes. The proof is by hand and complete ([PROOF.md](PROOF.md)). Theorem 1 and its converse are also **proved in Lean 4** ([lean/](lean/)), so a computer has checked every step of a proof of it. The directing session compared the statement in Lean with the theorem. One AI session found a proof under the condition of the question, and the directing session read it and found it correct. Another AI session proved that again, found the proof without the condition, and wrote this page. A further AI session (also a Claude model) refereed both proofs and this page on 24 December 2026. It proved every step again and found no gap. Its corrections to the text are included. Its own programs agree with the table below. No human expert has checked the proofs. We found no earlier answer in the places searched, see [prior work](#prior-work).

## The two sides, with an example

Let X be the lifetime of a part, and X₁, X₂, … independent lifetimes with the same law.

- **The random sum.** Use one part after the other. After each failure throw a coin that shows "stop" with probability p. The number ν of used parts is geometric: P(ν = k) = p(1 − p)ᵏ⁻¹. The total time is S_ν = X₁ + … + X_ν. On average 1/p parts are used, so p S_ν has the same mean as X.
- **The first failure.** Start n parts at the same time. The first failure comes at X_{1,n} = min(X₁, …, X_n).

For an exponential X, both p S_ν and n X_{1,n} have again the law of X.

**Another lifetime.** Take p = 1/2 and n = 2, and let X be uniform between 0 and 1. The mean of X is 1/2, so the mean of S_ν/2 is 1/2. The mean of min(X₁, X₂) is 1/3, so the mean of 2 min(X₁, X₂) is 2/3. The laws are different.

**Equal means are not enough.** Let X be 0 or 1, each with probability 1/2. Then S_ν/2 and 2 min(X₁, X₂) both have the mean 1/2. But the first one is 0 with probability 1/3, and the second one with probability 3/4.

## What was asked

The question is from the book **A. V. Kakosyan, L. B. Klebanov, J. A. Melamed**, *Characterization of Distributions by the Method of Intensively Monotone Operators*, Lecture Notes in Mathematics 1088, Springer, 1984, p. 41, [doi:10.1007/BFb0101656](https://doi.org/10.1007/BFb0101656). We have not seen the book. We know the question from **C.-Y. Hu and G. D. Lin**, *Characterizations of the exponential distribution by stochastic ordering properties of the geometric compound*, Annals of the Institute of Statistical Mathematics 55 (2003), 499–506, [free PDF](https://www.ism.ac.jp/editsec/aism/pdf/055_3_0499.pdf). There, on pages 499 and 500, the condition is

(C) F(x)/x → λ as x → 0+, for some λ with 0 < λ < ∞,

where F(x) = P(X ≤ x), and the question is:

> "(KKM) Under the condition (C), is it true that the identity pS_ν =ᵈ nX_{1,n} (for some n ≥ 2) is a characteristic property for the exponential distribution? The KKM question still remains unanswered."

The sign =ᵈ means "has the same law as".

## The answer

**Theorem 1.** Let X ≥ 0 with P(X > 0) > 0, 0 < p < 1 and n ≥ 1. If p S_ν and n X_{1,n} have the same law, then X is exponential.

Here X may have an infinite mean, and its law may have jumps. For n = 1 this is a known theorem of Arnold (1973) and of Azlarov, Dzamirzaev and Sultanova (1972). The question is the case n ≥ 2, with (C) as an extra condition.

**The idea of the proof.** For x > 0 let α(x) = −log P(X > x) / x. This is the average failure rate up to the time x, and it is constant exactly for exponential laws. Look at its smallest and its largest value (more exactly, its infimum and its supremum).

1. *Far away α settles down.* At the first failure after the time x, the process starts again, as if nothing had happened. This gives P(S_ν > x + y) ≥ (1 − p) P(S_ν > x) P(S_ν > y), and so −log P(S_ν > x)/x has a limit. The identity carries this over to α.
2. *At a finite point or at 0, an extreme value of α forces the exponential law.* Suppose α(z) = λ is the smallest value. Compare X with the exponential law of rate λ. One of the two distribution functions is always above the other one, and they meet at z. By the identity they also meet at zn/p, and there the random sum forces them to agree everywhere up to zn/p. Repeat this. If the smallest value is only approached near 0, the identity moves it to a finite point.
3. So if X is not exponential, both extreme values are approached only at infinity. But there α has only one limit. So α is constant, and X is exponential after all.

**The other proof, with (C).** Two solutions with the same λ differ near 0 by less than any multiple of x. The identity shrinks this difference further. So they agree near 0, and then step by step everywhere. This works also if n is replaced by a random number N with any law on 1, 2, 3, …, independent of the lifetimes (Theorem 2 in PROOF.md).

## Is the condition near zero needed?

**Not here.** By Theorem 1 it follows from the identity.

**Without the random sum it is.** Compare X itself with n X_{1,n}. R. C. Gupta (1973) proved that X is exponential if the two have the same law and (C) holds. Without (C) there are other laws, for example for n = 2

P(X > x) = exp( −x (1 + 0.1 sin(2π log₂ x)) ).

If x is doubled, the sine does not change. So this law fits, although F(x)/x has no limit at 0.

**A test with numbers.** For p = 1/2, n = 2 one can start near 0 with the same kind of wobble and compute how the function must go on, F(y) = y(1 + ε sin(2π log₄ y)) + smaller terms:

| x | exponential law e⁻ˣ | with the sum, ε = 0.01 | with the sum, ε = 0.1 | without the sum, ε = 0.1 |
|---|---|---|---|---|
| 0.5 | 0.6065 | 0.6070 | 0.6108 | 0.6065 |
| 1 | 0.3679 | 0.3664 | 0.3515 | 0.3679 |
| 1.5 | 0.2231 | 0.2168 | 0.1616 | 0.2408 |
| 2 | 0.1353 | 0.1388 | 0.1672 | 0.1353 |
| 3 | 0.0498 | 0.0547 | 0.1008 | 0.0580 |
| 4 | 0.0183 | 0.0135 | −0.0321 | 0.0183 |

The numbers should be probabilities P(X > x), so they must fall and stay positive. For ε = 0.1 they rise between 1.5 and 2 and are negative at 4. For ε = 0.01 they begin to rise at x = 5.5. So these functions solve the equation (up to small numerical errors), but they are not laws. This table is computed with floating-point numbers. It illustrates the theorem and proves nothing.

## What is known and what is added

- **Known, from Hu and Lin (2003):** the answer is yes without (C) if X is "new worse than used", and also if X is "new better than used" and has a finite mean. For these classes they need only an inequality between the two sides, and they allow a random number N of parts. Theorem 1 does not contain these results on inequalities.
- **Known, from M. Ahsanullah (1988),** *On a conjecture of Kakosyan, Klebanov and Melamed*, Statistical Papers, [doi:10.1007/BF02924520](https://doi.org/10.1007/BF02924520): laws with a monotone hazard rate. We have not read the paper, only descriptions of it.
- **Known tools:** the comparison of two solutions at a point where they meet. By the review of L. Bondesson (Zbl 0551.62008), the book of 1984 is built on a method of this kind.
- **Not found in the places searched:** Theorem 1 for n ≥ 2, and Theorem 2.
- **Not answered:** whether (C) is needed if the number of parts is random; and what happens if ν has another law than the geometric one. There Theorem 2 only says that at most one law fits for each λ.

This is a short answer to a special question. It says nothing about how to test real lifetimes, or about laws for which the two sides are only nearly equal.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- OpenCitations: the 37 works listed as citing the book of 1984, the 7 citing Hu and Lin (2003), and the 2 citing Ahsanullah (1988), by title. One of the 37 is a preprint of L. B. Klebanov and Z. E. Vol'kovich, *Some more results on characterization of the exponential distribution*, [arXiv 1911.11193](https://arxiv.org/abs/1911.11193). We read only its abstract. It is about the independence of linear forms and the constancy of regression, and it does not mention this question. From this list we looked through L. B. Klebanov, *Some more results on characterization of the exponential and related distributions*, Stats 6 (2023), 740–746. It has other identities and does not mention this question;
- zbMATH: searches for titles on the exponential law with geometric sums, random sums and minima;
- DataCite: records by the authors named here, and records on characterisations of the exponential law with geometric sums or minima;
- our own list of results, and public lists of recent proofs made with AI.

**Web searches (24 December 2026):** three, for papers that cite the source and for two papers named above. They showed no answer to the question.

**Not searched:** GitHub and Crossref.

**Not read.** These works are near the question, and we know only their titles or summaries:

- the book of 1984 itself, and the paper of Ahsanullah (1988);
- M. Iwińska and B. Popowska, Fasciculi Mathematici 47 (2011), 5–10, and M. Iwińska and M. Szymkowiak, *Characterizations of the exponential distribution by Pascal compound*, Communications in Statistics – Theory and Methods, [doi:10.1080/03610926.2013.818699](https://doi.org/10.1080/03610926.2013.818699). By their summaries both use conditions on ageing;
- N. G. Ushakov and V. G. Ushakov, Journal of Mathematical Sciences (2018), [doi:10.1007/s10958-018-4041-4](https://doi.org/10.1007/s10958-018-4041-4). By its title it is about laws with a monotone hazard rate;
- C.-Y. Hu and T.-L. Cheng, *A characterization of distributions by random summation*, Taiwanese Journal of Mathematics 16 (2012), 1245–1264, [doi:10.11650/twjm/1500406734](https://doi.org/10.11650/twjm/1500406734). By its abstract it is about random sums alone;
- C.-Y. Hu, J.-T. Wang and T.-L. Cheng, *A characterization of exponential distribution in risk model*, Sankhya A 80 (2018), 342–355, [doi:10.1007/s13171-017-0115-5](https://doi.org/10.1007/s13171-017-0115-5). By its abstract it is about ruin probabilities;
- the papers of Gupta, Arnold, and Azlarov and coauthors, which we quote from Hu and Lin.

## Checking

```sh
sh check.sh        # about a second, needs Python 3.9
```

[lean/](lean/) has the proof of Theorem 1 and of its converse in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only. It follows the plan of PROOF.md but is shorter in some places. Theorem 2 and the remarks are not in Lean.

[check.py](check.py) checks with exact fractions that, among power series, only the exponential one solves the equation up to order 10, for five pairs (p, n). It tests the inequality for the tail of S_ν and two bounds of the proof on 40 random laws. Then it computes the table above, and tests the solution with ε = 0.1 with a second method ([check.out](check.out)). At the end five false statements must be recognised as false. These are tests, not a proof. The proof is not in Lean. [picture.py](picture.py) draws the picture.

## Use of AI

The proofs, the programs, the picture, the search and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Kakosyan, Klebanov and Melamed for the question, and Hu and Lin for the form in which it is given here.
