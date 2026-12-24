# A balanced mean that is not quasi-arithmetic

**In short.** Take two numbers x and y and a mean z of them. Now take the mean of x and z, and the mean of z and y. Is the mean of these two again z? For the ordinary mean (x + y)/2 it is, and so it is for the geometric mean and for all other "quasi-arithmetic" means. Such a mean is called *balanced*. T. Kiss and G. Nagy (2024) call it an open question whether there is any other continuous, symmetric and strict mean with this property. **Yes, there is.** G. Aumann, who introduced the equation, already stated this in 1937, in one sentence, without an example or a proof ([details](#what-was-asked)). This page gives examples, with proofs.

- **An example with fractions.** For x < y let p be the largest power of two (…, 1/4, 1/2, 1, 2, 4, …) that is not larger than y − x. Take the smaller one of x + p and y − p/2. Everybody can check it with a pencil.
- **A smooth example.** There is also one that is continuously differentiable and strictly increasing in both variables. This one matters most, because Aumann's sentence of 1937 is only about means that are not strictly increasing, like the first example.
- **Not smoother.** If a balanced, symmetric and strict mean is *twice* continuously differentiable, then it is quasi-arithmetic. So the smooth example has about as much smoothness as possible.

The same example, written for positive numbers, also answers a question of M. Raïssouli (2011) about *stable* means.

![Top: a ruler whose marks are 1 apart up to the number 0 and 1/2 apart after it. The numbers −1/2 and 1/4 are half marks one step apart, and the mark halfway between them is 0, their mean. Bottom: the mean of 0 and d divided by d swings between 1/2 at the powers of two and 2/3 at 3/4, 3/2, 3, 6 and 12.](picture.svg)

> **Status (24 December 2026):** settled for two variables, the answer is yes, there is such a mean. Proved by hand ([PROOF.md](PROOF.md)). Both examples and the statement about twice differentiable means are also **proved in Lean 4** ([lean/](lean/)), so a computer has checked every step of a proof. In Lean the last statement is for means on the whole real line that are twice continuously differentiable everywhere. The smooth example was found by one AI session. Another AI session found the example with fractions and the statement about twice differentiable means, and wrote the proofs, the Lean file and this page. A further AI session (also a Claude model) refereed the page on 24 December 2026. It derived every step again, tested the examples with its own programs, compiled the Lean file and compared its statements with the question. It found no error in the theorems. It filled in one step of the proof of Theorem 5 and corrected some wording and one quotation. No human expert has checked it. G. Aumann stated in 1937, without an example or a proof, that such means exist. We found no earlier example and no earlier proof in the places searched, see [prior work](#prior-work).

## An example by hand

The rule: **E(x, y) = the smaller one of x + p and y − p/2**, where x < y and p is the largest power of two with p ≤ y − x. If x > y, swap the two numbers first. The mean of x and x is x.

Start with 0 and 5.

- The distance is 5, so p = 4. The candidates are 0 + 4 = 4 and 5 − 2 = 3. So the mean of 0 and 5 is **3**.
- The mean of 0 and 3: the distance is 3, so p = 2. The candidates are 2 and 3 − 1 = 2. So it is 2.
- The mean of 3 and 5: the distance is 2, so p = 2. The candidates are 5 and 5 − 1 = 4. So it is 4.
- The mean of 2 and 4: p = 2, the candidates are 4 and 3. So it is **3** again.

This always works, and the proof has only two cases. The mean moves continuously with x and y, and it is always strictly between them.

**Why is it not quasi-arithmetic?** A quasi-arithmetic mean first replaces each number x by f(x), where f is a continuous function that always rises or always falls. Then it takes the ordinary mean, and then it goes back: f(M(x, y)) = (f(x) + f(y))/2. Examples are the geometric mean (f = log) and the quadratic mean (f(x) = x²). In such a mean, a larger y gives a larger mean. But the mean E of 0 and 3 is 2, and the mean E of 0 and 4 is also 2:

| d | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| E(0, d) | 1/2 | 1 | 2 | 2 | 3 | 4 | 4 | 4 |

**The idea: a ruler.** Take a ruler whose marks are not evenly spaced. Let the mean of two neighbouring marks be the half mark between them, the mean of two neighbouring half marks be the quarter mark between them, and so on. Then the balance is clear: start with the marks 0 and 1. The mean is the mark 1/2, the next two are 1/4 and 3/4, and their mean is 1/2 again. The difficulty is that each pair of numbers must get only one mean, wherever the ruler is put. For the example above the marks are 1 apart on the left and 1/2 apart on the right. A step of the size 1 then has a length between 1/2 and 1, a step of the size 1/2 a length between 1/4 and 1/2, and so on. These ranges touch only at their ends, and this is why it works.

## What was asked

**Tibor Kiss and Gergő Nagy**, *On the σ-balancing property of multivariate generalized quasi-arithmetic means*, Mathematical Inequalities & Applications 27 (2024), 1009–1019, [doi:10.7153/mia-2024-27-67](https://doi.org/10.7153/mia-2024-27-67), [arXiv:2405.08583](https://arxiv.org/abs/2405.08583). On page 1010, about quasi-arithmetic means and equation (2), which for two variables is Aumann's equation M(M(s, M(s, t)), M(M(s, t), t)) = M(s, t):

> "These give a continuous, symmetric, strict solution to (2). We know of no other solution of this type. In fact, the problem of the existence of a continuous, symmetric, strict solution of (2), which fails to be a quasi-arithmetic mean is an open question."

We answer the case of two variables. For means of three or more numbers we claim nothing.

**Mustapha Raïssouli**, *Stability and stabilizability for means*, Applied Mathematics E-Notes 11 (2011), 159–174, [free PDF](https://www.math.nthu.edu.tw/~amen/2011/110217-2.pdf). Means are here symmetric, homogeneous, increasing and continuous functions of two positive numbers. "Stable" is another word for balanced. A cross mean satisfies m(m(a, b), m(c, d)) = m(m(a, c), m(b, d)). Every cross mean is stable. Page 170:

> "However, we don't know if the reverse of the above theorem is true. Precisely, we put the following. Problem 1. Prove or disprove that every stable mean is a cross mean."

**Lucio R. Berrone**, *The Aumann functional equation for general weighting procedures*, Aequationes Mathematicae 89 (2015), 1051–1073, [doi:10.1007/s00010-015-0344-4](https://doi.org/10.1007/s00010-015-0344-4), [free copy in the repository of CONICET](http://hdl.handle.net/11336/13389). Page 3 of this copy, about Aumann's equation (6):

> "Indeed, a continuous symmetric strict solution of (6) which is not a quasiarithmetic mean is not known."

T. Kiss wrote the same in *On the balancing property of Matkowski means*, Aequationes Mathematicae 95 (2021), 75–89, [doi:10.1007/s00010-020-00758-7](https://doi.org/10.1007/s00010-020-00758-7) ([arXiv:2010.01536](https://arxiv.org/abs/2010.01536)). The equation goes back to Georg Aumann, who proved in 1935 that analytic balanced means are quasi-arithmetic (*Aufbau von Mittelwerten mehrerer Argumente II*, Math. Ann. 111 (1935), 713–730, [doi:10.1007/BF01472248](https://doi.org/10.1007/BF01472248)). **Aumann also stated in 1937 that other balanced means exist** (*Vollkommene Funktionalmittel und gewisse Kegelschnitteigenschaften*, J. Reine Angew. Math. 176 (1937), 49–55, page 49):

> "man kann nämlich reelle Mittel angeben, die (1) erfüllen (allerdings nicht streng monoton sind), aber nicht quasiarithmetisch […] darstellbar sind"

In our translation: "for one can give real means that satisfy (1) (admittedly they are not strictly monotone) but cannot be written in quasi-arithmetic form". Here (1) is the equation above. For the word "mean" Aumann refers to a definition of 1933 (*Konvexe Funktionen und die Induktion bei Ungleichungen zwischen Mittelwerten*, Sitzungsberichte der Bayerischen Akademie der Wissenschaften 1933, 403–415, page 404, [free copy](https://publikationen.badw.de/de/003383423)). There a mean is continuous, symmetric and never decreasing, and its distance from x and from y is at least a fixed positive part of the distance between x and y. So it is strict, and the minimum and the maximum are not means in this sense. This means that Aumann's sentence already gives the answer "yes" for two variables, but the paper contains no example and no proof. We also found none in seven other papers of Aumann on means from 1933 to 1944 (two of them we searched mostly with text recognition). The mean E of this page is of exactly this kind: it is never decreasing, not strictly increasing, and at least one third of the distance away from both x and y. We do not know which example Aumann had. The mean of Theorem 3 is strictly increasing, so the sentence of 1937 does not cover it.

**Does this contradict a known theorem?** No. The two papers of 2021 and 2024 mention a theorem of Berrone of 2015 in short words: a mean with a more general balancing property is quasi-arithmetic if it is symmetric, strict and continuously differentiable. In these short words it would seem to exclude our smooth example. The paper itself says more. Its theorems about continuously differentiable means (Theorems 17, 20 and 21, Propositions 18 and 19) are about "simple weighting procedures". Aumann's equation belongs to another procedure, the "dyadic" one, and page 15 of the copy says: "Whichever be the pair (p, q), the dyadic w.p. is not a (p, q)-simple w.p." (w.p. stands for weighting procedure). The abstract also says that the general solution is obtained "for a particularly tractable class of weighting operators". So these theorems do not speak about Aumann's equation, and our example does not contradict them. One can also see this from Theorem 17: there the arithmetic mean is the only symmetric, continuously differentiable solution, but Aumann's equation has others, for example the geometric mean.

## The answer

**Theorem 1.** The mean E above is continuous, symmetric, strict and balanced on the real line, and it is not quasi-arithmetic. The same is true if x and y are taken from any fixed interval of positive length.

**Theorem 2.** Let θ be a strictly increasing, concave function on (0, ∞) with θ(2s) = θ(s) + c for all s. For x < y find s with θ(s + 1) − θ(s) = y − x, and put

M(x, y) = x + θ(s + 1/2) − θ(s).

This is a continuous, symmetric, strict, balanced mean. It is quasi-arithmetic only if θ(s) = α log s + β.

So a ruler whose marks are placed almost like the logarithms of the numbers gives an example. Between the marks 1 and 2 one can choose the shape almost freely, and the rule θ(2s) = θ(s) + c then fixes the rest. So there are very many examples.

**Theorem 3.** Take θ(s) = log s + sin(2π log₂ s)/100. The mean of Theorem 2 is then continuously differentiable on the whole plane and strictly increasing in each variable, and it is not quasi-arithmetic.

For example, the mean of 0 and 1 is 0.629071, and without the sine it would be log((1 + e)/2) = 0.620115. The amplitude 1/100 can be replaced by any positive number below 0.0120966…, exactly 1/(K√(1 + K²)) with K = 2π/log 2. Above this number, θ is no longer concave.

**Theorem 4.** Let M be a continuous, symmetric, strict, balanced mean on an open interval. If M is twice continuously differentiable near the diagonal x = y, then it is quasi-arithmetic.

The first derivatives of the mean in Theorem 3 even satisfy a *Lipschitz condition* near each point: if x and y change a little, the derivatives change at most by a fixed multiple of that. Only the second derivatives on the diagonal are missing. Away from the diagonal they exist, and near it they stay bounded, but they have no limit as x and y come together. By Theorem 4 one cannot have continuous second derivatives there.

**The question of Raïssouli.** For positive numbers put m(a, b) = 2 to the power E(log₂ a, log₂ b). This mean is homogeneous and stable. It is not a cross mean: for a, b, c, d = 1, 1, 2, 4 one side is 2 and the other is 2^(3/4) = 1.68. So the answer to Problem 1 is: disproved. The mean E is never decreasing, but it is constant in places. This is allowed: the paper also counts the minimum and the maximum of a and b as means. If one wants a strictly increasing example, one can take the mean of Theorem 3 instead of E.

## What is known and what is added

- **Known:** the equation and the analytic case (Aumann); the statement, without an example or a proof, that there are strict balanced means that are not quasi-arithmetic and not strictly increasing (Aumann 1937); that quasi-arithmetic means are balanced; that balanced means are quasi-arithmetic inside several families, for example the Cauchy means (Aumann 1937), the Matkowski means (Kiss 2021) and the generalized quasi-arithmetic means (Kiss and Nagy 2024); that cross means are stable (Raïssouli).
- **Not found elsewhere:** the examples themselves with their proofs, a strictly increasing or continuously differentiable example, Theorem 2, Theorem 4, and a description of a class of translation invariant examples ([PROOF.md](PROOF.md), Section 6). Theorem 4 has a short proof and may be known to experts.
- **Not answered:** a description of all balanced means, and the case of more than two variables.

## Prior work

**The search (24 December 2026).** Apart from Aumann's sentence of 1937 we found no earlier answer in these places:

- DataCite (since 2024): records with the names of Berrone, Raïssouli, Matkowski, Kiss, Nagy, Mihoković and Páles, and records on balanced and stable means, Aumann's equation, quasi-arithmetic means and bisymmetric means. We judged most hits by their titles and some by their abstracts;
- OpenCitations: nine papers that cite Berrone 2015 and two that cite Kiss 2021, by title. For Kiss and Nagy there are no entries. Raïssouli's paper has no DOI, so we could not ask for it;
- zbMATH: title searches for the balancing property, stable means and quasi-arithmetic means, and the papers of Berrone and of Raïssouli with "means" or "mean" in the title;
- the publication list of T. Kiss at the University of Debrecen (state of November 2026);
- L. Mihoković, *Asymptotic expansions of stable, stabilizable and stabilized means with applications* (2024, [arXiv:2303.05217](https://arxiv.org/abs/2303.05217)). It treats other questions from Raïssouli's paper;
- G. Kiss and E. Shulman, *N-ary quasi-arithmetic means and families without regularity* (2026, [arXiv:2606.05221](https://arxiv.org/abs/2606.05221)). It cites Kiss and Nagy in the introduction and is about bisymmetric means, not about balanced ones;
- one extended web search for the question and for papers that cite the source;
- our own list of results, and public lists of recent proofs made with AI.

**Not searched:** GitHub and Crossref.

**Not read:** two recent papers of L. R. Berrone on neighbouring subjects, *An algebraic classification of means* (Acta Mathematica Hungarica, 2024, [doi:10.1007/s10474-024-01471-6](https://doi.org/10.1007/s10474-024-01471-6)) and, written with G. E. Sbérgamo, *C₂-cyclic means* (Aequationes Mathematicae 100, 2026, no. 2, paper no. 33, [doi:10.1007/s00010-026-01277-7](https://doi.org/10.1007/s00010-026-01277-7)). We could not get a free copy. The list of references of the second one, as zbMATH shows it, contains none of Aumann, Berrone 2015, Kiss 2021, and Kiss and Nagy 2024. Of Aumann we have read the paper of 1937, the two parts of *Aufbau von Mittelwerten mehrerer Argumente* (Math. Ann. 109 and 111), the paper of 1933 with the definition, and two short papers (Math. Z. 39, 1935, and Math. Ann. 119, 1944). Two more (Sitzungsberichte der Bayerischen Akademie der Wissenschaften 1934 and 1935) we searched mostly with text recognition. We know *Über einen elementaren Zusammenhang zwischen Mittelwerten, Streckenrechnung und Kegelschnitten* (Tôhoku Math. J. 42, 1936, 32–37) only from its review. So Aumann's example may be printed in a place that we have not seen. We also have not read Aczél's paper of 1948, whose classical theorem we use for one remark.

## Checking

```sh
sh check.sh             # a few seconds, needs Python 3.9
```

[check.py](check.py) checks the example E with exact fractions: the balance at the 17 distances 1, 17/16, …, 2, which is enough because both sides are piecewise linear, and 20,000 random pairs. It checks a second ruler with corners in exact fractions, and the smooth example with floating-point numbers, which is only a test ([check.out](check.out)). At the end, three false statements must be recognised as false ("planted errors" in the output). The folder [lean/](lean/) has Theorem 1, Theorem 3, Theorem 4 for means that are twice continuously differentiable on the whole plane, and the answer to Problem 1 in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only. Not in Lean: Theorem 2 in its general form, the full Theorem 4 (other open intervals, and smoothness only near the diagonal), the Lipschitz condition and the behaviour of the second derivatives for the mean of Theorem 3, and Section 6 of the proofs. [picture.py](picture.py) draws the picture.

## Use of AI

The examples, the proofs, the Lean file, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Kiss and Nagy, Raïssouli, and Berrone for the questions, and Aumann for the equation and for the first statement that such means exist.
