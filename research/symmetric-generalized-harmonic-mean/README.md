# The generalized harmonic mean of Kahlig and Matkowski can be symmetric without being harmonic

**In short.** A *mean* of two numbers is a number between them. The best known one is the arithmetic mean: for 40 and 80 it is 60. But suppose you drive to a town at 40 km/h and come back on the same road at 80 km/h. Then your average speed is not 60 km/h, because you spend more time on the slow way. It is 53.33… km/h. This is the *harmonic mean*, 2xy/(x + y).

These means are *symmetric*: the order of the two numbers does not matter. In 2020 Peter Kahlig and Janusz Matkowski found a large family of generalized harmonic means. You choose two functions f and g, and under simple conditions you get a mean H_{f,g}. For most choices it is not symmetric: the order of the two numbers matters. The authors asked: **is H_{f,g} symmetric only if it is the usual harmonic mean?** Two special cases seemed to suggest a yes.

**The answer is no.** There is a simple example for numbers between 1/3 and 1. It can be checked by hand in five lines. There is also a complete answer: apart from the usual harmonic mean there is exactly one more family of symmetric examples. It lives only on intervals whose upper end is at most three times the lower end. So

**the answer is *yes* on an interval I exactly if sup I > 3 inf I,** that is, if the upper end of I is more than three times the lower end. In particular it is yes for the set of all positive numbers.

> **Checking status (23 December 2026):** a counterexample checked by hand, and a full proof of the complete answer, also by hand, with exact computer tests. The notes behind this page were refereed once, by a separate AI session with its own programs. That referee found them sound and removed an assumption: the first version of the theorem was only for functions with five derivatives. The proof without this assumption was then worked out again, step by step, when this page was written, and one step that needed a computer was replaced by a calculation by hand. After that a second AI referee, again in a separate session with its own programs, read this page and the whole proof line by line, including the new calculation. This referee found no gap and asked for small changes of wording, which have been made. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier answer. The search was limited. See [Not checked](#not-checked) and [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

P. Kahlig, J. Matkowski, *Generalization of the harmonic weighted mean via Pythagorean invariance identity and application*, [Annales Mathematicae Silesianae 34 (2020), no. 1, 104–122](https://doi.org/10.2478/amsil-2020-0015). On page 118:

> **Problem 1.** Is it generally true that the generalized harmonic mean H_{f,g} is symmetric if, and only if, H_{f,g} = H, A_f = A and G_g = G?
>
> The above two propositions seem to suggest that the answer is affirmative.

A, G, H are the usual arithmetic, geometric and harmonic means. The geometric mean of H and A is G. The authors turn this old identity into a definition. They take an interval I of positive numbers and two functions f, g on I, with g > 0, such that f, x − f(x), g and x/g(x) are strictly increasing. They put

```math
A_f(x,y)=f(x)+y-f(y),\qquad G_g(x,y)=\frac{g(x)}{g(y)}\,y,\qquad
H_{f,g}(x,y)=g^{-1}\!\left(\frac{g(A_f(x,y))}{A_f(x,y)}\,G_g(x,y)\right).
```

A_f and G_g generalize the weighted arithmetic and geometric means, and H_{f,g} is made so that G_g(H_{f,g}, A_f) = G_g. For f(x) = x/2 and g(x) = √x we get A, G and H.

**What this does not touch.** The problem was posed as an open question. Our answer does not contradict any theorem of the paper. (Two small points of wording. In Proposition 4 "increasing" has to be read as "strictly increasing", as in Theorem 1. And the formula for H_{f,g} is defined for all x and y if condition (2) or (3) of Theorem 1 holds, but not always without them. See Section 1 and the last remark in [PROOF.md](PROOF.md).)

## The example, by hand

Take I = (1/3, 1) and

```math
g(x)=x\,e^{-x},\qquad f(x)=\frac{\log x-x}2 .
```

**The functions are allowed.** For 1/3 < x < 1 the number 1/x lies between 1 and 3. The derivative of f is (1/x − 1)/2 > 0. The derivative of x − f(x) is (3 − 1/x)/2 > 0. The derivative of g is (1 − x)e^(−x) > 0. And x/g(x) = e^x increases.

**The calculation.** Write a = A_f(x, y). Then a = (log x − log y − x + 3y)/2. Since g(t)/t = e^(−t), the argument of g⁻¹ is

```math
e^{-a}\cdot x\,e^{-x}\cdot e^{y}=x\,\exp\Bigl(-\frac{\log x-\log y}2+\frac{x-3y}2-x+y\Bigr)=\sqrt{xy}\;e^{-(x+y)/2}=\sqrt{g(x)\,g(y)} .
```

So **g(H_{f,g}(x, y)) = √(g(x)g(y)).** Nothing changes if we exchange x and y: H_{f,g} is symmetric. It is a strict mean, because √(g(x)g(y)) lies strictly between g(x) and g(y) for x ≠ y.

**It is not the harmonic mean.** Take x = 0.4 and y = 0.8. The arithmetic mean is 3/5 and the harmonic mean is h = 8/15. If H_{f,g} were h, then g(h) would be √(g(x)g(y)). But

```math
\frac{g(h)^2}{g(x)\,g(y)}=\frac{h^2}{xy}\;e^{\,x+y-2h}=\frac89\;e^{2/15}>\frac89\Bigl(1+\frac2{15}\Bigr)=\frac{136}{135}>1 .
```

So H_{f,g}(0.4, 0.8) is smaller than the harmonic mean. The values are 0.52460… and 0.53333…. Also A_f(0.4, 0.8) = 0.6534… is not 0.6. ∎

For this example condition (3) in Theorem 1 of the paper holds too. So it has all the properties which the authors prove for their means. On the shorter interval (1/3, 1/2] it also satisfies their condition (2).

## What is proved

**Theorem.** Let I be an interval of positive numbers with more than one point, and let f and g be as in the paper. No derivatives are assumed. (If the formula for H_{f,g} is not defined for all x and y, "symmetric" means equation (1) in [PROOF.md](PROOF.md).) Then H_{f,g} is symmetric exactly in these two cases:

- **(a)** f(x) = x/2 + const and g(x) = d√x with d > 0. Then A_f = A, G_g = G and H_{f,g} = H.
- **(b)** For some c, d > 0 the interval I is contained in [1/(3c), 1/c], and

```math
g(x)=d\,x\,e^{-cx},\qquad f(x)=\frac{\log x}{2c}-\frac x2+\text{const}.
```

An interval fits into some [1/(3c), 1/c] exactly if sup I ≤ 3 inf I. So the answer to Problem 1 depends on the interval only:

| interval I | answer to Problem 1 |
|---|---|
| all positive numbers; (0, 1); (1, 4) | yes: sup I > 3 inf I |
| (1/3, 1); [1, 3]; (1, 2) | no: sup I ≤ 3 inf I |

**What are the new means?** Put φ(x) = log x − cx. In case (b)

```math
\varphi(H_{f,g}(x,y))=\frac{\varphi(x)+\varphi(y)}2 .
```

Translate the two numbers with φ, take the usual average, and translate back. Such means are called *quasi-arithmetic*, and φ is called the generator. The harmonic mean is of this type too, with φ(x) = 1/x.

**Why does the family exist?** The definition of H_{f,g} says

log g(H_{f,g}(x, y)) = u(A_f(x, y)) + log g(x) − u(y), where u(t) = log(g(t)/t).

Now A_f(x, y) = f(x) + (y − f(y)) is a sum of a part with x and a part with y. If the graph of u is a straight line, the whole right side is such a sum. Then symmetry only says that the two parts are the same function, up to a constant. This is easy to achieve by the choice of f. A straight line u(t) = −ct + const means g(x) = d x e^(−cx).

**The idea of the proof that there is nothing else.** Near the diagonal x = y symmetry gives equations for the slopes of f and u. Suppose that the slope of f is greater than 1/2 at both points x and y, or smaller than 1/2 at both. Then the slopes of u at the two points A_f(x, y) and A_f(y, x) turn out to be weighted averages of its slopes at x and at y. Averages make functions smoother. From this we get, step by step, that f and g have derivatives of all orders wherever it matters. Then we compare the terms of third and fifth order. This gives a differential equation which can be solved by hand, and only the family (b) survives. All steps are in [PROOF.md](PROOF.md).

## What was known, and by whom

- **Kahlig and Matkowski (2020):** the means H_{f,g}, their properties and the problem. They proved that the answer is yes if f(x) = tx with 0 < t < 1 (Proposition 3, for differentiable g) and if g is a power x^t (Proposition 4). In Remark 7 they derived the first relation between f and g, and they noted that the next step leads to a complicated differential equation of third order for g. Our result agrees with both propositions.
- D. Głazowska and J. Matkowski studied *another* generalized harmonic mean, with one function: H_f(x, y) = xy/(f(x) + y − f(y)) ([Results Math. 77 (2022), 72](https://doi.org/10.1007/s00025-022-01608-5); [Aequationes Math. 99 (2025), 2903–2921](https://doi.org/10.1007/s00010-025-01220-2)). It is symmetric only if f(x) = x/2 + const, that is, if A_f = A. Our example says nothing against this. We know these papers from summaries only.
- Quasi-arithmetic means are classical.

## What is not proved

- We treat only *strictly* increasing functions, as in Theorem 1 of the paper. If x − f(x) may be constant, there is another simple example on every interval: f(x) = x, g(x) = x^(2/3) gives H_{f,g} = √(xy). We did not classify these cases.
- We say nothing on the other questions of the paper.

## Check it yourself

```sh
sh check.sh        # about one second, needs Python 3.9
```

Set `PYTHON` to choose an interpreter. [check.py](check.py) uses only the standard library. With fractions and exact polynomials it tests the example, the formulas in each step of the proof and the solution of the differential equation. It also confirms a second way to finish the proof, by elimination of a variable. At the end there is a numerical test with 50 digits ([check.out](check.out)). The steps of the proof that speak about general functions (Steps 1 to 5 and 7) are arguments, not calculations. The program tests only the formulas in them.

## Not checked

- The two papers by Głazowska and Matkowski were not read in full. The same is true for J. Matkowski, *Means, generalized harmony proportion and applications*, Colloq. Math. 160 (2020), 109–118. We know it from its review only.
- Crossref, arXiv, MathSciNet and Google Scholar were not searched for this question, and we have no list of the papers that cite the source.

## Use of AI

The notes, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Kahlig and Matkowski for the means and the problem.
