# Can every joint law be built from factors that agree on pairs? Projective factorization over K₃

**In short.** F. Matúš and B. Strohmeier (1998) conjectured that some joint law of three quantities is not *projectively factorizable* over the complete directed graph K₃. The answer depends on a detail: may a quantity have only one possible value?

- **If every quantity has at least two possible values, every law is projectively factorizable** over K₃, and over every Kₙ with n ≥ 2. So in the case that matters the conjecture is false.
- **If some quantity has only one possible value, projective factorization means independence.** The definition in the paper allows such a quantity. So, read literally, the conjecture holds, in a trivial way: take two equal fair bits and a constant.

It follows that one and the same law can have such factors or not. It depends only on whether an impossible second value is on the list of values.

![Top: the law with probability 3/4 at 000 and 1/4 at 111, and its factors in eighths. Bottom: two equal bits and a third quantity that is always 0. Without a second value for the third quantity there are no factors, with it there are factors in nineteenths.](picture.svg)

> **Status (24 December 2026):** true. Proved by hand ([PROOF.md](PROOF.md)). One AI session found a proof. A second one refereed the result and found a shorter proof. A third one proved every statement again, shortened that proof a little more, and wrote this page. The session that directs the work then read this page and the last form of the proof line by line and found no mistake. No human expert has checked them. We found no earlier answer in the places searched, see [prior work](#prior-work).

## Factors that share their two-way marginals

Take three quantities. Their *joint law* P says how probable each combination of values is. A common way to describe P is by a graph: an arrow from u to v means that v depends directly on u. If the arrows never go in a circle, P is a product. For each quantity there is one factor, the probability of its value when the values of its parents are given.

With feedback the arrows go in a circle. One can still write down such a product. But the product need not be a probability law. So one has to say where the factors come from. The paper compares four answers. In the *projective* one, each quantity v has its own law Q_v. The factor for v is a conditional probability under Q_v. The laws may differ, but they must agree on the parts that they have to share.

In K₃ every quantity is a parent of both others. Think of three experts. Each one has a joint law of all three quantities: Q₁, Q₂, Q₃. For every *pair* of quantities all three laws give the same two-way table. They may differ only in the way all three quantities work together. Now multiply:

P(x₁, x₂, x₃) = Q₁(x₁ given x₂, x₃) · Q₂(x₂ given x₁, x₃) · Q₃(x₃ given x₁, x₂).

If this holds for all values, P is *projectively factorizable* (PF) over K₃. (If a condition has probability 0, the factor counts as 0.)

**Which laws P do we get?** If all three experts have the same law, we get only independent quantities. This is Lemma 2.3 of the paper. The question is how much is gained when they may differ.

## An example by hand

Let each quantity be 0 or 1. Let P(000) = 3/4 and P(111) = 1/4. So the three quantities are always equal. Here are the factors, in eighths:

| | 000 | 111 | 100, 010, 001 | 011, 101, 110 |
|---|---|---|---|---|
| **Q₁** | 3 | 2 | 1 each | 0 |
| **Q₂ = Q₃** | 4 | 1 | 0 | 1 each |

*They agree on pairs.* For any two of the three quantities, both rows give 4/8 for 00, 2/8 for 11, and 1/8 for 01 and for 10.

*The product is right.*

- At 000: 3/4 · 4/4 · 4/4 = 3/4.
- At 111: 2/2 · 1/2 · 1/2 = 1/4.
- At every other point Q₁ or Q₂ is 0, so the product is 0.

The same pattern works for P(000) = w and P(111) = 1 − w, for every w between 0 and 1. The weights are

| | 000 | 111 | 100, 010, 001 | 011, 101, 110 |
|---|---|---|---|---|
| **Q₁** | a | b | 1 each | 0 |
| **Q₂ = Q₃** | a + 1 | b − 1 | 0 | 1 each |

with a = w/(1 − w) and b = 1/(1 − √(1 − w)), all divided by a + b + 3. For w = 3/4 this gives a = 3 and b = 2.

## An impossible value makes the difference

Take two bits that are always equal, and a third quantity that is always 0. Let P(000) = 9/25 and P(110) = 16/25.

**The third quantity can only be 0.** Then the two-way table of the first two quantities already is the whole law. So all experts have the same law, and the product gives only independent quantities. Two equal bits are not independent. So P is not PF.

**The third quantity may also be 1,** but P gives this the probability 0. Then the experts may give the value 1 a positive probability. In nineteenths:

| | 000 | 110 | 101, 011 | 100, 010, 001, 111 |
|---|---|---|---|---|
| **Q₁** | 5 | 10 | 2 each | 0 |
| **Q₂ = Q₃** | 3 | 8 | 0 | 2 each |

All two-way tables agree. The product at 000 is 5/5 · 3/5 · 3/5 = 9/25, and at 110 it is 10/10 · 8/10 · 8/10 = 16/25. So now P is PF.

## What was asked

**František Matúš and Bernhard Strohmeier**, *On factorizations of probability distributions over directed graphs*, Kybernetika 34 (1998), no. 1, 57–68, [free PDF at the journal](https://www.kybernetika.cz/content/1998/1/57/paper.pdf). Page 60, after a proof that over K₂ every law is PF:

> "We conjecture that over K₃ there exists a probability distribution that is not PF (and is RF as we saw above); its construction might be similar to the construction of Example 3.3 below."

RF means *recursively factorizable*. This is the product of conditional probabilities with no condition on where they come from. Over K₃ every law is RF. The state spaces are introduced on page 58: "With every vertex v ∈ V, a finite nonempty state space X_v is associated". So a space with one point is allowed. Example 3.3 has three quantities with three values each. This suggests that the authors had such laws in mind, and not a constant.

## The answer

**Theorem.** Let P be a law of n ≥ 2 quantities, each with finitely many possible values.

- **(A)** If each quantity has at least two possible values, P is PF over Kₙ. The laws Q₂, …, Qₙ can be chosen equal.
- **(B)** If some quantity has only one possible value, P is PF over Kₙ if and only if the quantities are independent.

"Possible values" are the points of the state space. P may give some of them the probability 0.

**The idea for (A).** Choose a function h that is never 0 but has the sum 0 along every line parallel to an axis. For bits, take h = 1 if the number of ones is even, and −1 if it is odd. Adding a multiple of h to a law does not change its two-way tables. This is where two values are needed. Now look for factors of the form

Q₁ = N + (negative part of h), Q₂ = … = Qₙ = N + (positive part of h),

with an unknown N ≥ 0 that is 0 where P is 0. Write down a certain function F(N), built from entropies. If P is not a product, F has a minimum. At the minimum N is positive wherever P is positive, and the condition "derivative = 0" is exactly the product formula. Dividing by the total mass gives the laws.

**The idea for (B).** All factors are the same law. Then the proof of Lemma 2.3 in the paper applies.

So part (B) is only a remark. The part that needed a proof is (A).

## What is known and what is added

- **From the paper:** the definitions, the question, the formula for K₂ (Q₁ = P, Q₂ = the product of the two marginals), and Lemma 2.3. Also Example 3.3: a law that is RF but not PF over the *circuit* C₃. This is another graph, and the example stands. Seen over K₃, the same law is PF.
- **Known tool:** an inequality between entropies, called Han's inequality (Te Sun Han, 1978). PROOF.md has a short proof.
- **Not found elsewhere:** part (A) for n ≥ 3, and the closed forms.
- **Not answered:** the paper names other open questions, for example whether PF implies RF for every graph. We did not work on them. We also have no closed form for the factors of a general law on three bits.

This is a short note on a special question. It says which laws have such factors. It does not say that such factors are useful for data.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- DataCite: records with the names of the authors, and records on projective factorization, on factorization over directed and cyclic graphs, on laws with the same marginals, and on compatible conditional laws. We judged most hits by their titles;
- two extended web searches, one for papers that cite the source, one for the question in neutral words;
- our own list of results, and public lists of recent proofs made with AI.

**Not searched.** GitHub and Crossref were not searched. In zbMATH we saw only the entry of the source (Zbl 1274.60016). We know no DOI for the paper. So lists of citations could not be used, and papers that cite it were looked for only by the web search.

**Not read.** The paper says that it "refines and completes results" of a dissertation: B. Strohmeier, *Cyclical Causal Networks and Knowledge Integration*, Universität Bielefeld, 1996. We have not seen it. We also did not read the article of Han.

## Checking

One AI session found a proof. The session that directs the work read it step by step. A second session wrote its own, shorter proof before it opened the other one. It then checked the other one, found it correct, compared the quotations with the pages of the paper, and solved 20 laws to 49 digits. A third session proved everything again, and wrote the programs and this page. At the end the directing session read the page and the proof in its last form.

```sh
sh check.sh        # about a second, needs Python 3.9
```

[check.py](check.py) checks the examples and the closed forms with exact fractions. Then it uses the method of the proof to find the factors of eleven laws, among them the laws of Examples 3.1 and 3.3 of the paper. The marginals agree exactly, and the product is right up to an error below 10⁻⁴⁵ ([check.out](check.out)). Ten planted errors must be caught. These are tests, not a proof. [picture.py](picture.py) draws the picture.

## Use of AI

The proofs, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Matúš and Strohmeier for the question and the definitions.
