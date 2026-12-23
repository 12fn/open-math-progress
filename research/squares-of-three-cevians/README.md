# The squares of three cevians that meet in one point

**In short.** Draw a line from each corner of a triangle through one point P inside, as far as the opposite side. The three segments are called *cevians*. Square their lengths, add, and divide by the area of the triangle. **How small can this number be?** For the triangle with the corners (0, 0), (2, 0), (0, 2) and the lines to the midpoints of the sides we get 5 + 5 + 2 = 12, divided by the area 2: this is 6. In 2022 Stanley Rabinowitz found an example with 4.9503, and conjectured that the number is never below 7√2/2 = 4.9497…. **This is very close to the truth, but not quite right.** A triangle with small whole numbers gives 4.9152. The best bound is 2√6 = 4.8990…: the number is always larger, and it can come as close as we like.

![A flat triangle with the corners (0, 5), (−6, 0), (6, 0) and three cevians through a point P just below the top. The top is also shown enlarged](figure.svg)

*The example. P lies very close to the corner A.*

> **Status (23 December 2026):** the example and the proof can be checked by hand. An AI session refereed the notes behind this page, found them right, and gave a proof that is easier to follow, which is used here. Another AI session refereed this page and found no error. No human expert has checked it, and it is not in Lean. More: [prior work](#prior-work), [checking](#checking).

## The conjecture

S. Rabinowitz, *Inequalities involving Central Cevians*, p. 206 (K is the area):

> **Conjecture 1.** Let P be a point inside △ABC. Let x be the sum of the squares of the lengths of the cevians through P. Then x ≥ (7√2/2) K.

**Theorem.** x > 2√6·K for every triangle and every point P inside. No larger constant works.

## The example, by hand

Let A = (0, 5), B = (−6, 0), C = (6, 0) and P = (0, 49/10). Then K = 30, D = (0, 0) and AD² = 25.

The line BP is y = 49(x + 6)/60, and CA is y = 5 − 5x/6. They meet in E = (2/33, 490/99). So

BE² = (200/33)² + (490/99)² = 600100/9801 = CF².

So x = 25 + 1200200/9801 = 1445225/9801, and x/K = 289045/58806 = 4.9152….

This is less than 7√2/2, because 2·289045² = 167094024050 is less than 49·58806² = 169449136164.

## The proof

Let a, b, c be the sides. The cevians are AD, BE, CF. Write

BD/BC = ½ + p, CE/CA = ½ + q, AF/AB = ½ + r.

Then p, q, r lie between −½ and ½. By Ceva's theorem (½ + p)(½ + q)(½ + r) = (½ − p)(½ − q)(½ − r), and this means

p + q + r = −4pqr. (1)

**Step 1: the lengths.** Stewart's theorem gives AD² = (½ − p)c² + (½ + p)b² − (¼ − p²)a², and the same for BE² and CF². The sum is x = αa² + βb² + γc² with

α = ¾ + p² + r − q, β = ¾ + q² + p − r, γ = ¾ + r² + q − p.

**Step 2: a known inequality.** Let Q = αβ + βγ + γα. If Q > 0, then x ≥ 4√Q·K.

We have α + γ = 1 + (½ + r)² + (½ − p)² > 0 and β + γ = 1 + (½ + q)² + (½ − r)² > 0. Let φ be the angle at C. As c² = a² + b² − 2ab cos φ,

x = (α + γ)a² + (β + γ)b² − 2γab cos φ ≥ 2ab(√((α + γ)(β + γ)) − γ cos φ).

Now (α + γ)(β + γ) = γ² + Q. By Cauchy's inequality √(γ² + Q) ≥ γ cos φ + √Q sin φ. So x ≥ 2ab√Q sin φ = 4√Q·K.

**Step 3: Q > 3/2.** Put e = pqr, E = pq + qr + rp and V = (p − q)(q − r)(r − p). Multiply out, and use (1):

Q = 3/2 + M − V with M = 3/16 + 16e² + E².

So we need M > V. The square V² is the discriminant of the cubic polynomial with the zeros p, q, r. With (1) it is

V² = 16e²E² − 4E³ + 256e⁴ − 72Ee² − 27e².

This gives

M² − V² = (1 + 4E)(64E³ + 240E² − 36E + 9)/256 + e²(16E² + 72E + 33). (2)

All factors are positive:

- By (1), r = −(p + q)/(1 + 4pq). So 1 + 4E = (1 − 4p²)(1 − 4q²)/(1 + 4pq) > 0, that is E > −¼.
- If −¼ < E ≤ 0, then 64E³ + 240E² = 16E²(4E + 15) ≥ 0 and 9 − 36E > 0. If E > 0, then 240E² − 36E + 9 > 0, because 36² < 4·240·9.
- 16E² + 72E + 33 grows with E for E > −¼, and it is 16 for E = −¼.

So M² > V². As M > 0, we get M > V and Q > 3/2. With Step 2, x > 4√(3/2)·K = 2√6·K.

**Step 4: no larger constant.** Let P move to A along the median. Then E and F tend to A, so x tends to AD² + b² + c². Take the base a = 2 and b = c with the height h. Then K = h, and x/K tends to (h² + 2(1 + h²))/h = 3h + 2/h. For h = √(2/3) this is 2√6. ∎

**Remark.** Let u, v, w be the weights of P at A, B, C. Then

Q − 3/2 = N / (2(u + v)²(v + w)²(w + u)²),

where N = u⁴(v − w)² + v⁴(w − u)² + w⁴(u − v)² + 2(u³v³ + v³w³ + w³u³) + 2uvw(u²(v + w) + v²(w + u) + w²(u + v)) + 6u²v²w². This is a second proof of Q > 3/2, but it takes longer to multiply out.

## Prior work

S. Rabinowitz, *Inequalities involving Central Cevians*, Int. J. Computer Discovered Math. 7 (2022), 195–213, [journal](https://www.journal-1.eu/). The paper has the question, the example with 4.9503 (Figure 5), in which P is also close to a corner, and the best constant 4.3195… for three cevians that need not meet in one point (Proposition 7). As 4.9503² is close to 24.5, the conjecture was a natural guess.

We found no earlier answer on 23 December 2026 in a web search, one query in DataCite (titles only) and some public lists of results by other AI-assisted projects. The search was small. Step 2 is a known type of inequality.

## Checking

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

[check.py](check.py) tests the example and every formula of the proof in fractions, on 4000 random triangles and points, and Step 4 with 50 digits ([check.out](check.out)). These are tests, not a proof. [figure.py](figure.py) draws the picture. There has been no peer review.

## Use of AI

The example, the proof, the programs, the picture, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Stanley Rabinowitz for the question.
