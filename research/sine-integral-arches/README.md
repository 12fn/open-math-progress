# Areas under the arches of the sine and cosine integrals: not completely monotonic

**In short.** The *sine integral* si(x) is the function that has the slope (sin x)/x at each x > 0 and tends to 0 for large x. The *cosine integral* Ci(x) has the slope (cos x)/x instead. Both curves swing around the axis in smaller and smaller arches. Lee Lorch (2001) proved that the areas of the arches decrease and that the sequences of areas are convex. A conjecture at the end of the paper says, as a review reports it, that the two sequences are even *completely monotonic*: the differences of every order have the right sign. **This is false for both sequences.**

- **It cannot be repaired by leaving out some arches at the beginning.** Whatever arch you start with, some difference has the wrong sign.
- **The wrong signs come late.** For si, starting at x = 0, the first one is the 17th difference, −0.000349. For Ci it is the 183rd. For si without the arch at 0 it is the 394th.
- **Every single order is fine far out.** For each order m, the m-th differences are positive from some arch on.
- The proof that both sequences fail is by hand and takes about two pages. Only the numbers 17, 183 and 394 come from a computer. The program works with whole numbers and bounds every rounding error, so the signs are certain if the program is right.

![Top: the sine integral from 0 to 20 with its arches; the areas are 1.348, 0.529, 0.299, 0.206, 0.156, 0.126. Bottom: the differences of order 10 to 25 at the first arch: positive up to order 16, then −0.000349 at order 17 and negative after that.](picture.svg)

*Status (24 December 2026): found by AI sessions. A further AI session (also a Claude model) refereed it on the same day: it proved every step of Theorems 1 and 2 again, got the orders 17, 183 and 394 with its own program, and tested the error bounds of check.py. No human expert has checked it. We have not read the paper of 2001. We know it only from its review in zbMATH.*

## What does "completely monotonic" mean?

Take the areas for si: 1.3482, 0.5287, 0.2989, 0.2058, …

- They decrease. So the first differences (each number minus the next one) are positive: 0.8195, 0.2298, 0.0931, …
- These differences also decrease. So the second differences are positive: 0.5898, 0.1367, … This is convexity.
- One can go on like this: third differences, fourth differences, and so on.

The differences of order 17 are what you get after 17 such rounds. The first of them uses the first 18 areas: |A₀| − 17·|A₁| + 136·|A₂| − … − |A₁₇|. The numbers 1, 17, 136, … are binomial coefficients, and the signs alternate. "Order 0" means the areas themselves.

If no difference of any order is ever negative, the sequence is called completely monotonic. The sequence 1, 1/2, 1/3, 1/4, … is an example. Far out the areas behave like 2/(πk), that is, like a multiple of this example. So the conjecture looks natural.

## The table

The m-th difference at the first term of each sequence:

| order m | si, from x = 0: \|A₀\|, \|A₁\|, … | si, without the arch at 0: \|A₁\|, \|A₂\|, … | Ci: \|B₁\|, \|B₂\|, … |
|---|---|---|---|
| 0 | 1.348201 | 0.528654 | 0.818403 |
| 1 | 0.819547 | 0.229779 | 0.434821 |
| 2 | 0.589768 | 0.136678 | 0.295232 |
| 5 | 0.291659 | 0.052851 | 0.145771 |
| 10 | 0.107609 | 0.021538 | 0.074354 |
| 16 | 0.010526 | 0.010875 | 0.044090 |
| **17** | **−0.000349** | 0.009918 | 0.041050 |
| 100 | −0.181710 | 0.000439 | 0.002464 |
| 182 | negative | positive | 0.00000673 |
| **183** | negative | positive | **−0.00000681** |
| 393 | negative | 0.0000000360 | negative |
| **394** | negative | **−0.0000000929** | negative |

All lower orders at the first term are positive. The signs of the three bold numbers, and of all differences before them in the same column, are certified. The other negative entries are high-precision values without a certificate.

If two arches are left out for si, the first negative difference has order 832. If one arch is left out for Ci, it has order 612. These two numbers come from a high-precision computation without certified bounds ([more.py](more.py)). The same program looked at the later terms too, as far as 900 zeros allow: in no column does a lower order fail further out.

## What was asked

**Lee Lorch**, *Monotonicity and convexity of the sequences of the areas bounded by the sine and cosine integrals*, Analysis (München) 21 (2001), 365–371, [doi:10.1524/anly.2001.21.4.365](https://doi.org/10.1524/anly.2001.21.4.365). The review by P. K. Banerji (zbMATH, Zbl 0998.26011) says that the sequences of the areas bounded by consecutive zeros "are each convex and strictly decreasing to zero". For the sine integral "this concept holds also when the sequence begins with the area between x = 0 and the first zero of si(x)". For Ci the area between 0 and the first zero is smaller than the next one. The review ends:

> "Three theorems and two lemmas structure the article and a conjecture (which concludes the article), which states that the numerical calculations of sequences of areas {|A_k|} and {|B_k|}, k = 0, 1, 2, …, and k = 1, 2, …, suggest that they form, respectively, completely monotonic sequences."

So this was a conjecture suggested by numbers, and it was stated as one. We do not know up to which order the calculations went.

We read the statement like this. |A₀| is the area from x = 0 to the first zero of si, |A₁| is the next one, and so on. |B₁| is the area between the first two zeros of Ci. The answer does not depend on this reading: it is "no" for every first index. The theorems of the paper (decreasing and convex) are not touched.

## The answer

**Theorem 1.** No sequence |A_K|, |A_{K+1}|, … (K ≥ 0) and no sequence |B_K|, |B_{K+1}|, … (K ≥ 1) is completely monotonic.

**Theorem 2.** For every m, the m-th differences of |A_k| and of |B_k| are positive for all k ≥ K(m).

**Theorem 3 (computer, certified).** The first negative differences at the first term have the orders 17 (from |A₀|), 394 (from |A₁|) and 183 (from |B₁|).

**The idea of the proof of Theorem 1.**

1. The areas are simple. The function x·si(x) + cos x has the derivative si(x). So its change from one zero to the next is the area of the arch, up to the sign. At a zero only cos x is left, and its sign changes from each zero to the next. So the area is the sum of |cos x| at the two zeros. For Ci it is the same with sin.
2. All these numbers are values of *one* smooth function h, at points in steps of π. The function lives on s > −π/2. The zeros of si belong to s = π/2, 3π/2, …, and the zeros of Ci to s = 0, π, 2π, ….
3. h is so tame far out that the values in steps of π determine it. So if some tail of one of the sequences were completely monotonic, the whole function h would be so too, down to s = −π/2. That means: h is never negative, its slope is never positive, its second derivative is never negative, and so on. In particular h would be convex: its graph never bends downwards.
4. But near −π/2 the function h looks like a cosine at its top: it starts at the value 1 with a horizontal tangent, and then it falls to 0. A convex function that starts horizontally cannot fall. This is the contradiction.

[PROOF.md](PROOF.md) has all steps. It uses three classical theorems: Hausdorff's on completely monotonic sequences, the Blaschke condition for zeros in a half-plane, and Landau's on Laplace integrals of positive measures.

**Is the arch at x = 0 special?** It looks so in the table, but it is not. The value 1 = cos 0 is the limit of h at −π/2, so |A₀| belongs to the same function h as all others. No other first term would help either.

**Why does it take hundreds of steps?** One can think of h as a mixture of parts that fall at different speeds. Some of the fast parts have the wrong sign. The m-th difference weakens the slow parts, and only for m in the hundreds are they weak enough for the wrong sign to show. (This picture rests on a formula that we do not prove.) So a numerical test up to order 100 sees nothing wrong for Ci. Section 8 of the proof explains this.

**Why is it easy to miss?** High differences need very exact numbers. In the 183rd difference for Ci the areas are multiplied by numbers up to 7·10⁵³, and then almost everything cancels: −0.0000068 is left. So the areas are needed with about 60 decimals. Ordinary computer numbers have 16 digits, and with them the signs are meaningless from about order 60 on. The 17th difference for si is easier: nine correct decimals of the first 18 areas are enough. But one has to go up to order 17, and all orders before it look fine.

## What is known and what is added

- **From the paper, as the review reports it:** both sequences decrease to 0 and are convex; the conjecture.
- **Classical:** the auxiliary functions f and g behind si and Ci, and the three theorems named above.
- **Not found elsewhere:** Theorems 1 to 3.
- **Not answered:** a formula for the first bad order when the first K arches are left out. Whether all later differences at the same place stay negative is also open.

This is a small question. Its interest is that the numbers mislead: the sequence for Ci passes all tests up to order 182 before it fails, and the one for si without the arch at 0 passes all up to order 393.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- zbMATH: the review of the source, and all titles with "sine integral" (18) or "cosine integral" (16). Also the list of 85 records for Lee Lorch, with a look at the later ones. A few titles are hidden by the publishers. Some other queries got no answer from the server;
- DataCite: records by Lorch, Muldoon and Szego, records on the sine or cosine integral with areas, arches, zeros or complete monotonicity, and records on completely monotonic sequences with these words. We judged the hits by their titles;
- OpenCitations: no citing paper is listed. We found no record of the paper itself there either, so this says little;
- one extended web search for papers that cite the source;
- our own list of results, and public lists of recent proofs made with AI.

**Not searched:** GitHub and Crossref. If the paper of 2001 itself has a remark on this, we do not know it.

## Checking

```sh
sh check.sh          # about 15 seconds, needs only Python 3.9
python3 check.py quick   # one second: only the orders 17 and 183
python3 second.py    # about two minutes, needs mpmath
python3 more.py      # about half a minute, needs mpmath and gmpy2
```

[check.py](check.py) proves Theorem 3. It works with integers only and counts every rounding error. It encloses 397 zeros of si and 186 zeros of Ci, and it certifies the sign of every difference up to the bad one ([check.out](check.out)). [second.py](second.py) gets the orders 183 and 394 in a different way, without any zeros, from an integral formula that we do not prove ([second.out](second.out)). [more.py](more.py) computes the zeros with other software and looks at more starting points ([more.out](more.out)). The last two programs do not prove anything. [picture.py](picture.py) draws the picture. The proof of Theorem 1 is not formalised.

## Use of AI

The proof, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Lee Lorch for the question.
