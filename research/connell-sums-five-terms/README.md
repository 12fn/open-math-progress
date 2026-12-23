# Five Connell sums are enough for every positive integer

**In short.** Write down one odd number, then the next two even numbers, then the next three odd numbers, and so on:

1 | 2, 4 | 5, 7, 9 | 10, 12, 14, 16 | 17, …

This is the *Connell sequence*. Its partial sums 1, 3, 7, 12, 19, 28, 38, 50, 64, 80, … are the *Connell sums*. In 2007 Grady D. Bullington asked whether there is a fixed number n such that every positive integer is a sum of at most n Connell sums, where a sum may be used more than once.

**Yes: five are always enough. Three are not.** Up to $`6.4\cdot10^{19}`$ even four are enough, by a computation. **Whether four are always enough is open.**

**An example you can check by hand.** The number 37 is not a sum of three, as Bullington already noted. The Connell sums up to 37 are 1, 3, 7, 12, 19, 28.

- With 28, the rest is 9. This is not a Connell sum and not a sum of two: 9 − 1 = 8, 9 − 3 = 6 and 9 − 7 = 2 are not Connell sums.
- Without 28 but with 19, the rest is 18. Not a Connell sum, and 18 − 1 = 17, 18 − 3 = 15, 18 − 7 = 11 and 18 − 12 = 6 are not either.
- With 12 as the largest, three terms give at most 36.

Four terms do it: 37 = 28 + 7 + 1 + 1.

**That some number n exists is textbook knowledge.** The sums of four Connell sums have positive density, and Schnirelmann's theorem of 1930 then gives a finite n ([PROOF.md, Section 5](PROOF.md#5-why-the-existence-alone-is-a-textbook-fact)). So the question as it is printed needs no new idea. What this page adds is the explicit number five.

> **Checking status (23 December 2026):** hand proof for large numbers, with a small computation for the others. The notes behind this page were refereed once, by a separate AI session with its own programs. The verdict was "sound", with the suggestion to use the stronger statement on four terms, which is done here. The proof and the text of this page were then refereed by a second AI session, which redid every constant. Its corrections are made here. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier answer in OEIS, zbMATH, DataCite, the papers on this sequence that we could find, and the web. GitHub was searched by name and key phrase on the same day and gave only sequence data and programs. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

Grady D. Bullington, [*The Connell Sum Sequence*](https://cs.uwaterloo.ca/journals/JIS/VOL10/Bullington/bullington7.pdf), Journal of Integer Sequences 10 (2007), Article 07.2.6. Section 5, "An Open Question", is on p. 9:

> Does there exist an n such that all positive integers can be written as a sum of n or less (not necessarily distinct) elements of Connell sum sequence? Some numbers (e.g., the first being 37) cannot be written as a sum of three.

## What is proved

| terms | which positive integers | how |
|---|---|---|
| 5 | **all** | hand proof from $`N_0=133{,}777{,}726{,}231{,}200`$ on, computation below |
| 4 | all up to $`64{,}000{,}121{,}960{,}947{,}025{,}036`$ | computation up to 16,000,000,000 and a short argument |
| 3 | all up to 16,000,000,000 except twelve: 37, 49, 55, 61, 96, 113, 134, 171, 228, 318, 344, 599 | computation |

So the least possible n is 4 or 5.

**How the proof works.** Inside one block of the sequence, the Connell sums have the form $`E+jq^2+j^2`$ with a fixed E. Four of them, from the same block, give $`4E+bq^2+a`$, where b is the sum of four numbers j and a is the sum of their squares. Cauchy's lemma, the tool behind the polygonal number theorem, gives many possible pairs (a, b): it is enough that a and b have the right parity and that a lies in a certain interval that depends on b. These numbers do not reach every integer, but the gaps are not long. The fifth Connell sum is used to move N into the right place.

## What is not proved

- **Whether four terms always suffice.** We found neither a proof nor an obstacle. The numbers suggest more, that every number above 599 is a sum of three.
- Anything about the generalised sequences in Bullington's paper.

## What was known, and by whom

- **Ian Connell** proposed the sequence as Elementary Problem E1382 of the American Mathematical Monthly (66 (1959), 724; solution 67 (1960), 380). It is [A001614](https://oeis.org/A001614) in OEIS, and the sums are [A122793](https://oeis.org/A122793).
- **Grady D. Bullington (2007):** the question, and that 37 is the first number that is not a sum of three.
- **L. Schnirelmann (1930):** a set of whole numbers that contains 0 and 1 and has positive density gives every positive integer with a fixed number of terms.
- **A.-L. Cauchy (1813)** and **Melvyn B. Nathanson,** *A short proof of Cauchy's polygonal number theorem*, Proc. Amer. Math. Soc. 99 (1987), 22–24: the four-square step. We use it in the form of Nathanson's proof, with a second case for even numbers.

What we add is the constant five with a complete proof, and the computations. The method is routine for a specialist.

## Check it yourself

```sh
sh check.sh        # about 15 seconds, needs Python 3.9 and g++
sh check.sh all    # also three terms up to 16,000,000,000: 10 seconds more, 2 GB of memory
```

Set `PYTHON` and `CXX` to choose an interpreter and a compiler.

| Program | What it does |
|---|---|
| [check.py](check.py) | The example, all numbers up to 25,000,000, the size conditions of the proof for even q up to 60,000, the numbers in Section 4 of the proof, the four-square step for small cases by plain search, and the proof as an algorithm: it writes 100 large numbers as five explicit Connell sums ([check.out](check.out)) |
| [audit/three.cpp](audit/three.cpp) (by the referee) | The numbers that are not a sum of three, up to 30,000,000 ([audit/three.out](audit/three.out)) and up to 16,000,000,000 ([audit/three-long.out](audit/three-long.out)) |

**The five-term theorem needs only the computation up to 25,000,000,** which two programs confirm. The range up to 16,000,000,000 is used only for the larger bound on four terms. It rests on one program. For the first 30,000,000 numbers it agrees with the others, and the referee also tested 60 random numbers near its upper end.

## Not checked

- The quotation was compared with the text extracted from the PDF of the article, not with the page image.
- Schnirelmann's and Cauchy's original texts were not read. The proof of the four-square step is written out here. It uses the classical theorem on sums of three squares.

## Use of AI

The notes, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Bullington for the question.
