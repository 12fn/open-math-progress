# Fibonacci periods of products: 58 · 145, and the values 4 and 6

**In short.** Take the Fibonacci numbers 0, 1, 1, 2, 3, 5, 8, … and keep only the remainders after division by n. They repeat. The length of the shortest repeating piece is the *Fibonacci period* k(n), also called the Pisano period. For n = 5 it is 20, which is long. For n = 29 it is 14, which is short.

Call n *short* if k(n) < n. In 2009 Chuya Guo and Alan Koch studied the ratio Q(n) = k(n)/n. They showed that the product of two short numbers without a common factor is short, and they conjectured that this holds for all short numbers.

1. **The conjecture does not hold.** 58 and 145 are short, and 58 · 145 = 8410 is not.
2. **Two of their questions on the values of Q have the answer yes:** 4 and 6 are isolated values. Between 24/7 and 6 the only value of Q is 4. So the values of Q are not dense in the interval from 0 to 6. A good part of this was known, see below.

**The example, by hand.** Three periods are needed.

- k(2) = 3 and k(5) = 20.
- k(29) = 14. The Fibonacci numbers $`F_7=13`$, $`F_{14}=377=13\cdot29`$ and $`F_{15}=610=21\cdot29+1`$ show that the remainders start again after 14 steps, and not after 1, 2 or 7.
- k(29²) = 14 · 29 = 406. By a rule of D. D. Wall (1960) k(29²) divides 29 · 14 and is a multiple of 14. So it is 14 or 406, and it is not 14, because 377 is not divisible by 29².

For numbers without a common factor the period of the product is the least common multiple of the periods. So

| n | period k(n) | short? |
|---|---|---|
| 58 = 2 · 29 | lcm(3, 14) = 42 | yes |
| 145 = 5 · 29 | lcm(20, 14) = 140 | yes |
| 8410 = 2 · 5 · 29² | lcm(3, 20, 406) = 12,180 | **no** |

**Why it happens.** The number 29 is short enough to make up for a factor 2 or for a factor 5, but not for both. Multiplying 58 and 145 brings 2 and 5 together. The second factor 29 does not help, since k(29²)/29² is the same as k(29)/29.

> **Checking status (23 December 2026):** short hand proofs, with an exact computation as a test. The notes behind this page were refereed once, by a separate AI session with its own programs. The verdict was "sound". The list of all n with Q(n) = 4 is read off the same proof and was added for this page. The proofs and the text of this page were then refereed by a second AI session with its own program. Its corrections are made here. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier counterexample. The part on the values 4 and 6 is half known. There are many recent papers and preprints on Pisano periods, and we saw only a part of them, by title. GitHub was searched by name and key phrase on the same day, with nothing relevant. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

Chuya Guo and Alan Koch, [*Bounds for Fibonacci period growth*](https://doi.org/10.2140/involve.2009.2.195), Involve 2 (2009), no. 2, 195–210. With $`U=\{n\in\mathbb Z^+\mid Q(n)<1\}`$, on p. 208:

> **Conjecture 5.4.** If m, n ∈ U, then mn ∈ U.

And on p. 209, on the set of values of Q as a part of the rational numbers from 0 to 6:

> Is it dense? What are its limit points?

> Is 6 an isolated point? What about 4?

**What stands.** Corollary 4.7 of the paper (p. 205): U is closed under multiplication of relatively prime numbers. The paper also says that U is closed under powers, and nothing here contradicts this.

## What is proved

**Theorem 1.** For every b ≥ 1 the numbers 58 and 29 · 5ᵇ are in U, and their product is not. The three ratios are 21/29, 28/29 and 1218/841 = 1.448…, whatever b is.

**Theorem 2.** Q(n) = 6 exactly for n = 2 · 5ᵇ with b ≥ 1. Q(n) = 4 exactly for n = 5ᵇ with b ≥ 1 and for n = 6 · 5ᵇ with b ≥ 0. For every other n, Q(n) ≤ 24/7 = 3.428…, and Q(14) = 24/7.

The proofs are in [PROOF.md](PROOF.md).

**The smallest example** [computation]. Among all pairs of numbers in U with a product up to 2,000,000 there are eight whose product is not in U. The smallest product is 58 · 145. In all eight, both numbers are divisible by 29:

58 · 145, 58 · 725, 58 · 3625, 58 · 4205, 145 · 1682, 58 · 18125, 58 · 21025, 725 · 1682.

## What is not proved

- Whether 1, 2, 3 or other numbers are limit points of the values of Q, and what the closure of the set is. The paper shows that 0 is a limit point, and that its Conjectures 5.5 and 5.6 would give 2 and 1.
- Conjectures 5.1 (Wall's question, whether k(p²) = p·k(p) always), 5.2, 5.5 and 5.6 of the paper. They are not touched.

## What was known, and by whom

- **D. D. Wall (1960):** the rules for the period that are used here.
- **Peter Freyd** posed k(n) ≤ 6n as Problem E3410 in the American Mathematical Monthly. **K. S. Brown,** *The period of Fibonacci sequences modulo m*, Amer. Math. Monthly 99 (1992), 278–279, proved it, with equality exactly for n = 2 · 5ᵇ. A version on Brown's website (mathpages.com, page kmath078) also notes that the ratio is less than 4 if n is a product of odd primes that end in 3 or 7.
- **Wikipedia,** [*Pisano period*](https://en.wikipedia.org/wiki/Pisano_period): "If n is not of the form 2 · 5ʳ, then π(n) ≤ 4n." No source is given there. **So the gap between 4 and 6, and that 6 is isolated, were known.**
- **Guo and Koch (2009):** 5 is not a value of Q (Theorem 3.7).

What we add is the counterexample, the constant 24/7 with the list of all n with Q(n) = 4, and so the answer for the value 4. The case analysis is Brown's method, carried one step further.

## Check it yourself

```sh
sh check.sh        # a few seconds, needs Python 3.9
sh check.sh all    # also the referee's program, about 70 seconds
```

Set `PYTHON` to choose an interpreter.

| Program | What it does |
|---|---|
| [check.py](check.py) | The example from the definition, the family for b ≤ 5, the values of Q for all n ≤ 182,000, and all pairs in U with a product up to 2,000,000 ([check.out](check.out)) |
| [audit/fib.py](audit/fib.py) (by the referee) | The example, the values of Q above 3 for all n ≤ 200,000, and pairs in U, with every period of a prime power up to 200,000 found by direct iteration ([audit/fib.out](audit/fib.out)). It tests only pairs with both numbers up to 20,000, and so it lists seven of the eight pairs |

## Not checked

- The quotations were compared with the text extracted from the PDF of the paper, not with the page image.
- Brown's note in the Monthly was not read, only the web version. Wall's paper was not read either. Its rules are quoted in the paper of Guo and Koch.

## Use of AI

The notes, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Guo and Koch for the conjecture and the questions, and Brown for the bound 6n.
