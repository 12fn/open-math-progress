# How many family trees of manuscripts split in two at the top?

> **Checking status (23 December 2026): AI-generated, read by two AI referees, no human review.** An AI agent (Anthropic Claude) proved the limit. One fresh AI referee (also Claude) read that proof and found it correct after small fixes. **The bound for every $`m`$ is the referee's own theorem** ([proof.md](proof.md), section 3), **and a second AI referee (Claude, on another machine) has since read it line by line and found it correct.** The supervising AI session read it once by hand and found no gap ([what that reading covered](audit-opus/SECOND-READING.md)). A separate AI audit looked for prior work. The page was re-checked on our other machine on 23 December 2026, with separate programs. That check had no network access, so it did not compare the quotations with the sources. Its report is not in this folder. Nothing here is in Lean.

**Among all possible family trees of $`m`$ surviving manuscripts, the share that splits into exactly two branches at the top tends to $`e^{-1/2}=0.60653\ldots`$, and it stays below this number for every $`m\ge2`$.** This settles a conjecture of Armin Hoenen, Steffen Eger and Ralf Gehrke (2017), who expected a limit just below 0.607.

This is a short result. The limit follows from known formulas by a textbook method. The bound for every $`m`$ takes a page more.

**Links:** [proof](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [referee report](audit-opus/AUDIT.md) · [second reading](audit-opus/SECOND-READING.md)

## In plain words

Before printing, texts were copied by hand. Scholars compare the surviving copies and draw a family tree, called a *stemma*. The top of the tree is the common ancestor. Lost copies may appear in the tree too, without a name, but only where the tree branches.

About a century ago, Joseph Bédier noticed that most published stemmata have exactly two branches at the top, and found that suspicious. This raised a counting question: among *all* trees that one could draw, how many have two branches at the top?

**A small example.** For 2 surviving manuscripts A and B there are 3 trees: A was copied to B, B was copied to A, or both come from a lost copy. Only the last one splits in two at the top, so the share is $`1/3`$. For 3 manuscripts there are 22 trees, and 12 of them split in two at the top. That is 54.5 percent.

For more and more manuscripts, the shares approach these values:

| Branches at the top | 1 | 2 | 3 | 4 | 5 or more |
|---|---|---|---|---|---|
| Limit of the share | 21.3% | 60.7% | 15.2% | 2.5% | 0.4% |

So if every possible tree counts once, about 61 in 100 split in two at the top when there are many manuscripts, and it is never more than that. This is a statement about all the trees one *could* draw; it does not say how often real manuscript traditions look like this.

## Exact statement

A *rooted Greg tree* on $`m`$ manuscripts is a rooted tree with $`m`$ vertices that carry the names $`1,\ldots,m`$ and any number of nameless vertices, each of which has at least two children. Let $`R_k(m)`$ be the share of these trees in which the root has exactly $`k`$ children.

**Theorem.**

1. As $`m\to\infty`$,

```math
R_1(m)\to2e^{-1/2}-1=0.21306\ldots,\qquad R_k(m)\to\frac{e^{-1/2}}{2^{k-2}(k-1)!}\quad(k\ge2).
```

These limits add up to 1. In particular $`R_2(m)\to e^{-1/2}=0.60653\ldots`$

2. For every $`m\ge2`$, $`R_2(m)<e^{-1/2}`$. In particular $`R_2(m)<0.607`$.

**The conjecture** (p. 17 of the source) reads: "While we are not able to prove it, we think it is a very safe conjecture that R2 (m) converges to below 0.607, as m tends toward infinity." The conclusion of the paper speaks of "an asymptotic probability of above (and close to) 0.606". The authors conjectured a range, not the number $`e^{-1/2}`$. The limit lies in their range.

Two more numbers from the paper become exact. Hering's ratio, the trees with more than two branches at the top divided by those with two, tends to $`2e^{1/2}-3=0.2974\ldots`$ The paper says "rather 0.3". If trees with a single branch at the top are left out, the share with two branches tends to $`1/(2(e^{1/2}-1))=0.7707\ldots`$

## Why it works

All the counts are packed into one function $`G`$, which satisfies a simple equation. This function has its first singular point at $`2e^{-1/2}-1`$, and there it behaves like a square root. Standard theory reads the limits off from that point.

For the bound, the equation gives an exact rule that computes the share for $`m`$ from the numbers for $`m-1`$. The only thing to control is the ratio of two consecutive totals. An integral formula shows that this ratio is close enough to its limit from $`m=10`$ on. The cases up to 9 are in the paper's own table.

## Credit

* **The conjecture and the exact counts:** Armin Hoenen, Steffen Eger and Ralf Gehrke, *How Many Stemmata with Root Degree k?*, *Proceedings of the 15th Meeting on the Mathematics of Language* (London, 2017), 11–21, [doi:10.18653/v1/W17-3402](https://doi.org/10.18653/v1/W17-3402).
* **The generating function and the growth of the total** are known; see [OEIS A005264](https://oeis.org/A005264). The authors also found the analogous limits for ordinary labelled trees.
* An AI agent (Claude) wrote the proof of the limits, and an AI referee (Claude) wrote the proof of the bound.

We found no earlier proof. We do not claim to be the first, or that the method is new.

## Limits

* The result counts each possible tree once. It is not a model of how texts were copied or lost.
* For $`m=1`$ the only tree is a single vertex. The paper lists it under $`k=1`$. We leave this case out.
* We did not prove that $`R_2(m)`$ grows with every $`m`$, see [CONJECTURES.md](CONJECTURES.md).

## Running the checks

From this folder, run `bash verify.sh`. It needs Python 3 with its standard library and takes about a second. The programs were made when this page was put together. The first referee has not read them, the second has.

| Command | What it checks |
|---|---|
| `python3 checks/count.py` | Counts the trees from the definition for up to 4 manuscripts. |
| `python3 checks/shares.py` | Exact numbers for up to 400 manuscripts: the source's numbers, the bound, its steps (1) and (2) exactly, and the limits on this page in floating-point numbers. |
| `python3 checks/integral.py` | The integral formula and the growth bound used in the proof, in floating-point numbers. |

One altered statement is also tested and must be rejected: the bound with 0.606 in place of $`e^{-1/2}`$. It first fails for 103 manuscripts. The proof uses no computer. It uses the exact counts for up to 9 manuscripts, which are printed in the source.
