# A Kaprekar routine in base 2: where it always ends

**In short.** Take a number in base 2 with six digits, for example 100000. Rearrange its digits in all ways. Take the second largest number that you get, and subtract the second smallest: 010000 − 000010 = 001110. Do the same with the result: 110100 − 001011 = 101001. Once more: 110100 − 001011 = 101001. We are stuck at 101001, which is 41. **Does every number with six digits end there, and what happens for other lengths?** Shoei Takahashi, Unchone Lee, Hikaru Manabe, Aoi Murakami, Daisuke Minematsu, Kou Omori and Ryohei Miyadera asked this in 2023. By computer they found one end point for 6 and for 8 digits, and a loop of two numbers for 7 and for 9 digits. They conjectured that this goes on. **The conjecture is true, for every number except 11…1.** The idea: only the numbers of ones and zeros matter. Their difference shrinks until it is 0, or, for odd lengths, until it goes back and forth between 1 and 3.

> **Status (23 December 2026):** proved completely in [Lean 4](lean/README.md), for every length. Another AI session refereed the proof and made it shorter. A further one refereed this page and compared the Lean statements with the paper. No human expert has checked anything. More: [checking](#checking), [prior work](#prior-work).

## The statement

Fix a length L. All numbers are written with L binary digits, with zeros in front if necessary. Let α₂ be the second largest and β₂ the second smallest of the numbers that one gets by rearranging the digits of n (each number is listed once). Put K(n) = α₂ − β₂. This is how we read Definition 7 of the paper, and Table 1 of the paper fits. (If equal numbers were listed several times, α₂ would be the largest number, and 101001 would not be a fixed point.) The number 11…1 has only one rearrangement, so α₂ does not exist; the conjecture does not mention this exception.

**Theorem (Conjecture 8 of the authors).** Let m ≥ 3, and let n have L = 2m or L = 2m + 1 digits, not all equal. Repeat K.

- If L = 2m, the sequence reaches the fixed point 2^(2m) − 3·2^m + 1.
- If L = 2m + 1, it enters the loop of the two numbers 2^(2m+1) − 7·2^m + 2^(m−2) + 1 and 2^(2m+1) − 7·2^m + 10·2^(m−2) + 1.

This happens after at most m − 1 steps. (The number of steps is not part of the conjecture.)

## The proof

Let n have k ones and z zeros, k, z ≥ 1. We write 1^k for k ones in a row. The two largest rearrangements are 1^k 0^z and 1^(k−1) 01 0^(z−1), the two smallest are 0^z 1^k and 0^(z−1) 10 1^(k−1). (Every word except 1^k 0^z has a 0 among its first k digits. It is largest if the first 0 is at place k and a 1 follows. For the smallest words exchange 0 and 1.) So α₂ = 2^L − 2^z − 2^(z−1), β₂ = 2^k + 2^(k−1) − 1, and

K(n) = 2^L + 1 − 3(2^(k−1) + 2^(z−1)).

This does not change if k and z are exchanged. Let s be the smaller and t the larger of the two, and d = t − s. For L ≥ 6:

| case | K(n) in base 2 | ones in K(n) | new d |
|---|---|---|---|
| s ≥ 2, d = 0 | 1^(s−2) 010 0^(s−2) 1 | t | 0 |
| s ≥ 2, d = 1 | 1^(s−2) 0111 0^(s−2) 1 | t + 1 | 3 |
| s ≥ 2, d ≥ 2 | 1^(s−1) 00 1^(d−2) 01 0^(s−2) 1 | t − 1 | d − 2 |
| s = 1 | 00 1^(L−3) 0 | L − 3 | L − 6 |

*Check of the second column.* Exchange 0 and 1 in the word. The new word must have the value 2^L − 1 − K(n) = 3(2^(s−1) + 2^(t−1)) − 2. For example, in the third row it is 0^(s−1) 11 0^(d−2) 10 1^(s−2) 0, with the value 3·2^(t−1) + 2^s + (2^(s−1) − 2), as it should be. The other rows are done in the same way.

Now read the last column. The number d always has the same parity as L. If s = 1, then d = L − 2, and it falls to L − 6.

- **L = 2m.** d is even and falls until it is 0. Then it stays 0, and s = t = m gives K(n) = 2^(2m) + 1 − 3·2^m.
- **L = 2m + 1.** d is odd and falls until it is 1 or 3. From then on it alternates between 1 and 3 (for d = 3 we have s = m − 1 ≥ 2, so the third row applies). For d = 1, s = m and K(n) = 2^L + 1 − 9·2^(m−1), the second number of the loop. For d = 3, K(n) = 2^L + 1 − 27·2^(m−2), the first one.

*The number of steps.* The last step is always the one from d = 0 (or from d = 1 or 3) to the number itself.

- L = 2m. If s ≥ 2, then d ≤ 2m − 4, so at most m − 2 steps lead to d = 0. If s = 1, one step leads to d = 2m − 6 and m − 3 more to d = 0. With the last step this is at most m − 1.
- L = 2m + 1. If s ≥ 2, then d ≤ 2m − 3, so at most m − 3 steps lead to d = 3 or 1. If s = 1, one step leads to d = 2m − 5. This is 1 for m = 3; for m ≥ 4, m − 4 more steps lead to d = 3. With the last step this is at most m − 1. ∎

## Remarks (by hand, not in Lean)

1. **Why m ≥ 3.** With 4 digits there are two fixed points, 0010 and 0101. The table in the paper lists both. With 5 digits the pattern already holds: the loop is 00110, 01111.
2. **Zeros in front must be kept,** as the authors say. If they are dropped after every step, the pattern fails for exactly L + 1 numbers of L ≥ 6 digits: 10…0, the L − 1 numbers with a single 0, and 11…1. For the first L of these, K(n) = 00 1^(L−3) 0. So the length falls to L − 2, and it never grows again. For all other numbers the first three rows of the table apply: K(n) begins with 1 and again has at least two ones and two zeros, so no zero is ever dropped. The program tests this for L = 6 to 13.

## Prior work

**The source:** S. Takahashi, U. Lee, H. Manabe, A. Murakami, D. Minematsu, K. Omori, R. Miyadera, *Curious properties of iterative sequences*, [Parabola 59 (2023), no. 3](https://www.parabola.unsw.edu.au/sites/default/files/2024-02/vol59_no3_4.pdf), Definition 7 and Conjecture 8. It is also Conjecture 7 in [arXiv 2308.06691](https://arxiv.org/abs/2308.06691), version 1, where the authors checked it for 6 to 9 digits by computer.

We found no proof on 23 December 2026. We looked with web searches, in DataCite, in zbMATH (papers on Kaprekar from 2023 to 2026, titles only), on arXiv (one query, Kaprekar with binary or base 2) and in some public lists of results by other AI-assisted projects. M. Kahramanlar, *An Ordered-Gap Simplex Reduction for Kaprekar Dynamics in Arbitrary Digit Length and Base*, [doi 10.5281/zenodo.21472305](https://doi.org/10.5281/zenodo.21472305), treats base 2 for the usual routine (largest minus smallest), not this variant.

## Checking

Lean proves the theorem and the table. One AI session found the proof, a second one refereed it and gave the table, a third one wrote the Lean proof and this page, a fourth one refereed the page and read the Lean statements. There has been no peer review.

```sh
sh check.sh        # about a second, needs Python 3.9
```

[check.py](check.py) uses the definition for all numbers with 6 to 16 digits, and tests the table for 6 to 60 digits and both remarks ([check.out](check.out)). The Lean proof has its own check, see [lean/README.md](lean/README.md).

## Use of AI

The proof, the Lean file, the program, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Takahashi and co-authors for the conjecture.
