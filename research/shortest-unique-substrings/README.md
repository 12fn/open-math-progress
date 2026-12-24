# How many shortest unique substrings can a text have? A conjecture for fixed alphabets is false

**In short.** Take a text of n letters. For each position look for the shortest piece of the text that covers this position and occurs only once. How many such pieces can there be, for all positions together? T. Mieno, S. Inenaga, H. Bannai and M. Takeda (2016/2017) proved that there are at most (3n − 1)/2. For texts with a fixed number σ of different letters they conjectured that the maximum is n + σ − 2.

- **The conjecture is false for every σ ≥ 2.** The word abbbc has 5 letters and 7 such pieces. The conjecture allows 6.
- **With three or more letters it fails by a fixed percentage of n.** With 3 letters there are texts with almost (10/9)n pieces, with 6 letters almost (4/3)n. With many letters the factor gets close to 3/2.
- **With two letters it fails for all large n,** and the difference grows without a bound. We do not know if it can be a fixed percentage of n.
- **For long texts over a fixed alphabet the factor 3/2 of the authors' general bound cannot be reached.** For two letters the factor is at most 5/4 for long texts, for three letters at most 1.378.

![Two blocks of a word with six letters. Below it, bars show the shortest unique substrings: one of length 3 for each of the two groups of pairs, six that start or end at a group, and five of length 6 in the middle.](picture.svg)

> **Status (24 December 2026):** settled, the conjecture is false. The small counterexamples can be checked by hand. The theorem below is proved by hand ([PROOF.md](PROOF.md)). That the conjecture is false is also **proved in Lean 4** ([lean/](lean/)), so a computer has checked every step of a proof: for every σ ≥ 2 and every n ≥ 2σ + 14, for two letters from n = 12 on; and with three or more letters by at least n/1000 for all long texts. The directing session compared the definitions in Lean with the paper. The proof was found and written by one AI session, and programs confirm its formulas on examples. A further AI session (also a Claude model) refereed the proof and this page on 24 December 2026. It checked every step by hand and found no wrong step. Its corrections are included: some short reasons in the proof, and two wrong sentences about the texts with six letters on this page. Its own programs agree with every number of SUSs on this page. No human expert has checked the proof. The counterexamples were found by another AI session, and the session that directs the work checked abbbc by hand. We found no earlier answer in the places searched, see [prior work](#prior-work).

## The objects, with an example by hand

A piece of a text is *unique* if it occurs there exactly once. A *shortest unique substring* (SUS) for a position p is a unique piece that covers p, and no shorter unique piece covers p. A position can have several. The paper calls them point SUSs. We count all SUSs of all positions, each one once.

Take the text **abbbc**.

| position | letter | shortest unique substrings that cover it |
|---|---|---|
| 1 | a | a |
| 2 | b | ab |
| 3 | b | abb, bbb, bbc |
| 4 | b | bc |
| 5 | c | c |

For example, position 2 is covered by b, bb and ab. Only ab occurs once. Position 3 is covered by b, bb (first and second place), and these occur more than once. All three pieces of length 3 that cover it are unique. Together there are 7 SUSs. Here n = 5 and σ = 3, so the conjecture says at most 6.

With two letters the shortest counterexamples have 9 letters. One is **aabaaaabb** with 10 SUSs.

## What was asked

**Takuya Mieno, Shunsuke Inenaga, Hideo Bannai and Masayuki Takeda**, *Tight Bounds on the Maximum Number of Shortest Unique Substrings*, 28th Annual Symposium on Combinatorial Pattern Matching (CPM 2017), LIPIcs 78, paper 24, [doi:10.4230/LIPIcs.CPM.2017.24](https://doi.org/10.4230/LIPIcs.CPM.2017.24), and [arXiv:1609.07220](https://arxiv.org/abs/1609.07220) (version 2, 20 February 2017). They prove the bound (3n − 1)/2, and that it is reached for every odd n ≥ 5 if the alphabet may grow with n. For a fixed σ they give a text with n + σ − 2 SUSs. The last section of the arXiv version says:

> "An interesting open question is to show a non-trivial upper bound of the maximum number of point SUSs for a fixed alphabet size σ. We conjecture that the tight upper bound matches our lower bound n + σ − 2."

The conference version has the same conjecture on page 24:11.

## The answer

Let p_σ(n) be the largest number of SUSs of a text with n letters and exactly σ different ones.

| letters | texts with at least | for long texts never more than |
|---|---|---|
| 2 | n + c·n/(log n)⁴ | (5/4 + small) n |
| 3 | (10/9 − small) n | (1.378 + small) n |
| 6 | (4/3 − small) n | (1.44 + small) n |
| 4 + 2^β, with β = 3, 4, … | ((3β − 2)/(2β − 1) − small) n | below (3/2) n |

"Small" means a number that goes to 0. The middle column holds for infinitely many n. For *all* large n we also have p_σ(n) ≥ (1 + 1/150) n if σ ≥ 3. The first row of the middle column holds for all large n, with some c > 0. The factor in the last column is 1 + w/(1 + w) with w = √(1 − 1/log₂ σ), for σ ≥ 3.

**A simple count.** Let λ(p) be the length of a SUS for the position p. We think of it as a height. Then

number of SUSs = number of the SUSs that contain no smaller unique piece + number of steps p → p + 1 with λ(p) ≠ λ(p + 1).

So for many SUSs the height should go up and down all the time, and at the tops there should be many unique pieces of the same length.

**The texts with six letters.** Write the numbers 0, 1, 2, …, 4^v − 1 in binary with 2v digits, one after the other, and at the end once more the number 0. Let a be the first half of the digits of a number and b the second half. The block of this number is: the v digits of a, then v *pairs* (first digit of a, first digit of b), (second, second), …, then the v digits of b. A pair counts as one letter. So there are the letters 0, 1 and four pairs. The picture shows two blocks for v = 3.

The v pairs know the whole number, so they are unique (except for the number 0). A unique piece that does not contain a whole group of pairs needs at least 2v letters. From one group of pairs to the next one there are 3v letters, and 4v SUSs: the group itself, 2v that start or end at a group, and 2v − 1 of length 2v in between. This gives the factor 4/3. For v = 4 the text has 3084 letters and 4097 SUSs.

**Three letters** need a small trick with groups of three letters, and **two letters** need another method, with de Bruijn words. The **upper bounds** use entropy: the lengths of all smallest unique pieces of a text have together at most (n + 1) log₂(n + 1) letters.

## Computed, not proved

[maxima.cpp](maxima.cpp) tries all texts. The largest numbers of SUSs ([maxima.out](maxima.out)):

| n | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 2 letters | 8 | 10 | 10 | 11 | 13 | 14 | 15 | 16 | 17 | 18 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 |
| 3 letters | 10 | 11 | 12 | 13 | 14 | 16 | 17 | 18 | 20 | | | | | | | | | | |

For two letters the conjecture holds for n ≤ 8, and for n = 10 and 11.

## What is known and what is added

- **From the paper:** the question, the bound (3n − 1)/2, the texts with n + σ − 2, and the use of minimal unique substrings to count SUSs.
- **Known tools:** de Bruijn words made by joining cycles, and entropy. Our bound for the total length of the minimal unique substrings is close to known bounds for sums of "irreducible LCP values" in work on suffix arrays (J. Kärkkäinen, G. Manzini and S. J. Puglisi, 2009, and later papers). We know these from memory and did not open them.
- **Added:** the counterexamples, the texts, the formula, and the upper bounds for fixed alphabets.
- **Not answered:** the true factor for any σ. For two letters it may be 1. The paper also counts *interval* SUSs. We did not look at them.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- DataCite: records since 2017 with the names of the authors, records with the words "shortest unique substring(s)" or "unique substrings", and records that cite the conference paper. We judged them by their titles;
- OpenCitations: it lists no citations of the conference paper;
- one extended web search for papers that cite the paper and for the conjecture;
- a survey by P. Abedin, M. O. Külekci and S. V. Thankachan, *A Survey on Shortest Unique Substring Queries* (2020), [doi:10.3390/a13090224](https://doi.org/10.3390/a13090224): a word search finds no conjecture in it;
- P. Charalampopoulos and others, *Faster Algorithms for Shortest Unique or Absent Substrings*, [arXiv:2605.04826](https://arxiv.org/abs/2605.04826) (2026): a word search finds nothing on the conjecture;
- H. Fujimaru, T. Mieno and S. Inenaga, *On the number of MUSs crossing a position*, [arXiv:2508.16092](https://arxiv.org/abs/2508.16092) (2025): it bounds the number of minimal unique substrings that contain one position. We read it. It does not mention the number of SUSs or the conjecture;
- our own list of results, and public lists of recent proofs made with AI.

**Not searched:** GitHub, zbMATH, Crossref.

## Checking

```sh
sh check.sh        # less than a minute, needs Python 3.9
```

[lean/](lean/) has proofs in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only. They use other texts than this page. For two letters these are 1100010010100000 followed by letters 1, with n + 1 SUSs for every n ≥ 19. The larger factors 10/9, 4/3 and nearly 3/2, the unbounded difference for two letters and the upper bounds are not in Lean. [lean/README.md](lean/README.md) explains the statements.

[check.py](check.py) tests the formula against the definition on 3000 random texts. It builds the texts of the proof with 6, 12, 3 and 2 letters, up to 73,749 letters long, counts their SUSs exactly and compares them with the theorem. For three letters the longest one has 74,006 SUSs. For two letters it finds, for example, 2048 SUSs in 2028 letters. There the program chooses the cycles by direct tests, not by the general rule of the proof. It also tests the bound for the total length on all these texts, and it must recognise three wrong words, for example one with the blocks in random order ("planted errors" in [check.out](check.out)). These are tests, not a proof. [picture.py](picture.py) draws the picture.

## Use of AI

The proofs, the programs, the picture, the search and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Mieno, Inenaga, Bannai and Takeda for the question and the definitions.
