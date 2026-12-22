# Keeping every third letter in a Parry numeration system

**In plain English.** We usually write numbers with the place values 1, 10, 100, and so on. Other place values work too. Here they are

1, 4, 15, 54, 195, 705, 2550, …

where from 195 on each new one is 3 times the last, plus 2 times the one before it, plus 3 times the one four places back. To write a number, always take out the largest place value that fits. For example 65 = 54 + 2·4 + 3·1, so 65 is written 1023.

Now take an endless row of zeros and ones, numbered from 0, with a 1 exactly at the positions 1, 4, 15, 54, … . Keep only every third letter: those at positions 0, 3, 6, 9, … . **Can a machine with finitely many states tell, by reading the digits of k, whether the k-th letter that was kept is a 1?** For every *second* letter the answer is no. For every third letter Massuir, Peltomäki and Rigo expected yes. They wrote down the exact pattern of digits but did not prove it. We give the short proof.

**A check by hand.** The place values from 15 on are divisible by 3, and position 3k is a place value when k is one third of it:

| Place value | One third | Taken apart | Digits |
|---:|---:|---|---|
| 15 | 5 | 4 + 1 | 11 |
| 54 | 18 | 15 + 3·1 | 10**3** |
| 195 | 65 | 54 + 2·4 + 3·1 | 10**23** |
| 705 | 235 | 195 + 2·15 + 2·4 + 2·1 | 10**222** |
| 2550 | 850 | 705 + 2·54 + 2·15 + 4 + 3·1 | 10**2213** |
| 9222 | 3074 | 2550 + 2·195 + 2·54 + 15 + 2·4 + 3·1 | 10 2212 **3** |

After that the block 2212 is repeated over and over. The pattern of the authors is: either just `11`, or `10` followed by any number of copies of `2212` (also none) and then one of `3`, `23`, `222`, `2213`.

**This is a small result.**

1. **The question, the pattern and most of the idea are the authors'.** They also state that one third has the expansion $`10(2212)^\omega`$ in the real base that belongs to this system. That statement already gives the four-step recurrence on which the proof rests. See [PROOF.md, Section 5](PROOF.md#5-how-much-was-already-in-the-source).
2. **What is added:** a few starting values, the check that the digits are the greedy ones, and the same pattern for a family of systems with one parameter.
3. **It says nothing about other step lengths.** We do not know for which steps the answer is yes.
4. **Status:** see the next two notes.

> **Checking status (22 December 2026):** hand proof with programs as a check. **Nothing is checked in Lean.** The proof was written by one AI agent (OpenAI's GPT-6.3 Astra) and checked by one separate AI referee (Anthropic's Claude) with its own program. The referee found no error and asked for five additions, which are made here. After that the text was rewritten and the proof was rearranged. A second AI referee (also Claude) checked this version with its own programs, without reading the first report. It found no error in the proof and asked for small corrections, which are made here. **There has been no peer review, and no human expert has checked it.**

> **Prior-work audit (22 December 2026):** a separate AI audit looked for an earlier proof and for a general theorem that settles the question. We found no earlier proof. **Later the same day GitHub was searched for the topic and for the arXiv number of the source, in issue titles and texts and in the files of four public proof projects, with no hit.** GitHub search does not cover everything. The audit could not get the citation list of one service. We make no claim of priority.

## The source

Adeline Massuir, Jarkko Peltomäki and Michel Rigo, [*Automatic sequences based on Parry or Bertrand numeration systems*](https://doi.org/10.1016/j.aam.2019.03.003), Advances in Applied Mathematics 108 (2019), 11–30. At the end of Section 4 ([authors' manuscript, p. 12](https://orbi.uliege.be/bitstream/2268/234073/1/parry-automatic-FINAL.pdf#page=12); [arXiv:1810.11081](https://arxiv.org/abs/1810.11081), p. 11) they write, symbols retypeset:

> Even though y is not U-automatic, we suspect that the word obtained from x, the characteristic sequence of $`\{U_n \mid n\ge0\}`$, by keeping only the letters at indices that are divisible by 3 is U-automatic. This would follow from our conjecture that $`\mathrm{rep}_U(\{U_n/3 \mid n\ge0 \text{ and } U_n\equiv0\ (\mathrm{mod}\ 3)\})`$ equals 11 + 10(2212)\*(3 + 23 + 222 + 2213), but we have not attempted to prove this rigorously.

Here + means "or", and y is the word made of every second letter. [Adeline Massuir's thesis](https://orbi.uliege.be/bitstream/2268/258492/1/These-Massuir.pdf#page=153) (Liège, April 2021, p. 139) repeats the passage with the same conjecture.

**What stands.** Everything in the paper. Theorem 4.5 and Corollary 4.7, on every second letter, are not touched.

## The result

Fix an integer $`a\ge2`$, put $`b=a-1`$, and let

```math
U_0=1,\quad U_1=a+1,\quad U_2=a(a+2),\quad U_3=aU_2+bU_1+1,\qquad
U_n=aU_{n-1}+bU_{n-2}+aU_{n-4}\quad(n\ge4).
```

For $`a=3`$ this is the system of the authors: 1, 4, 15, 54, 195, … .

1. **Digits.** $`U_n`$ is divisible by a exactly for $`n\ge2`$. The greedy digits of $`U_n/a`$ are the first n letters of $`10\,(bb1b)(bb1b)\cdots`$ with 1 added to the last letter. So all of them together are

```math
11\quad\text{or}\quad 10\,(bb1b)^*\,\bigl(a\mid ba\mid bb2\mid bb1a\bigr).
```

2. **Every a-th letter.** The word x with ones at the positions $`U_n`$ is U-automatic, and so is the word formed by its letters at positions 0, a, 2a, … .
3. **The other starting points are trivial.** Letters at positions c, a + c, 2a + c, … with $`1\le c<a`$ contain at most two ones.

With a = 3, part 1 is the conjecture and part 2 is the expectation of the authors. The letters a and b stand for single digits, also when they are larger than 9.

**The machine for a = 3.** Start in S and read the digits from the left. The answer is 1 exactly when the machine stops in F. A dash means that no answer 1 is possible any more.

| State | digit 0 | digit 1 | digit 2 | digit 3 |
|---|---|---|---|---|
| S | S | A | – | – |
| A | B | F | – | – |
| B | – | – | C | F |
| C | – | – | D | F |
| D | – | E | F | – |
| E | – | – | B | F |
| **F** | – | – | – | – |

**Why no general theorem settles it.** For systems whose base is a Pisot number, keeping every t-th letter always preserves automaticity. This is known (the authors recall it and cite Bruyère and Hansel, 1997). Here the base is $`\beta\approx3.6165`$, and it has a conjugate near −1.0968, outside the unit circle. So β is not a Pisot number. (In the family below this holds for every a ≥ 3. For a = 2 the base is a Pisot number, and there part 2 of the result is a case of the known theorem. See [PROOF.md, Section 6](PROOF.md#6-scope).) The authors prove that in this very system the step 2 fails. Any argument must therefore use something special about the step 3. The audit found no published theorem that does so. A recent general paper on addition in numeration systems, by [Carton, Couvreur, Delacourt and Ollinger](https://arxiv.org/abs/2406.09868), assumes the Pisot property in its Theorems 1 to 3.

**How the proof works.** Put $`D_m=U_{m+2}/a-U_{m+1}`$. The recurrence shows that $`D_{m+4}-D_m`$ is the value of the digits b, b, 1, b at the places m + 3 down to m. With four starting values this gives the digits. Every digit except perhaps the last is smaller than a, and each place value is more than a times the one below, so the digits are the greedy ones. The full proof is in [PROOF.md](PROOF.md).

## What is ours and what is not

**Not ours:** the question, the exact pattern for a = 3, the divisibility by 3, the expansion of one third, the step from the pattern to automaticity (their Theorem 2.9), and all background on Parry systems.

**Ours, as far as the audit found:** the proof that the pattern is right, which is an induction with a few starting values and a greedy check, and the version with the parameter a (for a = 2 only the digits, because automaticity is known there). The authors could have written this down themselves. We found no earlier proof.

## What stays open

- **Other steps.** For which t does keeping every t-th letter preserve automaticity in this system? The step 2 fails, the step 3 works. A natural thing to look at is whether the expansion of 1/t in the base β is ultimately periodic. We did not study this.

## Check it yourself

```sh
sh check.sh        # a few seconds, needs only Python 3.9
sh check.sh all    # also the referee's program, needs SymPy
```

| Program | What it does |
|---|---|
| [verify.py](verify.py) | Greedy digits by division for 2 ≤ a ≤ 32 and all n from 2 to 129, compared with the formula: 3968 cases ([verify.out](verify.out)) |
| [automaton.py](automaton.py) | The machine above against the word itself for k < 200,000. Also the polynomial identity behind the recurrence, the prefix formula and the residues of the $`U_n`$ ([automaton.out](automaton.out)) |
| [audit/digits.py](audit/digits.py) (by the referee) | Digits and greediness for 2 ≤ a ≤ 40, the canonical Parry system, the pattern against the word for k < 400,000, and the identities symbolically ([audit/digits.out](audit/digits.out)) |

The programs test finitely many cases. The statement for all n rests on the proof.

**Referee fixes applied.** The referee asked for the special start of the recurrence, the reason why the systems with a ≠ 3 are Parry systems, the two sets needed for Theorem 2.9, a word on digits above 9, and the other starting points. All are in PROOF.md. The start needs no special case in the present arrangement. After the audit the credit for the recurrence was added.

## Not checked

- We compared the quotations and page numbers with the authors' manuscript and the thesis, not with the journal's own pages. We did not check the authors' proofs of their theorems.
- The audit covers what was public and findable on 22 December 2026. GitHub was only searched, not read. Recent or unindexed work may be missing.

## Use of AI

The original proof and `verify.py` were written by an AI system (OpenAI's GPT-6.3 Astra). The program in `audit/` was written by the AI referee, and the prior-work audit was made by an AI as well (both Anthropic's Claude). Another Claude agent rearranged the proof, and wrote this page, PROOF.md in its present form, `automaton.py` and `check.sh`. A second AI referee (Claude) checked these and supplied the paragraph on Pisot bases in Section 6 of PROOF.md. One more Claude session checked that paragraph by hand. The work was directed by Finnegan Norris. Please cite Massuir, Peltomäki and Rigo for the question and the pattern.
