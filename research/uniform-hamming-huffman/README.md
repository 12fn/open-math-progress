# With 71 equally likely symbols, a Hamming–Huffman code can need three word lengths

> **Checking status (22 December 2026): AI-generated, read by two AI referees, no human review.** The theorem was found and proved by an AI agent (OpenAI GPT-6.3 Astra, via Codex). A separate AI referee from another vendor (Anthropic Claude) checked every step and found no error in the mathematics. Their four corrections to scope and credit are applied. Lean also checks the theorem. **The exact optimum at 71 symbols and the claim that 71 is the smallest such size have had fewer checks**, see [refinements.md](refinements.md).

**Take 71 equally likely symbols. The best code with at most two word lengths has a total length of 525 bits, all 71 codewords together. A code with three lengths has 524.** So no code with at most two lengths is optimal. The same happens for $`2^{h-1}+h`$ symbols, for every whole number $`h\ge7`$.

This answers a question from 2022 and disproves a conjecture from 2020, both by the same five authors. Their newer conjecture, that three lengths are always enough, **stays open**.

**Links:** [proof](proof.md) · [refinements](refinements.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [what Lean proves](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

A Huffman code gives each symbol a string of bits, so that no string is the beginning of another, and makes the average length as small as possible. If all symbols are equally likely, an optimal Huffman code never needs more than two lengths.

A Hamming–Huffman code must also notice an error. If one bit of a codeword is flipped, the decoder must notice by the end of that codeword. This means: compare any two codewords up to the end of the shorter one, and they must differ in at least two places.

Do two lengths still suffice for equally likely symbols? For small alphabets they do. At 71 symbols they do not.

## What the authors asked

Min C. Lin, Fabiano S. Oliveira, Paulo E. D. Pinto, Moysés S. Sampaio Jr. and Jayme L. Szwarcfiter ask it in *Restricted Hamming–Huffman trees*, *RAIRO Operations Research* 56(3) (2022), [doi:10.1051/ro/2022066](https://doi.org/10.1051/ro/2022066). [Section 5, p. 1830](https://www.numdam.org/item/10.1051/ro/2022066.pdf#page=8), where HT stands for Huffman tree and HHT for Hamming–Huffman tree:

> Recall that (optimal) HTs for symbols with uniform frequencies have all leaves in at most two levels. It is unknown whether the same holds for HHTs.

It does not hold. Their [LAWCG 2020 poster](https://www.lawcg.mat.br/lawcg20/posters/LAWCG2020_poster_28.pdf) had conjectured, for symbols of equal frequency:

> There exists an optimal Hamming-Huffman tree associated with Σ in which all leaves are on at most two levels.

This is false. We use the definition of Hamming–Huffman tree in §2 of the 2022 paper, which is also what the poster's figure and algorithm use. The conjecture fails even if only symbol leaves are counted, hence also if error leaves are counted.

**The poster words its definition differently.** Taken literally, it demands more. It would then exclude the poster's own example, the cost printed there and its algorithm. **Under that literal reading we claim nothing.** The [proof](proof.md) explains the difference.

## The result

Let $`h\ge7`$ be a whole number and $`N=2^{h-1}+h`$.

* With at most two lengths, the least total length is exactly $`hN+4h`$.
* A code with $`2^{h-1}-h`$ words of length $`h`$, one word of length $`h+1`$ and $`2h-1`$ words of length $`h+2`$ has total $`hN+4h-1`$.

| h | Symbols | Words of length h, h+1, h+2 | Total with three lengths | Best total with at most two |
|---:|---:|---:|---:|---:|
| 7 | 71 | 57, 1, 13 | 524 | 525 |
| 8 | 136 | 120, 1, 15 | 1119 | 1120 |
| 9 | 265 | 247, 1, 17 | 2420 | 2421 |
| 11 | 1035 | 1013, 1, 21 | 11428 | 11429 |
| 13 | 4109 | 4083, 1, 25 | 53468 | 53469 |

**The code.** Take all words of length $`h`$ with an odd number of ones, except the $`h`$ words with exactly one 1. Below each of those $`h`$ words $`v`$ put $`v00`$ and $`v11`$. This is a best code with two lengths. Now choose one such word $`u`$ and replace $`u00`$ and $`u11`$ by $`u0`$ and $`0\cdots0\,10`$, where $`h`$ zeros come first. This saves one bit.

**Why two lengths cannot do better.** Pair the possible beginnings of long words that differ only in their first bit. If both words of a pair are used, that pair and all neighbouring pairs contain no short codeword. Counting the loss gives the bound, for any two lengths.

**Weaker status:** the [refinements](refinements.md) show that these three-length codes are optimal among all codes, so 524 is the exact optimum for 71 symbols. They also show that 71 is the smallest size where two lengths fail. The referee wrote the first proof and one other AI agent checked it. The proof of the second was written by that agent. A second AI referee then read both proofs, repeated the computations with other programs, and found no error.

## What is and is not new

* **The authors' own algorithm already gives 525.** Theorem 4.1 of the 2022 paper finds the best code with two lengths exactly, and the authors report running it for sizes up to 4096.
* **The authors already report a tie.** They say that at 38 symbols a tree with three levels is as good as the best with two. If only the levels of symbols are counted, we cannot confirm this size: at 38 every optimal code has exactly two lengths (total 250, and 251 with three). At 37 symbols there is such a tie, with total 242. They report that two levels suffice up to 38. What they did not have is a size where three lengths are strictly better.
* **The conjecture is older than the poster.** Moysés da Silva Sampaio Júnior stated it in a dissertation of 2015, with experiments up to 64 symbols.
* **New here, as far as we could find:** the codes with three lengths that beat every code with two, the closed form $`hN+4h`$ and its proof. [PRIOR_WORK.md](PRIOR_WORK.md) says how we searched. Not finding an earlier answer does not prove there is none.

## What this does not say

* **Nothing about whether three lengths are always enough.** That is the authors' conjecture in [§7, p. 1838](https://www.numdam.org/item/10.1051/ro/2022066.pdf#page=16), and it stays open.
* **Nothing about unequal frequencies.**
* **Nothing about most other sizes above 71.** For 72 symbols, for example, we do not know the answer.
* **No practical gain.** The saving is one bit over all 71 codewords together, about 0.2%, and smaller for larger $`h`$.

## What Lean proves

Lean 4.33.1 with Mathlib proves, for every $`h\ge7`$, the least total with two lengths, a valid code that is one bit cheaper, and that every optimum needs at least three lengths. It uses only the standard axioms. The step from trees to sets of codewords is proved in prose. The Lean statements give the size, validity and total of the cheaper code, but not how many words it has of each length. That part is in the proof and the certificates. Lean does not cover the refinements. See [faithfulness.md](lean/faithfulness.md).

## Running the checks

```sh
./verify.sh
```

This needs bash and Python 3.10 or newer, no other packages and no network. For the Lean step, put `lean` (elan) on your PATH and set `FC` to a built checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at Lean 4.33.1. Without them the step says `LEAN SKIPPED`. With Lean, a run took about 15 seconds and 1.4 GB of memory.

| File | What it does |
|---|---|
| [certificates/](certificates/7.json) | both codes in full, for each row of the table |
| [checks/check.py](checks/check.py) | compares all pairs of words, and excludes every cheaper pair of lengths with the two counting inequalities of the proof |
| [checks/mutation.py](checks/mutation.py) | damages a certificate in five ways and confirms that each is rejected |
| [checks/generate.py](checks/generate.py) | rebuilds the certificates |
| [checks/refinements.py](checks/refinements.py) | the finite part of the refinements, without a solver |
| [checks/solver.py](checks/solver.py) | optional solver runs, not used in any proof and not part of verify.sh |
| [lean/](lean/faithfulness.md) | the Lean file |
| [audit-opus/](audit-opus/AUDIT.md) | the referee's report and programs, not part of verify.sh. Some need OR-tools, NumPy or SciPy |

The referee's `bounds.py` computes the least total with two lengths in another way, from the paper's Theorem 4.1.
