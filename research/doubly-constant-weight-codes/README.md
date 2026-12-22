# Two-by-two constant-weight codes of odd lengths: the exact size for every pair

> **Checking status (22 December 2026):** the theorem for all lengths is a computer-assisted paper proof. Lean checks 638 finite codes and the upper bound for every odd length, but not the induction. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the theorem, asked for changes to the credit and wording, and showed that lengths 61 and 63 also needed a proof. On our other machine a second AI referee (also Claude) read the induction and found it sound, and the Lean files were rebuilt and pass. **No human expert has reviewed it.**

**Theorem.** For every positive odd $`v,s`$ with $`v\le s\le2v-1`$,
```math
T(2,v;2,s;6)=\left\lfloor\frac{s(v-1)}4\right\rfloor
\quad\text{unless }(v,s)=(5,7),\quad T(2,5;2,7;6)=6.
```
Here $`T`$ is the largest size of a binary code of minimum Hamming distance at least six with exactly two ones in each of two coordinate parts, of lengths $`v`$ and $`s`$.

**Status.** The general theorem has a computer-assisted paper proof. Lean checks 638 of the finite cases and the upper bound for every odd $`v`$, but not the induction to all lengths.

## What was known

Xin Wang, Hengjia Wei, Chong Shangguan and Gennian Ge, [*New bounds and constructions for multiply constant-weight codes*, arXiv:1512.08220v1, Theorem 6.13, p. 15](https://arxiv.org/pdf/1512.08220v1#page=15), state (formula transcribed)

> Theorem 6.13: Let $`n_1,n_2`$ be two odd integers with $`0<n_1\le n_2\le 2n_1-1`$. Then $`T(2,n_1;2,n_2;6)=\lfloor n_2(n_1-1)/4\rfloor`$, except for $`(n_1,n_2)=(5,7)`$, and except possibly for $`n_1\in\{23,27,31,35,39,45,47,53,55,57,59,65,67,165,175,191\}`$.

The theorem above removes the "except possibly" clause. The real exception stays. Most of the range, the upper bound and the main construction methods are theirs. Bailey and Burgess ([arXiv:1107.4120](https://arxiv.org/pdf/1107.4120#page=28), §5.4) had asked the same question as a packing problem, and Chee and co-authors ([arXiv:1411.2513](https://arxiv.org/pdf/1411.2513)) left the odd range open. The bound $`T(2,5;2,7;6)\le6`$ is due to Agrell, Vardy and Zeger.

## Three gaps in the preprint

These concern **arXiv version 1 only**. We could not get the journal version ([IEEE Trans. Inform. Theory 62 (2016) 6315–6327](https://doi.org/10.1109/TIT.2016.2609389)), which may already fix them. None of them makes the stated theorem false.

1. **165 looks like a misprint for 167.** Lemma 6.12 of the preprint covers 165. No lemma covers 167.
2. **61 and 63 are not proved there.** Lemma 6.8 at $`2t+1=31`$ needs a design on 31 points with blocks of sizes 5, 7 and 9. Theorem 2.6 of the same paper lists 31 among its exceptions, and [the referee report](audit-opus/AUDIT.md) proves that no such design exists.
3. **One table is under the wrong heading.** The list for $`a=8`$ in [Lemma 8.12](https://arxiv.org/pdf/1512.08220v1#page=30) has 128 words where 136 are needed. It is a correct list for $`a=7`$. We supply a new list for $`a=8`$.

So the first lengths that needed settling were 23, 27, 31, 35, 39, 45, 47, 53, 55, 57, 59, 61, 63, 65, 67, 167, 175 and 191. Some of this is easy. The values 167, 175 and 191 follow quickly from the paper's own ingredients (group sizes $`16^5\,3`$, $`16^5\,7`$ and $`16^5\,8\,7`$). The equal-length cases $`s=v`$ for 45, 53, 57 and 65 follow from known designs.

## The finite cases

| First length | Second lengths, step 2 | Codes | Words across row |
|---:|:---|---:|---:|
|23|23–45|12|2,238|
|27|27–53|14|3,633|
|31|31–61|16|5,512|
|35|35–69|18|7,947|
|39|39–77|20|11,010|
|45|45–89|23|16,951|
|47|47–93|24|19,308|
|53|53–105|27|27,729|
|55|55–109|28|30,982|
|57|57–113|29|34,510|
|59|59–117|30|38,265|
|61|61–121|31|42,315|
|63|63–125|32|46,608|
|65|65–129|33|51,216|
|67|67–133|34|56,083|
|165|165–329|83|840,541|
|175|175–349|88|1,002,892|
|191|191–381|96|1,304,112|
|**Total, checked in Lean**||**638**|**3,541,852**|
|167 (Python only)|167–333|84|871,458|

## How it is proved

**Lean 4.33.1** checks two theorems. `theorem_6_13_rows` gives the exact value for the 18 first lengths above, all but 167. `odd_upper` gives the upper bound for every odd first length. Both use only `propext`, `Classical.choice` and `Quot.sound`. [lean/faithfulness.md](lean/faithfulness.md) explains how the Lean statements match the words.

**All lengths.** [proof.md](proof.md) gives the induction. It starts from 818 finite cases with first length at most 79, the exceptional case and 51 small frames, all checked by program. The induction is not in Lean. It covers 167, and `row167.py` also builds and checks all 84 codes for that length.

For the upper bound, the words through a fixed second coordinate use disjoint pairs in the first part, and summing counts each word twice. For the construction, frames on the blocks of a design cover the pairs between groups. Smaller codes fill the groups and share one new coordinate in each part, relabelled so that those two never occur together. At most one group loses half a word to rounding.

## Reproduce

Python 3 and Bash are enough, with no solver and no network.

```sh
bash verify
```

This checks the compact data, expands and checks the 638 codes, tries deliberate corruptions, builds row 167, rebuilds the three largest printed rows a second way, and exercises the recursive program. The transcript is [verification.log](verification.log). To print one code, run for example `python3 family.py 191 381`. Each line gives two positions in the first part and two in the second, counted from zero.

For Lean, run `bash build` in the `lean` folder, with a built [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) checkout in the environment variable `FC`. It rebuilds every module, prints the axioms and confirms that a corrupted witness is rejected. The transcript is [lean/replay.log](lean/replay.log). More detail is in [REPRODUCE.md](REPRODUCE.md).

## Prior work

We searched on 22 December 2026 and found no earlier claim to the whole theorem. Parts were known, as credited above: length 165 in full, the other large lengths by short arguments, and the four equal-length cases. The journal version is unread, and citation indexes and repository searches are never complete.
