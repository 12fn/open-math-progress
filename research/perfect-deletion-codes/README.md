# Perfect deletion codes with two surviving symbols

> **Checking status (22 December 2026):** explicit codes checked by two programs and in Lean; the general theorems are paper proofs. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the main results but one wrong word in a printed table of the proof (the machine-checked copy was right), now corrected, and asked for smaller wording changes. A second AI referee on our other machine then rebuilt the claims with independent programs and found no mathematical error; its wording corrections are applied. `exclude.cpp` has positive controls at four to six letters only; separate programs confirmed the exclusions at seven and eight. **No human expert has reviewed it.**

**Verdict. Both missing codes exist.** This completes the length-four spectrum for every alphabet size, using the published results below. At length five we obtain an exact formula for every sufficiently large alphabet, complete small spectra through nine, and explicit infinite families. There is no claimed numerical threshold for the eventual formula.

## Length four

Hengjia Wei and Gennian Ge, [*Spectrum of sizes for perfect 2-deletion-correcting codes of length 4*, Des. Codes Cryptogr. 74 (2015), 127–151](https://doi.org/10.1007/s10623-013-9848-x), end the abstract with the following words, with mathematical typography restored.

> “leaving the existence of $(4, 2)_{19}$-DCC of size 62 and $(4, 2)_{34}$-DCC of size 196 in doubt.”

The [paper's §1 and Theorem 1.4](https://www.academia.edu/101470011/Spectrum_of_sizes_for_perfect_2_deletion_correcting_codes_of_length_4) specify perfection and confirm that these were the only two undetermined memberships. The associated [arXiv paper](https://arxiv.org/abs/1008.1343) is the earlier Chee–Ge–Ling article.

Write $S_n(q)$ for the set of sizes of perfect length-$`n`$ codes on $q$ letters correcting $n-2$ deletions. For each word take the **set** of ordered pairs occurring at increasing positions. All $q^2$ ordered pairs, equal-letter pairs included, must belong to exactly one word's set. Multiple embeddings in that word count once.

The two lists are in **cert/4-19-62** and **cert/4-34-196**. Two separate programs and Lean checked them, with the following results.

| Alphabet | Words | Pairs covered exactly once | Numbers of words by descendant-set size |
|---|---:|---:|---|
|19|62|361|11 of size 5 and 51 of size 6|
|34|196|1156|1 of size 3, 17 of size 5 and 178 of size 6|

Define the usual bounds
```math
L_n(q)=\left\lceil\frac qn\left\lceil\frac{2q}{n-1}\right\rceil\right\rceil,
\qquad
U_n(q)=q+\left\lfloor\frac qn\left\lfloor\frac{2(q-1)}{n-1}\right\rfloor\right\rfloor .
```
All intervals below contain integers only. For every positive $q$ the completed classification is
```math
S_4(q)=
\begin{cases}
[4,6] & q=4,\\
\{6\}\cup[8,10] & q=6,\\
[15,19] & q=9,\\
[L_4(q),U_4(q)] & \text{otherwise}.
\end{cases}
```
In particular the two completed intervals are $[62,76]$ and $[196,221]$. At nine letters the row rests on Wei and Ge alone. We read their paper only through the linked copy.

**Credit.** Bours gave the upper bound. [Chee, Ge and Ling](https://arxiv.org/pdf/1008.1343) gave the lower bound, the group-filling construction, the two exceptional spectra at 4 and 6, and the interval outside those and 19 possible exceptions. Wei and Ge determined the remaining cases including 9, apart from the two minima just verified. The two lists came from an earlier automated search in this project. The 34-letter list incorporates Chee–Ge–Ling's ten-point construction. The only new length-four inputs are the two witnesses.

## Length five

Let $[P]$ equal one when $P$ holds and zero otherwise. Put
```math
A(q)=L_5(q)+[q\bmod10\in\{4,6\}],\qquad
B(q)=U_5(q)-[q\bmod10\in\{7,9\}].
```
Then $`S_5(q)\subseteq[A(q),B(q)]`$ for every positive $`q`$, with **equality for all sufficiently large $`q`$**. Equality also holds explicitly for every $`45\cdot5^a7^b9^c`$ with $`a,b,c`$ nonnegative integers. The proof gives a universal obstruction to the original lower bound in residues 4 and 6. For the eventual construction, small collections first cover all loops. A degree correction and [Barber, Kühn, Lo and Osthus, Theorem 1.2](https://arxiv.org/pdf/1410.5750#page=2) then allow the remaining pairs to be covered by ordinary five-letter words.

| $q$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|
| $S_5(q)$ | $`\{1\}`$ | $[1,2]$ | $[2,3]$ | $[3,4]$ | $[4,7]$ | $[5,8]$ | $[7,10]$ | $[8,12]$ | $[9,15]$ |

For every positive power $q$ of five the proved interval includes every size from $q(q+3)/10$ through $q(q+9)/10$. Examples include 70–85 at 25 and 1600–1675 at 125. At 45 the exact spectrum is 207–243.

[Wang](https://doi.org/10.1007/s10623-008-9212-8), as reported in [Chee–Ge–Ling Theorem 2.3](https://arxiv.org/pdf/1008.1343#page=3), already gives the maximum constructions except for five possible orders in the cited statement. The maxima at 5, 6 and all powers of five are old. [Mahmoodi](https://ndl.iitkgp.ac.in/re_document/springer_link/1234_Springer_10623/1264) previously settled existence of some perfect code for every alphabet size. Bours also has codes of size 7, 8 and 12 on seven, eight and nine letters. The two explicit families follow from published group divisible designs once the small codes in the table are known, so the new input there is the table.

**Limits.** We do not classify every intermediate order. At ten symbols size ten is impossible by a separate argument, so the eventual formula cannot simply be started at nine. The explicit power-of-five construction alone does not determine the minimum. We found no matching completion or general spectrum theorem, but some full texts were closed. **PRIOR_WORK.md** has the details.

## Trust and reproduction

The companion proof gives the full mathematical arguments, including the exhaustive search reduction. **High confidence** in the finite existence results. Two independent methods check the large lists, including Lean kernel proofs. The negative exhaustions rely on a short deterministic C++ verifier. The infinite results are paper proofs. The length-four classification depends on the earlier published theorems and the eventual length-five proof uses the cited graph theorem. These literature inputs have not been formally re-proved.

From the unpacked project root run the following command. It runs all mathematical checks serially and stops on error.

```sh
sh reproduce.sh
```

Use Python 3, GNU C++17, Lean 4.33.1 and a formal-conjectures checkout selected by the environment variable FC. The Lean modules use only the standard library. To run just the independent finite verification, including the mutation tests, use `sh run.sh`. No search program, network access or external solver is required for the mathematical checks.

* The finite run checks both length-four lists, all 31 length-five witnesses, both cyclic group designs, both partial codes and the degree correction. It expands all stated sample intervals at 25, 45 and 125. It exhausts the five small exclusions, checks the ten-point obstruction and tests corrupted inputs and altered verdicts.
* The Lean run checks the certificate transcription, proves the descendant and partition interpretation, checks all 33 codes and the additional pair collections with `decide +kernel`, and proves the classification conditional on the inherited result. It also checks a mutation of each large list. Printed dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`.
* Lean does not formalize the general graph arguments, the exhaustive negative computations or the published proofs. The companion faithfulness note maps the formal statements to the paper.
