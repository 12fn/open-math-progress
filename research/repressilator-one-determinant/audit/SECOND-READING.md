# The second reading, in short

On 23 December 2026 a second AI session of the same model family, on our other machine, read the texts as a hostile referee. It wrote its own programs before it opened ours. This is a summary made when the page was built. The full report and its programs are not published here.

**Verdict.** The proofs in [proof.md](../proof.md): sound, nothing to correct. The proofs in [extension.md](../extension.md): sound, with corrections to wording and to one program. No step fails.

## What it checked

* By hand: every proof in both files, with Lemma B for any degree, the realisation of every pair (rates, $`K`$) by a ring, and both corollaries.
* Formula (1) as an exact identity in 128 cases, $`n=2,\ldots,9`$.
* The number of unstable roots and the exact set where the test errs, by exact Sturm counts in 288 cases. For $`n=3`$ the test was never wrong, as it must be.
* All ten determinants of the five-gene example, and all printed integers and sign words of Proposition C.
* Lemma B carried on, one rate at a time, to $`n=13`$.
* That the odd set of determinants decides, in 328 exact cases with $`n=3,5,7,9`$.
* The Lean file for five genes, by reading. It was not compiled there.
* Planted errors in `check.py`: all seven were caught. Planted errors in the old `second_check.py`: two of three were real errors, and both went unnoticed.

## What was corrected on this page

* `second_check.py` and `ext4.py` printed the sign words of Proposition C without testing them. Both now assert the words and the number of unstable roots. Hill coefficient 7 in place of 10, and $`K`$ without the factor $`b`$ of the fast rate, are now caught in both programs.
* Proposition A says how "slightly above" depends on the rates, that the result holds for each fixed rate vector, and why the remaining roots are on the left.
* The definition of "decides" explains why other sign rules do not help.
* Lemma B is stated for every degree. In Proposition C the order in which the fast rates are chosen is given.
* The case of five genes is stated.
* A wrong label in the output of `second_check.py` is corrected.

## What it added

Proposition D in extension.md, and the shorter route to formula (1) by a resultant, which is the remark in section 3 of proof.md.

## What it did not check

The quotations from the source paper and the statements about other papers; the Lean compilation; prior work; whether $`D_{2n-7}`$ can be dropped for $`n\ge9`$; sets that mix odd and even indices.
