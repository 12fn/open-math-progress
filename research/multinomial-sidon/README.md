# Multinomial Sidon numbers after order 16


**Standalone repository with a draft paper:** [12fn/multinomial-sidon](https://github.com/12fn/multinomial-sidon).
> **Trust.** Computer-assisted (exhaustive search with certificates). The four witness Sidon sets were checked independently, and an independent automated referee ([audit-astra](audit-astra/AUDIT.md), SOUND) **reproduced s(17), s(18) and s(19) with its own exact search from scratch**. For **s(20)** the upper bound rests on the supplied search, confirmed by replay and by a second implementation of the certificate check; a fully independent search at n = 20 was not completed. Lean verifies the lower bounds and the search principle, not the numerical upper bounds. No human has checked the argument line by line.


Felix Huber, [*Large Sidon Subsets and Pair-Sum Multiplicities of Distinct Multinomial Coefficients*, arXiv:2608.02667v2, §14.4, p. 22](https://arxiv.org/pdf/2608.02667v2#page=22), asks

> **Question 14.3.** Determine $s(17)$ and compute further exact values.

Here $s(n)$ is the largest size of a Sidon subset among the **distinct** values $n!/\prod p_i!$ for partitions of $n$. Pairs are unordered and may have equal summands.

## Verdict

**Exact.** The four consecutive values are
```math
\boxed{s(17)=96,\qquad s(18)=119,\qquad s(19)=134,\qquad s(20)=160.}
```
Each row has an attaining Sidon set and a checked exclusion of a set one element larger. No assertion is made for orders above 20.

| $n$ | $\lvert\mathcal M_n\rvert$ | Lower bound | Upper bound | Certificates |
|---:|---:|---:|---:|:---|
| 17 | 193 | 96 | 96 | [witness](certs/17.txt) · [prefix bounds](certs/17.ub) |
| 18 | 243 | 119 | 119 | [witness](certs/18.txt) · [prefix bounds](certs/18.ub) |
| 19 | 296 | 134 | 134 | [witness](certs/19.txt) · [prefix bounds](certs/19.ub) |
| 20 | 366 | 160 | 160 | [witness](certs/20.txt) · [prefix bounds](certs/20.ub) |

**Prior work (audited 19 December 2026).**

[Devin Liu, 11 December 2026](https://zenodo.org/records/25098600) gave a [96-element witness](https://zenodo.org/api/records/25098600/files/a398429-n17-k96.txt/content) at order 17 and [left optimality open](https://zenodo.org/api/records/25098600/files/note.pdf/content). The [OEIS A398429](https://oeis.org/A398429) extension rule then gives lower bounds 97, 98 and 99 at orders 18–20. Our contribution is to exclude 97 at order 17 and determine the exact values 119, 134 and 160 at orders 18–20.

Huber reports exact values through 16 and a size-89 witness at 17 in [§14.1, p. 21](https://arxiv.org/pdf/2608.02667v2#page=21). The [prior-work check](PRIOR.md) found no earlier proof of optimality at 17. [OEIS A398429](https://oeis.org/A398429/internal) still ended at 16. Priority is unproved.

## Proof and trust level

This is a **computer-assisted proof by exhaustive enumeration**. See [proof.md](proof.md) for the induction, certificate format, and correctness argument for the bit operations. The small upper certificates encode prefix inequalities. The verifier must still do significant work. It tries to falsify each inequality, using only smaller-cardinality inequalities as pruning rules. A larger Sidon set would give a surviving path. For 20, some prefix bounds were deliberately loosened to redistribute work across the tree. No claim of exactness at individual prefixes is needed.

The lower checker reconstructs the universe by ordered compositions. The upper checker reconstructs it by part sizes and tests repeated positive differences. They are standalone and use no code or generated collision data from the sum-based search. The result relies on their correctness and the usual compiler, runtime and hardware assumptions. No SAT or optimization solver is trusted.

Lean verifies the **unconditional lower bounds** and the equivalence of the sum and difference definitions. It also verifies the upper search principle, coverage by the actual lists, list order and threshold endpoints. The numerical upper and exact theorems in Lean are conditional on the finite exclusion tests. The C++ computation discharges the mathematical tests outside Lean. There is no kernel proof of the large exhaustive runs or of the implementation of the C++ checker. Details are in [lean/faithfulness.md](lean/faithfulness.md).

## Reproduction

From this directory, use Bash, Python 3.8 or later and GNU C++ with C++17 support. For the simplest serial replay run

~~~sh
bash verify.sh
~~~

The script builds the verifier in a temporary subdirectory, runs the witness, data and mutation checks, then checks all four upper bounds. Approximate serial CPU times on this AArch64 machine were 3 seconds, 28 seconds, 25 minutes and 68 minutes in order. Times depend on hardware and compiler. For up to four workers, use `bash verify.sh 4`. This optional driver checks the same implications concurrently and requires every one to pass. The [full four-worker run](logs/verify.txt) passed in 27 minutes 54 seconds.

To replay one row use the following commands, substituting the order and claimed sizes from the table.

~~~sh
export TMPDIR="$PWD"
g++ -std=c++17 -O3 check_upper.cpp -o check_upper
g++ -std=c++17 -O3 check_tables.cpp -o check_tables
python3 check_lower.py 17 96 certs/17.txt
./check_upper 17 96 certs/17.ub
python3 check_data.py certs/instances.txt
./check_tables
python3 mutate.py ./check_upper ./check_tables
~~~

The last three commands cover all orders. The data audit independently reconstructs the numbers of values, active vertices and inclusion-minimal supports. A separate audit decodes every filter in the C++ checker, checks each byte lookup and compares all the forbidden patterns with a direct enumeration by sums. The mutation tests corrupt a byte lookup, change the support count, introduce a duplicate, force a collision among legal distinct values, and move an upper-certificate jump one position too late without changing the final number. They require rejection for the intended reason.

The optional Lean rerun uses the existing Lean 4.33.1 and Mathlib installation. The first command checks that the Lean inputs agree with the certificates. The second rebuilds the proofs and prints the axiom dependencies. Only `propext`, `Classical.choice` and `Quot.sound` occur in the [Lean output](logs/lean.txt).

~~~sh
bash lean/compare.sh
FC="$HOME/lean/formal-conjectures" bash lean/check.sh
~~~

[Discovery instructions](search/README.md) and [work log](NOTES.md) are provided separately. Discovery is unnecessary for replay.
