# Thejitha–Fathima Conjecture 7.1 is true

> **Trust and prior work.** All nine congruences are kernel-checked in Lean 4 (`OC.conjecture71`, standard axioms only) for the generating function (1.2) of the paper; the link from the combinatorial definition to (1.2) is the paper's own derivation, independently confirmed by direct enumeration for n ≤ 11. Two independent automated referee audits ([audit-opus](audit-opus/AUDIT.md), [audit-astra](audit-astra/AUDIT.md)) both return SOUND. The three rows with k = 5 follow quickly from earlier results on overpartition tuples (see [PRIOR_WORK.md](PRIOR_WORK.md)); no prior proof of the full list was found.


**Verdict. All nine congruences are proved for every $n\ge0$.** The same proof gives $25n+15$ in the first group and $25n+5$ in the second.

## Exact statement settled

M. P. Thejitha and S. N. Fathima, *Overcolored Partition $k$-tuples Restricted by Parity of the Parts*, [arXiv:2609.03926v4, 15 November 2026, p. 29](https://arxiv.org/pdf/2609.03926v4#page=29). Transcribed from the rendered page with the original wording, punctuation, tuple order and notation.

> **Conjecture 7.1.** *For all $n\geq 0$ and*
>
> 1. *for $(r,s,k)\in\{(5,2,2),(4,4,5),(1,2,2),(3,1,6),(4,1,5)\}$,*
>
>    $$\bar b_{r,s}^k(25n+10)\equiv 0\pmod{5}.$$
>
> 2. *for $(r,s,k)\in\{(5,3,2),(4,5,5),(1,3,2),(4,1,9)\}$,*
>
>    $$\bar b_{r,s}^k(25n+20)\equiv 0\pmod{5}.$$

**Prior work (audited 19 December 2026).**

By [equation (1.2)](https://arxiv.org/pdf/2609.03926v4#page=3) modulo 5, the k = 5 series reduces to the k = 1 series at q⁵. [Keister, Sellers and Vary, Theorem 6](https://math.colgate.edu/~integers/j17/j17.pdf#page=3) gives (4,4,5) at 25n+10 and, after doubling residues, (4,5,5) at 25n+20. [Thejitha and Fathima, Theorem 1.15](https://arxiv.org/pdf/2609.03926v4#page=6) gives (4,1,5) at 25n+10. These deductions also give 25n+15 for the two cases at 25n+10 and 25n+5 for the case at 25n+20. The [companion preprint](https://arxiv.org/pdf/2609.32614v1#page=13) proposed all nine and was [withdrawn on 15 November 2026](https://arxiv.org/abs/2609.32614).

The audit found no earlier proof for the other six tuples. We prove (5,2,2), (1,2,2) and (3,1,6) at 25n+10 and (5,3,2), (1,3,2) and (4,1,9) at 25n+20, together with their companion progressions.

## Proof and trust level

[proof.md](proof.md) gives a self-contained formal power series proof starting from [equation (1.2)](https://arxiv.org/pdf/2609.03926v4#page=3). In characteristic five, $F-D^4F=(U_5F)^5$ for $D=q\,d/dq$. A theta duplication identity gives polynomial rules for differentiating the series. For each tuple we compute the extraction and prove $D^3(U_5F)=\pm D(U_5F)$, forcing the claimed coefficient classes to vanish. The proof needs only polynomial identities of degrees at most 12 and 10 in its two finite tests. There is no extrapolation from a prefix of the partition sequence.

**Kernel-checked from (1.2).** [Main.lean](lean/Main.lean) proves `OC.conjecture71` and `OC.reflected` for integer coefficients, with exactly `propext`, `Classical.choice` and `Quot.sound` reported for both. Lean proves the product identity, duplication, differentiation, polynomial calculations, reduction modulo 5 and all coefficient extractions. The [definition map](lean/faithfulness.md) explains the scope. The identification of (1.2) with the combinatorial count is also justified in the paper proof. Lean uses the authors' series definition and does not formalize a second model enumerating the partitions.

## Reproduction

Run from the project root. Both Python verifiers are standalone and require only Python 3 with its standard library. Each also accepts a certificate path as its single argument.

```sh
python3 check.py certificates/rows.csv
python3 paper_check.py certificates/rows.csv
python3 mutate.py
FC=~/lean/formal-conjectures ./lean/check.sh
```

* [check.py](check.py) differentiates in two variables and reduces by the invariant. [paper_check.py](paper_check.py) verifies the one-variable equalities (8) by integer convolution. Each checks the full ordered tuple lists, shifts and both offsets against [rows.csv](certificates/rows.csv). Both reported `PASS all nine tuples`.
* [mutate.py](mutate.py) runs both checkers on the original and on separate corrupted copies. Each rejected 29 corruptions, comprising a changed constant coefficient, sign and shift in each row, one deletion and one duplication. The script checks the rejection reason for each mathematical mutation.
* [lean/check.sh](lean/check.sh) uses Linux, Bash, Python 3, `taskset`, Lean 4.33.1 and the prebuilt Mathlib packages in `FC`. It rebuilds all eight local modules under `lean/.build/`, checks the two axiom reports and expects a separate corrupted copy of row 1 to fail. This passed, including the negative control. It writes nothing to `FC`.
* Optional reconstruction of the guesses is `python3 search.py | diff -u certificates/rows.csv -`. This gave no differences. The verifiers and Lean proofs use no code from that search. No scout computations are assumed.

## Prior work and limitations

[PRIOR_WORK.md](PRIOR_WORK.md) records the 19 December 2026 recheck, including citations and search limitations. The latest [arXiv history](https://arxiv.org/abs/2609.03926) showed v4. I found no prior proof of the full list. Three cases with $k=5$ are quick consequences of Frobenius and earlier results of [Keister, Sellers and Vary, Theorem 6](https://math.colgate.edu/~integers/j17/j17.pdf#page=3) and [Thejitha and Fathima, Theorem 1.15](https://arxiv.org/pdf/2609.03926v4#page=6). The [withdrawn companion](https://arxiv.org/abs/2609.32614) had a longer conjectural list in v1. There is no claim of priority or of settling additional problems in that preprint.

I know of no remaining mathematical gap for the quoted statement. As with any formalization, the transcription of the statement and the choice of definition remain open to human inspection.

