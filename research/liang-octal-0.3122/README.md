# Liang 0.3122, Conjecture 4.1 (v2)

> **Prior work: this conjecture was already settled.** Salem Levinstein, [*Resolution of Liang's Conjecture 4.1 on the Misère Octal Game 0.3122*](https://zenodo.org/records/24568033), Theorem 2 (Zenodo, 26 November 2026), proves the same statement. We found it only after completing our own proof. What follows is an **independent proof and Lean 4 kernel check**, published as a confirmation; full credit for the result goes to Levinstein. Details: [prior-work.md](prior-work.md).


**True for every $`x,y\ge3`$. Already settled by Salem Levinstein.** This package gives an independent proof and a Lean 4 kernel verification. The [prior paper, Theorem 2, p. 1](https://zenodo.org/records/24568033/files/paper.pdf#page=1) states exactly the restricted result. Its [26 November 2026 deposit](https://doi.org/10.5281/zenodo.24568033) predates [Liang's v2 of 30 November](https://arxiv.org/abs/2611.29198). I found it through the citation search after verifying the result here. No priority claim is made.

## Exact statement

Kai Liang, *Quaternary games with infinite misère quotients*, [arXiv:2611.29198v2, p. 8](https://arxiv.org/pdf/2611.29198v2#page=8), with line breaks and mathematical typography normalized.

> **Conjecture 4.1.** In 0.3122, for all $x,y\ge3$, the slice $o(2,2,x,y)$ depends only on $`(x\bmod 7,\ y\bmod 7,\ [\,|x-y|\le4\,])`$, a table of $7\times7\times2=98$ values.

[proof.md](proof.md) starts with the two complete tables. All 98 ordered keys occur and 26 give P. The only keys whose outcome changes with the distance flag have both residues in $`\{0,4\}`$. For these, equality of residues gives P near the diagonal and inequality gives P outside the band.

The [v1 counterexample on Is it solved?](https://isitsolved.com/journal/2611.00140/a-positive-heap-counterexample-to-the-98-type-rule-for) uses $(7,2)$ and $(14,2)$. Our checks also give N and P, respectively. This shows why the common lower bound 3 is sharp. See [prior-work.md](prior-work.md) for the citation trail, other sources and search limits.

## Proof and trust level

* The [paper proof](proof.md) and [certificate](certificate.txt) give a finite calculation and an unbounded argument. For each of the nine fixed pairs in $`\{0,1,2\}^2`$, fold the minimum starting at 13 and the gap starting at 6, both with period 7. These smaller cutoffs replace the scout's proposed 16. Check $`0\le m<24`$, $`0\le d<17`$ in both orders. Outside that rectangle a translation preserves the candidate at the parent and every corresponding option. This proves the recurrence everywhere. Uniqueness by token-count induction identifies the candidate with the actual outcome.
* [check.py](check.py) is a standalone Python verifier. It decodes the octal digits on labelled slots and checks local equations without calling [generate.py](generate.py), which uses memoized recursion on unordered multisets. [mutate.py](mutate.py) checks acceptance of the original and rejection of nine single-bit mask changes, fourteen individual matrix changes and a truncation.
* [lean/Liang.lean](lean/Liang.lean) defines the game directly by well-founded recursion. `Liang.table_rule`, `Liang.conjecture_4_1` and `Liang.sharpness` all passed. Each reports precisely `propext`, `Classical.choice` and `Quot.sound`. The large computation uses `decide +kernel`. [lean/check.py](lean/check.py) also confirms that corrupting either the empty-position bit or a near-table bit makes the finite theorem fail. See [lean/faithfulness.md](lean/faithfulness.md) for the correspondence to Liang's definitions.

**Scope and gaps.** Complete for the quoted conjecture. The machine proof relies on the Lean kernel and the stated interpretation of the rules, with no Python or external search result as a premise. It uses the toolchain of the specified Mathlib checkout and needs only `Std`. No proof of another slice conjecture is assumed. I did not run Levinstein's external code. Screening for other prior work is necessarily incomplete.

## Reproduction

Run from this directory with Python 3 (tested on 3.12), Elan, the installed Lean 4.33.1 toolchain and the supplied checkout. No downloads or third-party Python packages are required. The full run passed.

~~~sh
FC=~/lean/formal-conjectures python3 verify.py
~~~

This runs the checks below, compares the regenerated data byte for byte and checks the copies in the paper and Lean source. The parts can also be run separately.

~~~sh
python3 -O check.py certificate.txt
python3 mutate.py
python3 generate.py | cmp - certificate.txt
export FC=~/lean/formal-conjectures
python3 lean/check.py
~~~

For a direct Lean replay without the Python harness use

~~~sh
export FC=~/lean/formal-conjectures
lean +"$(cat "$FC/lean-toolchain")" -j 3 -M 8192 lean/Liang.lean
~~~

The data format is nine 65-digit hexadecimal masks in order $3a+b$, followed by the seven near rows and seven far rows in residue order. [NOTES.md](NOTES.md) records the work.
