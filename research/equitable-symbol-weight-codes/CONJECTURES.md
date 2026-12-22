# Two patterns we expect but cannot prove

Both statements below are **unproved**. The evidence is the published existence theorem, taken as stated, and the finite checks in this folder.

## 1. Block size five with distinct blocks

For every integer $`m\ge5`$, there exists a $`\mathrm{GBTD}_4(5,m)`$ with all cells distinct as sets of points. Without the word "distinct" this is proved here.

**Evidence.** Theorem 3.5(iv) of Chee, Kiah, Ling and Wang gives sizes 5–18, 30, 42, 46, 48–50, 54–57 and everything from 62. We have not checked whether those designs have distinct blocks. Our own checks cover 5, 20, 21, 25, 26, 31–41, 43–45, 47, 51–53 and 58–61. Each of these has exactly $`m(5m-1)`$ distinct blocks, every pair meets four times, and only the two allowed row frequencies occur. The sizes fall in every residue class modulo five and come from several unrelated constructions.

The seven sizes left open are 19, 22, 23, 24, 27, 28 and 29. At each we have an optimal code with the right row and pair counts, but the array repeats blocks. So the parameters and the row condition alone are no obstacle. At 19 there is also an arrangement with distinct blocks that passes every pair test. In it exactly 114 point-row counts are too large, each by one.

To repeat the checks, run from this folder:

```sh
python3 check.py cert/D*.txt
python3 check.py cert/C19.txt cert/C22.txt cert/C23.txt cert/C24.txt cert/C27.txt cert/C28.txt cert/C29.txt
python3 partial19.py
python3 obstruction.py
bash verify19.sh
```

**Why the present methods stop.**

* The field construction for block size five needs $`m-1`$ to be a multiple of five, which fails at all seven sizes.
* The frame with 25 extra points needs at least 25 ordinary rows, so $`m\ge30`$. A version with three extra rows would need a resolvable (15, 5, 4) design, and none exists.
* The construction with one extra row works at all seven sizes but always repeats at least one block. No choice of its four offsets changes that.
* At 19, the first 76 columns of the arrangement have exactly 221 completions under the symmetry described in [the proof](proof.md). All of them fail on a single row, even when the choices in different columns are independent. Reordering the last 18 columns cannot repair it.

## 2. The frame with 25 extra points at every size

For every integer $`t\ge27`$ there is an abelian group $`X`$ of order $`t`$, with starter blocks and an assignment of ordinary and special rows, that satisfies the frame criterion in [the proof](proof.md), where the extra offsets come from one of the three affine-plane recipes given there. This concerns one construction, so in its range it is stronger than existence.

**Evidence.** It holds for $`t`$ equal to 27–36, 38–40, 42, 46–48 and 53–55. The first ten are consecutive. The list has odd and even orders, primes and composites, and every residue modulo five. At 27 and 39 the group is a product, and at the others it is cyclic. Every case was checked on the full array.

```sh
python3 inputs.py
python3 partial.py
python3 check.py cert/D{32,33,34,35,36,37,38,39,40,41,43,44,45,47,51,52,53,58,59,60}.txt
```

The third command uses Bash brace expansion. No size between 27 and 55 outside the list has been decided, and this statement is less certain than the first.

**What a proof would need.** The differences in the starter blocks must match exact counts, and the rows must then be assigned by a permutation. The offset recipes separate the two conditions but do not show that both can be met together. There is also no uniform argument that the extra blocks stay distinct. At 48 a natural assignment gives 240 points one row count that is too large by one (`near53.txt`), while a different one with the same starter blocks works.
