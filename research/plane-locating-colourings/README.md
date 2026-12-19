# Bounds on locating colourings of field planes

**Verdict — solved in the stated range.** Araujo-Pardo, Cordero-Michel, González-Moreno and Hernando, *Locating and neighbor-locating chromatic numbers of Moore cages of girth 5 and 6*, [arXiv:2612.25442v1, §5, p. 17](https://arxiv.org/pdf/2612.25442v1#page=17), ask

> 2. Improve the bounds for both parameters when $q \ge 6$.

I use their field-plane graph $G_q$ on p. 7. Table 5 and §4.3 give the $2q$ benchmark. The displayed range in Theorem 16 on p. 17 reads $q\le3$, inconsistent with that discussion.

For **every prime power $q\ge7$** the result is
$$\chi_L(G_q)\le\chi_{NL}(G_q)\le q.$$
At $q=7$ both equal **7**. For $q\ge23$ the upper bound improves to $\lfloor(q+1)/2\rfloor$. Order 6 is outside the field orders. A separate observation (not a claim of the source): a bound of $q+1$ would fail at orders 2, 3 and 4. It holds at 5.

For **arbitrary finite projective planes** put $n=q^2+q+1$ and $L=\log_2 n$. Every locating $k$-colouring satisfies $n\le 2^{k-2}+64kq$. For all orders $q\ge2^{40}$ (a threshold from [the Astra audit](audit-astra/AUDIT.md); the $(2+o(1))\log_2 q$ statement below does not depend on it),
$$
 L+2-O((\log q)/q)\le \chi_L(G)\le \chi_{NL}(G)
 \le \lceil L\rceil+4\lceil\sqrt{L/2}\rceil+9 .
$$
In particular both parameters are $(2+o(1))\log_2 q$. The same leading term follows for partition dimension, answering [Blázsik and Nagy, Problem 4.2](https://arxiv.org/pdf/1611.09637#page=9).

**Prior work (audited 19 December 2026).**

[Blázsik and Nagy](https://arxiv.org/pdf/1611.09637v1#page=2) (2016) gave leading constants 2 and 4 for the lower and upper partition-dimension bounds. Splitting each class into points and lines yields χNL ≤ 2 pd, hence an upper bound of (8+o(1)) log₂ q and eventually ≤ q. This is a deduction from their theorem. [Araujo-Pardo and Hernando](https://upcommons.upc.edu/server/api/core/bitstreams/0e431109-42de-4cb9-84af-e30256e27e50/content) gave 2q+1 for prime q. [TrureTuring](https://github.com/the-omega-institute/trureturing/issues/45516) (18 December 2026) reported both values 6 at orders 4 and 5. A [19 December project](https://github.com/the-omega-institute/trureturing/issues/45806) reports a weaker bound of 4 + 32⌈log₂(q+1)⌉ for q ≥ 256 with formal work pending.

Our contribution for field planes is the bound q for every prime power q ≥ 7, equality at 7 and the bound ⌊(q+1)/2⌋ from 23. For arbitrary planes we obtain the sharp upper constant 2 for both colouring parameters and partition dimension.

[Proof and certificate specifications](proof.md) · [Prior-work audit](PRIOR.md) · [Lean faithfulness](lean/faithfulness.md) · [Research notes](NOTES.md)

## What makes the bounds work

For the uniform construction, independent bits on selected lines in a pencil separate all lines outside the pencil. Short binary labels handle the pencil itself. The dual construction supplies the other half of a proper colouring. The finite certificates cover every remaining field order. A second construction pairs two pencils and allows repeated binary words.

For the sharp asymptotic bound, each bit uses both a point and an incident line as the basis for one mixed colour. The tests distinguish vertices already assigned that colour. For the rest, the tests need only keep each group of equal words small, since each such group can use the same few extra colours. In the opposite direction a colour used many times must occur in most opposite neighbourhoods. Counting distinct sets with those forced entries sharpens the lower bound. At small orders we also count the total sizes of the sets, with a weighted version in §6.

## Certified finite bounds

Each interval contains both parameters. Equal endpoints give exact values. The table lists only field planes.

| Order | Bounds | Order | Bounds |
|---:|:---|---:|:---|
| 2 | 5 | 31 | [11, 14] |
| 3 | 5 | 32 | [11, 14] |
| 4 | 6 | 37 | [12, 16] |
| 5 | 6 | 41 | [12, 16] |
| 7 | 7 | 43 | [12, 17] |
| 8 | [7, 8] | 47 | [12, 17] |
| 9 | [7, 8] | 49 | [12, 17] |
| 11 | [8, 9] | 53 | [13, 18] |
| 13 | [8, 10] | 59 | [13, 19] |
| 16 | [9, 11] | 61 | [13, 20] |
| 17 | [9, 11] | 64 | [13, 20] |
| 19 | [9, 11] | 67 | [13, 20] |
| 23 | [10, 12] | 71 | [14, 20] |
| 25 | [10, 13] | 73 | [14, 21] |
| 27 | [11, 13] | 79 | [14, 22] |
| 29 | [11, 14] |  |  |

These are the bounds certified here. At 8 and 9, for instance, the remaining gap is one. This work does not determine all exact values or settle the paper's general equality conjecture. The all-plane statements do not assert the field-plane certificate bounds for arbitrary small non-Desarguesian planes.

## Verification and trust

Use Python 3.10+ and g++ with C++17 support. Run the following from this directory.

```bash
./verify.sh
```

* `python3 check.py` checks all field orders in [2, 80] using [certificates](certificates/). It builds the field by polynomial arithmetic and the graph by homogeneous linear equations. It checks every edge and signature. To check one vector use `python3 check.py certificates/7.txt`.
* `python3 small.py` independently reproduces the lower-bound tables, including the Fano exhaustion. `g++ -std=c++17 -O2 rank.cpp -o rank` followed by `./rank < certificates/rank.txt` checks the other exclusions by exact integer dynamic programming. The allowed sizes in `rank.cpp` keep indices and all costs in range. Even $13\cdot 10^5\cdot(79^2+79+1)$ is below the infinity sentinel.
* `python3 mutate.py` requires a built `./rank`. It creates a monochromatic edge, creates a proper colouring with a repeated signature, substitutes a reducible field polynomial, changes a counting minimum, and perturbs a weight. It requires rejection for the intended reason in each case. See [recorded output](checks.log). The last step, `python3 audit.py < checks.log`, compares this table with the computed endpoints and rejects a changed order-7 entry.

The search used no trusted solver or imported colour data. The copied scout directory contained summary logs but no actual vectors or probe sources. I generated fresh witnesses and used separate programs for verification. The search need not be replayed. [Search details](search/README.md) describe its role.

For the formal checks use

```bash
FC="$HOME/lean/formal-conjectures" ./lean/build.sh
```

The [Lean 4.33.1 log](lean/build.log) shows only `propext`, `Classical.choice` and `Quot.sound` for the audited theorems. The exact result at 7, the upper certificates for field orders through 13 and a general upper construction for every field of order at least 76 are kernel-checked. The Lean mutation test also confirms rejection of a monochromatic edge at order 7. This is a partial formalisation. The intermediate field orders use the standalone verifier. The stronger general estimates have paper proofs. The finite rank exclusions use the independent C++ verifier. No claim depends on the quality of the heuristic search.

**Prior work.** The [older partition-dimension result](https://arxiv.org/abs/1611.09637) already implies logarithmic growth up to constants. The source gives the exact cases 2 and 3. [trureturing #45516](https://github.com/the-omega-institute/trureturing/issues/45516) already reports the values at 4 and 5. I found no earlier solution of the all-orders bound here or the order-7 equality in the public checks. The [search record](PRIOR.md) notes indexing and access limitations.


## Referee audits

Two independent automated referees, [audit-opus](audit-opus/AUDIT.md) and [audit-astra](audit-astra/AUDIT.md), both return **SOUND**. Changes made after review: the $q+1$ remark is stated as an observation rather than a refutation, and the explicit asymptotic bound now carries the threshold $q\ge2^{40}$. The $2q$ benchmark is from §4.3 of the source; its Theorem 16 prints "$q\le3$", a typo for $q\ge3$. No human has checked the argument line by line.
