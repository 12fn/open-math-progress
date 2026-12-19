# Double pouring with three vessels

**Partial solution of Lemma X.** This extends
[`research/double-pouring-three-vessels/`](../README.md) at
`4b4bab0f0285435e5f7a6cb89e4187e816a97a47` for Conjecture 17 of
Jäger and Lehtilä. See [the proof](proof.md) for the arguments,
including the exact finite checks.

**Exact values.** For every $1\le N\le49$ we prove
$$
 h(N,3)=5\cdot2^{N-1}.
$$
At $N=49$, the last sum to check is
$2048\cdot688650664411=1410356560713728$. The second referee's
[triple](audit-astra2/N49.md)
$(512,14874854351257,1395481706361959)$ is 48-safe, as verified
independently in [Section 19](proof.md#19-the-last-sum-for-49-pours).
This gives $h(49,3)=1407374883553280$. The general conjecture
remains open.

## Coverage

Let $M=N-1$, $U=2^M$ and $5U<n<5.6U$. Write $n=2^e q$ with $q$ odd.
Lemma X asks for a positive triple of sum $n$ with no equal pair
reachable in at most $M$ pours, for each residual sum (the criterion
is in [Section 6](proof.md#6-families-along-prime-chains)). The earlier
proofs cover the upper tail and the nonresidual sums. In the open
band we prove the following coverage of residual sums.

* **Every composite odd part $q$**, with no restriction on the sizes
  of the factors (Theorem 1).
* **Every odd part $q<2^{40}$ except $688650664411$**, uniformly in
  $e$ (Theorems 2 and 20). The single exception to uniform
  coverage has $M-e=37$. Its residual sums are covered through
  $e=10$ by the valuation results and at $e=11$ by Section 19.
* **Every residual sum with $1024\nmid n$** (Corollary 4 and Theorems 7, 9, 12, 14, 16, 18 and 23).
* For $e=10$, Theorem 25 covers every sum for $M\le2^{82}$, and
  for larger exponents leaves only five exponent classes on two
  families in [Section 18.3](proof.md#183-simultaneous-failures).
* For $M\ge3$, Proposition 3 also covers $n>5.25U$ when $n/U$ modulo 3 is 2 and
  $n/U$ modulo 5 is neither 0 nor 1. The fraction modulo an odd integer
  uses the modular inverse of $U$.

For a direct example with no computer step, Section 2 gives
$(3,b,n-3-b)$ for **all multiples of 24 in the band** at $M\ge5$.
Take $b$ in $(2n/5-3,2n/5]$ congruent to 1 modulo 3, switching to
2 modulo 3 if $n/3-U/2\equiv1\pmod3$. This includes $5U+64$
for every even $M\ge8$.

**Density.** The number of residual sums still needing a witness is
$O(2^M/M)$ as $M$ grows, a vanishing fraction of the residuals in
the band (Corollary 6). The results for $h$ also use the earlier
proofs in [the parent folder](../proof.md) and [lemmaX](../lemmaX/proof.md).

**Upper bound.** For every $N\ge49$, Corollary 26 gives
$$
       h(N,3)<\frac{28}{5}\,2^{N-1}-2^{34}.
$$
This is a uniform additive improvement. The leading coefficient
remains $5.6$. The proof covers the further infinite subfamily
$55999/10000\le n/U<28/5$ with $28\cdot 2^{M-e}-5q<41943040$.

## Open part

A counterexample would require $M\ge49$ ($N\ge50$), $1024\mid n$, $M-e\ge37$ and a
prime odd part. Either $M-e=37$, $q=688650664411$ and $e\ge12$, or
$M-e\ge38$ and $q>2^{40}$. Its sum would lie in the open band,
below the new upper bound and outside Proposition 3.

* At $e=10$ a gap requires $M>2^{82}$. For $n=5U+1024$ the only
  possible residues of $M$ modulo 2520 are 1103, 1343 and 1825.
  For $n=5U+13312$ they are 227 and 867. See
  [Section 18.3](proof.md#183-simultaneous-failures).
  These are necessary conditions only. No other sum at $e=10$
  remains open.
* For $e\ge11$ the general prime case is open subject to the
  restrictions above.

The residue tests give additional sufficient conditions for individual
sums. No counterexample is known from this work.

## Changes after referee

* Theorem 7 covers the whole band for $n\equiv8\pmod{16}$ at $M\ge3$.
  The only nonresidual case through $M=11$ is $(4,88)$. Its witness
  $(1,35,52)$ is checked separately.
* For Theorem 12 the checker proves strict separation of unequal
  slopes across choices for every $U\ge2^{35}$ before intersecting
  formulas. The same 18 cases suffice. A regression test requires
  rejection of two different formulas that agree at $2^{35}$.

The [referee report](audit-astra/AUDIT.md) describes the earlier version.
Neither fix changes the original certificate files. Theorems 14, 16, 18
and 23 extend the proof to valuations 6, 7, 8 and 9. See
[Section 12](proof.md#12-exactly-six-factors-of-two),
[Section 13](proof.md#13-exactly-seven-factors-of-two),
[Section 14](proof.md#14-exactly-eight-factors-of-two) and
[Section 17](proof.md#17-exactly-nine-factors-of-two).
[Section 15](proof.md#15-a-larger-range-of-prime-chains) adds
prime-chain certificates through $q<2^{40}$ with one gap.
[Section 16](proof.md#16-a-wider-range-of-endpoint-offsets)
extends the endpoint calculation to 16,777,216 offsets.
[Section 18](proof.md#18-exactly-ten-factors-of-two) gives
the partial result for valuation 10.

## Changes after second referee

The [second audit](audit-astra2/AUDIT.md) confirmed coverage of
every residual sum with $1024\nmid n$ and the unique uniform gap
$q=688650664411$ below $2^{40}$.

* Section 18.1 now uses $n/x>5\cdot2^{14}$ for $l\ge16$ in the
  exceptional small-$k$ cases. Even at $k=6,l=16$ the estimate
  gives $0.3n>24576x>(4T+1)x$. The reversal cutoff remains 15.
* The referee identified an extra exclusion in case 21. A separate
  check of the row congruences confirmed the contradiction for
  $t\equiv126\pmod{630}$. The verifier now checks that class
  without a cutoff, leaving five exponent classes in Section 18.3.
* Section 18.2 gives an arithmetic bound valid before filtering
  the prefix records. The sieve comment now describes all eight
  extension bands.
* The referee supplied the [witness for $N=49$](audit-astra2/N49.md).
  The new [checker](check_n49.cpp) verifies it directly. This
  extends Corollary 26 by one value of $N$ and leaves the uniform
  prime-chain exception open for $e\ge12$.

## Verification

Run `python3 -B test.py` in this folder with Python 3.9 or newer and GNU C++
supporting C++20 and signed 128-bit integers. No downloads or external
packages are required. The script builds in a temporary subdirectory
and checks all of the following. Section 15 uses four threads for the
prime sieve and Section 16 uses two for the offsets. Section 17 uses
four worker processes for its phase calculation. Compile
`check_chains.cpp` and `check_offsets.cpp` with `-pthread`.

| Verifier | Input | Finite claim | Corrupted input tested |
|---|---|---|---|
| [check_divisor.cpp](check_divisor.cpp) | [divisor.txt](divisor.txt) | Recompute the integer bounds in Sections 3–5 and check the inequalities for induction | Change a count |
| [check_chains.cpp](check_chains.cpp) | [chains.txt](chains.txt) | Derive the excluded classes from the 3,097 families and check coverage of 30,641,907 prime chains | Remove the last family, leaving $q=1438594603$ uncovered |
| [check_chains.cpp](check_chains.cpp) with `--more` | [chains.txt](chains.txt) and [more.txt](more.txt) | Verify 3,154,897,023 additional prime chains with 906 more rows | Omit the extra rows, leaving $q=5368983043$ uncovered |
| [check_chains.cpp](check_chains.cpp) with `--last` | [chains.txt](chains.txt), [more.txt](more.txt) and [last.txt](last.txt) | Check all 3,019,151,312 primes at $M-e=37$ and verify the sole gap $688650664411$ | Omit the last 378 rows, leaving $q=687200855947$ uncovered |
| [check_four.py](check_four.py) with [check_chains.cpp](check_chains.cpp) | [affine.txt](affine.txt) | Check the size-4 witnesses and seven exceptional affine families | Remove the row for affine case 5 |
| [check_edge.py](check_edge.py) with [check_chains.cpp](check_chains.cpp) | [edge.txt](edge.txt) | Check all 131,072 possible offsets near the upper endpoint | Keep only the first ten rows |
| [check_edge.py](check_edge.py) with [check_chains.cpp](check_chains.cpp) and [check_offsets.cpp](check_offsets.cpp) | [edge.txt](edge.txt) and [wide.txt](wide.txt) | Check all 16,777,216 offsets in the larger range | Omit the 64 additional rows, leaving offset 445457 uncovered |
| [check_five.py](check_five.py) with [check_chains.cpp](check_chains.cpp) | [five.txt](five.txt) | Check the size-8 witnesses, affine separation and 18 exceptional formulas | Remove the row for case 12 and separately test a crossing |
| [check_six.py](check_six.py) with [check_chains.cpp](check_chains.cpp) | [six.txt](six.txt) | Check early reversals, size-16 witnesses, separation and 31 exceptional formulas | Remove all rows for case 1 |
| [check_seven.py](check_seven.py) with [check_chains.cpp](check_chains.cpp) | [seven.txt](seven.txt) | Check both slopes for size 32, separation and 28 exceptional formulas | Remove all rows for case 6 |
| [check_eight.py](check_eight.py) with [check_chains.cpp](check_chains.cpp) | [eight.txt](eight.txt) | Check size-64 witnesses, interval separation and 24 exceptional formulas | Remove all rows for case 15 and separately test touching intervals |
| [check_nine.py](check_nine.py) with [check_chains.cpp](check_chains.cpp) and [check_reversals.cpp](check_reversals.cpp) | [nine.txt](nine.txt) | Check size-128 witnesses, interval separation and 27 exceptional formulas | Remove all rows for case 10 |
| [check_ten.py](check_ten.py) with [check_chains.cpp](check_chains.cpp), [check_reversals.cpp](check_reversals.cpp) and [check_prefixes.cpp](check_prefixes.cpp) | [ten.txt](ten.txt) | Check size-256 witnesses, 40 exceptional formulas and the bounded and unbounded exponent tests | Remove all rows for case 1 |
| [check_n49.cpp](check_n49.cpp) | [n49.txt](n49.txt) | Check the sum, positivity and absence of a tie through depth 48 | Transfer two units from the third vessel to the second, giving a tie at depth 48 |
| [check_small.py](check_small.py) | [small.txt](small.txt) | Enumerate all 307 residual sums for $3\le M<12$ in the band and check every word on the supplied witnesses, plus the separate case 88 | Give the first witness an equal pair |

The suite also tests an exponent system with least solution 32
at the two exclusive bounds 32 and 33.

The divisor and chain verifiers and `check_small.py` also run individually with
the matching file as their one argument. For Section 9 run
`python3 -B check_four.py ./check_chains affine.txt` after compiling
`check_chains.cpp` to `./check_chains`. For Section 10 run
`python3 -B check_edge.py ./check_chains edge.txt` with the same executable.
For Section 11 run `python3 -B check_five.py ./check_chains five.txt`.
For Section 12 run `python3 -B check_six.py ./check_chains six.txt`.
For Section 13 run `python3 -B check_seven.py ./check_chains seven.txt`.
For Section 14 run `python3 -B check_eight.py ./check_chains eight.txt`.
For Section 15 run `./check_chains --more chains.txt more.txt` and
`./check_chains --last chains.txt more.txt last.txt`.
For Section 16 compile `check_offsets.cpp` to `./check_offsets` and run
`python3 -B check_edge.py ./check_chains edge.txt ./check_offsets wide.txt`.
For Section 17 compile `check_reversals.cpp` to `./check_reversals` and run
`python3 -B check_nine.py ./check_chains ./check_reversals nine.txt`.
For Section 18 also compile `check_prefixes.cpp` to `./check_prefixes` and run
`python3 -B check_ten.py ./check_chains ./check_reversals ./check_prefixes ten.txt`.
For Section 19 run `g++ -std=c++20 -O3 check_n49.cpp -o check_n49`
and `./check_n49 n49.txt`.
The Python scripts for Sections 9–14, 17 and 18 share the congruence routine
in `check_four.py`. Sections 11–14, 17 and 18 use the separation and exponent
tests in `check_five.py`. Sections 12–14, 17 and 18 share the phase calculations
in [check_powers.py](check_powers.py).
These are computer-assisted paper proofs. There is no
Lean formalization. [NOTES.md](NOTES.md) is a research log, including
failed searches and observations that the proof does not use.
