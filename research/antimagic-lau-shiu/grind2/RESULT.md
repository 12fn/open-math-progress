# The local antimagic chromatic number of disjoint copies of a matching joined to an independent set

> **Large files:** some generated or very large files are not in this repository. See [LARGE-FILES.md](LARGE-FILES.md) for what was left out, how to regenerate it, and SHA-256 hashes.


> **Verification and prior work (19–20 December 2026).** Two independent referee audits: [Astra](audit-astra/AUDIT.md) SOUND and [Opus](audit-opus/AUDIT.md) SOUND WITH GAPS. Both accept every impossibility argument (Section 1) and every labelling checked (over 10,000 instances, including all 6,128 candidates with a ≤ 32, b ≤ 25). Not independently checked line by line: the long construction for b ≥ 900 (Section 4) and the general "every a" constructions (Sections 6, 7, 9, 12). These rest on the written proofs and on generators validated up to a = 1024. Sections 8 and 10 (relaxation exactness, coefficient formula) were not audited. **Prior work:** the single counterexample 2(3P₂ ∨ O₂) with value 4 is due to [Myeongjin Kang, MathDB 2611.00049, 4 November 2026](https://mathdb.com/abs/2611.00049). Our pre-publication audit found no earlier general classification. Unpublished; no human mathematician has checked it.


**Partial classification, 19 December 2026.** Write
$G=a(bP_2\vee O_m)$, $a\ge2$ even, $b\ge3$ odd, $m\ge2$.
These are $a=2r$, $b=2s+1$ for $r,s\ge1$, the scope of
Lau–Shiu Conjecture 4.1 in [arXiv:2410.17674](https://arxiv.org/abs/2410.17674).
The starting point was [the earlier report](../REPORT.md) and its
[referee audit](../audit/AUDIT.md) in `research/antimagic-lau-shiu/`.
I used the local snapshot without consulting Git. All new work is
in this directory.

**The equivalence $\chi_{la}=3\iff m>b$, which we proposed in our earlier report ([guess R8](../REPORT.md)), is false.** (Lau–Shiu's Conjecture 4.1 itself asserts $\chi_{la}=3$ throughout the family; Kang refuted it first, see below.) For example,
$\chi_{la}(2(3P_2\vee O_7))=4$. The obstruction is divisibility,
since $4\nmid2$. The values at $m=6$ and $m=8$ for
the same $a,b$ are both three. There are also failures independent
of divisibility, including every $m\ge4b$.

## Classification proved here

The only possible values for odd $b\ge3$ are **three and four**.
Call a triple a candidate if it satisfies all of
$$
 b<m\le4b-1,\qquad 4b-3m\le4,\qquad
 2^{v_2(m-b)}\mid a,\qquad (a,m)\ne(2,4b-1).
$$
Test the strict inequality $m>b$ first. The power of two in
the formula is the largest one dividing $m-b$. This condition is
automatic for even $m$.

**Outside this range the answer is four.** This includes all $m\le b$
for arbitrary even $a$. It follows from [proof.md](proof.md),
Sections 1 and 2. Section 2 gives a uniform four-colour construction
over the entire family, so a failure of three can never require five.

**Inside this range the answer is three in every row of this table.**
The rows are alternatives.

| Conditions within the candidate range | Proof sections |
|---|---|
| $m$ even, all parameters | 3, 5, 6 |
| $m$ odd and $m\le4b-3$, with $b\le25$ | 7, 9 |
| $m$ odd and $m\le4b-3$, with $b\ge900$ | 4 |
| $m=4b-1$, $a\ge6$, $b\ge900$ | 4 |
| $m=4b-1$, $a=4$, $b\ge2900$ | 4 |
| $a\le32$, $b\le25$, all $m$ | 11 |
| $b=3$, $a\le128$, all $m$ | 11, 12 |
| $m=4b-1$ and the conditions below | 9, 11, 12 |

The extra upper-boundary rules in the last row hold for unbounded $a$.

| $b$ | Sufficient condition on $a$ |
|---|---|
| 3, 5 | An odd multiple of 8 |
| 7 | A multiple of 12, 16 or 20 |
| 9 | An odd multiple of 12 or 20 |
| 11 | Every candidate, equivalently $32\mid a$ |
| 13 | A multiple of 8 |
| 15, 23 | Every candidate, equivalently $4\mid a$ |
| 17 | A multiple of 4 or 6 |
| 19 | Every candidate, equivalently $8\mid a$ |
| 21 | A multiple of 6 or an odd multiple of 8 |
| 25 | An odd multiple of 6, 8 or 12 |

In particular this resolves **all even $m$**, **all $b$ in
$\{11,15,19,23\}$**, and **all $b\ge2900$**. The grid $a\le32$,
$b\le25$ is resolved for unbounded $m$. At $b\ge900$ the only possible gap is
$a=4$, $m=4b-1$, $b<2900$ in the candidate range.

## Why the exclusions apply to every number of copies

With three colours the independent vertices in a copy have a
common sum $t_i$. If $T$ is the sum of the three colours and
$q=ab(2m+1)$, counting edges in two ways gives
$$
(m-b)\sum_i t_i=ab\big((2m+1)(q+1)-T\big).
$$
For odd $m$ the sum $T$ is even, so the factor in parentheses
is odd. This proves the divisibility restriction. For the size
bounds, each matching edge has an endpoint whose colour occurs
on the independent vertices of some other copy. Selecting one
such endpoint per edge gives $ab$ disjoint sets of incident
labels. Section 1 compares their possible totals to the range of
the $t_i$, keeping track of the mean matching label.

## What remains open

The remaining candidate triples have odd $m$. Below $4b-1$ the
unresolved matching sizes are $27\le b<900$. At $m=4b-1$ the
unresolved cases have $b<900$ if $a\ge6$, or $b<2900$ if $a=4$,
after deleting the two small grids and the extra rules in the table.
These gaps include infinitely many copy counts. For example this
work leaves $(144,3,11)$ and $(2,27,37)$ undecided. In the gaps we
prove only $3\le\chi_{la}\le4$ as a range result.

There are two further conclusions.

* Section 8 proves that the candidate range is **exact** for the
  relaxation testing integer target colours, integral matching and
  spoke totals per copy and every union-of-atoms label-sum bound.
  One can even require integer entries on every edge and impose
  the distinct-label sum bounds on arbitrary edge subsets. Repeated
  labels remain possible.
* Section 10 gives a finite coefficient formula returning the exact
  answer for any one input, with witness recovery. It also proves
  restrictions on the number of types, their difference, and their
  frequencies at the upper boundary. The formula is exponential in
  the edge count and does not settle the open range uniformly.

[CONJECTURES.md](CONJECTURES.md) states the remaining conjecture,
the evidence and where construction attempts stopped.

## Reproduction and trust

This is a paper proof with independently verifiable finite arrays.
No new Lean result is claimed. No negative solver output is used.
The finite certificates require only Python 3 and its standard
library. From this directory run

```sh
python3 test.py --wide
python3 label.py 2 3 7 --emit | python3 check.py 4
python3 label.py 2 3 8 --emit | python3 check.py 3
python3 label.py 32 3 11 --emit | python3 check.py 3
python3 label.py 40 3 11 --emit | python3 check.py 3
python3 label.py 128 3 11 --emit | python3 check.py 3
python3 label.py 144 3 11
```

The last command reports the unresolved case. To get a four-colour
upper-bound witness there, add `--four --emit`. By default
`label.py` classifies without constructing the full array. With
`--emit` it writes one checked JSON record. Output and working space
can be large. For Section 4 the CLI reports the value and
identifies the method as `large`. Use the separate C++ generator
below for those witnesses.

* [check.py](check.py) reconstructs the graph and checks a bijection,
  all adjacencies and the exact colour count. Its input is one JSON
  record per line, $[a,b,m,\text{rows}]$. The rows are in copy
  order, each giving the matching label followed by the two spoke
  labels for each independent vertex in order.
* [test.py](test.py) checks the finite permutations, coverage of
  all finite cases needed in the proofs, 345 direct labellings
  for the small grids, a further three-type example at $(4,3,5)$,
  and mutations. It calls [liftcheck.py](liftcheck.py),
  [oddcheck.py](oddcheck.py), [mixedcheck.py](mixedcheck.py),
  [variablecheck.py](variablecheck.py), [boundcheck.py](boundcheck.py)
  and [constantcheck.py](constantcheck.py).
  These check algebraic conditions on the arrays independently of
  the search programs. Generated examples are additional end-to-end
  tests. The unbounded extension arguments are in the paper.
* [relaxation.py](relaxation.py) constructs the rounded edge vectors
  for odd candidates. Running `python3 relaxcheck.py` independently
  checks their vertex sums and all prefix bounds on two grids.
  This is also included in the wide test.
* The optional [search tools](search/README.md) illustrate the
  heuristic searches. The [certificate files](lab/) suffice for
  verification. Running a search is unnecessary for reproducing the
  evidence.

### Optional streaming tests of the large odd construction

On a little-endian host with g++ supporting C++17, 32-bit `int`
and `__int128`, the following commands generate and independently
check explicit graphs from Section 4.

```sh
python3 streamtest.py --wide
export TMPDIR="$PWD"
g++ -std=c++17 -O3 large.cpp -o large
g++ -std=c++17 -O3 streamcheck.cpp -o streamcheck
set -o pipefail
./large 6 1401 5603 | ./streamcheck
```

The first command compiles both programs in a temporary directory,
tests the checker against four mutations and verifies ten graphs.
The other commands show how to check an individual graph.
[large.cpp](large.cpp) writes a binary stream of 32-bit positive
integers. First come $a,b,m$, then $N=ab$ matching labels, then for
each column the $N$ labels on the $u$ side followed by the $N$ on
the $v$ side. Each group of $N$ is in copy order, then matching-edge
order. [streamcheck.cpp](streamcheck.cpp) checks the parameters,
exact length, label permutation, equality of the $x$ sums within
each copy, the sums across every edge and the count of three colours.
It shares no generator code. The implementation covers the Section 4
ranges subject to $q\le350{,}000{,}000$, $a\le100{,}000$ and
$b\le10{,}000$. The proof applies without those limits.

## If odd $b$ is taken to include 1

The tables and `label.py` use $s\ge1$. For the additional case $s=0$
see Section 13 of [proof.md](proof.md). Here three always fails.
Four suffices at $a=2$ for every $m$, and also for $a\equiv2\pmod4$
and odd $m\ge a-1$. At fixed $m$ the answer grows without bound
with $a$. In particular it exceeds four for $a>6(m+1)$. Section 13
gives an exact finite test, leaving a uniform classification outside
those four-colour subfamilies open. Run `python3 bookcheck.py` to
check the small exclusion and sample constructions.
