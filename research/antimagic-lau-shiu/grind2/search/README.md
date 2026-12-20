# Optional searches for witnesses

These are research utilities for small parameters. None of the proofs
depends on a failure to find a solution. All the finite data used in
the paper are already in [lab](../lab/). To reproduce the evidence
exactly run `python3 test.py --wide` in the parent of this directory.
The search programs can produce different witnesses and can fail even
in cases with archived solutions. Their random shuffles depend on
the implementation of the C++ library. The versions here consolidate
several exploratory programs. They are not a transcript of the search.

Run these examples from `grind2`. They use Python's standard library
and g++ with C++17. Every solver writes completed witnesses on standard
output and diagnostics on standard error.

```sh
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
g++ -O3 -std=c++17 search/direct.cpp -o search/direct
g++ -O3 -std=c++17 search/odd.cpp -o search/odd
g++ -O3 -std=c++17 search/mixed.cpp -o search/mixed
python3 search/targets.py 2 3 | search/direct 4 > sample_direct
python3 search/packcert.py < sample_direct | python3 check.py 3
printf '5 7 2 0\n5 7 2 1\n' | search/odd 75 4 150000 > sample_odd
python3 search/slabset.py sample_odd | python3 -c 'import sys,json,oddcheck; r=list(sys.stdin); assert len(r)==2; [oddcheck.verify(*json.loads(l)) for l in r]'
printf '15 59 8 60 1 3 6 11 4 2 1\n' | search/mixed 0 6 1200000 > sample_mixed
python3 search/mixset.py sample_mixed | python3 -c 'import sys,json,mixedcheck; r=list(sys.stdin); assert r; [mixedcheck.verify(*json.loads(l)) for l in r]'
```

## Direct labellings

`targets.py A B` looks for two types and a third colour satisfying
the aggregate filter for even copy counts through A and odd matching
sizes through B. The objective is to leave slack in the subset
inequalities. The input for `direct` has columns
`a b m number_high high low third`. The optional argument is the
number of attempts. The program splits the labels into three classes
per copy with prescribed totals, then balances rows and columns
by annealing and subset exchanges. It includes specialized searches
for $(b,m)=(3,4),(3,11)$. For the latter, first find a partition
into eleven columns with the correct sums, then use two independent
meet-in-the-middle searches to permute the triples on each side.
`packcert.py` converts the result to the graph checker's format.

## Templates

`odd` reads `b m D e` from Section 7 and tries the centred block
pattern. The first search sets the block indices. The second assigns
the local ranks by giving each copy several intervals, exchanging
ranks to obtain the required copy totals and annealing inside each
copy. For the half adjustments, use pairs separated by half a block.
`slabset.py` only emits complete pairs of templates.

`mixed` searches for Section 9 templates and can vary the block
indices between copies. Both template searches take a seed, an
attempt limit and a local iteration budget. For the boundary one
can obtain input lines from `python3 search/upper.py 15,8`.
The fields are `b m A L f x d t lo hi e`. Use $A$ base copies, $L$
blocks of $n=Ab(2m+1)/L$ ranks and $f$ high types. In centred block
indices the target at each column is $x+d$ for high types and $x$
for the others. Here $t=(m-b)(x+fd/A)/b$. The corresponding
centred rank contributions are `hi` and `lo` before the extra term
for the half adjustments. The flag $e$ selects those adjustments.
`choice.py` tests aggregate inequalities for the block indices.
`upper.py` tries to keep the local matching and third-colour offsets
small enough to be realizable. Even after these filters the allocation
can fail. A diagnostic of zero only means the solver believes that
it completed its targets. Use the independent checkers on the output.

`relax.py` generates the small upper-boundary target records in
Section 8. With `PYTHONPATH=.`, `python3 search/arrays.py` attempts
to write fresh copies of the two Section 5 tables under the names
`new_groups.jsonl` and `new_tunes.jsonl`. It does not overwrite the
archived certificates. Section 6 uses fixed, independently verified
arrays. The experimental variants that found them are omitted.

### Larger examples

The direct solver also accepts a boundary target chosen by
`boundary.py`. It uses one high copy and tests several type
differences near the two bounds determined by the high matching
mean and the total on one side of the spokes. For larger matching
sizes the solver samples up to 24 exchanges in two rows on one
side or in two columns. It splits these exchanges into two lists
to find a subset reaching one of the targets. Here are examples
including the large grid's final boundary case and the largest
two centred templates. The last search can take many minutes.

```sh
python3 search/boundary.py 48,3 128,3 4,25 32,25 | search/direct 10 | python3 search/packcert.py | python3 check.py 3
printf '25 89 64 0\n25 89 64 1\n' | search/odd 61 3 1800000 > sample_89
python3 search/slabset.py sample_89 | python3 -c 'import sys,json,oddcheck; r=list(sys.stdin); assert len(r)==2; [oddcheck.verify(*json.loads(l)) for l in r]'
```

The centred solver uses disjoint exchanges of nearby ranks to try
to remove the last few units of error. The large mixed arrays used
variants with the same technique and with subset exchanges in the
block index stage. The single regular example used the direct
search with a separate choice of which type occurred in each copy.

For the unequal widths at $(3,11)$ the block pattern has three
wide blocks of size 24 and sixty of size 8. I fixed the wide
matching positions, assigned other blocks by total for each
copy and side, then permuted within those sets. I searched for
signs of the eight remaining columns by listing the sign vectors
of zero weighted sum in each column and backtracking with the six
row sums. The local ranks were arranged by random exchanges within
blocks followed by a bounded search over disjoint exchanges of
adjacent ranks. The exploratory variants for these stages are omitted.
The saved arrays include the block indices, signs and ranks needed
for checking every identity.
