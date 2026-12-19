# Independent numerical cross-check

The [certificate](maxima.csv) gives $n$, both predicted maximum node counts, then the number of maximizing partitions for each game. It covers every integer $1\le n\le13$. This is a regression test. The [general proof](../proof.md) uses no finite cases from it.

Run these commands in the problem directory with Python 3.

```sh
python3 checks/make_certificate.py | diff -u checks/maxima.csv -
python3 checks/check.py checks/maxima.csv
python3 checks/mutate.py
```

The generator uses the central binomial expressions. The checker imports neither the generator nor the scout. It uses arbitrary-precision integer arithmetic, without binomial coefficients. The mutation test first checks the original and then increases each of the four output fields in the last row by one in separate temporary copies. Each must fail with a discrepancy at that row.

## Why the checker is exhaustive

Fix the empty contribution $e=0$ for Downright or $e=1$ for LCTR. First compute the rectangular counts $G(r,w)$ from the two first moves. Both axes are initialized to $e$, and for positive arguments $G(r,w)=1+G(r-1,w)+G(r,w-1)$.

Appending a bottom row of width $w$ below $r$ rows all at least that wide increases the count by $G(r+1,w)-G(r,w)$. Indeed, the new Downright histories are exactly those ending in that row. All such paths stay in the first $w$ columns, so the increment is the same as below the rectangle. For LCTR each such newly available box history changes a leaf into an internal node with two children, adding two nodes per history, in order of increasing path length. The rectangular difference therefore works for both games, including the first row.

Process widths from $13^2$ down to 1. Before processing $w$, each state $(a,r)$ stores the optimum and its multiplicity for area $a$ in $r$ rows of widths strictly greater than $w$. The empty shape has value $e$ and multiplicity one. Keep those entries and append a row of width $w$ wherever possible, in order of increasing source area. Every resulting entry can therefore be extended again with $w$. Each diagram using $w$ has a unique predecessor by removing its last row, and those omitting $w$ are the retained entries. The increment depends only on $r,w$, so smaller values in a state cannot become optimal on extension. Equal-best multiplicities add. Induction gives the claim with allowed widths at least $w$ after that pass. The area cap loses no predecessor because appending rows increases area.

Finally maximize over all row counts at each required area, add all tied multiplicities, and compare with the square grid entry and the exact CSV row. This tests the optimal value, the witness and uniqueness separately for each game.
