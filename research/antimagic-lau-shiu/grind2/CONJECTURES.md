# Remaining conjecture

## A corrected criterion for three colours

For every even $a\ge2$, odd $b\ge3$ and $m\ge2$, I conjecture
$$
 \chi_{la}\bigl(a(bP_2\vee O_m)\bigr)=3
 \quad\Longleftrightarrow\quad
 \begin{cases}
 b<m\le4b-1,\\
 4b-3m\le4,\\
 2^{v_2(m-b)}\mid a,\\
 (a,m)\ne(2,4b-1).
 \end{cases}
$$
The valuation is only evaluated for $m>b$. All other values are
proved to be four. The conjectural part is sufficiency on the
remaining odd triples listed in [RESULT.md](RESULT.md). In particular
the upper boundary is included when the divisibility condition
holds and $a\ge4$. The earlier guess with $m>b$ alone has a
counterexample at $(2,3,7)$ and fails on infinite ranges.

## Evidence and how to rerun it

Run the following certificate checks from `grind2` using Python 3
and its standard library.

```sh
python3 test.py --wide
python3 check.py 3 < lab/grid.jsonl
python3 check.py 3 < lab/extra.jsonl
python3 check.py 3 < lab/top.jsonl
python3 check.py 3 < lab/more.jsonl
python3 check.py 3 < lab/twentyfive.jsonl
python3 check.py 3 < lab/three.jsonl
python3 check.py 3 < lab/regular.jsonl
python3 relaxcheck.py
python3 label.py 2 3 7 --emit | python3 check.py 4
python3 label.py 32 11 43 --emit | python3 check.py 3
python3 label.py 40 3 11 --emit | python3 check.py 3
python3 label.py 96 11 43 --emit | python3 check.py 3
```

* All 6128 candidate triples with $a=2,4,\ldots,32$,
  $b=3,5,\ldots,25$ and $2\le m<4b$ are covered. That is
  3648 even cases, 2357 odd cases below the upper boundary and 123
  on the boundary. The coverage check enumerates this range from
  the inequalities. There are 142, 106, 34, 42 and 15 full
  labellings in the first five direct files, respectively. The remaining
  grid entries use the proved constructions. No inference of
  nonexistence from timed-out searches enters the counts.
  At $b=3$ all even copy counts through 128 are covered. The
  sixth direct file handles $m=11$ with $a=48,64,80,96,112,128$.
  A separate witness at $(4,3,5)$ uses all three types. Its
  replications are also checked for multipliers $3,5,11$.
* For these twelve matching sizes the 219 odd interior pairs $(b,m)$
  are covered for every allowed copy count. There are 216 pairs of
  centred arrays in `lab/slab.jsonl`. Six records in
  `lab/mixed.jsonl` settle $(9,11)$, $(15,19)$ and $(21,27)$, with 34 more
  records proving upper-boundary families. The full list of those
  families is in Section 11 of [proof.md](proof.md). Section 12
  adds every odd multiple of 8 at $(3,11)$ using one unequal-width
  array, also tested with multipliers $1,3,5,7,11$. Both the
  rank checks and the arithmetic of enlargements are reproducible
  through the first command. In particular $b\in\{11,15,19,23\}$ leaves no gap.
* The 207 records in `lab/bound.jsonl` cover all eligible
  upper-boundary cases with $3\le b<17$ and $4\le a<100$ for the
  aggregate test. The checker examines every subset of the merged
  atom classes. These are target records. They do not by themselves
  prove the existence of any labelling. The separate relaxation
  checker tests integer edge entries on all 1233 odd candidates
  with $a\le16$, $b\le25$ and separately on all 232 upper-boundary
  candidates with $a\le110$, $b<17$. It tests the actual prefix
  sums of the sorted integer vector and rejects a mutation that
  preserves all vertex sums but breaks a prefix bound.
* The even theorem and the large-$b$ odd theorem are uniform
  positive results. For additional checks the wide run constructs
  small-$b$ even labellings at every even $a$ from 2 through 128,
  every $b\in\{3,5,7\}$ and every admissible even $m$. For
  $b=9,11,\ldots,39$ it checks the six values
  $2\lfloor(4b+1)/6\rfloor,2b-2,2b,4b-2,4b-4,2b+8$ at
  $a\in\{2,4,6,8,10\}$ and additionally $a=24$ when $b<31$.
  It also checks all 972 candidate even-$m$ triples with
  $a\in\{2,4,6\}$ and $9\le b\le31$ odd.
  For the unconditional upper bound it checks every even $a$ from
  2 through 80, every odd $b$ from 3 through 13 and $2\le m\le10$.
  The large odd proof uses estimates checked by `constantcheck.py`.
* The additional command `python3 streamtest.py --wide` (g++ and
  Python 3, as in [RESULT.md](RESULT.md)) constructs and independently
  checks the ten triples below. These test both choices of
  complement, different divisibility conditions, and both boundary
  constructions. Every graph passed. The last has 269,665,476 edges.

  ```text
  2 901 1203
  4 901 1201
  8 903 1203
  2 901 1803
  2 901 3599
  8 901 3603
  6 901 3603
  6 1401 5603
  4 2901 11603
  4 2903 11611
  ```

I believe the criterion because all four restrictions have independent
counting or parity explanations, every surviving triple passes the
full aggregate relaxation, both edges of the proposed range occur
in the positive results, and the exact large-size constructions
achieve the bounds with room to spare. The most uncertain part is
the upper boundary for small $b$ and unbounded $a$. Tight sums there
leave little freedom in apportioning the individual labels. The
data do not rule out additional arithmetic restrictions.

## Attempts and precise obstructions

1. **Bounds using only two copies.** The earlier Theorem C loses
   force as the other copies increase the label range. Using all
   $ab$ disjoint endpoint stars and retaining the dependence on the
   mean matching label gives the exclusions of Section 1. The
   remaining union-of-atoms inequalities cannot prove more
   exclusions. Section 8 constructs integer atom totals meeting
   every such inequality, and even an integer edge vector in the
   convex hull of bijections meeting the individual vertex targets.
   The rounding may repeat labels many times. Selecting a single
   bijection from a convex combination need not preserve the sums.

2. **Using the smallest matching labels.** Taking the first $N$
   labels in preliminary coordinates gives mean matching label $(N+1)/2$, $N=ab$,
   and integral mean type $bK$. For odd $m$ this forces $T$ odd
   in the global identity of Section 1, contrary to the copy identity.
   At $m=4b-1$ even exchanging two types equally often already
   fails the disjoint-star bound by at least $b$. A third type cannot
   participate there by Section 10. The upper boundary needs an
   unequal split and a nonzero displacement of the matching mean.

3. **Permutation chains.** In the even case the chain carries
   centred group sums between columns and local adjacent exchanges
   adjust the two endpoint targets. Applying it directly to the odd
   case keeps the aggregate column totals at $abK$, the integral-mean
   obstruction just described. Displacing labels between the matching
   and spoke blocks fixes the totals but leaves damaged permutations.
   The clean permutations assumed in the chain no longer exist in
   those blocks. Section 4 bypasses that problem by reserving common
   ranks in pairs of columns. For small $b$ its inequalities can
   require more such columns than exist. For instance the interior
   schedule needs $27\cdot14+186=564$ columns before the other
   exclusions.

4. **Centred equal-block templates.** Section 7 requires the same
   block pattern for all copies, independent of $a$. Its leading
   type slopes coincide and force a centrally placed matching. At
   the upper boundary the slopes alone violate the all-copy endpoint
   bound. Indeed as $a$ grows the mean matching label differs from
   the label centre by only a bounded amount, so $X=b(q+1)+O(1)$.
   The exchanged endpoint mean is then $b(q+1)+O(1)$, below $Y_-$
   by $bN+O(1)$. The same centred construction misses the narrow
   lower edge. At $(9,11)$, $(15,19)$ and $(21,27)$ the prescribed macro sums
   cannot supply the required total on the $u$ side. In each case
   the requested sum $b^2(2b-m-1)/2$ exceeds even the sum of all
   positive indices $(2m+1)(b^2-1)/8$, giving $243>230$,
   $1125>1092$ and $3087>3025$, respectively. The two-stage
   search first used adjacent ranks within blocks, and tended to
   stall with small remaining errors when $D$ was large. Assigning
   whole-copy totals first and then solving each copy separately
   reached all the centred templates reported here. It gives no
   existence theorem for arbitrary block sizes.

5. **Different patterns in different copies.** The Section 9
   enlargement permits distinct block sums and exact half adjustments
   of sizes $\lfloor n/2\rfloor,\lceil n/2\rceil$. This solved
   the three narrow lower pairs and several infinite upper families.
   Each template covers multiples of its base order with the
   specified parity. When $D=2$ at the upper boundary, a template
   with two base copies and a fixed assignment of their types cannot
   work. A one-to-one assignment violates the strict minority rule.
   Section 10 proves that even a finite list of such templates
   leaves some candidate orders uncovered, by considering twice
   a sufficiently large odd prime.
   Combining independent templates by just translating their labels
   changes sums at $x$ by $2b$ times the translation and endpoint
   sums by $(m+1)$ times it. The exchanged colours then cease to
   coincide. There is no general gluing argument here.

6. **Unequal block widths.** At $(b,m)=(3,11)$ I used widths
   24 and 8 with one higher type in eight copies. The three narrow
   columns in Section 12 exactly compensate the wider matching.
   For even replication the zero-sum triple fails. I tried a
   16-copy base with two higher types and the half adjustments of
   Section 9. Pairing these two copies in both adjusted matching
   positions forces a collision. Their required matching totals
   differ by one block width because the three adjusted columns
   contribute that width on each side of the mean to the total of
   the column sums, and the matching total uses half their difference.
   The two adjusted matching positions already account for that
   entire difference. So their third labels would agree. Crossing
   one of the pairings with a lower-type copy removes this argument.
   I found no full rank array meeting all the constraints of this
   modification. Other attempts split the ranks into two subsets or
   fixed the block totals in small groups of copies before assigning
   the individual labels. The remaining row and column equations
   resisted the restricted exchanges, even in runs that came within
   a few units of the totals. In another attempt I allowed separate
   ranks for the two halves of the replication index. Rows 0 and
   1 visit opposite halves of the level interval, so one can impose
   a separate rank permutation in each half. Row 2 visits levels
   split by parity, forcing a different compatibility condition.
   I kept its first three columns and matching ranks fixed across
   halves. The search over the resulting coupled permutations did
   not achieve all the vertex sums at once. This gives no exclusion.

7. **Direct search and coefficient extraction.** Splitting by
   matching, $u$ spokes and $v$ spokes and then exchanging subsets
   of two rows or columns reached the finite data. Narrow columns
   make the last unit corrections difficult. For larger multiples of 8 at
   $(b,m)=(3,11)$ a separate search first partitions into columns and
   then permutes two sets of triples by meet-in-the-middle. See
   [search/README.md](search/README.md). These methods find single
   witnesses. They provide no uniform bound on the work required
   and a failed run says nothing about impossibility. Section 10
   supplies an exact count, but summing over all label subsets
   leaves exponentially many terms and I have no positivity proof
   for that sum in the remaining ranges.

I do not propose a separate conjecture about which specific rank
templates or search heuristics must succeed.

The corrected criterion concerns $s\ge1$. For the separate $b=1$
appendix, `python3 bookcheck.py` independently enumerates the
possible pairs of copies at $(2,1,2)$ and checks four-colour
labellings for even $m$ from 2 through 64 at $a=2$ and for
$a=2,6,\ldots,50$ with odd $\max(3,a-1)\le m\le63$. The rank
pair construction there uses an odd order $a/2$ for its three
permutations. For even order the desired constant sum is a
strict half-integer. With even $m$ the bit counts cease to be
integers, and for $m<a-1$ the first count exceeds $m$. I do not
conjecture that these limitations are necessary for four colours.
