# Lab log (UTC, 2026-12-19)

## 09:37
Read both existing proofs and checkers, both READMEs and lean/STATUS.md at
4b4bab0f0285435e5f7a6cb89e4187e816a97a47. Baseline through T14.
First priority X(14,16). No installed OR-Tools in system python. Will try
combinatorial matching and local templates with exact replay. The longer-range
obstacle in allv2 is the residual small tree high above the shaved bands.

## 09:40
Confirmed baseline by reading the six requested files and lean/STATUS.md.
The existing X(4,16) cannot be reached by the available shaves from
X(14,16). Instead split X(6,16) into eight T3 blocks and an 8-vertex
top, choose six receiver blocks and backtrack on the vectors of contributions
to these receivers from internal block populations. First random trial worked.
Saved z6_1_16.json. Shave 14 -> 10 -> 6. Replayed all T15 depths with
allv2/check.py via trial.py (65,534 moves per depth). Working on m=7.
Long-term idea is to fill receivers with packets sent from disjoint subtrees
by shorter exports. The residual top cannot be handled by isolated bands alone.

## 09:41
CSP propagation on possible per-block contributions and the attainable
subset sums for each receiver quickly solved X(7,c) for c=16..19.
T16 fully replayed, including 131070 moves each at depths 15 and 16.
Exploring a stronger induction for Z with long tails, reducing height by
splitting instead of shaving. A long initial path near the sink can be
shortened directly by sending its own prefix to the sink.

## 09:50
Tried several reservoir constructions. Assigning entire chunks to crown
vertices needs a solution to divisibility and to the inherited tail problem.
Two-sink splits might work but direct induction asks for many small mixed
instances. A more concrete method is working in search: prescribe a LIST
of stack sizes and heights and decompose it at the root into two lists
with exact masses, by choosing incoming movers for each demand. T7 bottom
case via backtracking over T3 block options plus top groups. Exploratory
runs succeed for many weights at m up to 12. No new verified range since
T16 yet. Cost of a fresh T7 search at every leaf grows exponentially.

## 09:51
Promising concrete induction. For a huge prescribed weight w use bottom
T3 blocks in each half as receiver blocks (preload two receivers at heights
0 and 1, with flexible masses e.g. 6+9, 7+8). Send remaining whole
T_s bands to opposite receivers by B(2m-j,3,s) for j=0,1. Preload
flexibility adjusts divisibility by 15*2^(s-3). Upper residual T_(m-5)
with tail can itself be sent to one of the opposite heights by Z at weight
2m-4. Want to guarantee packing of all packets by having enough adjacent
sizes. Must bridge to finite range.

## 09:57
By adding seven-layer bands (K=6, top groups two T2) verified all targets
through T111 in preliminary tables. Much more promising for the infinite
part: bypass any finite gap up to B by using very distant ancestors. For
leaf targets collect each sibling T_(i-1) to its root; jump size 2^i-1
to ancestor at p_i=2^i+i-2; preload there i-2 path cups on interval
[p_i,p_i+i-3], then send to leaf. Leftover path gaps [a,b],[c,d] in pairs
of lengths n,m can be sent together by packing the first at index m, the
second at n+m, then jump n and n+m. Can leave arbitrarily much path after B
if Y(m,c) available for all sufficiently large m,c on the diagonal. This
avoids verifying the very large finite gap for a cofinite leaf theorem.

## 09:58
Fix the total weight w=m+c. Splitting preserves w, so no need for
logarithmic bands or four base heights in the asymptotic theorem. Choose
one convenient height L. A tail at least L+1 long can jump as a single
packet to a leaf receiver (shorten it first if needed); shorter tails go
with upper T_(L-5). This leaves the finite obligation Z(L-5,t,L+1) for
one fixed L and a band at weights 2L,2L-1. The same gap pairing works
when the target is e levels above leaves, with 2^i replaced by 2^(e+i).

## 10:00
Concrete induction parameters now work on paper. w>=2^20. For w<2^46
take L=100; at larger w take L=max(2^19+2,4 ceil(log2 w)).
Verified Z(95,l,101) for l<=50 by explicit bases plus shaves and
B(199,3,13), B(200,3,14) with >=10% heights 1 and 2.
Longer tails first shortened on the sink side. Choose identical number
of receivers on both sides, total weights allow different multiplicities
of heights 0,1. Round receiver block count to a whole number of band groups,
tune by 6+9 vs 7+8. Reserve p packets of each adjacent size per bin to
correct greedy rounding by swaps. Preliminary tables currently T111.
Writing full proof and additional checks next.

## 10:07
Drafted Sections 1–4. Corrected an off-by-one in the path plan while
writing it. The interval starting at r_i has length i−1, not i−2.
With this correction the paired gaps have second length 2^(e+i)−i+2.
Need replays and adversarial audit.

## 10:12
All T111 checks and 2376 mutations passed. T208 preliminary chains.
New approach to replace exponential height. Put y at distance D=2r−110
from target, below one child of a far branch root at distance r=2W+1.
After removing 104 layers of the problematic side tree, export the
rest to distinct copies of y using weight D+e−104. From y jump to z
in the other half of the far branch whose distance from target is
110 plus this jump length. Preload z using a path of length 110.
The shave gives room beneath z to clear its children using the large
weight theorem. Need bounded depth through 220 and packing checks.

## 10:14
Verified all depths through 266 by preliminary table and X(m,c)
for 16..266 in the relevant low range. Linear height proof drafted
in linear.md. Investigating improved packet filling when w is only
hundreds or thousands. Direct export cost grows roughly quadratically
in w. To strengthen the result need get around the packet granularity
and the mix of different heights across tail lengths.

## 10:20
A route to the FULL conjecture is now in sight. Finite packet packing uses
groups of mass Q with two different certified populations, chosen by the
number of packets. In each bin of n packets summing to d, the sum of heights
must be h=np−d. Use one height 1 or 2 for h mod 3. A slot consists of 3
units of slack from each end (remaining height and remaining coheight).
It can add (1,2), two slots can add (1,1,1) or (2,2,2). Place all needed
triples then pairs. Remaining heights 0 and 3 forced. Large records bands.gz,
sevens.gz, xs.gz all accepted by arithmetic.py. This covers B, X and
alternative width 7 in much of the middle regime. Closing missing small
weights and linking shaves using fill.py and fix.py. Outstanding until the
final checks pass. New W=65536 with an extra regime L=45. Proof.md still
needs edits and the finite section. The earlier gap arguments (proof.md
Section 4 and linear.md) will become unnecessary if the full proof works.

## 10:23
Found a geometry issue on review. For the upper left resource the tail
above g is on a different arm than the receiving leaf. Its distances to
that leaf differ from those in the export host. Fix by requiring all
final jump sources to be in the tree (not the tail). This already holds
for every arithmetic supply via bank plus shaving. Strengthen the induction
by omitting all tail shortening and partitioning a very long path into
two packets directed to two leaves. Generated the missing long tails for
the two primers without shortening. Need recheck. Remaining direct links
at c=501..504 and 665 being searched.

## 10:27
Final direct link B(696,3,16) joins c=665. The complete checker passed
with no missing weight and no missing export column. 11986 mutations
rejected. Replayed each of the three forms of large record at level 21,
including X(21,271) in 4,194,304 legal moves. Running final --expand
on the complete bank. The induction now uses Z⁺ throughout its upper
resources, with all 147 tail cases. Section 6 concludes the full conjecture.
Earlier paired-gap and two-landing drafts are superseded. Neither is a
dependency of the result. During a search driver run a module-name clash
imported the allv2 fill helper, which started redundant local checker
processes. Stopped these and changed to explicit imports. No changes
outside grind3 (checked repository status).

## 10:34
The optional full target run passed for all 221 depth representatives on
T4 through T20 (83,885,542 moves). Removed two unnecessary dependencies.
First, discarding the mixed states entirely leaves no missing weight or
column. The table now does this explicitly, and primer bands come from
bank alone. Second, the large-weight construction without the upper tree
proves the band theorem in the same induction. Take H=15·2^(L−4) instead
of 2^L in the band case. Use the bound H≥30w² for both, and allow the
adjacent packet sizes to come from heights 0,1 as well as 1,2.
Thus no earlier asymptotic or root result is needed. Rounding with a
long tail costs up to 3w/2 in the estimate on n_1−k/2. Added exact
rational checks for the constants and two coverage mutations (11988
rejections). Rechecking --expand. No open case in the stated conjecture.

## 10:37
Finished RESULT.md and the paper proof. Added packing.py as a second
check on every packet assignment in the large records. It constructs
receiver rows with four explicit packet counts and verifies all demand
and supply equalities by multiplicity. The final check.py --expand run
passed, including all 190161 large records, zero missing weights and
columns, all 2377 small recursive plays, every depth at h=15,16 and
the three level-21 expansions. The last mutation run rejected 11991
changes. Also reran the short original-rule check on both leaf files.
Logs are finalcheck.log, mutation.log and moves.log. This is a
computer-assisted proof for all h≥4, unreviewed and unformalized.
No known remaining mathematical gap. See RESULT.md for scope and tests.
