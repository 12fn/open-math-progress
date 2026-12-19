# Research log (UTC, 2026-12-19)

## 09:37
Read README, both proof documents and both script collections in the parent
folder at 4b4bab0f0285435e5f7a6cb89e4187e816a97a47. Baseline is
5.6 and no infinite family inside the reduced residual set. Previous work
found the 5-cycle fails on the residual sums, and changing the first vessel
spoils the final ordering estimates. Plan to keep the order only through
M-r and then pull back equalities as integer linear forms for the r-step
suffix. Use residues and size jointly to rule them out. Start with a | n.
Time limit around 13:36 UTC. No new result yet.

## 09:45 UTC
Read both proofs and all the scripts again after finding this log and forms.py
already here. New approach. Track x=a*2^j until the first pour which subtracts
from x. For k steps on the other pair put T=2^k. Starting at b in
(beta*n-a,beta*n], the tracked labelled y satisfies
 y=T*beta*n-m*(n-x)-a*2^(j+k)*theta,   0<=theta<1,
 y = T*b-m*n mod a,   0<=m<T.
Pair steps append 0 or 1 to m. Small-vessel doublings average theta
with m/T or (m+1)/T. For the suffix starting with y<x, pull back
equality segments on the simplex (seg.py). A segment with equation
u*x+v*y=w*n, l remaining, can only hit if
 theta=(T*beta-m-w/v)*nu*2^l/a+(m+u/v)/T
and (w-v*(T*r-m))*n = u*x mod a*v when b=r*n mod a. Here nu=n/U.
Direct equality is included at l=0 since the theta intervals nest.
The congruence restricts s=n/U modulo odd integers.
For a|n and b a unit this seems to prove C3,C5, among others.
For a coprime to n select beta={a*alpha}, r=-floor(a*alpha).
Periodic doubling orbits for alpha avoid direct equality, while beta
controls late reversals. Initial exploration with scan.py, grid.py, find.py
over small a, rough cutoff on k,l only, showed promise for a covering by
residue classes. These explorations are NOT rigorous (in particular truncation
of l, assumed units and floating point). Need exact interval checker, CRT cover,
and singular sums. No completed theorem yet.

## 09:56 UTC
Important fix to 09:45. The nesting for direct collisions holds for y=z.
For x=y the constant is (m-1)/T and may be negative at m=0. Check all l.
The complementary label can have theta=1, so a final checker should use
closed bounds. gen.cpp, fast.cpp, sat.cpp and the runs sc2, sx, sy are
exploratory. CRT search still finds simultaneous blockers even near 5.6,
including with many preperiodic slopes. These are gaps in the sufficient
conditions, not counterexamples. However sc2 suggests all the difficult
fixed chains q=11,41,43,83,... can be handled. Plan an independent checker
with inclusive bounds and an explicit list of families.
For odd prime a | n take beta=1/3 and b nonzero mod a. Then v must be
a multiple of a, so l>=floor(log2 a) apart from vertical segments, which
require the odd part of n to divide a. For such l and theta in [0,1]
reverse can only occur at k=0,1,2 and l=floor(log2 a) or one larger.
Count forbidden residues of b per segment. Working towards a theorem
for all small prime divisors, plus prime and other chains. I have no
general bound yet for the number of segments for a specified v.

## 09:58 UTC
New general result in progress. For p an odd prime properly dividing n's odd
part and beta=1/3, count the dangerous suffix words uniformly as p grows.
Length l within one of log2(p), final coefficient difference v=±p,±2p,±3p.
Split the pullback word in halves. Either half sends a triple of coefficients
to another by reflecting a coordinate about a second one (for the forward
half use the three cyclic differences of a triple as a zero-sum derivative).
Diameters must grow at near-maximal rate. First half has 2^(l/2+o(l))
possibilities by convexity on ordered gaps and blocks. Given it, v fixes
a dot product and the primitive vector on the second half has O(1)
possibilities by gcd and size. Inverse histories for that vector have
subexponential multiplicity: parity picks a pair, only a near midpoint
allows two near-halvings, after which a pair is very close. This would
settle all sufficiently large proper prime divisors. Working on making
bounds effective and rigorous. Also even without inversion, summing all
high-growth words gives at most x^epsilon exceptional primes <=x.

## 10:06 UTC
Sharper plan for proper prime divisor p, t=floor(log2 p). To ensure only
l=t matters for every p, use beta=1/3 for p<=5/3*2^t (then only k=0)
and beta=2/5-1/(15*2^r), r=4 ceil(t/4), otherwise. The latter goes to
1/3 after r steps, and the slight change from .4 costs less than the margin
1-p/2^(t+1). The dangerous v then has to be exactly p. Split t=h+g+1,
evaluate h steps on coefficients, g steps as forward derivative starting
from (-1,2,-1) after the reverse. Sorting the coefficient triple lets one
use *one* canonical start (0,1,2). Given a derivative word ending on that
canonical ordering, the start after reverse determines which coordinate
has 2. At most two ways to label the others. Exact small half enumeration
suggests enough slack starting t=17. Working on an interval DP to prove
the bounds uniformly for all lengths. No claim of a full solution for
prime odd parts.

## 10:12 UTC
Best result written in proof.md Sections 1–5. Theorem 1 covers ALL
composite odd parts. check_divisor.cpp recalculates the finite bounds in
divisor.txt. Enumeration through t=16, exact halves through 13, then
120-bin interval DP for t through 89 and a uniform 30+30 step block
estimate. The computed block constants satisfy 3*Aplus*Aminus<2^60.
UBSan also passed. Need mutation test, final audit, and prime chain work.
For q prime the vertical segment exclusion fails with a=q (indeed x=n/2
is fatal). The next approach is to rigorously certify fixed small coprime
vessels on prime chains with a separate checker using Section 1.

## 10:21 UTC
Current best result. Added Section 6 of proof.md, check_chains.cpp,
chains.txt, check_small.py, small.txt, Section 7 and test.py. Exact
verification succeeds for every prime q<2^28 in the open band uniformly
along the entire chain q*2^e for M>=12, with direct exhaustive witness
checks for all residuals at smaller M. test.py reports 2,207,343 chains,
307 small cases, and three successful mutation tests. Last q=84197221
required pulling back one extra step, supplied by big.cpp. Hence N<=29
proved and all but O(2^M/M) residuals for every M by Theorem 1. Need
RESULT.md, cleanup, further audit. Aim to address arbitrary prime q.
No numerical improvement on 5.6 yet.

## 10:31 UTC
Seeking a strict ratio improvement near 5.6. SAT encoding (clause.cpp,
reduce.cpp, files red2, gapr2) looks for simultaneous blocking residues
for all coprime families. Considerably increased preperiod, depth and
range of a. Still satisfiable even in [5.5999,5.6], with a few targeted
escapes if depth extended to 11. An obstruction for this sufficient
condition is not an actual counterexample. Tried the alternative
(x,y,2y), y a unit mod n. A row equality forces -3C_x+C_y+2C_z in
{0,n,-n}, with the latter two very near maximum growth. The zero case
ruins this: for x<y double x against y, then 2x against 2y, obtaining
(4x,y-x,2(y-x)). Repeat until the first entry >= the second, then
doubling the second against it forces equality. More generally for
states obtained as fractional parts of a fixed primitive zero-sum
integer vector D times a parameter, pour between odd coefficients of D
and divide the new vector by two (double the parameter). Its maximum
absolute coefficient is nonincreasing, will drop unless the largest
coefficient keeps getting doubled. Width 2 forces equality. This
makes a construction with all coefficients fixed implausible.
Best result remains Sections 1–7. Further goal improve prime case.

## 10:36 UTC
New Proposition 3 and Corollary 4 in proof.md. A small a=5 hand
argument gives all s=n/U congruent to 2 mod 3 and neither 0 nor 1
mod 5, for nu>21/4. In particular resolves 5.5U+4 when 4|M.
Thus every residual not divisible by 8 is settled without a finite
search, the first two sporadics using Section 2 with p=3. Still
working on prime multiples of 8. Current larger slope search f11
running on four cores. Also investigated two small vessels a,b
with an effectively inexhaustible reservoir. Their equality time
can be substantially below the binary gcd bound log2(ab), even
when a is a power of two. No uniform construction there yet.

## 10:45 UTC
Promising hand proof of v2(n)=3, for M>=12 and q prime. Take a=2,
beta=3/10, 5b=3n/2+h with h=3,-9,-1,-3 for q=n/8 residues 1..4
mod 5. b odd, theta0=-h/10 in [-.3,.9]. Preliminary scratch8.
Direct low-value equalities or reversal use theta=.3+d*(nu H/2-1/T)
+rho/T, d=T*.3-m' with m'=m or m+1, |rho|<=1. Only k=2mod4,l=0,
d=.2, x=y or x=z. Other equality k=1mod4 l0 or1 or k3mod4 l0.
Parity forces most x doublings late, bounding theta. For j=2 the
only exceptions seem n=5.5U+8 (M odd), n=5.25U+8 (4|M), both resolved
by Prop.3, or n=5U+8, M odd, a multiple of 3. Working out details.

## 10:47 UTC
Section 8 written. Theorem 7 proves v2(n)=3. For M>=12 this proof
is entirely by hand. A check over the indicated size-2 candidates for
M through 13 agrees. It was important to include x=z as well as x=y
when k=2 mod 4, and bound theta slightly below zero for h=3. Corollary
8 proves N<=30. Possible counterexamples now require 16|n and prime
odd part >=2^28. The current SAT search near 5.6 is red3, gapr3.

## 10:50 UTC
The extended SAT at depth 11 still finds compatible blocking residues
even in [5.5999,5.6]. This appears robust under expanding the slope
search. Next test lifts of Section 8 for e=4. Initial a=4, b near
3n/20, b=-q mod4 works for most n=16q. The other possible lift with
a=4 has b replaced by n/2-2-b. Direct equality k=3, m=0, y=z at
nu<~5.33 is an important obstruction if b=q mod4.

## 10:55 UTC
For e=4 a candidate proof is now down to finitely many exceptional
affine families n=lambda*U+C, including 5U+16 with M odd.
Assume M>=30 (Corollary 8), q=n/16 prime, choose h congruent to
3q mod20, b=(12q+h)/5, a=4, c=.15, theta0=-h/20. No reversal
with equality is possible. For k=0 x may overtake only l<=3,
v divisible by 16 not possible for reversal width <=16. k=1
can only l<=1, v divisible by 8 impossible. k>=2 and l>=2,
equation (15) uses nu H/4, |D|>=.2. Impossible for j>=1
when h<=29, and for j=0, x=4 with y,z divisible by 4 so no
first reversal. At l=1 equality after reversal requires y=x/3,
impossible by integrality as x a power of 2, or x>n/4 impossible.
Direct equalities (15) with rho=-1,0,1, W=(Tb-m'(n-x)+rho*x)/4.
e4small.py and high4.py are exploratory exact calculations (to
clean up and convert into rigorous verifier). See data4low and
high4out. k=2..11 first, W mod 2^min(k,3+v2(2m')) known, use low
v2 forcing some r_i high then interval bound. For k,j>=12 (14)
forces theta close to c. j<12 k>=16: split r_i into small r<8
(discrete values), intermediate (interval around c), or large
r>=k-bits+1 (d_i=c+exact multiple of 1/T). Retain W congruence,
compare with (15), leaving only n=lambda U+C in chosen cases.
Further elimination via Section 6 families tested on those sequences
using t=(M-M%4)/4 congruences, see affine.py, aff.py, affout. SAT
core sol2 solves Delta=48 M%4=2, larger slope search vv files for
Delta=16 M odd underway. No new completed result yet.

## 10:58 UTC
Breakthrough on e=4. For n=5U+16 M odd use alternate beta=7/20,
h=-13 for M=1 mod4, and M=3 mod4 appears covered by res4 using
enhanced W valuation rule on k<=11 in Section 6 for e=4. sol2 covers
n=5U+48 M=2 mod4. Both modular disjunction lists independently proved
inconsistent by simple recursive CRT verifycrt.py (401 and 13 nodes).
Need verify regenerated lists from chosen parameters, document proof
and tests. h for beta=.15 chosen 1,23,7(27 if M%4=2),9,11(-9 if
M%4=2),13,-3,-1 for q mod20 =7,1,9,3,17,11,19,13. See high4.py
and e4small.py. Delta=16,48 and 11/2 U+16 (M even),21/4 U+16
(M%4=1) and four odd sixteenths U + constants (M%4=3) left by
necessary conditions. Last 4 addressed by affout. Cases 11/2
and 21/4 by Prop.3. The intended consequence is N<=31 and
32|n required for a counterexample.

## 11:03 UTC
Theorem 9 written. All sums with v2(n)=4 proved by finite phase and
CRT tests in check_four.py, affine.txt and check_chains.cpp --affine.
Section 9 also uses M=1 mod4 for 5U+16 via extra affine case 6, so
no alternative beta=.35 needed. All four correct verifiers and
mutation tests in test.py passed. Current best: possible exceptions
require 32|n, prime odd part >=2^28, M>=31. Hence N<=31 proved.
RESULT.md is in sync. Need final audit, cleanup. General prime
case remains. Next idea is to use improved valuation testing even
for v2(n)>=5 or find a scalable obstruction argument.

## 11:13 UTC
Endpoint result proved. With M>=31 we can sharpen the unconditional
upper bound to 5.6U-2^17 (strict) using D=28*2^(M-e)-5q, an odd integer
prime to 5 below 20480 in that range. 94 ordinary slope and factor
tests in edge.txt exclude all 8192 offsets via incompatibility of
congruences on t where M-e=mu+4t. Section 10, check_edge.py, new
--band flag in check_chains.cpp. Truncating to ten rows is rejected
at offset 1. This is an additive improvement only. Combined with
the other results, M>=31, 32|n and a large prime odd part remain
necessary for a counterexample. Reviewed Sections 2-9 and code,
including UBSan checks on chains and affine. No errors found so far.
The 13,5,56 slope in rep3 works at 5.5999 but fails the closed-interval
test over [5.5999,5.6]. Additional composite coprime vessels up to 511
in targeted search repcomp did not eliminate the compatible residue
assignments. For a=2^(e-2), short k<e-2 requires v divisible by
2^(e-k) when j>=2. However as k grows, l can be as large as e and
this multiple constraint alone does not limit suffixes effectively.

## 11:21 UTC
Current best now Theorems 1, 2, 7, 9, 11 in proof.md, as in
RESULT.md. With a segmented prime sieve up to 2^32, 3097 rows cover
30,641,907 prime chains. The final missing q on removal of the last
row is 1438594603. Thus N<=35 holds and remaining sums need a prime
odd part >=2^32. Enlarged the endpoint certificate to cover D<327680
via 142 rows (131072 admissible offsets). Hence for N>=36 we have
h(N,3)<5.6U-2097152. Both verification runs passed, still need clean
test.py run. No improvement of the leading coefficient.
Further exploring e=5 with a=8, beta=3/40. Low-phase refinement
enumerates W modulo 2^P even when W is 0 modulo that power. A DP
tracking last rank and the residual in the congruence makes it cheap.
Many of the high-phase tests fail to give a finite set of affine
formulas, due to j=2 and an early digit at any intermediate rank.
Especially Q=1, mu=1 where failures may approach 5.5U+32. Experiments
in e5d.py, runhigh5.py, high5a, high5b and the CRT test e5crt.sh.
No e=5 theorem claimed at this stage.

## 11:28 UTC
Theorem 12 written and verified. All n with v2(n)=5 now proved.
Trying one or two h for each q mod 40 and M mod 4 gives a finite
list after intersecting the low and high formula sets. Q=1, mu=1
needed h=63 to avoid a positive interval error in high phases.
Eighteen formulas remain. A stronger check_chains.cpp --five mode
uses W on y=z too, for k<=11 and l<=10. The CRT tests in five.txt
work for all 18, including n=5U+32 in the difficult even phases.
The size-8 test rejects deletion of the row for case 12. New best
N<=36; h<5.6U-2^22 for N>=37 since e>=6, M>=36 for any remaining
case, prime q>2^32. Leading coefficient still 5.6. Proof and result
files in sync. Need final audit, cleanup, test.py rerun as needed.

## 11:33 UTC
Full audit and cleanup. All six positive checks and all six corruption
tests passed together. Also ran the C++ verifiers with the undefined
behavior sanitizer, including the three modes of the chain calculation.
The example in Section 2 gives the no-computer subfamily 24|n.
A final exploratory attempt to cover q=5B+1 (B=2^(M-e)) by ordinary
Section 6 families and the exponent test, without fixing e, left
compatible residue assignments in odd phases of M-e. This is a failure
of the particular search. In particular it says nothing against the
existence of witnesses for these sums.

The compact working set now consists of the paper, the certificates
and their verification code. The temporary search programs, binaries
and tables named in earlier time entries were exploratory and have
been removed. Their outputs are not assumptions of the proof. The
pre-existing forms.py is not used in verification.

### Resuming the search

* Start from Section 11 for e=6. A possible trial is a=16, c=3/80,
  5b=12q+h with q=n/64 odd. Derive the k<4 reversals anew. Both
  k=0 and k=1 need attention because the initial second coordinate
  is small. For k>=4 the phase test will also allow longer suffixes
  than in Section 11. The exact scripts check_four.py and check_five.py
  show how to translate a new set of candidate lines into finite tests.
* The C++ verifier accepts --band and a stream of L J a p d rows on
  standard input. It returns a count followed by (modulus, forbidden
  residue) pairs per row. A rejected family stops the stream. Run
  rows individually when trying new parameter sets. A starting search
  grid is a odd up to 255, d = odd * 2^j with odd dividing 2^t-1 for
  2<=t<=10, and p coprime to d. Filter via the inequalities of
  Section 6.1. For speed, precompute lines by k,l,R mod a and first
  test direct equalities. A search may use additional pruning since
  the certificates are independently verified with closed intervals.
* For any remaining affine n = lambda*U + C, fix M mod 4, take the
  bands bracketing lambda, and convert each excluded residue to
  conditions on the exponent as in Section 9.3. Look for a small
  incompatible subset of these disjunctions. The search can use
  propositional variables for each congruence with implications to
  the digits modulo its prime power factors. Always verify the result
  again with the exact recursive incompatibility test.
* The large open issue is to handle e and the prime q unbounded
  together. An improvement of one more valuation or another fixed
  range of prime chains would still leave this issue open.

## 11:35 UTC
After removing the exploration files I reran python3 -B test.py in
the cleaned directory. It exited successfully in about 130 seconds,
with all six certificates accepted and all six mutations rejected.
The final result is Corollary 13. Lemma X for the remaining prime
odd parts and a smaller leading coefficient remain open here.

## 12:47 UTC — referee repairs and a new valuation

I read audit-astra/AUDIT.md first, checked the recorded source hashes before
editing, and kept the audit directory unchanged. The missing sum in Theorem 7
is outside the residual set. I added the complement check and the direct
depth-four witness test for 88. Theorem 12 now checks strict separation for
all pairs across choices before intersecting. Two disjoint singleton lists
meeting at the smallest U exercise equality in the separation bound.
The six original certificates and mutations passed, as did the crossing
test. I reran the independent calculations in a disposable sibling copy,
moving the diagnostic print to the new list accumulation line. The logs
matched, including 74 pre-intersection sets and the count of 28 comparisons
of unequal slopes.

Section 12 now proves the whole case n = 64q with q odd. This gives
N through 37, an additive saving of 2^23, and 128 | n necessary.
For a = 16, 5b = 12q+h, the key simplification at k >= 4 is that the
third vessel cannot take part in the tie after a reversal. The other two
must have a dyadic ratio Y/x before the reversal. Inverse segments through
four steps give the required ratios. The finite calculation for k < 4
uses segments through depth 7, retaining the actual length as well as the
available budget. A phase calculation adapted from the referee's integer
bounds leaves 31 formulas. The long-phase comparison includes the infinite
endpoint and the reversal list includes every shorter suffix.

For the hardest formula n = 5U+64 with M = 1 mod 4 I searched for more
families using the low bits through k = 15. The search prefiltered slopes
by direct collisions, grouped suffix lines by residues, and concentrated
on classes of t = (M-1)/4 mod 630 still compatible with the earlier rows.
Among the useful families were a = 95, 109. The search filters are
heuristic. The exact checker only needs the 125 rows of six.txt.
A direct sweep using the referee's large.py on 2,248 size-16 triples
at M = 36..39, 52..55, 64, 79 saw 79 simultaneous failures, all allowed.
An adaptation of the referee's forward matrices with the new valuation
and cutoff reproduced the 108 full nonfactor lists, and pairwise exponent
compatibility gave contradictions for all 31 cases (107 recursion nodes).
Both C++ verifiers passed with undefined-behavior checks and all original
lists still matched. The expanded test.py passed seven positive checks,
seven certificate mutations and the crossing regression. The unrestricted
prime case is still open. Next investigate e = 7 and larger e together.

## 13:08 UTC — valuation seven

For n = 128q the same approach works at a = 32 after two changes.
I kept the ratio test on each actual segment even at small k, and
used c = 3/160 or 7/160. The latter still makes Tc at most 0.7
before k = 5. For the long phases the remaining digits must stay
inside the current rank interval by nesting. This accelerates the
search enough to use 13 early ranks when k >= 25. Repeating the
calculation without the extra nesting cut gave the same 28 cases.
An exploratory exponent search initially mixed the scales on the two
terms. The verifier rejected the affected rows. I corrected the scale,
replaced those rows, and reran both the verifier and a separate check.

The 406 choices in Section 13 suffice. On M = 37..40, 52..55, 64, 79
a direct test using the referee's large.py on 5,129 triples found 70
sums where all choices failed, each in the predicted set. The adapted
forward-matrix check agreed with the 104 ordinary exclusion lists.
Pairwise compatibility of exponent congruences gave contradictions in
all 28 cases (145 recursion nodes). The eight certificates passed,
with all eight mutations and the crossing regression rejected.
Corollary 17 gives N through 38 and an additive saving of 2^24.
At e = 8 the first search encounters nonzero error intervals even at
j = 2. I am testing the intersections of these intervals.

## 13:19 UTC — valuation eight

Section 14 extends the proof to n = 256q. With a = 64 and
c = 3/320 or 7/320, requiring every surviving branch to have zero
error left gaps for (Q,mu) = (1,0), (1,1), (257,2) in the search.
At (1,0) positive errors occurred even with j = 2. For example,
(C,h) = (3,83) gave one interval centered near 5.5 while (7,87)
gave one near 5.0833. Disjoint positive-error regions force at least
one exact formula for any simultaneous failure. Intersecting with
this proviso gave a much smaller list. The verifier checks both
types of separation and uses closed intervals. A second regression
test checks that intervals meeting at an endpoint are rejected as
evidence for disjointness.

The hardest exponent tests were 5U+256 in the odd phases, 5U+2304
at M = 3 mod 4, and 5U+3328 at M = 1 mod 4. I filtered candidate
families by which residue classes of t modulo 630 they could still
help to rule out. At 3328 the search for a contradictory subset
was faster with the full list of 18,022 distinct short clauses
than with smaller prefixes. The final proof is independent of the
search. All 227 nonfactor lists matched the forward-matrix check
and the separate pairwise compatibility test contradicted all 24
cases in 3,231 recursion nodes. The first draft of the interval
code had a local variable shadowing the phase radius. This raised
an exception on execution and was fixed before verification.
Corollary 19 gives N through 39 and the additive saving 2^25.

## 13:26 UTC — testing and prime chains

The expanded test.py passed all nine certificates, all nine mutations
and both regressions. A search with ordinary Section 6 families in
[5.5999,5.6] still admitted simultaneous blocking residues for the
first 8,719 distinct short clauses tested. Thus that search gave no
strict improvement of the leading coefficient. I also tried bounding
the density of the remaining residue classes by conditioning on
small primes, then multiplying bounds on disjoint sets of moduli.
The resulting estimates were much weaker than direct counts suggest.

For a larger prime bound I grouped exclusions by h and sieved blocks
of odd integers. For B = 2^30 through 2^34, the original 3,097
families left 480, 969, 1,875, 3,606 and 7,100 prime chains. I used
the same slopes on more precise bands, scanned earlier search outputs
and searched for slopes targeting the surviving residue profiles.
The last five for this search were q = 21602103253, 43020580333,
43229793571, 43230691871, 86623396567. Suitable odd first vessels
were 181, 211, 191, 227, 197 respectively. The search estimated
windows in floating point. Recomputing the actual closed interval
tests rejected some of these windows. After discarding or narrowing
them and pruning redundant families I obtained 436 additional rows
for full verification with the original rows.

## 13:37 UTC — extension to 2^37

All 810,894,849 further prime chains passed the full integer sieve.
Deleting (50000,56000,233,1875,7936) gave q = 5368983043 as the
first uncovered prime. All 436 full exclusion lists matched the
forward-matrix implementation with no valuation refinement. A separate
prime-counting recurrence on floor quotients agreed in each band,
giving 28,682,607, 55,646,387, 108,061,519, 210,012,762 and 408,491,574.
Theorem 20 and Corollary 21 now give N through 44.

The direct experiment for Section 14 used M = 38..41, 52..55, 64, 79.
I sped up the referee's large.py search by precomputing forward
suffix lines for k below 6 and checking possible y before exploring
the suffix. At M = 38 the unmodified search agreed (1,259 triples,
seven sums where all choices failed). In the faster run, among
12,358 triples there were 58 sums where every choice failed, all
allowed by Section 14. This is a diagnostic outside the proof.

Now trying n = 512q at a = 128 with the extra five bits from
Theorem 20. The difficulty at small k is the length 13 enumeration.
A forward matrix calculation pruning by projected x reduces this to
about 17 million words at the last length. The interval calculation
at large k is under way.

## 13:42 UTC — widening the endpoint calculation

The necessary congruences for an offset D have a particularly simple
form. For each blocked residue b mod h, look up D in the doubling
orbit of 28-5b mod 5h. The index gives the exponent class, its
remainder mod 4 is automatic. With this lookup and the referee's
pairwise compatibility test I could check 4,194,304 offsets. The
original 142 rows left 53 gaps, the first at D = 445457. I found
52 additional rows and checked the union in check_offsets.cpp.
The Python orbit and exponent tests independently found all 53
failures on the old rows and covered those gaps and 15,915 sampled
offsets with the new rows. All 52 new lists of excluded classes
agreed with the forward matrices. Theorem 22 gives the additive
saving 2^30 before using valuation nine.

## 13:56 UTC — valuation nine

For n = 512q, taking a = 128 and the minimum M = 44 works.
The forward enumeration visits 16,988,848 words at depth 13 after
pruning. I also implemented the reverse computation with inverse
segments for this test. Both gave the same two sets of forbidden
residues, leaving 9 and 18 allowed residues for C = 3,7. For the
prefixes, 2,201 choices across the 1,024 combinations of Q and
phase leave 27 formulas. The complete phase and exponent verifier
passed. This gives Theorem 23 and Corollary 24, through N = 45
with a saving of 2^31 for N >= 46.

The first attempt to assemble nine.txt used some search outputs
while they were still being written. A separate exponent check
rejected the list at case 10 (q = 5B+7, M = 2 mod 4). I rebuilt
it using completed searches. The forward implementation agreed
with all 584 ordinary exclusion lists, and the separate test using
pairwise congruence compatibility contradicted the 27 cases in 2,777
recursion nodes. The 65 other rows are factor tests. The combined
test and mutation run is in progress.

## 13:57 UTC — trial of a = 256

At k < 8 the forward search through depth 15 visits 268,810,916
words at the last depth. It leaves only r = 101,165 at C = 3 and
r = 7,37,39,71,101,135,165,167,199,229,231 at C = 7. For each
of 512 unit classes Q mod 1280 the short-phase sign and precision
tests still admit 21 choices. I am testing whether the resulting
long-phase lists are usable. In a separate trial several slopes
with C proportional to a failed the short-phase sign test even
at Q = 1, including C = 384 and 512. This failure alone says
nothing about actual states.

## 14:07 UTC — the size-256 prefixes

C = 7 alone leaves overlapping positive-error regions. I added
C = 13 and kept the exact tests modulo powers of two and 5 after
clearing denominators. A first assembly of the verifier missed the
filter that integral 2^45 times the slope forces integral intercept.
It rejected the proposed list of cases. Restoring that necessary
condition and keeping the new congruences made the lists agree.

The same rank recurrence at j < 21 is expensive in Python. I kept
the generation of all transitions in Python and implemented the
nested recursion in `check_prefixes.cpp`, using integers. I compared
the exact sets and interval unions with the Python implementation on
eight choices, including both occurrences of the extra slope below.
All eight agreed. The programs need only the supplied choices, so
the search and its approximations play no role in verification.

## 14:23 UTC — two fewer cases

The first 42 formulas include q = 5B + 19 in phases 1 and 3, with
B = 2^(M−10). At Q = 19, adding C = 27, h = −127 in those two
phases removes both cases. Here k = 6 is special since Tc = 1.35.
Allowing either sign of the residue and omitting the interval test
at this k still gives enough allowed residues. The forward and
inverse calculations of the forbidden sets agree at all three
slopes. There are 5,013 choices in the resulting table, and
the union of possible simultaneous failures has 40 formulas when
the phase is included.

## 14:31 UTC — exponent search

The remaining issue was the supply of Section 6 families for the
special values near 5U. I tried subdividing the range of slopes
according to the first eight values of k. For a fixed a, the
requirements from a line at a fixed residue forbid intervals.
Intersecting their complements before enumerating fractions is a
useful speedup. I also tried larger denominators and doubling periods
in scratch searches. No uniform proof for large primes emerged.
Only rows passing the ordinary exact verifier with its stated
parameter bounds are used below.

The exponent search improved considerably when I separated
t = (M−mu)/4 into its 630 residue classes. This gave full coverage
of 37 cases and initially left 14 residue classes in cases 1, 3 and
21. The first independent check matched the ordinary lists on all
765 rows then used, and checked the unbounded part of the exponent
test by pairwise compatibility.

## 14:34 UTC — B = 2^35

The 3,097 original rows and first 436 extra families left 372 gaps
among 795,136,739 primes in the new interval. Another 223 rows
closed those gaps. The independent forward calculation agreed on
all 223 exclusion lists. A separate prime-counting recurrence on
floor quotients also gave the same count. With 659 extra rows the
integer verifier passed on 1,606,031,588 further prime chains. This
extends the odd part range to 2^38. The previous mutation at
q = 5368983043 is covered by other rows now. Removing the row
(50000,50476,53,55,56) left q = 5370405277 uncovered.

## 14:47 UTC — six exponent classes and a bounded check

Using more rows at fixed t mod 630 removed seven classes.
Subdividing t = 306 + 630s by s mod 13 in case 21 gave enough
rows to remove that class too. The verifier recomputes the whole
contradiction directly, starting with t = 306 mod 630.

For the six classes left I tried ruling out exponents below a
cutoff by tracking the least nonnegative representative at each
step. An initial scratch search had a missing gcd table entry
at zero and gave spurious one-row answers. I replaced the lookup
with gcd and regenerated the proposed rows. The final verifier
uses Python integers, with and without the bound as specified in
Section 18.3. It verifies all t below 2^80 even on the six classes.
I added a regression for a simultaneous lift whose least solution
is 32, using exclusive bounds of 32 and 33.

The resulting ten.txt has 1,171 ordinary rows and 65 factor rows.
A separate forward program agreed on the 1,171 complete lists.
For the unbounded tests I used the independent pairwise compatibility
recursion on directly evaluated powers of 16 (11,752 nodes).
For each bounded test I instead substituted t = r + pj on each
branch, computing a new upper bound on j and transforming each
remaining option into a congruence on j. These six trees took 8,594
nodes altogether. Both checks passed. This leaves q = 5B + 1 or
5B + 13 only, with M > 2^82, when e = 10. It gives no such bound
when e is larger.

## 14:52 UTC — trials beyond the six classes

More bits of the short-prefix residue did not remove the exceptional
cases I tested. For instance at Q = 1, C = h = 7 the same two
possible boundary events at k = 8 and 9 persist through 28 bits.
I also tried a mixed even first vessel a = 2^f A with A odd, b
odd and b congruent to a fixed multiple of n modulo A. Some
fractions passed a search restricted to k through 18. None of
the candidates in the initial grid survived the full periodic
tail tests. This is a failure of those sufficient conditions.
I started a sieve for B = 2^36 and an extension of the offset
calculation in parallel with the test suite.

## 15:04 UTC — wider uniform ranges

For B = 2^36 the 3,756 earlier rows left 350 uncovered among
1,548,865,435 primes. The search gave 247 further rows. The
separate matrix checker agreed on their exclusion lists. The
enlarged `--more` test with 906 extra rows checks 3,154,897,023
primes over all seven bands. I split the sieve by the block index
modulo 4. The old mutation no longer offered a reliable test of
the combined list. Removing all 906 extra rows leaves 5368983043
uncovered. The six original certificate files still match their
referee hashes.

The endpoint test with 194 rows left 11 gaps in
10485760 <= D < 41943040. Another 12 rows sufficed, giving
64 rows in wide.txt and 206 in all. Their exclusion lists
agreed with the forward calculation. The Python orbit test
confirmed each of the 11 gaps with the old list, excluded all
11 on the enlarged list and checked another 4,000 sampled offsets.
The complete integer test passed for the 16,777,216 offsets.
Dropping wide.txt's contents still leaves 445457. This range
and the valuation-ten reduction give the 2^34 improvement in
Corollary 26.

## 15:10 UTC — isolating one prime

For B = 2^37 the separate floor-quotient recurrence gives
3,019,151,312 primes. A block sieve with the first 3,756 rows
left 740. I found 377 rows to handle 738 of them. For the last
two, I tried computing allowable intervals of alpha using the
actual ratio q/B for the first eight pair counts, including the
necessary odd-modulus tests. My first scratch program addressed
an empty residue table at modulus 1. After correcting the index,
it gave a new row with a = 199 and alpha = 449741/491520 for
q = 689402350411. Its band can be restricted to [5.0160,5.0161].
The forward program agreed with the full exclusion lists for all
378 new rows. A separate check on the 740 candidates using the
lists confirmed the 739 successes and verified that the remaining
prime is excluded by every applicable row, including the 247
found at B = 2^36.

The single gap is q = 688650664411, q/B = 5.0105930452...
For N = 49 the sum to test is 1410356560713728. More precise
necessary conditions for the ordinary family method at very
small k, first vessels outside its search range, or a construction
specific to this prime might help. Neither the inability to find
a row nor the verified gap implies pourability. For larger odd
parts the general case is still open.

For the exponent cutoff I also compared 10,000 small random systems
of congruence disjunctions against direct enumeration with the
same starting class and exclusive bound. All agreed.

## 15:16 UTC — verification after the referee

The combined run passed all 13 certificates then in the suite
and their mutations, including the final ten.txt, the crossing
case and the touching-interval case. It took about 31 minutes
while other searches shared the same six cores. The larger
prime and endpoint calculations were checked separately as the
lists grew. The final script includes those enlarged lists, the
extra prime interval and the exclusive-bound regression.
The run for the original small data again checked 307 residual
sums plus the nonresidual 88. The 14 independent referee log
files produced from the disposable copy matched the archived
logs byte for byte. All six original data files still matched the
recorded hashes. These comparisons concern the referee's scope.
The new valuation and prime-range extensions have no external audit.

The final two sieve runs passed. The first seven bands gave
3,154,897,023 primes covered. In the last band the verifier
confirmed 3,019,151,311 successes and exactly one gap. Omitting
last.txt's rows exposed q = 687200855947. Across the combined
and separate runs all 14 certificate checks and 14 mutations
passed, as did the three regression tests.

## After the second referee

The [second report](audit-astra2/AUDIT.md) supersedes the six-class
description in the 14:47 entry. For an independent check of those
six classes, take $t=r+630s$ and $M=\mu+4t$. For each modulus $h$
from the ordinary rows of `check_chains --ten` evaluate
$5+\delta 2^{10-\mu-4r}(2^{-2520})^s\bmod h$ over one period.
Keep matches to unit exclusions. For a factor row keep the
nonzero values modulo the factor. Select a residue from a shortest
remaining row and filter the other rows by pairwise compatibility
modulo the gcd of the periods. Recurse on all possible selections.
At $r=126$ in case 21 no selection survives. Each of the other five
classes gave a simultaneous solution checked by substitution into
all its rows. This concerns only the congruences. The main checker
reproves the exclusion without a bound and checks $t<2^{80}$ for
the other five classes.

For $q=688650664411$ a direct check confirmed primality and an
exclusion in each of 1,735 applicable ordinary rows. The second
referee's [new triple](audit-astra2/N49.md) closes the case at
$M=48$. The Section 19 checker agreed with direct search on all
ordered positive triples of sums 3 through 70 at depths 0 through 6
(383,180 tests). It rejected each shift of the second vessel by
$\pm1,\pm2,\pm3$ with an opposite shift of the third vessel.

The permanent mutation adds two units to the second vessel and
subtracts two from the third. Running the same check to depth 47
accepted that neighbor. With A, B, C denoting the vessel left
untouched at each pour, the following 48 moves give a tie.

```text
AAACCCCCBBCBCCBBBBCBCCCBCCCCCBCCBCCCCBBCCAAAAAAA
```

Direct replay gives $(140737488355328,634809536179200,634809536179200)$.

Both modes of `check_reversals.cpp` reproduced the allowed counts
(9, 18 for size 128 and 11, 32, 57 for size 256). The valuation-nine,
valuation-ten and Section 19 checks passed and rejected their
mutations. The crossing, touching and exclusive-bound tests also
passed. All earlier certificate files match the second audit's hashes.
