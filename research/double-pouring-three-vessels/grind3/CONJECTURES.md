# A single rational slope along a prime chain

I have one conjecture beyond the original goal. The notation
and definition of safety are in [proof.md](proof.md), §1.

**Conjecture.** For every integer $K\ge37$ and every prime
$`5\cdot2^K<q<(28/5)2^K`$ there are an odd integer $a\ge3$
coprime to $q$ and a rational number $`0<\alpha<1`$ with
```math
r=-\lfloor a\alpha\rfloor,\qquad
a/q<\beta=a\alpha+r\le1/2
```
such that for **every** integer $e\ge0$, putting $n=q2^e$,
```math
(a,b,n-a-b),\qquad b=a\lfloor\alpha n\rfloor+rn,
```
is $(K+e)$-safe. Here $a,\alpha$ may depend on $K,q$.
There is no proposed uniform bound on them. The formula puts
$b$ in $(\beta n-a,\beta n]$ with residue $rn$ modulo $a$.
Both $b$ and $n-a-b$ are positive by the inequalities on $\beta$.

This would suffice for the remaining prime case. It asks for
the same first entry and rounding rule at all valuations on
a given chain, including where the sum is nonresidual.

## Evidence

* At $K=37$ the specific former gap $q=688650664411$ works
  with $a=163$, $\alpha=28195/114688$. Indeed
  $163\cdot28195=40\cdot114688+8265$, so $r=-40$ gives
  the residue in Theorem 1. The command `python3 -B test.py`
  checks this chain and tests the changed numerator.
* At $K=38,39,40,41$ every prime in the indicated open band
  works. Here are the exact counts from §18, with the number
  of primes requiring a row beyond the 4,381 original families
  in [grind2](../grind2/proof.md).

  | $K$ | Primes | Additional rows |
  |---:|---:|---:|
  | 38 | 5,888,826,845 | 519 |
  | 39 | 11,493,185,649 | 1,020 |
  | 40 | 22,444,322,810 | 2,021 |
  | 41 | 43,854,513,318 | 4,046 |

  Run `python3 -B verify_bands.py 38 41 4`. The supplementary
  fractions are columns four and five of `b38.txt` through
  `b41.txt`. The old families use exactly this rounding rule
  by grind2 §6.1. The new rows satisfy $\beta q>a$ since
  $\beta\ge 2^{-22}$ and $a\le511$.
* At each $42\le K\le52$ the same assertion holds for primes
  with $`0<(28/5)2^K-q\le2^{36}`$. Run
  `python3 -B verify_bands.py 42 52 4`. The sieve counts and
  counts per strip are in §21. The 121 supplemental fractions
  are in [upper.txt](upper.txt). The input to the coverage test
  includes composites here, so these counts do not give the
  number of primes. Both band commands test a damaged numerator
  and a missing certificate.

In all these computations the valuation is quantified by a proof
using periodicity. There is no cutoff in $e$. My reason for
taking the stronger conjecture seriously is the persistence of
this restricted construction through four complete successive
bands. Even the fraction missed by the same original collection
stays close to one in eleven million across those bands. Each
miss has a short periodic certificate after using the actual
available number of steps in the angular test. The outer strips
give some additional evidence at larger sizes, only near the
upper endpoint. None of this estimates a probability of failure
at an untested prime.

## Attempts and obstructions

1. **Fixed periodic families.** The first 4,381 leave precisely
   the numbers of primes shown in the last column above.
   In the old test one may replace $H$ by 1 for an other-pair
   tie. At the new $K=37$ witness, $k=1,m=1,H=1$ in (3)
   gives an angular value in range, but $x/n=163/(2\nu)>1$.
   Testing feasible $H$ repairs that false obstruction. In
   general a relaxed failure of a row does not construct an
   actual pouring word.
2. **Intervals of slopes and congruence covers.** For fixed
   $a,r$ I removed intervals of $\beta$ using inverse segments
   and tried to cover all remaining residue assignments by
   periodic extensions. The search could still choose a
   blocking congruence in every tested row simultaneously.
   A compatible assignment to a finite collection says neither
   that a prime in the required real interval realizes it nor
   that every extension is blocked. This method explains how I
   found individual rows. I have no termination argument as
   the period or $a$ increases.
3. **The simple thirds orbit.** With the residue corresponding
   to division by three, the condition $3y=n-x$ in (4)
   can leave an odd modulus of three. At two consecutive
   scales the factor 2 swaps the units mod 3. A nonzero
   forbidden class then sweeps out both units if the same
   event remains feasible at both scales. The periodicity
   argument alone cannot exclude that event.
4. **Separate the residue from the slope.** The rank gap in
   §2 excludes late phases through a nonzero rational with
   bounded denominator. It needs an affine displacement $F$
   and $a\nmid FC$. Holding $q,K$ fixed makes
   $F=(q-5\cdot2^K)2^e$ grow. The estimate on $F/T$ with
   bounded $j,l$ no longer goes to zero as $e$ increases.
   The affine certificates in §§9 and 12 also change witnesses
   between exponent classes.
5. **A moving orbit and varying the second entry.** The
   transition time in §19 depends on $e$, and the first entry
   there is 1. In §§20 and 22 the first entry itself varies
   with $e$. For §20 the spacing and count require room for
   an interval of width $aY$ in $b$. Near five the test at
   $t=2,H=1,m'=1$ needs $`4\xi\nu<0.4(\nu-5)`$.
   The available margin depends on $\delta$, and the count
   does not secure it on all of (31). For §22 the two local
   rows only have the required missing classes at 2 and 6
   modulo 7. The other units remain. These restrictions limit
   even the weaker goal of finding a separate triple for each
   valuation.

The failed searches in items 2 and 3 are motivations and
obstructions to those arguments. I use no negative search result
as evidence that a prime, a slope or a pouring word exists.
