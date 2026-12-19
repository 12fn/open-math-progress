# Second referee report on double pouring with three vessels

**Verdict — SOUND WITH GAPS**

Both defects in the [first report](../audit-astra/AUDIT.md) are fixed. **All three ranges requested for review pass**. The revision actually reaches every residual sum with $1024\nmid n$. The only proof correction I require is a factor of two in a later estimate for $v_2(n)=10$. A weaker inequality proves the same cutoff, so the submitted certificates need no change. I found no counterexample to a theorem in the revision.

| Claim in [RESULT.md](../RESULT.md) | Finding |
|---|---|
| Every composite odd part, without a size restriction | Pass. The block estimate extends the finite calculation to arbitrary lengths. |
| Every odd part below $2^{40}$ except $688650664411$, uniformly in $e$ | Pass. I found exactly this one gap in 6,204,690,242 prime chains. |
| Residual sums with $64\nmid n$, and the stronger $1024\nmid n$ | Pass. The corrected separation test also works in the extensions. |
| $e=10$ through $M=2^{82}$, and outside the listed six residue classes thereafter | Pass with correction 1. The same data can exclude one more class. |
| Proposition 3, the multiples of 24, density and the endpoint subfamily | Pass, with the indicated band and index restrictions. |
| $h(N,3)=5\cdot2^{N-1}$ through $N=48$, the bound for $N\ge49$ and the one remaining sum at $N=49$ | Pass with correction 1. The statement about the remaining sum describes the submitted argument. |

**Additional result of this audit.** I found a 48-safe state for the one remaining sum at $N=49$. With the correction below this gives **$h(49,3)=1407374883553280$**. See [the separate proof and independent checker](N49.md). The uniform prime-chain exception is still real. The general conjecture remains open here.

## Scope and evidence

I use **G** for [grind2/proof.md](../proof.md), **R** for [RESULT.md](../RESULT.md), **P** for [the parent proof](../../proof.md), and **A** for [lemmaX/proof.md](../../lemmaX/proof.md). The base identified by G is `research/double-pouring-three-vessels/` at `4b4bab0f0285435e5f7a6cb89e4187e816a97a47`. The [input hashes](input.sha256) identify the actual files and line numbers reviewed. I used the local definitions and the local proofs, with no external lookup or history operations.

I reviewed the mathematical reductions, the implementations and the correspondence between them. I recomputed the finite bounds, sieve, phase reductions and covering tests independently from the numerical inputs. I also ran the supplied suite in a disposable copy. [The replay log](replay.log) contains all 14 acceptances, their 14 intended rejections, the crossing and touching regressions and the exclusive-bound test. The nonzero subprocess exit printed for the damaged `wide` input is part of its expected rejection. [NOTES.md](../NOTES.md) records a sequence of different search states. I checked the final claims and reproducible intermediate counts identified below. Timing reports, discarded search grids, unpublished random draws and earlier versions of the code are outside the evidentiary basis of this report. These are computer-assisted paper arguments.

## Findings in the revision

### 1. Incorrect lower bound in the small-$k$ argument

**Minor proof gap, repair required.** G 2424–2435, especially line 2430, in Section 18.1. This justifies the depth limit in [check_reversals.cpp](../check_reversals.cpp), used in Theorem 25 and Corollary 26. It has no bearing on Theorem 20 or the results through valuation nine.

The exceptional subcase $(k,C)=(6,27)$ is included in the claim $n/x>5\cdot 2^{15}$ for $l\ge16$. At $l=16$ we have
$$
 \frac n x=\frac{\nu TH}{a}=\nu\,2^{6+16-8}=\nu\,2^{14}<5\cdot2^{15}.
$$
This parameter combination occurs even on legal prefixes. Take $M=49$, prime $q=2748779074579$, $n=1024q$, $(Q,\mu)=(19,1)$, and the listed $(C,h)=(27,-127)$. Double the first vessel 27 times against the third, then pour six times on the other pair. [tables.py](tables.py) checks all comparisons and obtains
$$
 (34359738368,\ 985196780065856,\ 1829518632564672).
$$
Here $n/x=2748779074579/33554432$. Neither other entry can reverse at this point. The example tests the estimate used to exclude a reversal.

**Repair.** Replace $2^{15}$ by $2^{14}$ in that line. Both $k=6,7$ then satisfy the bound. The term of magnitude at least $0.3n$ still dominates $(4T+1)x$, since $0.3\cdot5\cdot2^{14}=24576>513\ge4T+1$. Equivalently use $Tx\le U/256$ directly. The cutoff $l\le15$ follows with room to spare. No extra suffix length needs checking.

### 2. One listed exponent class can already be removed

**Low severity, precision of the open set.** R 20–21 and 54–57, G 2598–2624, [check_ten.py](../check_ten.py) 568–578, [check_five.py](../check_five.py) 266–273 and the `14:47 UTC` entry in NOTES. The driver supplies six classes as inputs to the bounded check. It establishes exclusion outside those six and a lower bound inside them. It never requires each exempted class to have an unbounded solution. G 2624 correctly describes the table as necessary conditions only.

In case 21, the disjunctions are **incompatible even without a bound** at $t=126\bmod630$. This removes $M=4t+3=507\bmod2520$ for $n=5U+13312$. My [independent computation](powers.log) tried all 630 initial classes in each of cases 1, 3 and 21 without a bound. [extra_class.py](extra_class.py) separately takes the submitted clauses and calls the submitted `incompatible` without a limit for the three entries in case 21. It returns true only for 126 ([output](extra_class.log)).

| Sum at $e=10$ | Classes of $M\bmod2520$ still compatible with these disjunctions |
|---|---|
| $5U+1024$ | 1103, 1343, 1825 |
| $5U+13312$ | 227, 867 |

The log supplies a simultaneous $t$ for each of these five classes, checked by direct modular substitution into every row as well. None has a simultaneous solution below $2^{80}$. Compatibility alone does not establish primality of $q$, failure of the constructed states or a counterexample. R's six-class containment is valid. To state the sharper result, delete 126 from the case-21 exemption and 507 from the summary, and change the counts of exempted classes accordingly.

### 3. An arithmetic bound needs its scope specified

**Low severity, exposition only.** G 2513–2530, [check_powers.py](../check_powers.py) `long_tests` and `ten_leaves`, [check_prefixes.cpp](../check_prefixes.cpp) `Test::read`. The bound $T_0JH\le2^{48}$ holds for the actual input records after the Python filters. It does not follow just from taking the least representative with the given phase. For example $j=20,l=10,\mu=0$ gives $k=22$ before filtering and $T_0JH=2^{52}$. There is no explicit check of this product in the submission.

[sizes.py](sizes.py) checked all 33,035 filtered records. The maximum product is $2^{48}$, the maximum $J$ is 1024, and $|(m_2/2+\rho)J|$ needs at most 43 bits ([output](sizes.log)). One can also avoid reliance on this observed bound. From $k\le\max(25,48-j-l)$ one gets $T_0\le2^{48}$ and $T_0JH\le2^{55}$ before filtering. Thus $(T_0+1)J<2^{56}$ suffices for the term. The other bounds and the 128-bit range comparisons still work.

### 4. Stale sieve comment

**Cosmetic.** [check_chains.cpp](../check_chains.cpp) 188 describes six larger bands and two sets of rows. The loop at 209–210 covers **seven** bands with two files in `--more` and one further band with three files in `--last`. G 2136–2183, R and the code agree. Update the comment.

## Disposition of the previous two defects

* **Theorem 7, fixed.** G 742–752, R 66–68, [check_small.py](../check_small.py) 28–44. At $M=4$ the only $8\bmod16$ sum in the band is 88. Its only candidate gives $88-4=84$, with $8\nmid84$. The checker now subtracts the residual set from all such band sums at $3\le M<12$, requires exactly $(4,88)$, and verifies $(1,35,52)$ separately through depth four. For $M\ge5$ the $k=2$ criterion works. My search confirmed this complement and all 307 residual witnesses.
* **Theorem 12, fixed.** G 1462–1481, R 69–72, [check_five.py](../check_five.py) 190–220 and [test.py](../test.py) `crossing_formulas`. For each fixed $Q,\mu$, the combined short and long list for every choice exists before the pairwise check. Unequal slopes satisfy $|A-A'|2^{35}>64|B-B'|$ across choices, so cannot cross at any larger $U$. Equal slopes agree at one $U$ only with equal intercepts. Empty lists and single choices are handled correctly. Only then does the code intersect tuples. The regression forces equality at $U=2^{35}$. Independently I obtained 35 distinct unscaled slope/intercept pairs across 74 choices, minimum unequal slope gap $1/192$, maximum absolute intercept 544 and 18 simultaneous triples. Even $2^{35}/192>2\cdot544$ suffices. [Additional regressions](regression.log) force crossings at twice the minimum $U$ in all six valuations 5–10 and singleton intersections of closed intervals in 8–10.
* [tables.py](tables.py) compares the hashes of the six original certificate files, `check_divisor.cpp`, P and A to the first audit. They agree. The corrections are present in the proof and the active verification paths.

## Underlying reduction and composite odd parts

**P 28–82, 85–256, A 73–186, 203–214, G 12–20.** A pour replaces $x\le y$ by $2x,y-x$. A first zero from a positive state is preceded by a tie. The reverse implication takes one more pour. Thus testing depths 0 through $M=N-1$ inclusive is exactly right. The maximum defining $h$ requires all states at the proposed sum to be pourable, and one obstruction at each larger sum.

P's lower bound follows by pairing the two odd entries when necessary, halving an even state and lifting. For P's first-vessel-1 construction I checked the affine windows and final pair test. A mixed word with a pair step before the last doubling has $(1-2\theta)x\le U$ in the critical even phase. A final pure block of $k$ pair steps forces $5t-2^{k+2}=-1$, using $n-2^{M-k}>4.75U$ for $k\ge2$. The binary subtraction prefix realizes the converse. This gives the exact residual criterion in G 460–466. In A the $5/14$ start enters the $2/7,3/7,1/7$ cycle. In particular the tight comparison in its second phase is $0.75U< n/7$ for $n\ge28U/5$. The upper tail uses only the sufficiency direction of Theorem A. The [old report's auxiliary findings](../audit-astra/AUDIT.md#other-issues-in-the-supporting-material), including A's $M=0$ problem in Proposition N(b) and the old exploratory scans, are outside these dependencies.

**G 58–233.** Before a reversal, a pair step appends a bit to $m$. A doubling averages $\theta$ with $(m+\epsilon)/T$. These operations give (1), the strict inequalities in (2), and (3) by substitution. In the divisor argument the interval of length $p$ represents every nonzero class with positive contents even at $n=3p$. Modulo $p$ the other two entries remain nonzero and opposite, so a tie needs a reversal. An inverse pour has nonnegative columns and halves one entry, giving dyadic endpoints. A vertical pulled-back tie fixes $x/n$ to such an endpoint and would imply $q\mid a$. Hence $v\ne0$. The width bound and $p\mid v$ force $l\ge t=\lfloor\log_2 p\rfloor$.

For $P=p/2^t\le5/3$ with $p\ne3$, the thirds slope and $\nu/\lambda>3$ leave only the positive $1/3$ at $m=0$. Above that threshold $5\beta>2-2^{-t}$ rules out extra steps at $k=0$. For $k\ge1$ I checked the floor and ceiling inequalities separately. At $k=1$ only the larger label with $m=1$ can work. In phases 0 and 2 the distance is at least $2/5-1/120$ before the change at $R$, with $k=2$ handled separately. In phase 1 the relevant upper bounds are below $1/2$ for $k\ge5$. In phase 3 the minimum distance $1/6$ excludes another step since $5/6$ exceeds both relevant upper bounds. The later thirds phases are excluded. This yields $l=t$ and the claimed $3+2\lceil t/4\rceil$ count. With exactly $t$ suffix steps the positive multiple of $p$ is $p$ itself. Equation (5) loses at most one class per row and prefix type, including when $p^2\mid n$.

[hand.py](hand.py) also tests the limiting odd mantissas through $t=128$ and enumerates the initial permutations and free move for 5 and 7 ([output](hand.log)). For 3 the possible $k$ are 0, 1, 3. The bounds exclude $3y=x$, and $4x<n$ eliminates $3y=n-x$ except at $k=0$. The lost class there is at most $n/3-U/2\bmod3$, as used by R. For 5 the four possible signed rows lose at most three residues after the size cut. For 7 the two rows and the cuts at $k=0,1,3$ lose at most five.

**G 235–453, [check_divisor.cpp](../check_divisor.cpp).** I checked the six sorted transitions with multiplicity. A middle update staying between the extremes fails the strict normalized width test. The gcd of differences can only acquire factors of two and cannot lose a factor. Retained entries are distinct, so specifying the final rank assignment recovers all preceding labels. For the split, the cyclic differences of $(0,1,2)$ give $(-1,2,-1)$ and all six column pours correspond bijectively to row updates. The positive mass of a zero-sum triple equals its greatest absolute entry. Hence $WV\ge p$ and the normalized product is at least $P/2$. The possible second column components are spaced by $W$ by coprimality. An interval of length $2^{g+2}$ admits at most two at even $t$ and one at odd $t$. The initial entry 2 identifies $y$, leaving two assignments. This accounts for the factors 4 and 2 with no further permutation factor.

For inverse iteration the only equal-parity pair determines the two coordinates involved. For an adjacent pair, undoing just the middle would leave too much width. For extremes both inverse possibilities on the applicable side of the midpoint must be counted. This gives the maximum of two individual maxima and two sums. The code uses outer rectangles and the correct half-open endpoint. For short splits it uses upper bin endpoints in the product test. The long block extension truncates the row side and undoes the column side, so the relevant shorter widths are at least as large. Increasing $t$ by 60 preserves parity and multiplies the phase allowance by at most 3 from $t=30$ on.

[divisor.cpp](divisor.cpp) independently changes and sorts coordinates and constructs the grid images from test points with fractional parts 0 and $7/8$. For the integer linear forms used here the sum of absolute coefficients is at most 4 and the denominator is 1 or 2. The inward displacement from a missing endpoint is thus less than one numerator unit and attains the correct extremal floor. I reproduced all 88 rows exactly, including minimum direct slack 4, $A_+=29825571934460$, $A_-=6924$ and $2^{60}-3A_+A_-=533384724384243856$ ([log](divisor.log)). The strict inequality propagates to all lengths and gives fewer than $p-1$ lost classes.

## Prime-chain families and the extension to $2^{40}$

### Why a passing row works for every exponent

**G 455–627, [check_chains.cpp](../check_chains.cpp) 33–187.** For $M\ge12$ a power of two is outside the open band and $e>M$ would give an even integer in it. Write $B=2^{M-e}$. For prime $q$, odd $a$ and $q\nmid a$ imply $\gcd(n,a)=1$. The prescribed floor gives $\beta n-b=a\{\alpha n\}$, so both choices of tracked label have an initial parameter in $[0,1]$. The lower bound on $\beta$ and $\beta\le1/2$ ensure strict positivity.

I checked these possible sources of false positives in a coverage test.

1. **Losing a tie before the first reversal.** Both labels are tried. For the other-pair equality the congruence is $2(Tr_0-m)=1\bmod a$. The term $(m+1/2)/T$ is in $[0,1]$ for a real prefix, so replacing $H$ by 1 contracts the test into that interval. For refined modes from valuation five on, the small individual $k$ instead test each $l$ and contract to $l=11$ above it, with the unrefined check there. The direct tie with $x$ is included at every budget.
2. **Truncating the suffix.** The two inequalities of (9) enclose zero. Any $l\ge11$ that permits $0<y\le x$ passes (9) at 11. The checker rejects a row if that happens. The skip for $x\ge n$ is valid on the whole closed band and cannot discard this depth cutoff. The integer offset radius includes every possible floor offset, also for the other-pair test because $|Tc-m-1/2|\le aS/(LH)$ at the tested depth.
3. **Omitting inverse words.** The starting segments are the three pair equalities. The seven lifts are all six directed inverse pours and a doubling of numerators to retain a shorter segment. The final lift is the inverse of the forced reversal. At denominator $2H$ the cross product gives $(2H(y-Y),2H(j-i),jy-iY)$. The sign of the gcd makes $v$ positive. Vertical lines are impossible as above. Projecting $x/n=a/(TH\nu)$ gives (10). With the direct line's endpoints $0,H$ this says $x/n\le1/2$, as it should. Sorting by the smaller endpoint justifies the early break.
4. **Dropping a residue.** With $R=Tr_0-m$, the congruence $av\mid(w-vR)n-ux$ first gives $a\mid w-vR$. Divide by $a$, reduce modulo the odd part $h$ of $v$, multiply by $TH$, then cancel $2^e$. The result is $zTHq=uB\bmod h$ with $z=(w-vR)/a$. Replacing $R$ by its representative modulo $a$ changes $z$ by a multiple of $v$. A prime common to $z,h$ would divide $w$ and, by the congruence, $u$, impossible for the primitive triple. Thus a nonunit coefficient makes the line impossible. Modulus 1 would exclude all $q$ and is a rejection. The prime sieve keeps nonunit **answers** as well, important for small primes.
5. **Infinitely many pair counts.** $d\mid2^{k+sP}-2^k$ in a periodic group. With fixed floor offset this preserves $Tc-m$ and $R\bmod a$ since $c-r_0=\pm ap/d$. For $T\ge512$ a nonzero lower numerator fails (10) and a positive upper one suffices. The remaining tests are affine in $\nu$ and $1/T$ with fixed offset. The two band endpoints at the first representative and in the limit enclose all later values. Repeated modular halving $P$ times gives the full orbit under $2^{-P}$. Keeping even offsets infeasible at the representative is safe.
6. **Using the valuation refinement in the wrong phase.** G 1179–1201, 1506–1517, 1783–1793, 1965–1971, 2111–2116, 2374–2383, 2584–2596. The identity
   $$avW=vTb_0-(vm+w)n+(vm+u)x$$
   has right-side valuations at least $k+v_2(v)$, exactly $t=e+v_2(vm+w)$ for a nonzero middle coefficient, and at least $j$. The strict tests $s=t-v_2(v)<k$ and $t<j_*$ ensure a unique minimum. Negative $s$ is impossible. Otherwise all digits from index $s$ on lie in the width-$2^s$ block about $m$ divided by $T$. Expanding by $2^{s-j_*}$ covers the earlier terms. `tooLate` implements this with strict disjointness and never refines a grouped phase. For $e=4,5,6,7,8,9,10$ its respective last $k$ are $11,11,15,15,15,17,18$. The largest representative has $k\le28$. The unpromoted $vm+w$ is evaluated only after the refinement guard, hence at $m<2^{18}$, $v\le2^{11}$ and $|w|\le2^{22}$. The general offset is promoted before multiplication. The 128-bit interval products have ample room, using $T2^{j_*}\le2^{45}$ in the refinement. The powers of two in these tests multiply the relevant terms before any comparisons, so there is no rounding.

**Independent check.** [data.py](data.py) reads the certificates and literal choice and case tables as data. It obtains replacement bins by evaluating the displaced rational at the minimum $U$ and checking the limit. [pull.cpp](pull.cpp) walks words of **exact** length $s$ without identity padding, updates an independent three-entry row by $C_i\gets2C_i-C_j$ and propagates both inverse endpoints. It checks incidence at both ends, rescales the projection by $2^{l-s}$, scans a wider offset range, uses the actual signed $R$ and solves with modular inverses. The projection pruning is justified below. This produced all 6,919 ordinary lists in 7,124 row occurrences across all files. The other 205 are factor tests. [compare.py](compare.py) fed all 6,546 distinct combinations of mode and ordinary parameters to a separately compiled copy of the supplied verifier with undefined-behavior checks. Every full exclusion list agreed, including nonunit residues ([log](compare.log)).

### The sieve and the single missing prime

**G 629–647 and 2130–2183, [check_chains.cpp](../check_chains.cpp) 195–end.** The bands for different $B$ are disjoint. For $B=2^{29}$ the upper endpoint is below $2^{32}$, for $2^{30}$ the lower one is above it. The analogous transitions at 36 and 37 straddle $2^{39}$. All of band 37 is below $2^{40}$ and $5\cdot2^{38}>2^{40}$. This accounts for every eligible odd prime. The strict upper limit is $\lfloor(28B-1)/5\rfloor$. No positive power of two $B$ makes $28B/5$ integral.

The base sieve starts strikes at or above the square, including 2, and checks the exact closed band and $q\nmid a$. In the extension all candidate primes exceed 255 and all striking primes are below the band. The four odd-start block progressions are disjoint and exhaustive. The last partial block reads only valid slots. The square-root list through $2^{20}-1$ suffices, and the sieve products, $10000q$ and $bB$ fit signed 64 bits. The common row tables are read only, each worker has a private sieve and output slots, and the driver joins before aggregating. Binning by $L\le\lfloor10000q/B\rfloor<J$ is safe. Even the potentially omitted right endpoint cannot occur since $q$ is odd and $v_2(10000)=4$. The exception increments its counter **only on failed coverage**. Requiring one such prime and rejecting any other uncovered value rules out a silent skip.

[primes.cpp](primes.cpp) separately generated the 82,024 odd base primes by trial division, used a packed odd sieve with a $3\cdot5\cdot7\cdot11\cdot13\cdot17$ wheel for high blocks, and activated rows by exact closed endpoints, from $\lceil LB/10000\rceil$ to $\lfloor JB/10000\rfloor$. A bit mask handles up to 64 rows simultaneously. A bit can win only after its last exclusion modulus has been tested. Remaining rows and small primes get direct tests. I also checked every 16,384th candidate against a scan and checked all primes below 256 directly.

| $M-e$ | Cumulative rows used | Primes | Uncovered |
|---|---:|---:|---:|
| 0–29 | 3,097 | 30,641,907 | 0 |
| 30 | 4,003 | 28,682,607 | 0 |
| 31 | 4,003 | 55,646,387 | 0 |
| 32 | 4,003 | 108,061,519 | 0 |
| 33 | 4,003 | 210,012,762 | 0 |
| 34 | 4,003 | 408,491,574 | 0 |
| 35 | 4,003 | 795,136,739 | 0 |
| 36 | 4,003 | 1,548,865,435 | 0 |
| 37 | 4,381 | 3,019,151,312 | 1 |
| **Total** | | **6,204,690,242** | **1** |

The [full count](primes.log) gives 3,154,897,023 additions at 30–36 and **3,019,151,311 successes** at 37. The base checker prints its count from the loop, while the two new runs enforce their prime counts. [tables.log](tables.log) also gives a direct deletion check. With the indicated cumulative files, the only passing rows for $1438594603$, $5368983043$, $687200855947$ are respectively 3097, the pair 3249 and 3569, and 4048, numbered from one. Thus the stated mutations really remove their coverage. The last row 4381 is the only hit for $689402350411$.

I repeated the sieve with extra counters for the intermediate lists described in NOTES. The [bands through 35](band35.log) give 480, 969, 1,875, 3,606 and 7,100 misses at 30–34 with the initial 3,097 rows and zero with 3,533. Band 35 gives 372 misses with 3,533 rows and zero with 3,756. [Band 36](band36.log) gives 350 with 3,756 and zero with 4,003. [Band 37](band37.log) gives 740 with 3,756 and one with 4,381. These three logs use the inclusive index arguments `0 35`, `36 36` and `37 37` of `primes`. The current no-argument run includes all these counters and checks the totals.

**The gap itself.** Trial division through the integer square root confirms $q=688650664411$ is prime. $B=2^{37}$, $\nu\simeq5.0105930452$, $q/B=8\bmod15$, and $28B-5q=405037375161$. Thus the hand and endpoint results do not settle it. Exactly 1,735 rows are in band and every one excludes it. This proves a gap in the sufficient conditions. It would be invalid to infer failure even of a particular triple solely from its exclusion.

At $M=48$, $e=11$ the situation can be checked more directly. After removing duplicate triples I found a legal tie sequence for **each of 1,547 starts**. [paths.txt](paths.txt) records them. Running `python3 -B paths.py` checks the three original family files, regenerates the set of starts and replays the words with no phase or residue machinery. Letters A, B, C name the untouched vessel. The depths are 46 for 28 words, 47 for 188 and 48 for 1,331 ([log](paths.log)). These are lengths of valid paths, with no minimality claim.

For this sum $n=1410356560713728$, I instead obtained
$$
 (512,\ 14874854351257,\ 1395481706361959).
$$
The [direct proof](N49.md) uses an independent run-length recurrence before the first reversal and a forward search on arithmetic progressions afterward. Its [full check](fixed_tail.log) passes, and [six neighboring negative controls](negative49.log) reach actual ties. This settles one member of the exceptional chain. Nothing here extends this particular safe triple uniformly to higher powers of two.

## The valuation arguments

### Hand cases and bases of the phase tests

**G 650–738.** In Proposition 3 the chosen class of $b$ makes $3y=Dn\bmod5$. A tie of the other two vessels forces $2D-3=\pm5$ within the permitted size range, and the offset is in $[1/8,7/8]$. Since $\nu/6>7/8$, neither works. A direct tie with $x$ forces $T=1$ and then conflicts with $5\mid D$. At $l=1$ the only surviving possibility requires $s=1\bmod3$. At $l=2$ we must have $m=0,D=1,T=1$. After reversal $X<Y$ and $Z>X+Y$. A further pour can only tie via $5y=3x$, $2y=x$ or $7y=n-x$, forcing $s=1,0,0\bmod5$ respectively. This proves the strict-endpoint version in R. For a residual sum with $8\nmid n$ the criterion forces $M-k=1,2$. The first two forms in Corollary 4 have odd part divisible by 3 and greater than 3. The third gives $s=2\bmod15$ and $\nu>21/4$.

**G 754–951.** Each size-2 choice yields an odd integer $b$. In (13) the bit prefix is fixed by the number of pair pours at that doubling. If $v_2(W)=s$, some digit with $i\le s$ has $k-r_i+i\le s$, since otherwise every summand is divisible by $2^{s+1}$. The ranks are nondecreasing. This is a necessary condition even if bits cancel. In (15) the boundary tests use $\Delta\ge8$ for $T=2,D=-0.4$ and the separate $j=0,1$ targets for $D=-0.2$. At $D=-0.1,H\ge2$ the half-integral case would need $j=0$, contradicted by parity. This gives (16). At $k=2$ the residue $W=2\bmod4$ forces the bound on the first two digits, and $\Delta=8$ has the favorable initial sign. At $k\ge6$ the numerator has valuation 3 for $j\ge2$, forcing the bound by the third digit. For the other pair at $k\ge3$, $W$ has valuation 1 for $j\ge3$ and 0 for $j=1$. I checked the remaining four possibilities in (17) by interval arithmetic in [hand.py](hand.py), along with the hand replacements in (12) and Section 9.3.

**G 958–1167 and 1292–1460.** At small $k$, odd $b$ and divisibility of $x,n$ give the claimed valuations of the two other entries. For short suffixes the strict width bound follows because attaining the maximum in the forced last pullback requires equal old entries at one extreme, incompatible with exact doubling of every preceding width. For size 4, at $k\ge2$ the smallest positive $D=0.2$ requires $T\ge8$, and $D=-0.2$ requires $T\ge32$. With $j=0$ no reversal is possible, and at $l=1$ integrality and $4x<n$ suffice. For size 8 the delicate small-$k$ event is $k=0,l=5$. It forces $v=32$ and $w=1$ or 3. The first violates $b\ne q\bmod8$. The second would require two coefficients greater than 25 after four updates although three updates give magnitude at most 15 and the fourth changes only one entry. For $k\ge3$ the only additional integral ratio is $Y/x=1/2$ at $l=2$.

The size-4 short test may relax a zero residue and otherwise uses its first nonzero bit. Size 8 keeps the extremal sum for each fixed rank and remaining residue. Those two data determine the future options, so the optimization is valid. In (20) a negative $z_0$ requires the minimum, and the sign test justifies evaluation at the minimum $U$. For the long tests the least actual $k$ is 16 or 17. Changes in $Tc$ are multiples of $2^{14}$ even when the size-8 representative exceeds the actual exponent. The error allowances $1/128$, $1/64$ and $1/16384$ dominate the middle digit, late contribution and target errors at the least actual exponent. The two large-index estimates are below $0.03$ and $0.006$ respectively. I checked the signs in (19), (21), (23) and the factor of $J$ in the intercept. The supplied code checks containment for sizes 4 and 8. My independent calculation gives the same 12 triples including five hand dispositions at size 4, and the same 18 at size 8.

### New suffix and prefix reductions

**G 1534–1796, 1809–1972, 1983–2117, 2240–2385, 2398–2596.** The following table gives the parameters I used to cross-check [check_powers.py](../check_powers.py) and the five valuation drivers. $M_*$ is the minimum after reducing to the large prime case. $K$ begins the large-$k$ region, $j_c$ the large-$j$ region there. The suffix depth in this table concerns $k<\log_2 a$.

| $e$ | $a$ | $C$ | $M_*$ | Depth | $K$ | $j_c$ | Bound on $\lvert D\rvert$ | Choices | Joint formulas |
|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 6 | 16 | 3 | 36 | 7 | 16 | 15 | 9 | 175 | 31 |
| 7 | 32 | 3, 7 | 37 | 9 | 17 | 16 | 18 | 406 | 28 |
| 8 | 64 | 3, 7 | 38 | 11 | 18 | 17 | 36 | 987 | 24 |
| 9 | 128 | 3, 7 | 44 | 13 | 20 | 19 | 72 | 2,201 | 27 |
| 10 | 256 | 7, 13, 27 | 45 | 15 | 22 | 21 | 144 | 5,013 | 40 |

* **Choice coverage.** Here $n=4aq$, $5b=4Cq+h$. Increasing $q$ by $5a$ changes $b$ by $4aC$, so odd integrality and $b\bmod a$ are invariant. I checked the complete unit and phase indexing, nonempty choices and initial bounds. For the last two valuations the theorem on primes actually gives $M-e\ge37$, so using 35 in the weaker lower bound is conservative. There is no dependence on a later valuation theorem.
* **Early reversals.** Both other contents have valuation exactly $k$ while $k<\log_2a$. The only candidate direct tie has $j=0,k=\log_2a-1$ and fails by size, allowing the integer subtraction in G 2420–2422. A successful suffix needs $l\ge e-k$ by strict width, hence $x\le U/4$. For $Tc\le0.7$ in the usual subcases, positivity forces $m=0$ and $z>x$. At the first omitted length $Tx\le U/a$ and $Tc n-Tx>x$. Finding 1 supplies the missing estimate for the larger $Tc$ subcases. At $e=10,k=7$ the forced first step preserves the sum of the two small contents. Their sum stays below $Hx<n/2$, so only their tie is possible. Its primitive ratio would have denominator $2^{j+1}$, impossible for $j\ge23$, $l\le15$. At $(k,C)=(6,27)$, allowing both signs and omitting the $m=0$ interval covers both possible reversing labels.
* **Suffix enumeration.** For exact length $s$ the primitive row satisfies $4a\mid vT$. Since $a2^{v_2(v)}\mid x$ in the remaining small-$k$ range, the congruence $4aw=vTr\bmod a2^{v_2(v)}$ is necessary. I checked the projected endpoint test with $R=TH/a$ and the scaled interval for $-T\theta$ when used. In the forward code `pour` preserves $P\cdot V=2^sx$. The two projected numerators are $2P_t,P_i+P_j$. All weights are nondecreasing, so $\min P>a/5$ safely prunes descendants. Inverse enumeration can likewise prune once the smaller first numerator exceeds $a/5$, after collecting the required dyadic ratios, since the final inverse at least doubles it. My inverse walk instead used the common maximum threshold 51 after depth 8, visiting 4,750,725,924 entries at depth 15 ([log](early.log)). It reproduced $\{1,9,15\}$ at size 16, the displayed sets for 32 and 64, both displayed allowed sets of sizes 9 and 18 for 128, and 11, 32, 57 allowed residues for 256. Every chosen $bq^{-1}$ passes. [suffix_compare.py](suffix_compare.py) also compared each of these full sets and each exact-length dyadic ratio set used by the supplied code. All agree ([log](suffix_compare.log)).
* **Later reversals.** At $T\ge a$ we have $n>5Hx$. The sum of the two smaller entries is initially below $2x$ and can at most double per step, keeping the third separate. Thus $w=0$ and $Y/x$ must be dyadic. A reversal needs $j\ge1$ and even nonzero $d=10D$. Substitution in (27) excludes $l\ge e-1$ for reversals. Direct ties allow $l\le e$. All exact lengths through $e-2$ contribute to the dyadic lists, with denominators dividing $a/2$. At $e=10$, $|d|(5H-1)<24a$ implies $|d|H\le6a$. The signs of $\rho$ for $y,z$ are opposite and the positive choice also increments $m'$.
* **Short phases, `check_powers.py` 99–202.** Put $Z=dTH$, $F=2CT+5Z+10a\rho-ad$. From (27) I get $\Delta=(10aW-2Th-JF)/d$. At $j_0=M_*-k-l$ one has $j_0\ge13$, so the initial closed interval for $\theta$ is sufficient. The substitutions in $W$ preserve the first $P$ bits because the changes are multiples of $T$ and $2^{e-1}m_2$, and the last term is checked at $j_0$. The size-256 reduction of $P$ accounts for the reduced denominator of $m_2/2+\rho$. The remaining digit intervals are nested. The extreme slope and the extreme weighted sum at $j_0$ may come from different prefixes, since each is an upper bound in the needed direction. The sign test then handles every larger $j$. The size-256 shortcut uses both the sign and value tests after the first forced bit. The displacement step $20a^2$ is correct because $n=4aq$ and $5U$ is divisible by that step.
* **Both indices large.** The middle term of $W$ has uniquely lowest valuation $s=1+v_2(m_2)=1+v_2(d)\le e+1$. The bound on $d$ rules out $m_2=0$ here. For indices from $s$ onward, the digit is within $(2^s+|D|)/T$ of $c$. [tables.py](tables.py) checks the strict contradiction at the minimum $J,T$ and worst $s$ in each row, so the whole quadrant is excluded.
* **Long phases, `check_powers.py` 206–330, 395–448 and `check_prefixes.cpp`.** For $T=T_0\,16^t$, the change in $Tc$ is divisible by at least $2^{12}$, covering $2^P$ in every row. This fixes the late offsets, low residues, and parity of $m_2$. The early floors persist because $m/T$ moves toward $c$. The middle radius covers all intermediate ranks and the subsequent ranks for the nesting test. Only endpoints in $1/T$ are needed. A nonzero remaining bit at $s$ after $i$ digits forces width at most $2^{s-i}$ from index $s$ on. In the size-256 root test the two unequal valuations make their minimum independent of odd $Q$. Duplicate transitions may always be represented by their least permitted rank, which allows every continuation. I checked the C++ previous-occurrence test, signed offsets, accumulation of error and the exact $JH$ conversion from an offset divided by $T$ to an intercept. For exact leaves the cuts on $n$ are in the directions that become stronger with $U$. For size 256 the cleared identity gives both the modulo-5 condition and the power $2^{\min(45+v_2(y),18+v_2(z))}$ even with rational intercept. The integrality filters follow from $U$ being a power of two.
* **Simultaneous failures.** At sizes 16 and 32 every surviving radius vanishes. At sizes 64 and 128 an empty error union or a disjoint pair excludes a common all-error point. At size 256 the code actually intersects all the closed unions, retaining singleton contacts. Thus at least one exact formula is required. It must belong to each other exact list or its interval must meet that choice's error union. The unequal-slope check precedes membership tests. The fast version compares the smallest slope gap to the full intercept spread, reverting to the pair test if needed. The four odd classes modulo 8 partition all unit $Q$ in the size-128 worker split.

**Independent calculation.** [phase.cpp](phase.cpp) uses a different optimization for the prescribed low bits, either dropping a width or taking a digit there, with a closed binary formula at width 1. It uses a common scaling $10a\cdot8192$ for long phases and keeps a separate offset and error. It can use more precision than Section 9 at short phases, and uses a least actual representative for the size-4 and size-8 long phases. It does not rely on the size-256 Python root screen. [combine.py](combine.py) reads 4,290,288 leaf records, orders the extrema of adjacent slopes at minimum $U$, merges closed intervals and sweeps their endpoints with left endpoints first. I got the same final sets ([log](combine.log)). I also parsed the printed case numbers, coefficients and phases against the driver's actual table in each valuation ([log](tables.log)). The submitted checks for $e=6$ through 10 require equality with the computed sets of possible formulas. Membership in one of these sets is only a necessary condition for simultaneous failure.

## Affine and endpoint covering calculations

**G 1169–1227, 1497–1521, 1775–1796 and the corresponding later tables.** There are two uses of $B$. In this paragraph it is the intercept in $n=(A/S)U+B$, where $S=a_{\rm primary}^2$. For an ordinary replacement row, simultaneous failure requires one of
$$
 (A-Sb)2^\mu16^t+SB=0\pmod h,\qquad M=\mu+4t.
$$
The bracketing bin is valid at both endpoints of $0\le1/U\le1/U_*$, hence on the whole interval. A putative remaining $q$ is prime and larger than all moduli. Nonunit answers may now be removed. A factor row is different. If the factor divides $q$ the composite argument applies or the prime lower bound is violated, so failure requires the **complement** of divisibility. Both the submitted and independent calculations use this polarity.

| File | Ordinary rows | Factor rows | Submitted exponent test |
|---|---:|---:|---|
| `affine.txt` | 102 | 11 | 7 cases unbounded |
| `five.txt` | 55 | 8 | 18 unbounded |
| `six.txt` | 108 | 17 | 31 unbounded |
| `seven.txt` | 104 | 13 | 28 unbounded |
| `eight.txt` | 227 | 7 | 24 unbounded |
| `nine.txt` | 584 | 65 | 27 unbounded |
| `ten.txt` | 1,171 | 65 | 37 unbounded, 3 subdivided as in finding 2 |
| `edge.txt` | 123 | 19 | 131,072 offsets |
| `wide.txt` | 64 | 0 | Combined with `edge.txt` for 16,777,216 offsets |

I checked the row counts directly ([data.log](data.log)). The program uses the rows present. It need not reject every change in a row count to certify coverage. For the exponent recursion, a current class $x\bmod m$ can meet $r\bmod p$ only if $\gcd(m,p)\mid r-x$. If $p\mid m$ that option is automatic when compatible. Otherwise the updated least representative is $x+mj$ with $0\le j<p/\gcd(m,p)$. Later refinements cannot lower it. Thus `check_four.incompatible` can omit a branch at or above the exclusive bound. When the updated modulus is below the bound, its least representative is automatically below the bound as well. Every surviving residue in the final table has odd $\mu$, so $t\ge2^{80}$ implies **strictly** $M>2^{82}$.

[powers.py](powers.py) instead evaluates $A/S+B2^{-\mu}16^{-t}$ modulo each $h$ over the full inverse-power orbit, compresses the Boolean membership pattern, and branches on distinct lifts. All required contradictions hold. [regression.py](regression.py) also checked the submitted bounded solver on 10,000 fresh systems by exhaustive enumeration with a specified starting class and limit. All agreed, including 2,811 feasible instances.

**G 1236–1288, 2190–2238, [check_edge.py](../check_edge.py), [check_offsets.cpp](../check_offsets.cpp).** Here $B=2^{M-e}$, $D=28B-5q$. The identity $(28-5b)B-D=5(q-bB)$ requires modulus **$5h$**, even if $5\mid h$. Each doubling orbit has length divisible by four because its reduction modulo 5 starts at 3. The residue of $D\bmod5$ therefore fixes the phase for all rows. A missing orbit gives no option for a family and all options for a factor. Dropping a row with a forced option is valid. The shortest-row optimization may stop counting a row that cannot become the selected shorter one, but leaves the row pending. Pairwise compatibility is necessary along a branch. Any actual common solution would survive to a leaf. The two worker progressions cover all positive odd $D$ below 41,943,040 prime to 5.

[endpoints.cpp](endpoints.cpp) instead uses the full order of 16 modulo $5h$, tabulates $D$ directly for residues of $q/B$, projects options to $t\bmod45$ and merges surviving progressions by explicit Chinese remaindering. I bounded the joint period including 45 at 36,959,433,540,529,500. Both ranges pass ([log](endpoints.log)). The old 142 rows first miss 445457. They miss precisely 53 offsets below 10,485,760. The first 194 rows cover that range and miss 11 in the extension, as recorded in NOTES. All 206 rows together leave none. The subfamily is infinite, for example $B=16^r$, $D=3$, $q=(28B-3)/5$, $e=3$ for sufficiently large $r$.

## Independent pourability tests

* [small.cpp](small.cpp) builds the unordered graph of states for each sum 1 through 640 and propagates reachability of **zero** in at most $N$ moves. It visits 7,401,831 states. The maxima within this finite range match $5\cdot2^{N-1}$ for $1\le N\le8$. Separately it constructs the residual set by arithmetic progressions and tests P's witness by direct pours on all 2,451 open-band sums at $0\le M\le11$. Failure agrees exactly with the criterion. I checked the 307 rows, 88 separately, 287 instances of Proposition 3 and 100 multiples of 24 ([log](small.log)).
* [literal.py](literal.py) and [actual.cpp](actual.cpp) check concrete triples without using the Section 6 exclusion tests. Before the first reversal the exact digit identity is $y=Tb_0-m(n-x)-aW$. One can either consume a pair bit of $m$ or take a doubling digit. Each possible final $W$ has a recursion of this form. Direct ties determine targets. After reversal the implementations follow legal comparisons, splitting intervals of $y$ or $W$ at affine crossings. Both check for a tie at the last permitted depth. An algebraic prefix giving a positive target is legal, since inverse pours from positive entries return positive entries in the required strict order. For rejection of a proposed witness one can also replay actual paths, as done above. The Python and C++ implementations matched naive zero searches on 2,000 and 2,400 small random starts respectively.
* [samples.py](samples.py), seed 774021, selects a random eligible row for a sampled prime in each indicated file when available. The first three batches contain 756, 252 and 205 triples for `chains`, `more` and `last` at $12\le M\le54$. All 1,213 pass, as do nine tests for the three mutation primes. The files added later need not cover the entire band by themselves. I also checked 488 replacement triples, 202 primary choices and 400 near-endpoint triples ([log](samples.log)). A passing primary sample is a diagnostic. The theorem only needs the combined argument when a primary choice fails.
* [stretch.py](stretch.py) tests the named primes 11, 41 and 43, the three deletion primes and $689402350411$ from the first eligible $M\ge12$ through 54, then at 80 and 160 with Python integers ([log](stretch.log)). [hand.py](hand.py) adds 296 tests each for the divisor construction, Proposition 3 and the size-2 main case. These direct checks supplement the proofs of uniformity.

## Consequences and scope of R

* The $M<3$ residual set is empty. Theorems 1 and 2 with Corollary 4 give the result through $N=33$. Each step up through valuation eight raises the first unresolved $M$ by one, since $q<(28/5)2^{29}<2^{32}$ whenever $M-e\le29$. Theorem 20 then forces $M-e\ge37$, giving $M\ge46$ with $e\ge9$. Theorem 23 raises this to 47. Corrected Theorem 25 excludes $e=10$ there, giving $M\ge48$. At $M=48$ the only remaining indices are $e=11,M-e=37$ and the unique missing prime. The $k=2$ criterion makes that sum residual. All these statements use individual exclusions above $5U$, with no monotonicity assumption about $h$.
* For a failure of R's strict upper bound at $M\ge48$, $\nu\ge28/5-2^{-14}>55999/10000$. Neither exceptional valuation-ten form is that large. Thus $e\ge11$ and $0<D\le5\cdot2^{34-11}=41943040$. The endpoint is even, whereas $D$ is odd and prime to 5. Theorem 22 suffices. The earlier additive savings use the same calculation with the corresponding minimum $M,e$ and offset bound. The leading coefficient stays $28/5$.
* The density argument in G 727–738 uses the central binomial coefficient to bound prime counts in each dyadic interval. The $e\le M/2$ contributions sum to $O(2^M/M)$, and the rest to $O(2^{M/2})$. All multiples of eight are residual for $M\ge5$, so the denominator is of order $2^M$. If $M-e\ge38$, $q>5\cdot2^{38}>2^{40}$, as claimed.
* R states the correct scope of the submitted reductions subject to finding 1 and the necessary-condition reading in finding 2. The additional [single-sum check](N49.md) raises the lower bound on $M$ for a counterexample to 49. It gives no uniform proof for $q=688650664411$ at $e\ge12$, or for arbitrary larger primes at high valuation.

## Reproduction

Run from this directory with assertions enabled. I used Python 3.12.3 and GNU C++ 13.3.0 on Linux with the standard libraries. No downloads are needed. [run.sh](run.sh) contains the build and command sequence. I ran the stages individually, with large computations overlapping within the same four-core affinity. The script runs the stages sequentially. Its optional comparison mode includes the supplied suite and the checks that import supplied code.

```sh
sha256sum -c --quiet input.sha256
python3 -B paths.py
python3 -B fixed_tail.py
taskset -c 0-3 bash run.sh --compare
```

Omit `--compare` for the independent calculations alone. [replay.sh](replay.sh) stages copies of the original sources and input files under this directory, runs `test.py` there and deletes its temporary directory. The commands regenerate binaries, logs and intermediate data locally, including about 170 MiB of leaf records. Only `fixed_tail.py` together with its import `fixed.py` is needed for the new triple. The two checks of the gap and new witness can run without compiling anything. I also ran the new witness check in isolation with just the two Python files and reproduced the output byte for byte.
