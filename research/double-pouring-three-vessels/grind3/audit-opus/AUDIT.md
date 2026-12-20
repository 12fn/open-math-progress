# Referee report on grind3 (adversarial, Opus)

Scope: only what grind3 adds to grind2 (G), the parent proof (P) and lemmaX (A).
I read RESULT.md, NOTES.md, CONJECTURES.md and the relevant parts of proof.md:
the reading guide, §§1, 3, 4, 5, 6, 8.3, 9, 12, 18, 19 (statement) and 21.
A forked sub-referee read §10 (Theorem 9) line by line, and §20 (Theorem 20)
except for the §15 identities it imports. Its scratch scripts are in `thm9/`.
All of my code is new and is in this folder. I did not run any of the authors'
checkers except `verify_constants.py`, which is pure Python and writes no files.

## Verdict: **SOUND WITH GAPS**

The exact values h(N,3) = 5·2^(N−1) for N = 50..55 hold up. The reduction to
the checked cases is complete; I found no triple that escapes it, and every
witness I re-derived and re-checked with my own exact checker was M-safe.
Nothing I found is fatal. The gaps are as follows:

* Some theorems are labelled as paper proofs although they rest on
  computer-checked cases.
* A few small steps in the proofs are mis-stated.
* My independent check of the 83.7 billion-prime band coverage is a sample,
  not a full replay. This is a remaining point of trust, not a found error.
* The §20 argument imports identities from §15 that were not re-derived.

## 1. Is the reduction for N = 50..55 complete?

N ≤ 55 means M ≤ 54. Write n = 2^e·q with q odd, K = M − e, and put the sum in
the open band 5U < n < 5.6U. Grind2 left open only prime q with 1024 | n and
K ≥ 37. It left two such cases: K = 37 with q = 688650664411 and e ≥ 12, or
K ≥ 38 with q > 2^40. At e = 10 it left only M > 2^82. Grind3 closes these as
follows.

| Case at M ≤ 54 | Covered by | Type |
|---|---|---|
| K = 37, q = 688650664411, any e | Theorem 1 (a = 163) | finite tests as in G, plus a paper argument |
| K = 38..41, every prime q in the band, any e | Theorems 5 and 18 (G's 4,381 families plus 7,606 supplementary rows, checked by a sieve) | computer |
| e = 11, M ≥ 51 (so K ≥ 40, q > 2^42) | Proposition 6 and Theorem 7 | computer (4,096 groups, 1,164 affine rows, a CRT closure) |
| e = 12, M ≥ 52 | Theorem 11 | computer (8,192 groups, 56 affine families) |
| e = 10 | G Theorem 25 (M ≤ 2^82) | already refereed |
| e ≥ 13 and K ≥ 42 | impossible, since it forces M ≥ 55 | arithmetic |

* At M ≤ 54, e = 11 forces K ≤ 43 and e = 12 forces K ≤ 42. For larger e the
  band rows cover K ≤ 41.
* The edge ranges are covered. For K = 38 the whole band lies above 2^40,
  because 5·2^38 > 2^40. For K = 41, 5.6·2^41 < 2^44, so the sieve bound
  q < 2^44 and the sieving primes below 2^22 are enough.
* The band test runs from q = 5B+1 to ⌊(28B−1)/5⌋, which is the whole open
  band.
* Bins ⌊10000q/B⌋ in L..J−1 are a conservative choice for the closed row
  bands [L/S, J/S].
* The other inputs still apply: composite q (G Theorem 1), nonresidual sums
  (P), n ≥ 5.6U (A, Theorem A) and the lower bound 5U (P Theorem 1).

**I found no gap in this case split.** For N ≤ 55 the only new inputs are
Theorems 1, 5, 7, 11 and 18. Theorems 2, 9, 10, 13–17 and 19–22 are not
needed for the exact values.

## 2. Independent computation (all code new, in this folder)

**`brute.c`: exhaustive h(N,3).** For every sum s, this computes the exact
pouring distance of every state of sum s by backward induction over all
unordered triples. Results:

* N = 1..11: every sum from 1 to 7·2^(N−1) was scanned. The largest sum all of
  whose states are N-pourable is exactly 5·2^(N−1) (`brute_N1-11.log`).
* N = 12: sums from 5U to 5.7U were scanned (`brute_N12.log`; see the addendum
  for the result).
* Pourability is not monotone in the sum. For example, at N = 3 the sum 15
  already has a bad state but the sum 20 does not. So h has to be defined as
  "the largest n", as P does, and RESULT.md's wording matches.

**`safe.cpp`: exact M-safety checker for large depth.** I designed it
independently.

* Phase A follows the vessel that has only doubled. It keeps, for each key
  (j, k, m), the convex hull of an integer parameter W that encodes the
  interleaving, so that y = 2^k·b − m(n−x) − aW. I derived the update rules
  myself:
  * vessel 1 pours into vessel 2: W += (m+1)·2^j;
  * vessel 1 pours into vessel 3: W += m·2^j;
  * a pour between vessels 2 and 3: W ↦ 2W, m ↦ 2m or 2m+1.
* Phase B starts after the first reversal. It runs a generic DFS on families
  that are affine in W, splitting each interval at every crossing.
* The hull is an over-approximation. Every candidate tie is then checked by an
  exact backward search, which requires a valid move at each step. So a SAFE
  verdict is exact.
* Validation:
  * It agrees exactly with exhaustive DFS on 7,000 random small instances
    (`crosscheck.py`, `crosscheck.log`): 0 unsound and 0 spurious results.
  * It accepts G's N = 49 triple and rejects that triple's ±2 mutation.
  * Perturbing 25 supplementary witnesses gave these results (`negctl.log`):
    * every b+1 perturbation was rejected;
    * 20 of the 25 p+1 perturbations were rejected, and 4 runs hit the 30 s
      cap;
    * none of the b+a perturbations were rejected, which is expected, since
      that change keeps the residue modulo a.
* Guard: it refuses M > 60. 128-bit arithmetic is safe up to that point.
* Limitation: it is slow when a = 2^(e−2) and b is small (see §4, item 8).

**Replays of the folder's witnesses, all exact and all SAFE.**

| What | Sample | Result |
|---|---|---|
| Theorem 1, q = 688650664411, rule (163, b ≡ 123n mod 163, b ∈ (8265n/114688−163, 8265n/114688]) | every e = 0..17 (M = 37..54) | 18/18 SAFE (`thm1.log`) |
| **All** 7,606 supplementary rows b38–b41 | each at e = 54−K (M = 54), e = 13, e = 0 and e = 60−K (M = 60) | 11,166 + 15,212 runs, 0 failures (`allrows*.log`) |
| Random band primes not in the supplement, witness taken from any G family row in the prime's bin | 40 random primes, plus contiguous windows: 150 primes at each band edge, 250 near 5.3B and 8,000 at a random point, in each of K = 38..41; M = 54 | 34,280 primes, all covered, 0 uncovered (`gfam.log`, `cov*.log`) |
| e = 11, 12: a random prime with M up to 54, trying the power-of-two choices of its (Q, μ) group in eleven.txt / twelve.txt | 42 sums (M = 51..54) | 42/42 found a SAFE choice (`pow2.log`) |
| The exceptional affine sums n = 5U + 2048B from special.txt that are prime at some M ≤ 60 | 8 sums | every power-of-two choice fails, as Proposition 6 predicts, and a periodic row of affine.txt is SAFE in all 8 cases (`special.log`) |
| Theorem 21 strip rows (upper.txt) | all 121 rows at e = 0 and e = min(13, 60−K) | 242/242 SAFE (`upper.log`) |
| Theorem 3 (a moving slope near 5.6U) | 156 random sums with M ≤ 60 | all SAFE (`thm3.log`, `thm3_ctl.log`) |

`verify_constants.py` (the authors' file) passes, including its three
mutations.

## 3. Line-by-line check of the new arguments

* **§1 prefix identity (1).** Re-derived independently; it is the basis of my
  phase A, and the exhaustive agreement confirms it.
* **§5/§18 band reduction.** The parameter ranges are larger than in G:
  a ≤ 511 and d ≤ 2^22. Positivity still holds, since βn ≥ 5·2^38/2^22 > 511.
  The bound "tail start ≤ 16" and the 128-bit bounds are plausible, but I did
  not recompute them. The "exactly the leftover primes" step depends on G's
  own `--band` code (not independent).
* **§21.** The deduction of D > 2^49 splits on K and not on ν:
  * K ≤ 52: the strip gives D > 2^(36+e) ≥ 2^49;
  * K ≥ 53 and ν ≥ 5.5999: (30) gives D > 0.11958·2^K;
  * K ≥ 53 and ν < 5.5999: here M ≥ 66, so D > 10^−4·U.

  I first suspected a hole for M = 55..62 with ν < 5.5999. There is none,
  because that case only arises when K ≥ 53.
* **§10, Theorem 9.** From the sub-referee, with my own checks of the key
  steps:
  * The exponent comes from balancing the per-valuation bound
    2^(0.413M + 0.886f) against the trivial count 2^(M−e). They are equal at
    e ≈ 0.311M, which gives 0.6885M < 0.689M. I re-derived this
    independently.
  * At e ≈ 0.311M the condition M ≥ 3e+18 holds for large M.
  * Both the generating-function constants and the reduction to least ranks
    were checked; for the reduction, by brute force with k ≤ 6.
  * The short-phase table was re-enumerated exactly. It gives the same three
    equality cases, (1,4), (1,−1) and (2,−2).
* **§20, Theorem 20.** The §20.3 lifting, the uniqueness, the record count and
  the loss budget (1/4+1/4+1/5+1/8+1/Y < 1) all check out. K ≥ 32R/5 implies
  K ≥ 2R+P*. The identities (24)–(26) of §15 and the spacing argument of §11.3
  were **not** re-derived (see §4, item 3).

## 4. Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | proof.md §10.1, D = 0 case ("v = 2^(g+2), w = 7 by primitivity") | minor | Primitivity gives only odd(v) = 1. If v₂(w) = z₁ > 0, the primitive line can have v = 2^(g+2+z₁) and w = 7·2^(z₁). The argument uses only w/v = 7/2^(g+2) and v ≥ 2^(g+2), and both bounds (u ≤ 14·2^(b₁) against u > 28·2^(b₁)) hold for every z₁. The claim is harmless but mis-stated. |
| 2 | RESULT.md, first bullet ("These steps are paper proofs") and Theorem 9's first assertion | minor (claim scope) | Only the e ≥ 12 per-valuation bound is free of certificates. The global O(U^0.689) also needs no exceptions at e ≤ 11 for all M. That comes from computer-assisted results: G, Theorem 2 (with a CRT check) and Theorem 7 (with tables). RESULT.md should say that the global count is computer-assisted. |
| 3 | proof.md §20.1–20.2 (Theorems 20 and 22, and the "bounded interval at every fixed valuation" claim) | major-unverified (not a found error) | These sections reuse §15's identities (24)–(26), the spacing of §11.3 and §15.5's loss sum with substituted constants. The substituted loss sum was checked numerically below 1/4 for e = 12..199; the identities themselves were not re-derived. The headline structural claim therefore rests on sections this audit did not re-derive. A second reader should check §15. |
| 4 | proof.md §10.2 bullet list | cosmetic | The sub-cases d = −1 with t ≥ 16, d = −2 with t ≥ 32, d = 1 with t ≥ 64 and d = 3 with t ≥ 32 cannot occur in the branch "t < 16 or t ≤ 2^s", where s ≤ 2. They are dead text there; the large-phase paragraph is what covers them. |
| 5 | proof.md §10.4 | minor (exposition) | The constraints are derived on the real path and then applied to the reduced representation with least ranks. This is legitimate, since every property used depends only on W and the fixed m, but the proof should say so. |
| 6 | §§5, 18, 21: band coverage of 83,680,848,622 primes | residual trust | The 'every prime covered' step is carried out only by the authors' `bands.cpp`, which takes its exclusion lists from G's `check_chains --band`. My independent check samples the coverage: 34,280 primes, including all four band edges, and all 7,606 supplementary rows at four valuations. It is not a full replay. No failure was found. The same applies to the 4,096 + 8,192 e = 11/12 groups and the CRT closure in `verify_affine.py`. I sampled only the groups and the exceptional families. |
| 7 | Theorem 1 and the bands, "uniform in e" | minor (verification scope) | The claim for all e rests on the paper tail argument of G §6 and grind3 §5. My checks cover e = 0..17 for Theorem 1 and e ∈ {0, 13, 54−K, 60−K} for the rows. They are consistent with the claim but cannot prove it for every e. For N ≤ 55 only e ≤ 54−K matters, and that range is fully sampled for Theorem 1. |
| 8 | Theorem 9's single rule (a = 2^(e−2), 5b = 28q+h) | not tested | My checker is too slow on this rule (b is about 1.4n/a, which makes many early reversals). See the addendum for the outcome of the small run. This is not a defect of the proof. |
| 9 | RESULT.md "Reproduction" | cosmetic | The replay scripts build in temporary directories inside grind3/. A referee told to write only in a subfolder cannot run them without copying. Consider building in the system temp directory. |

None of these affects h(N,3) = 5·2^(N−1) for N ≤ 55.

## 5. Does RESULT.md claim exactly what is proved?

Mostly yes:

* The exact values for N ≤ 55 are correctly labelled as computer-assisted
  paper proofs.
* The remaining gap (M ≥ 55, e ≥ 13, K ≥ 42, q > 2^44 prime) matches
  §18/§21.
* The conjecture is correctly stated as open.
* CONJECTURES.md is clearly marked as conjecture. Its evidence is accurate:
  Theorem 1's residue −40 ≡ 123 (mod 163) checks.

Corrections:

* The wording of Theorem 9 (item 2).
* The structural "bounded interval at every fixed valuation" claim depends on
  §15 identities that this audit has not re-derived (item 3). It should be
  read as a paper argument with one unverified dependency.
* The upper bound h(N,3) < 5.6U − max{2^49, 1001√U} is trivially true for
  N ≤ 55, given the exact values. For N ≥ 56 it depends on Theorem 19 (not
  audited here) and on the §21 strips. I spot-checked the strip rows (242/242
  SAFE) and the case logic.

## Files

* `brute.c`: exhaustive h(N,3). Logs: `brute_N1-11.log`, `brute_N12.log`.
* `safe.cpp`: independent exact checker. `crosscheck.py` validates it, and
  `negctl.py` holds the negative controls.
* `samples.py` (modes `thm1`, `bands`, `gfam`), `allrows.py`, `allrows2.py`,
  `coverage.py`, `pow2.py`, `special.py`, `upper.py`, `thm3.py`,
  `thm3_ctl.py`, `thm9rule.py` and `samples_util.py`, each with a matching
  `.log`.
* `thm9/`: the sub-referee's exact-rational scripts for §10 (`short_phase.py`,
  `minrep.py`, `constants.py`).

Build: `g++ -O2 -std=c++20 safe.cpp -o safe` and `gcc -O2 brute.c -o brute`.
Pass the path of the binary as the first argument of each Python driver.

## Addendum: runs that finished after the report was drafted

* **N = 12.** Every sum in [5U, 5.7U] = [10240, 11681] was scanned
  exhaustively. The largest sum with all states 12-pourable is 10240 = 5·2^11,
  and 10241 already has a bad state (`brute_N12.log`). Sums above 5.7U rely on
  A's Theorem A (paper).

  So brute force confirms h(N,3) = 5·2^(N−1) for N ≤ 12. For N ≤ 11 the scan
  covers every sum up to 7·2^(N−1); for N = 12 it covers the band [5U, 5.7U],
  with larger sums resting on A's Theorem A.
* **Theorem 9's single rule.** The rule is a = 1024, C = r = 7,
  5b = 28q + h. I tested 3 random odd q at e = 12, M = 54. All 3 were exactly
  M-safe (`thm9rule.log`), at about 10^10 phase-B nodes each. That is
  consistent with the claim that the rule fails only on a sparse set. The
  sample is too small to test the exponent.
