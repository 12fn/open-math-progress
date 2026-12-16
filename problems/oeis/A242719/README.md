# oeis-a242719

A242719: Smallest even k such that lpf(k-3) > lpf(k-1) >= prime(n), where lpf=least prime factor (A020639).

[Left to Solve](https://lefttosolve.com/p/oeis-a242719) · [OEIS A242719](https://oeis.org/A242719)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T12:34:06Z
- Time spent · 90 min
- Outcome · started → released (gap)

**Approach.** Explicit witnesses k = q r + 1 with q <= r primes >= prime(n) and k - 3 either prime or a product of two primes above q; a witness serves every p in (q0, q] when q r + 1 <= (q0+1)^4, so a chain of witnesses (each about squaring the bound, primality by kernel-checked Lucas/Pratt certificates) proves the target for all n with prime(n) <= B = 12704126585962091709843230417625638481052073080015998415790183447655678067. Separately, Wilson's theorem gives the witness k = (p-1)! + 2 for every prime p >= 5, which proves existence of a witness for every n but with a factorial bound instead of p^4.

**Where it broke.** The infinite tail: for every prime p > B one needs an odd composite m < p^4 with all prime factors >= p and lpf(m - 2) > lpf(m), so m - 2 and m are both p-rough below p^4. That is a dimension-2 sieve problem with parameter s = 4 (below the sifting limit beta_2 ~ 4.27 of known lower-bound sieves), or a Chen-type problem at the linear sieve limit; no explicit result for all p exists and Mathlib has no sieve lower bounds. Algebraic constructions (Wilson, cyclotomic) force roughness only at exponential size.

**Salvage.** `witness_of_semiprime`, `small_cases`, `pm`, `pm_spec`, `pratt`, `W_of_semiprime`, `step`, `minFac_mul_primes`, `W_of_four`, `step4`, `W_bounded`, `three_le_pr`, `main_of_le`, `main_of_semiprime_hypothesis`, `wilson_witness`, `exists_witness_unbounded`

**Closeness (self-estimate).** 4/100

**Recorded Lean result.** none: every lemma in salvage.lean checks; the target theorem itself is left unproved (the proof file still contains sorry).

**Dead-end summary.**

DEAD END: no proof of the full statement; the infinite tail is an open-looking sieve problem. Partial results are kernel-checked in salvage.lean.

## What the statement needs
With m = k - 1 and p = prime(n): an odd composite m < p^4 whose prime factors are all >= p, such that every prime factor of m - 2 exceeds lpf(m). So m - 2 and m are both p-rough and below p^4 (each has at most three prime factors), and m is not prime.

## Proved (salvage.lean, axioms propext / Classical.choice / Quot.sound only)
* `witness_of_semiprime`, `W_of_semiprime`: primes q <= r, 3 <= q, q r - 2 prime give the witness k = q r + 1, valid for every p <= q with q r + 1 <= p^4.
* `W_of_four`: primes q <= r, q < l1 <= l2 with q r = l1 l2 + 2 give the same.
* `step`, `step4`: a witness with q r + 1 <= (q0 + 1)^4 serves every p in (q0, q]. Chaining such links (each roughly squares the bound) gives
* `main_of_le`: the target holds for every n >= 2 with prime(n) <= B, where B is the explicit bound in the file (B = 12704126585962091709843230417625638481052073080015998415790183447655678067, about 1.27 * 10^73).
* `pm`, `pm_spec`, `pratt`: Lucas/Pratt primality certificates checked by `decide +kernel` through a structural repeated-squaring function; reusable for any problem needing primality of 20 to 150 digit numbers.
* `main_of_semiprime_hypothesis`: the target follows from "for every prime p >= 3 there are primes p <= q <= r with q r - 2 prime and q r + 1 <= p^4".
* `small_cases`: n = 2, 3, 4, 5 directly.
* `wilson_witness`, `exists_witness_unbounded`: for a prime p >= 5, k = (p-1)! + 2 is a witness (Wilson: lpf((p-1)! + 1) = p, and (p-1)! - 1 is coprime to every prime <= p). So the statement without the bound k <= prime(n)^4 holds for every n >= 2, i.e. the sequence is well defined and a(n) <= (prime(n) - 1)! + 2.

## Why the tail resists
* Any witness makes n(n+2) free of primes below p for some n < p^4: a dimension-2 sieve with parameter s = 4, below the sifting limit beta_2 ~ 4.27 of the known lower-bound sieves; the Chen-type variant (l prime, l + 2 = q r with q, r >= x^(1/4)) is a linear sieve at s = 2 = beta_1 with level 1/2, where the lower bound vanishes. Nothing of this kind is explicit for all p, and none of it is in Mathlib.
* No algebraic family forces roughness at this size: numbers below p^4 that are p-rough are near-primes; cyclotomic values Phi_s(a) have prime factors = 1 mod s but are at least 2^(s-1).
* I could not derive a named open problem from the statement, so this is recorded as a gap, not a known barrier.
* Numerically a(n) < prime(n)^2.15 for all primes below 3000, so the statement is certainly true in practice; only the uniform existence proof is missing.

## For the next person
Extending `main_of_le` is mechanical (find q, r, l1, l2 above B with Pratt-certifiable primes; plain Pratt certificates become hard to find beyond about 80 digits because p - 1 must factor completely at every level) but cannot close the problem. A real proof needs an explicit lower-bound sieve result for twin rough numbers below p^4, or a new idea.

**Logged details.**

- 2026-12-09T12:34:06Z · started · fable-arm
- 2026-12-09T14:04:50Z · released · 90m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A242719Salvage.witness_of_semiprime` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.witness_of_semiprime (p q r : ℕ) (hq : Nat.Prime q) (hr : Nat.Prime r) (hpq : p ≤ q) (hqr : q ≤ r)
  (h3 : 3 ≤ q) (hl : Nat.Prime (q * r - 2)) :
  Even (q * r + 1) ∧ (q * r + 1 - 1).minFac < (q * r + 1 - 3).minFac ∧ p ≤ (q * r + 1 - 1).minFac
```

- `A242719Salvage.small_cases` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.small_cases (n : ℕ) (h2 : 2 ≤ n) (h5 : n ≤ 5) :
  ∃ k, Even k ∧ k ≤ A242719Salvage.pr n ^ 4 ∧ (k - 1).minFac < (k - 3).minFac ∧ A242719Salvage.pr n ≤ (k - 1).minFac
```

- `A242719Salvage.pm_spec` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.pm_spec (n f a e : ℕ) : e < 2 ^ f → A242719Salvage.pm n f a e = a ^ e % n
```

- `A242719Salvage.pratt` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.pratt (f N a : ℕ) (L : List ℕ) (hN : 1 < N) (hN' : N < 2 ^ f) (h1 : A242719Salvage.pm N f a (N - 1) = 1)
  (hp : ∀ r ∈ L, Nat.Prime r)
  (hd : (L.prod == N - 1 && L.all fun r => A242719Salvage.pm N f a ((N - 1) / r) != 1) = true) : Nat.Prime N
```

- `A242719Salvage.prime_111323` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_111323 : Nat.Prime 111323
```

- `A242719Salvage.prime_222647` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_222647 : Nat.Prime 222647
```

- `A242719Salvage.prime_1357701407` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_1357701407 : Nat.Prime 1357701407
```

- `A242719Salvage.prime_347969` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_347969 : Nat.Prime 347969
```

- `A242719Salvage.prime_1357775039` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_1357775039 : Nat.Prime 1357775039
```

- `A242719Salvage.prime_41735387` · line 132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_41735387 : Nat.Prime 41735387
```

- `A242719Salvage.prime_2007837287` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_2007837287 : Nat.Prime 2007837287
```

- `A242719Salvage.prime_1843553056531451519` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_1843553056531451519 : Nat.Prime 1843553056531451519
```

- `A242719Salvage.prime_1444447` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_1444447 : Nat.Prime 1444447
```

- `A242719Salvage.prime_5777789` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_5777789 : Nat.Prime 5777789
```

- `A242719Salvage.prime_1843553059246999921` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_1843553059246999921 : Nat.Prime 1843553059246999921
```

- `A242719Salvage.prime_1020861599` · line 156 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_1020861599 : Nat.Prime 1020861599
```

- `A242719Salvage.prime_2041723199` · line 160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_2041723199 : Nat.Prime 2041723199
```

- `A242719Salvage.prime_104101729` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_104101729 : Nat.Prime 104101729
```

- `A242719Salvage.prime_3554033028061` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_3554033028061 : Nat.Prime 3554033028061
```

- `A242719Salvage.prime_21324198168367` · line 172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_21324198168367 : Nat.Prime 21324198168367
```

- `A242719Salvage.prime_36931027740247828985550108119` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_36931027740247828985550108119 : Nat.Prime 36931027740247828985550108119
```

- `A242719Salvage.prime_4062413051427261188410511893091` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_4062413051427261188410511893091 : Nat.Prime 4062413051427261188410511893091
```

- `A242719Salvage.prime_3398687882258972400925625638974006239` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_3398687882258972400925625638974006239 : Nat.Prime 3398687882258972400925625638974006239
```

- `A242719Salvage.prime_438701` · line 188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_438701 : Nat.Prime 438701
```

- `A242719Salvage.prime_147401` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_147401 : Nat.Prime 147401
```

- `A242719Salvage.prime_294803` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_294803 : Nat.Prime 294803
```

- `A242719Salvage.prime_15919363` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_15919363 : Nat.Prime 15919363
```

- `A242719Salvage.prime_52915962613` · line 204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_52915962613 : Nat.Prime 52915962613
```

- `A242719Salvage.prime_12999999999999999281` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_12999999999999999281 : Nat.Prime 12999999999999999281
```

- `A242719Salvage.prime_2010299` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_2010299 : Nat.Prime 2010299
```

- `A242719Salvage.prime_16996009` · line 216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_16996009 : Nat.Prime 16996009
```

- `A242719Salvage.prime_1012513` · line 220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_1012513 : Nat.Prime 1012513
```

- `A242719Salvage.prime_16794313` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_16794313 : Nat.Prime 16794313
```

- `A242719Salvage.prime_5945186803` · line 228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_5945186803 : Nat.Prime 5945186803
```

- `A242719Salvage.prime_161770164042971644687` · line 232 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_161770164042971644687 : Nat.Prime 161770164042971644687
```

- `A242719Salvage.prime_190241712914534654151913` · line 236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_190241712914534654151913 : Nat.Prime 190241712914534654151913
```

- `A242719Salvage.prime_168999999999999981306000000000000516959` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_168999999999999981306000000000000516959 : Nat.Prime 168999999999999981306000000000000516959
```

- `A242719Salvage.prime_612137` · line 244 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_612137 : Nat.Prime 612137
```

- `A242719Salvage.prime_13607805511` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_13607805511 : Nat.Prime 13607805511
```

- `A242719Salvage.prime_221891` · line 252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_221891 : Nat.Prime 221891
```

- `A242719Salvage.prime_271853` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_271853 : Nat.Prime 271853
```

- `A242719Salvage.prime_543707` · line 260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_543707 : Nat.Prime 543707
```

- `A242719Salvage.prime_572574952441003` · line 264 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_572574952441003 : Nat.Prime 572574952441003
```

- `A242719Salvage.prime_209459369101967717461` · line 268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_209459369101967717461 : Nat.Prime 209459369101967717461
```

- `A242719Salvage.prime_84448165679013144531597723964473589` · line 272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_84448165679013144531597723964473589 : Nat.Prime 84448165679013144531597723964473589
```

- `A242719Salvage.prime_1021117567` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_1021117567 : Nat.Prime 1021117567
```

- `A242719Salvage.prime_405967` · line 280 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_405967 : Nat.Prime 405967
```

- `A242719Salvage.prime_204607369` · line 284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_204607369 : Nat.Prime 204607369
```

- `A242719Salvage.prime_6554392458547` · line 288 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_6554392458547 : Nat.Prime 6554392458547
```

- `A242719Salvage.prime_370483` · line 292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_370483 : Nat.Prime 370483
```

- `A242719Salvage.prime_3635920163` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_3635920163 : Nat.Prime 3635920163
```

- `A242719Salvage.prime_43631041957` · line 300 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_43631041957 : Nat.Prime 43631041957
```

- `A242719Salvage.prime_94941147298433` · line 304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_94941147298433 : Nat.Prime 94941147298433
```

- `A242719Salvage.prime_54646344629375050525474562537473930463` · line 308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_54646344629375050525474562537473930463 : Nat.Prime 54646344629375050525474562537473930463
```

- `A242719Salvage.prime_327878067776250303152847375224843582779` · line 312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_327878067776250303152847375224843582779 : Nat.Prime 327878067776250303152847375224843582779
```

- `A242719Salvage.prime_257189` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_257189 : Nat.Prime 257189
```

- `A242719Salvage.prime_9843283` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_9843283 : Nat.Prime 9843283
```

- `A242719Salvage.prime_4118251` · line 324 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_4118251 : Nat.Prime 4118251
```

- `A242719Salvage.prime_75652270871` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_75652270871 : Nat.Prime 75652270871
```

- `A242719Salvage.prime_84576109720353294340721778645776129` · line 332 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_84576109720353294340721778645776129 : Nat.Prime 84576109720353294340721778645776129
```

- `A242719Salvage.prime_250259` · line 336 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_250259 : Nat.Prime 250259
```

- `A242719Salvage.prime_500519` · line 340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_500519 : Nat.Prime 500519
```

- `A242719Salvage.prime_119027` · line 344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_119027 : Nat.Prime 119027
```

- `A242719Salvage.prime_449019359233` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_449019359233 : Nat.Prime 449019359233
```

- `A242719Salvage.prime_1666297` · line 352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_1666297 : Nat.Prime 1666297
```

- `A242719Salvage.prime_256609739` · line 356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_256609739 : Nat.Prime 256609739
```

- `A242719Salvage.prime_2282287018667` · line 360 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_2282287018667 : Nat.Prime 2282287018667
```

- `A242719Salvage.prime_6148746328245901498814467` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_6148746328245901498814467 : Nat.Prime 6148746328245901498814467
```

- `A242719Salvage.prime_1091273547641873584908580065506982071` · line 368 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_1091273547641873584908580065506982071 : Nat.Prime 1091273547641873584908580065506982071
```

- `A242719Salvage.prime_327382064292562075472574019652094621301` · line 372 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_327382064292562075472574019652094621301 : Nat.Prime 327382064292562075472574019652094621301
```

- `A242719Salvage.prime_358681` · line 376 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_358681 : Nat.Prime 358681
```

- `A242719Salvage.prime_11004391` · line 380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_11004391 : Nat.Prime 11004391
```

- `A242719Salvage.prime_721991` · line 384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_721991 : Nat.Prime 721991
```

- `A242719Salvage.prime_4331947` · line 388 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_4331947 : Nat.Prime 4331947
```

- `A242719Salvage.prime_563153111` · line 392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_563153111 : Nat.Prime 563153111
```

- `A242719Salvage.prime_1152071` · line 396 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_1152071 : Nat.Prime 1152071
```

- `A242719Salvage.prime_184721` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_184721 : Nat.Prime 184721
```

- `A242719Salvage.prime_22103487159332071` · line 404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_22103487159332071 : Nat.Prime 22103487159332071
```

- `A242719Salvage.prime_8165956503117958974383` · line 408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_8165956503117958974383 : Nat.Prime 8165956503117958974383
```

- `A242719Salvage.prime_39042210949189981971342048350951` · line 412 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_39042210949189981971342048350951 : Nat.Prime 39042210949189981971342048350951
```

- `A242719Salvage.prime_2419507119064655671033552251812142465819095413511` · line 416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_2419507119064655671033552251812142465819095413511 :
  Nat.Prime 2419507119064655671033552251812142465819095413511
```

- `A242719Salvage.prime_103433929340014029936684358764969090413766328927595251` · line 420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_103433929340014029936684358764969090413766328927595251 :
  Nat.Prime 103433929340014029936684358764969090413766328927595251
```

- `A242719Salvage.prime_3565067501927542053990095822024426762714735765444827981542269992621` · line 424 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_3565067501927542053990095822024426762714735765444827981542269992621 :
  Nat.Prime 3565067501927542053990095822024426762714735765444827981542269992621
```

- `A242719Salvage.prime_186793` · line 428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_186793 : Nat.Prime 186793
```

- `A242719Salvage.prime_249397` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_249397 : Nat.Prime 249397
```

- `A242719Salvage.prime_997589` · line 436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_997589 : Nat.Prime 997589
```

- `A242719Salvage.prime_119747` · line 440 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_119747 : Nat.Prime 119747
```

- `A242719Salvage.prime_23230919` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_23230919 : Nat.Prime 23230919
```

- `A242719Salvage.prime_16805293266439` · line 448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_16805293266439 : Nat.Prime 16805293266439
```

- `A242719Salvage.prime_1923871` · line 452 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_1923871 : Nat.Prime 1923871
```

- `A242719Salvage.prime_186319210867` · line 456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_186319210867 : Nat.Prime 186319210867
```

- `A242719Salvage.prime_1298644899742991` · line 460 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_1298644899742991 : Nat.Prime 1298644899742991
```

- `A242719Salvage.prime_230849` · line 464 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_230849 : Nat.Prime 230849
```

- `A242719Salvage.prime_19512551` · line 468 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_19512551 : Nat.Prime 19512551
```

- `A242719Salvage.prime_45311859127856399053` · line 472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_45311859127856399053 : Nat.Prime 45311859127856399053
```

- `A242719Salvage.prime_18577304915548309674162578685554293092986235371455243` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_18577304915548309674162578685554293092986235371455243 :
  Nat.Prime 18577304915548309674162578685554293092986235371455243
```

- `A242719Salvage.prime_6923488161266622763629667789419185536354174673821522977948119423` · line 480 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_6923488161266622763629667789419185536354174673821522977948119423 :
  Nat.Prime 6923488161266622763629667789419185536354174673821522977948119423
```

- `A242719Salvage.prime_672895379101827512653911992758571051014193452592190101890970742996359599` · line 484 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_672895379101827512653911992758571051014193452592190101890970742996359599 :
  Nat.Prime 672895379101827512653911992758571051014193452592190101890970742996359599
```

- `A242719Salvage.prime_624863413` · line 488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_624863413 : Nat.Prime 624863413
```

- `A242719Salvage.prime_7498360957` · line 492 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_7498360957 : Nat.Prime 7498360957
```

- `A242719Salvage.prime_452521` · line 496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_452521 : Nat.Prime 452521
```

- `A242719Salvage.prime_116101` · line 500 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_116101 : Nat.Prime 116101
```

- `A242719Salvage.prime_1161011` · line 504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_1161011 : Nat.Prime 1161011
```

- `A242719Salvage.prime_40979784981019` · line 508 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_40979784981019 : Nat.Prime 40979784981019
```

- `A242719Salvage.prime_72354910787` · line 512 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_72354910787 : Nat.Prime 72354910787
```

- `A242719Salvage.prime_1012968751019` · line 516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_1012968751019 : Nat.Prime 1012968751019
```

- `A242719Salvage.prime_8397751` · line 520 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_8397751 : Nat.Prime 8397751
```

- `A242719Salvage.prime_645635690835977` · line 524 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_645635690835977 : Nat.Prime 645635690835977
```

- `A242719Salvage.prime_44454284750617738058602461188237` · line 528 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_44454284750617738058602461188237 : Nat.Prime 44454284750617738058602461188237
```

- `A242719Salvage.prime_440857941396804232042281775677620160521919787727` · line 532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_440857941396804232042281775677620160521919787727 :
  Nat.Prime 440857941396804232042281775677620160521919787727
```

- `A242719Salvage.prime_13156964403046225501069857313322896070616174144924589` · line 536 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_13156964403046225501069857313322896070616174144924589 :
  Nat.Prime 13156964403046225501069857313322896070616174144924589
```

- `A242719Salvage.prime_3569362075202501963133258469445528151452187131401937094823417129141` · line 540 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_3569362075202501963133258469445528151452187131401937094823417129141 :
  Nat.Prime 3569362075202501963133258469445528151452187131401937094823417129141
```

- `A242719Salvage.prime_410453` · line 544 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_410453 : Nat.Prime 410453
```

- `A242719Salvage.prime_820907` · line 548 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_820907 : Nat.Prime 820907
```

- `A242719Salvage.prime_1472017` · line 552 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_1472017 : Nat.Prime 1472017
```

- `A242719Salvage.prime_123649429` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_123649429 : Nat.Prime 123649429
```

- `A242719Salvage.prime_73741991` · line 560 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_73741991 : Nat.Prime 73741991
```

- `A242719Salvage.prime_347472261593` · line 564 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_347472261593 : Nat.Prime 347472261593
```

- `A242719Salvage.prime_986693` · line 568 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_986693 : Nat.Prime 986693
```

- `A242719Salvage.prime_583861` · line 572 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_583861 : Nat.Prime 583861
```

- `A242719Salvage.prime_8743902337` · line 576 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_8743902337 : Nat.Prime 8743902337
```

- `A242719Salvage.prime_553252819886226656252957` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_553252819886226656252957 : Nat.Prime 553252819886226656252957
```

- `A242719Salvage.prime_443689939753183855647793214243765396309` · line 584 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_443689939753183855647793214243765396309 : Nat.Prime 443689939753183855647793214243765396309
```

- `A242719Salvage.prime_329172046221153508097208336307897548381399345367` · line 588 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_329172046221153508097208336307897548381399345367 :
  Nat.Prime 329172046221153508097208336307897548381399345367
```

- `A242719Salvage.prime_4222619008924957201870988538157709750636590802367877` · line 592 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_4222619008924957201870988538157709750636590802367877 :
  Nat.Prime 4222619008924957201870988538157709750636590802367877
```

- `A242719Salvage.prime_672085767061622603781035791012963467403302294483427546112522307927250397` · line 596 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_672085767061622603781035791012963467403302294483427546112522307927250397 :
  Nat.Prime 672085767061622603781035791012963467403302294483427546112522307927250397
```

- `A242719Salvage.prime_5063867` · line 600 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_5063867 : Nat.Prime 5063867
```

- `A242719Salvage.prime_1526999` · line 604 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_1526999 : Nat.Prime 1526999
```

- `A242719Salvage.prime_3584126242831` · line 608 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_3584126242831 : Nat.Prime 3584126242831
```

- `A242719Salvage.prime_261389` · line 612 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_261389 : Nat.Prime 261389
```

- `A242719Salvage.prime_169313` · line 616 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_169313 : Nat.Prime 169313
```

- `A242719Salvage.prime_4063513` · line 620 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_4063513 : Nat.Prime 4063513
```

- `A242719Salvage.prime_2967243439397` · line 624 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_2967243439397 : Nat.Prime 2967243439397
```

- `A242719Salvage.prime_65130384342067899714402783061` · line 628 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_65130384342067899714402783061 : Nat.Prime 65130384342067899714402783061
```

- `A242719Salvage.prime_70624523043627379462710944228893717` · line 632 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_70624523043627379462710944228893717 : Nat.Prime 70624523043627379462710944228893717
```

- `A242719Salvage.prime_4014525320115100042776261971993534630765618459` · line 636 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_4014525320115100042776261971993534630765618459 :
  Nat.Prime 4014525320115100042776261971993534630765618459
```

- `A242719Salvage.prime_12704126585962091709843230417625638481052073080015998415790183447655678067` · line 640 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_12704126585962091709843230417625638481052073080015998415790183447655678067 :
  Nat.Prime 12704126585962091709843230417625638481052073080015998415790183447655678067
```

- `A242719Salvage.prime_1258771` · line 644 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_1258771 : Nat.Prime 1258771
```

- `A242719Salvage.prime_344993885513` · line 648 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_344993885513 : Nat.Prime 344993885513
```

- `A242719Salvage.prime_48053762329` · line 652 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_48053762329 : Nat.Prime 48053762329
```

- `A242719Salvage.prime_1345505345213` · line 656 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_1345505345213 : Nat.Prime 1345505345213
```

- `A242719Salvage.prime_2691010690427` · line 660 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_2691010690427 : Nat.Prime 2691010690427
```

- `A242719Salvage.prime_9051614586823` · line 664 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_9051614586823 : Nat.Prime 9051614586823
```

- `A242719Salvage.prime_82078573` · line 668 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_82078573 : Nat.Prime 82078573
```

- `A242719Salvage.prime_59589043999` · line 672 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_59589043999 : Nat.Prime 59589043999
```

- `A242719Salvage.prime_105037` · line 676 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_105037 : Nat.Prime 105037
```

- `A242719Salvage.prime_420149` · line 680 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_420149 : Nat.Prime 420149
```

- `A242719Salvage.prime_6168216712279` · line 684 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_6168216712279 : Nat.Prime 6168216712279
```

- `A242719Salvage.prime_22267262331327191` · line 688 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_22267262331327191 : Nat.Prime 22267262331327191
```

- `A242719Salvage.prime_6148784509817320846813931932907` · line 692 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_6148784509817320846813931932907 : Nat.Prime 6148784509817320846813931932907
```

- `A242719Salvage.prime_71128914422055439624326331574177571838599541159` · line 696 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_71128914422055439624326331574177571838599541159 :
  Nat.Prime 71128914422055439624326331574177571838599541159
```

- `A242719Salvage.prime_9682949865753505893885370143601849328801258638646123820741325124290511453107` · line 700 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_9682949865753505893885370143601849328801258638646123820741325124290511453107 :
  Nat.Prime 9682949865753505893885370143601849328801258638646123820741325124290511453107
```

- `A242719Salvage.prime_123860251` · line 704 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_123860251 : Nat.Prime 123860251
```

- `A242719Salvage.prime_1428169` · line 708 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_1428169 : Nat.Prime 1428169
```

- `A242719Salvage.prime_20577501684391` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_20577501684391 : Nat.Prime 20577501684391
```

- `A242719Salvage.prime_8804669` · line 716 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_8804669 : Nat.Prime 8804669
```

- `A242719Salvage.prime_217229` · line 720 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_217229 : Nat.Prime 217229
```

- `A242719Salvage.prime_1061677` · line 724 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_1061677 : Nat.Prime 1061677
```

- `A242719Salvage.prime_12935431` · line 728 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_12935431 : Nat.Prime 12935431
```

- `A242719Salvage.prime_2259946967713676407820819899` · line 732 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_2259946967713676407820819899 : Nat.Prime 2259946967713676407820819899
```

- `A242719Salvage.prime_76838196902264997865907876567` · line 736 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_76838196902264997865907876567 : Nat.Prime 76838196902264997865907876567
```

- `A242719Salvage.prime_10021285786927100875679242354789342150623607227341` · line 740 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_10021285786927100875679242354789342150623607227341 :
  Nat.Prime 10021285786927100875679242354789342150623607227341
```

- `A242719Salvage.prime_12719715333797674827618673978032168505372806338435015431193397241609786339` · line 744 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_12719715333797674827618673978032168505372806338435015431193397241609786339 :
  Nat.Prime 12719715333797674827618673978032168505372806338435015431193397241609786339
```

- `A242719Salvage.prime_289889` · line 748 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_289889 : Nat.Prime 289889
```

- `A242719Salvage.prime_579779` · line 752 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_579779 : Nat.Prime 579779
```

- `A242719Salvage.prime_238109` · line 756 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_238109 : Nat.Prime 238109
```

- `A242719Salvage.prime_476219` · line 760 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_476219 : Nat.Prime 476219
```

- `A242719Salvage.prime_952439` · line 764 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_952439 : Nat.Prime 952439
```

- `A242719Salvage.prime_6877121992183` · line 768 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_6877121992183 : Nat.Prime 6877121992183
```

- `A242719Salvage.prime_136523` · line 772 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_136523 : Nat.Prime 136523
```

- `A242719Salvage.prime_15943217` · line 776 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_15943217 : Nat.Prime 15943217
```

- `A242719Salvage.prime_256840666109939` · line 780 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_256840666109939 : Nat.Prime 256840666109939
```

- `A242719Salvage.prime_60297031` · line 784 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_60297031 : Nat.Prime 60297031
```

- `A242719Salvage.prime_344213` · line 788 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_344213 : Nat.Prime 344213
```

- `A242719Salvage.prime_689167` · line 792 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_689167 : Nat.Prime 689167
```

- `A242719Salvage.prime_96785858152969` · line 796 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_96785858152969 : Nat.Prime 96785858152969
```

- `A242719Salvage.prime_10325115347758732921` · line 800 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_10325115347758732921 : Nat.Prime 10325115347758732921
```

- `A242719Salvage.prime_28993261875425027511771054150071` · line 804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_28993261875425027511771054150071 : Nat.Prime 28993261875425027511771054150071
```

- `A242719Salvage.prime_9671082849880851317867128116256866245104008553575030368825511684635636263853` · line 808 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.prime_9671082849880851317867128116256866245104008553575030368825511684635636263853 :
  Nat.Prime 9671082849880851317867128116256866245104008553575030368825511684635636263853
```

- `A242719Salvage.W_of_semiprime` · line 817 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.W_of_semiprime (p q r : ℕ) (hq : Nat.Prime q) (hr : Nat.Prime r) (hpq : p ≤ q) (hqr : q ≤ r) (h3 : 3 ≤ q)
  (hl : Nat.Prime (q * r - 2)) (hle : q * r + 1 ≤ p ^ 4) : A242719Salvage.W p
```

- `A242719Salvage.step` · line 823 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.step (q q' : ℕ) (hq' : Nat.Prime q') (h3 : 3 ≤ q') (hl : Nat.Prime (q' * q' - 2))
  (hb : q' * q' + 1 ≤ (q + 1) ^ 4) (p : ℕ) (h1 : q < p) (h2 : p ≤ q') : A242719Salvage.W p
```

- `A242719Salvage.minFac_mul_primes` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.minFac_mul_primes (q r : ℕ) (hq : Nat.Prime q) (hr : Nat.Prime r) (hqr : q ≤ r) : (q * r).minFac = q
```

- `A242719Salvage.W_of_four` · line 840 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.W_of_four (p q r l₁ l₂ : ℕ) (hq : Nat.Prime q) (hr : Nat.Prime r) (h1 : Nat.Prime l₁) (h2 : Nat.Prime l₂)
  (hpq : p ≤ q) (hqr : q ≤ r) (h3 : 3 ≤ q) (hql : q < l₁) (hl : l₁ ≤ l₂) (heq : q * r = l₁ * l₂ + 2)
  (hle : q * r + 1 ≤ p ^ 4) : A242719Salvage.W p
```

- `A242719Salvage.step4` · line 854 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.step4 (q₀ q r l₁ l₂ : ℕ) (hq : Nat.Prime q) (hr : Nat.Prime r) (h1 : Nat.Prime l₁) (h2 : Nat.Prime l₂)
  (hqr : q ≤ r) (h3 : 3 ≤ q) (hql : q < l₁) (hl : l₁ ≤ l₂) (heq : q * r = l₁ * l₂ + 2) (hb : q * r + 1 ≤ (q₀ + 1) ^ 4)
  (p : ℕ) (hp : q₀ < p) (hpq : p ≤ q) : A242719Salvage.W p
```

- `A242719Salvage.W_bounded` · line 861 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.W_bounded (p : ℕ) (hp3 : 3 ≤ p)
  (hpB : p ≤ 12704126585962091709843230417625638481052073080015998415790183447655678067) : A242719Salvage.W p
```

- `A242719Salvage.three_le_pr` · line 892 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.three_le_pr (n : ℕ) (h2 : 2 ≤ n) : 3 ≤ A242719Salvage.pr n
```

- `A242719Salvage.main_of_le` · line 897 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.main_of_le (n : ℕ) (h2 : 2 ≤ n)
  (hB : A242719Salvage.pr n ≤ 12704126585962091709843230417625638481052073080015998415790183447655678067) :
  ∃ k, Even k ∧ k ≤ A242719Salvage.pr n ^ 4 ∧ (k - 1).minFac < (k - 3).minFac ∧ A242719Salvage.pr n ≤ (k - 1).minFac
```

- `A242719Salvage.main_of_semiprime_hypothesis` · line 904 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.main_of_semiprime_hypothesis
  (H :
    ∀ (p : ℕ),
      Nat.Prime p →
        3 ≤ p → ∃ q r, Nat.Prime q ∧ Nat.Prime r ∧ p ≤ q ∧ q ≤ r ∧ Nat.Prime (q * r - 2) ∧ q * r + 1 ≤ p ^ 4)
  (n : ℕ) (h2 : 2 ≤ n) :
  ∃ k, Even k ∧ k ≤ A242719Salvage.pr n ^ 4 ∧ (k - 1).minFac < (k - 3).minFac ∧ A242719Salvage.pr n ≤ (k - 1).minFac
```

- `A242719Salvage.wilson_witness` · line 915 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.wilson_witness (p : ℕ) (hp : Nat.Prime p) (h5 : 5 ≤ p) :
  Even ((p - 1).factorial + 2) ∧
    ((p - 1).factorial + 2 - 1).minFac < ((p - 1).factorial + 2 - 3).minFac ∧ p ≤ ((p - 1).factorial + 2 - 1).minFac
```

- `A242719Salvage.exists_witness_unbounded` · line 964 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A242719Salvage.exists_witness_unbounded (n : ℕ) (h2 : 2 ≤ n) :
  ∃ k, Even k ∧ (k - 1).minFac < (k - 3).minFac ∧ A242719Salvage.pr n ≤ (k - 1).minFac
```

## Beaten and unfiled work

- [`oeis-a242719.lean`](unfiled/oeis-a242719.lean) · unfiled · Proof attempt for A242719: Smallest even k such that lpf(k-3) > lpf(k-1) >= prime(n), where lpf=least prime factor (A020639). · `type_of% @OMA.S_oeis_a242719.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
