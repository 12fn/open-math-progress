# oeis-a211384

A211384: a(1) = 1, a(2) = 3; for n>2, a(n) = smallest number > a(n-1) such that a(n) is divisible by a(d) for all divisors d of n.

[Left to Solve](https://lefttosolve.com/p/oeis-a211384) · [OEIS A211384](https://oeis.org/A211384)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T13:10:05Z
- Time spent · 68 min
- Outcome · capacity → released

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-09T13:10:09Z · released · 68m

**Lean files.** [`Base.lean`](lean/Base.lean), [`Bench.lean`](lean/Bench.lean), [`BenchBig.lean`](lean/BenchBig.lean), [`BenchBoth.lean`](lean/BenchBoth.lean), [`BenchNamed.lean`](lean/BenchNamed.lean), [`BenchTree.lean`](lean/BenchTree.lean), [`Blocks.lean`](lean/Blocks.lean), [`BoundedDivisors.lean`](lean/BoundedDivisors.lean), [`Certificate.lean`](lean/Certificate.lean), [`CertificateB.lean`](lean/CertificateB.lean), [`CheckedBlocks.lean`](lean/CheckedBlocks.lean), [`Cubic.lean`](lean/Cubic.lean), [`Gaps.lean`](lean/Gaps.lean), [`Growth.lean`](lean/Growth.lean), [`LargeBench.lean`](lean/LargeBench.lean), [`LargeCert.lean`](lean/LargeCert.lean), [`Moduli.lean`](lean/Moduli.lean), [`Obstruction.lean`](lean/Obstruction.lean), [`PrintGood.lean`](lean/PrintGood.lean), [`Quotient.lean`](lean/Quotient.lean), [`Rounds.lean`](lean/Rounds.lean), [`Scale.lean`](lean/Scale.lean), [`Slope.lean`](lean/Slope.lean), [`Smooth.lean`](lean/Smooth.lean), [`Smooth13.lean`](lean/Smooth13.lean), [`SmoothCover.lean`](lean/SmoothCover.lean), [`SmoothGeneral.lean`](lean/SmoothGeneral.lean), [`Throughput.lean`](lean/Throughput.lean), [`Tree.lean`](lean/Tree.lean), [`TreePrefix.lean`](lean/TreePrefix.lean), [`Try.lean`](lean/Try.lean), [`Verify.lean`](lean/Verify.lean), [`Window.lean`](lean/Window.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Base.lean`](lean/Base.lean)

**verified.**

- `A211384Partial.table_size` · line 10 · verified · axioms `propext`

```lean
A211384Partial.table_size (s : ℕ) : (OMA.S_oeis_a211384.terms s).size = s + 3
```

- `A211384Partial.table_prefix` · line 16 · verified · axioms `Quot.sound`, `propext`

```lean
A211384Partial.table_prefix {i t s : ℕ} (h : t ≤ s) (hi : i < t + 3) :
  (OMA.S_oeis_a211384.terms s)[i]? = (OMA.S_oeis_a211384.terms t)[i]?
```

- `A211384Partial.table_entry` · line 26 · verified · axioms `Quot.sound`, `propext`

```lean
A211384Partial.table_entry {s i : ℕ} (hi : i < s + 3) : (OMA.S_oeis_a211384.terms s)[i]? = some (OMA.S_oeis_a211384.a i)
```

- `A211384Partial.recurrence` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.recurrence (n : ℕ) (hn : 3 ≤ n) :
  OMA.S_oeis_a211384.a n =
    (OMA.S_oeis_a211384.a (n - 1) / n.properDivisors.lcm OMA.S_oeis_a211384.a + 1) *
      n.properDivisors.lcm OMA.S_oeis_a211384.a
```

- `A211384Partial.term_dvd` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.term_dvd {d n : ℕ} (hd : d ∣ n) : OMA.S_oeis_a211384.a d ∣ OMA.S_oeis_a211384.a n
```

- `A211384Partial.unit_iff_lcm` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.unit_iff_lcm {n : ℕ} (hn : 3 ≤ n) :
  OMA.S_oeis_a211384.a n = OMA.S_oeis_a211384.a (n - 1) + 1 ↔
    n.properDivisors.lcm OMA.S_oeis_a211384.a ∣ OMA.S_oeis_a211384.a (n - 1) + 1
```

- `A211384Partial.prime_power_lcm` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.prime_power_lcm {p k : ℕ} (hp : Nat.Prime p) :
  (p ^ (k + 1)).properDivisors.lcm OMA.S_oeis_a211384.a = OMA.S_oeis_a211384.a (p ^ k)
```

- `A211384Partial.unit_iff_prime_power` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.unit_iff_prime_power {p k : ℕ} (hp : Nat.Prime p) (hn : 3 ≤ p ^ (k + 1)) :
  OMA.S_oeis_a211384.a (p ^ (k + 1)) = OMA.S_oeis_a211384.a (p ^ (k + 1) - 1) + 1 ↔
    OMA.S_oeis_a211384.a (p ^ k) ∣ OMA.S_oeis_a211384.a (p ^ (k + 1) - 1) + 1
```

### [`Bench.lean`](lean/Bench.lean)

**verified (not standalone, imports `Verify.lean`).**

- `A211384Partial.tab_checked` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.tab_checked : A211384Partial.checkThrough A211384Partial.tab 100 = true
```

### [`BenchBig.lean`](lean/BenchBig.lean)

**verified (not standalone, imports `Tree.lean`).**

No named theorems or lemmas found.

### [`BenchBoth.lean`](lean/BenchBoth.lean)

**verified (not standalone, imports `CheckedBlocks.lean`).**

No named theorems or lemmas found.

### [`BenchNamed.lean`](lean/BenchNamed.lean)

**verified (not standalone, imports `CheckedBlocks.lean`).**

- `A211384Certificate.good0` · line 255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good0 : A211384Partial.verifiedRows A211384Certificate.tab 0
```

- `A211384Certificate.good24` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24 : A211384Partial.verifiedRows A211384Certificate.tab 24
```

- `A211384Certificate.good48` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good48 : A211384Partial.verifiedRows A211384Certificate.tab 48
```

- `A211384Certificate.good72` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good72 : A211384Partial.verifiedRows A211384Certificate.tab 72
```

- `A211384Certificate.good96` · line 259 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good96 : A211384Partial.verifiedRows A211384Certificate.tab 96
```

- `A211384Certificate.good120` · line 260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good120 : A211384Partial.verifiedRows A211384Certificate.tab 120
```

- `A211384Certificate.good144` · line 261 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good144 : A211384Partial.verifiedRows A211384Certificate.tab 144
```

- `A211384Certificate.good168` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good168 : A211384Partial.verifiedRows A211384Certificate.tab 168
```

- `A211384Certificate.good192` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good192 : A211384Partial.verifiedRows A211384Certificate.tab 192
```

- `A211384Certificate.good216` · line 264 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good216 : A211384Partial.verifiedRows A211384Certificate.tab 216
```

- `A211384Certificate.good240` · line 265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good240 : A211384Partial.verifiedRows A211384Certificate.tab 240
```

- `A211384Certificate.good264` · line 266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good264 : A211384Partial.verifiedRows A211384Certificate.tab 264
```

- `A211384Certificate.good288` · line 267 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good288 : A211384Partial.verifiedRows A211384Certificate.tab 288
```

- `A211384Certificate.good312` · line 268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good312 : A211384Partial.verifiedRows A211384Certificate.tab 312
```

- `A211384Certificate.good336` · line 269 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good336 : A211384Partial.verifiedRows A211384Certificate.tab 336
```

- `A211384Certificate.good360` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good360 : A211384Partial.verifiedRows A211384Certificate.tab 360
```

- `A211384Certificate.good384` · line 271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good384 : A211384Partial.verifiedRows A211384Certificate.tab 384
```

- `A211384Certificate.good408` · line 272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good408 : A211384Partial.verifiedRows A211384Certificate.tab 408
```

- `A211384Certificate.good432` · line 273 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good432 : A211384Partial.verifiedRows A211384Certificate.tab 432
```

- `A211384Certificate.good456` · line 274 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good456 : A211384Partial.verifiedRows A211384Certificate.tab 456
```

- `A211384Certificate.good480` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good480 : A211384Partial.verifiedRows A211384Certificate.tab 480
```

- `A211384Certificate.good504` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good504 : A211384Partial.verifiedRows A211384Certificate.tab 504
```

- `A211384Certificate.good528` · line 277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good528 : A211384Partial.verifiedRows A211384Certificate.tab 528
```

- `A211384Certificate.good552` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good552 : A211384Partial.verifiedRows A211384Certificate.tab 552
```

- `A211384Certificate.good576` · line 279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good576 : A211384Partial.verifiedRows A211384Certificate.tab 576
```

- `A211384Certificate.good600` · line 280 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good600 : A211384Partial.verifiedRows A211384Certificate.tab 600
```

- `A211384Certificate.good624` · line 281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good624 : A211384Partial.verifiedRows A211384Certificate.tab 624
```

- `A211384Certificate.good648` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good648 : A211384Partial.verifiedRows A211384Certificate.tab 648
```

- `A211384Certificate.good672` · line 283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good672 : A211384Partial.verifiedRows A211384Certificate.tab 672
```

- `A211384Certificate.good696` · line 284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good696 : A211384Partial.verifiedRows A211384Certificate.tab 696
```

- `A211384Certificate.good720` · line 285 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good720 : A211384Partial.verifiedRows A211384Certificate.tab 720
```

- `A211384Certificate.good744` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good744 : A211384Partial.verifiedRows A211384Certificate.tab 744
```

- `A211384Certificate.good768` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good768 : A211384Partial.verifiedRows A211384Certificate.tab 768
```

- `A211384Certificate.good792` · line 288 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good792 : A211384Partial.verifiedRows A211384Certificate.tab 792
```

- `A211384Certificate.good816` · line 289 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good816 : A211384Partial.verifiedRows A211384Certificate.tab 816
```

- `A211384Certificate.good840` · line 290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good840 : A211384Partial.verifiedRows A211384Certificate.tab 840
```

- `A211384Certificate.good864` · line 291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good864 : A211384Partial.verifiedRows A211384Certificate.tab 864
```

- `A211384Certificate.good888` · line 292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good888 : A211384Partial.verifiedRows A211384Certificate.tab 888
```

- `A211384Certificate.good912` · line 293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good912 : A211384Partial.verifiedRows A211384Certificate.tab 912
```

- `A211384Certificate.good936` · line 294 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good936 : A211384Partial.verifiedRows A211384Certificate.tab 936
```

- `A211384Certificate.good960` · line 295 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good960 : A211384Partial.verifiedRows A211384Certificate.tab 960
```

- `A211384Certificate.good984` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good984 : A211384Partial.verifiedRows A211384Certificate.tab 984
```

- `A211384Certificate.good1008` · line 297 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1008 : A211384Partial.verifiedRows A211384Certificate.tab 1008
```

- `A211384Certificate.good1032` · line 298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1032 : A211384Partial.verifiedRows A211384Certificate.tab 1032
```

- `A211384Certificate.good1056` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1056 : A211384Partial.verifiedRows A211384Certificate.tab 1056
```

- `A211384Certificate.good1080` · line 300 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1080 : A211384Partial.verifiedRows A211384Certificate.tab 1080
```

- `A211384Certificate.good1104` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1104 : A211384Partial.verifiedRows A211384Certificate.tab 1104
```

- `A211384Certificate.good1128` · line 302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1128 : A211384Partial.verifiedRows A211384Certificate.tab 1128
```

- `A211384Certificate.good1152` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1152 : A211384Partial.verifiedRows A211384Certificate.tab 1152
```

- `A211384Certificate.good1176` · line 304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1176 : A211384Partial.verifiedRows A211384Certificate.tab 1176
```

- `A211384Certificate.good1200` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1200 : A211384Partial.verifiedRows A211384Certificate.tab 1200
```

- `A211384Certificate.good1224` · line 306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1224 : A211384Partial.verifiedRows A211384Certificate.tab 1224
```

- `A211384Certificate.good1248` · line 307 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1248 : A211384Partial.verifiedRows A211384Certificate.tab 1248
```

- `A211384Certificate.good1272` · line 308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1272 : A211384Partial.verifiedRows A211384Certificate.tab 1272
```

- `A211384Certificate.good1296` · line 309 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1296 : A211384Partial.verifiedRows A211384Certificate.tab 1296
```

- `A211384Certificate.good1320` · line 310 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1320 : A211384Partial.verifiedRows A211384Certificate.tab 1320
```

- `A211384Certificate.good1344` · line 311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1344 : A211384Partial.verifiedRows A211384Certificate.tab 1344
```

- `A211384Certificate.good1368` · line 312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1368 : A211384Partial.verifiedRows A211384Certificate.tab 1368
```

- `A211384Certificate.good1392` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1392 : A211384Partial.verifiedRows A211384Certificate.tab 1392
```

- `A211384Certificate.good1416` · line 314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1416 : A211384Partial.verifiedRows A211384Certificate.tab 1416
```

- `A211384Certificate.good1440` · line 315 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1440 : A211384Partial.verifiedRows A211384Certificate.tab 1440
```

- `A211384Certificate.good1464` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1464 : A211384Partial.verifiedRows A211384Certificate.tab 1464
```

- `A211384Certificate.good1488` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1488 : A211384Partial.verifiedRows A211384Certificate.tab 1488
```

- `A211384Certificate.good1512` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1512 : A211384Partial.verifiedRows A211384Certificate.tab 1512
```

- `A211384Certificate.good1536` · line 319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1536 : A211384Partial.verifiedRows A211384Certificate.tab 1536
```

- `A211384Certificate.good1560` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1560 : A211384Partial.verifiedRows A211384Certificate.tab 1560
```

- `A211384Certificate.good1584` · line 321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1584 : A211384Partial.verifiedRows A211384Certificate.tab 1584
```

- `A211384Certificate.good1608` · line 322 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1608 : A211384Partial.verifiedRows A211384Certificate.tab 1608
```

- `A211384Certificate.good1632` · line 323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1632 : A211384Partial.verifiedRows A211384Certificate.tab 1632
```

- `A211384Certificate.good1656` · line 324 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1656 : A211384Partial.verifiedRows A211384Certificate.tab 1656
```

- `A211384Certificate.good1680` · line 325 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1680 : A211384Partial.verifiedRows A211384Certificate.tab 1680
```

- `A211384Certificate.good1704` · line 326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1704 : A211384Partial.verifiedRows A211384Certificate.tab 1704
```

- `A211384Certificate.good1728` · line 327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1728 : A211384Partial.verifiedRows A211384Certificate.tab 1728
```

- `A211384Certificate.good1752` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1752 : A211384Partial.verifiedRows A211384Certificate.tab 1752
```

- `A211384Certificate.good1776` · line 329 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1776 : A211384Partial.verifiedRows A211384Certificate.tab 1776
```

- `A211384Certificate.good1800` · line 330 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1800 : A211384Partial.verifiedRows A211384Certificate.tab 1800
```

- `A211384Certificate.good1824` · line 331 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1824 : A211384Partial.verifiedRows A211384Certificate.tab 1824
```

- `A211384Certificate.good1848` · line 332 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1848 : A211384Partial.verifiedRows A211384Certificate.tab 1848
```

- `A211384Certificate.good1872` · line 333 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1872 : A211384Partial.verifiedRows A211384Certificate.tab 1872
```

- `A211384Certificate.good1896` · line 334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1896 : A211384Partial.verifiedRows A211384Certificate.tab 1896
```

- `A211384Certificate.good1920` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1920 : A211384Partial.verifiedRows A211384Certificate.tab 1920
```

- `A211384Certificate.good1944` · line 336 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1944 : A211384Partial.verifiedRows A211384Certificate.tab 1944
```

- `A211384Certificate.good1968` · line 337 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1968 : A211384Partial.verifiedRows A211384Certificate.tab 1968
```

- `A211384Certificate.good1992` · line 338 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1992 : A211384Partial.verifiedRows A211384Certificate.tab 1992
```

- `A211384Certificate.good2016` · line 339 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2016 : A211384Partial.verifiedRows A211384Certificate.tab 2016
```

- `A211384Certificate.good2040` · line 340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2040 : A211384Partial.verifiedRows A211384Certificate.tab 2040
```

- `A211384Certificate.good2064` · line 341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2064 : A211384Partial.verifiedRows A211384Certificate.tab 2064
```

- `A211384Certificate.good2088` · line 342 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2088 : A211384Partial.verifiedRows A211384Certificate.tab 2088
```

- `A211384Certificate.good2112` · line 343 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2112 : A211384Partial.verifiedRows A211384Certificate.tab 2112
```

- `A211384Certificate.good2136` · line 344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2136 : A211384Partial.verifiedRows A211384Certificate.tab 2136
```

- `A211384Certificate.good2160` · line 345 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2160 : A211384Partial.verifiedRows A211384Certificate.tab 2160
```

- `A211384Certificate.good2184` · line 346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2184 : A211384Partial.verifiedRows A211384Certificate.tab 2184
```

- `A211384Certificate.good2208` · line 347 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2208 : A211384Partial.verifiedRows A211384Certificate.tab 2208
```

- `A211384Certificate.good2232` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2232 : A211384Partial.verifiedRows A211384Certificate.tab 2232
```

- `A211384Certificate.good2256` · line 349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2256 : A211384Partial.verifiedRows A211384Certificate.tab 2256
```

- `A211384Certificate.good2280` · line 350 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2280 : A211384Partial.verifiedRows A211384Certificate.tab 2280
```

- `A211384Certificate.good2304` · line 351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2304 : A211384Partial.verifiedRows A211384Certificate.tab 2304
```

- `A211384Certificate.good2328` · line 352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2328 : A211384Partial.verifiedRows A211384Certificate.tab 2328
```

- `A211384Certificate.good2352` · line 353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2352 : A211384Partial.verifiedRows A211384Certificate.tab 2352
```

- `A211384Certificate.good2376` · line 354 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2376 : A211384Partial.verifiedRows A211384Certificate.tab 2376
```

- `A211384Certificate.good2400` · line 355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2400 : A211384Partial.verifiedRows A211384Certificate.tab 2400
```

- `A211384Certificate.good2424` · line 356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2424 : A211384Partial.verifiedRows A211384Certificate.tab 2424
```

- `A211384Certificate.good2448` · line 357 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2448 : A211384Partial.verifiedRows A211384Certificate.tab 2448
```

- `A211384Certificate.good2472` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2472 : A211384Partial.verifiedRows A211384Certificate.tab 2472
```

- `A211384Certificate.good2496` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2496 : A211384Partial.verifiedRows A211384Certificate.tab 2496
```

- `A211384Certificate.good2520` · line 360 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2520 : A211384Partial.verifiedRows A211384Certificate.tab 2520
```

- `A211384Certificate.good2544` · line 361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2544 : A211384Partial.verifiedRows A211384Certificate.tab 2544
```

- `A211384Certificate.good2568` · line 362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2568 : A211384Partial.verifiedRows A211384Certificate.tab 2568
```

- `A211384Certificate.good2592` · line 363 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2592 : A211384Partial.verifiedRows A211384Certificate.tab 2592
```

- `A211384Certificate.good2616` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2616 : A211384Partial.verifiedRows A211384Certificate.tab 2616
```

- `A211384Certificate.good2640` · line 365 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2640 : A211384Partial.verifiedRows A211384Certificate.tab 2640
```

- `A211384Certificate.good2664` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2664 : A211384Partial.verifiedRows A211384Certificate.tab 2664
```

- `A211384Certificate.good2688` · line 367 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2688 : A211384Partial.verifiedRows A211384Certificate.tab 2688
```

- `A211384Certificate.good2712` · line 368 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2712 : A211384Partial.verifiedRows A211384Certificate.tab 2712
```

- `A211384Certificate.good2736` · line 369 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2736 : A211384Partial.verifiedRows A211384Certificate.tab 2736
```

- `A211384Certificate.good2760` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2760 : A211384Partial.verifiedRows A211384Certificate.tab 2760
```

- `A211384Certificate.good2784` · line 371 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2784 : A211384Partial.verifiedRows A211384Certificate.tab 2784
```

- `A211384Certificate.good2808` · line 372 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2808 : A211384Partial.verifiedRows A211384Certificate.tab 2808
```

- `A211384Certificate.good2832` · line 373 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2832 : A211384Partial.verifiedRows A211384Certificate.tab 2832
```

- `A211384Certificate.good2856` · line 374 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2856 : A211384Partial.verifiedRows A211384Certificate.tab 2856
```

- `A211384Certificate.good2880` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2880 : A211384Partial.verifiedRows A211384Certificate.tab 2880
```

- `A211384Certificate.good2904` · line 376 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2904 : A211384Partial.verifiedRows A211384Certificate.tab 2904
```

- `A211384Certificate.good2928` · line 377 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2928 : A211384Partial.verifiedRows A211384Certificate.tab 2928
```

- `A211384Certificate.good2952` · line 378 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2952 : A211384Partial.verifiedRows A211384Certificate.tab 2952
```

- `A211384Certificate.good2976` · line 379 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2976 : A211384Partial.verifiedRows A211384Certificate.tab 2976
```

- `A211384Certificate.good3000` · line 380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3000 : A211384Partial.verifiedRows A211384Certificate.tab 3000
```

- `A211384Certificate.good3024` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3024 : A211384Partial.verifiedRows A211384Certificate.tab 3024
```

- `A211384Certificate.good3048` · line 382 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3048 : A211384Partial.verifiedRows A211384Certificate.tab 3048
```

- `A211384Certificate.good3072` · line 383 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3072 : A211384Partial.verifiedRows A211384Certificate.tab 3072
```

- `A211384Certificate.good3096` · line 384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3096 : A211384Partial.verifiedRows A211384Certificate.tab 3096
```

- `A211384Certificate.good3120` · line 385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3120 : A211384Partial.verifiedRows A211384Certificate.tab 3120
```

- `A211384Certificate.good3144` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3144 : A211384Partial.verifiedRows A211384Certificate.tab 3144
```

- `A211384Certificate.good3168` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3168 : A211384Partial.verifiedRows A211384Certificate.tab 3168
```

- `A211384Certificate.good3192` · line 388 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3192 : A211384Partial.verifiedRows A211384Certificate.tab 3192
```

- `A211384Certificate.good3216` · line 389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3216 : A211384Partial.verifiedRows A211384Certificate.tab 3216
```

- `A211384Certificate.good3240` · line 390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3240 : A211384Partial.verifiedRows A211384Certificate.tab 3240
```

- `A211384Certificate.good3264` · line 391 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3264 : A211384Partial.verifiedRows A211384Certificate.tab 3264
```

- `A211384Certificate.good3288` · line 392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3288 : A211384Partial.verifiedRows A211384Certificate.tab 3288
```

- `A211384Certificate.good3312` · line 393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3312 : A211384Partial.verifiedRows A211384Certificate.tab 3312
```

- `A211384Certificate.good3336` · line 394 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3336 : A211384Partial.verifiedRows A211384Certificate.tab 3336
```

- `A211384Certificate.good3360` · line 395 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3360 : A211384Partial.verifiedRows A211384Certificate.tab 3360
```

- `A211384Certificate.good3384` · line 396 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3384 : A211384Partial.verifiedRows A211384Certificate.tab 3384
```

- `A211384Certificate.good3408` · line 397 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3408 : A211384Partial.verifiedRows A211384Certificate.tab 3408
```

- `A211384Certificate.good3432` · line 398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3432 : A211384Partial.verifiedRows A211384Certificate.tab 3432
```

- `A211384Certificate.good3456` · line 399 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3456 : A211384Partial.verifiedRows A211384Certificate.tab 3456
```

- `A211384Certificate.good3480` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3480 : A211384Partial.verifiedRows A211384Certificate.tab 3480
```

- `A211384Certificate.good3504` · line 401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3504 : A211384Partial.verifiedRows A211384Certificate.tab 3504
```

- `A211384Certificate.good3528` · line 402 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3528 : A211384Partial.verifiedRows A211384Certificate.tab 3528
```

- `A211384Certificate.good3552` · line 403 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3552 : A211384Partial.verifiedRows A211384Certificate.tab 3552
```

- `A211384Certificate.good3576` · line 404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3576 : A211384Partial.verifiedRows A211384Certificate.tab 3576
```

- `A211384Certificate.good3600` · line 405 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3600 : A211384Partial.verifiedRows A211384Certificate.tab 3600
```

- `A211384Certificate.good3624` · line 406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3624 : A211384Partial.verifiedRows A211384Certificate.tab 3624
```

- `A211384Certificate.good3648` · line 407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3648 : A211384Partial.verifiedRows A211384Certificate.tab 3648
```

- `A211384Certificate.good3672` · line 408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3672 : A211384Partial.verifiedRows A211384Certificate.tab 3672
```

- `A211384Certificate.good3696` · line 409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3696 : A211384Partial.verifiedRows A211384Certificate.tab 3696
```

- `A211384Certificate.good3720` · line 410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3720 : A211384Partial.verifiedRows A211384Certificate.tab 3720
```

- `A211384Certificate.good3744` · line 411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3744 : A211384Partial.verifiedRows A211384Certificate.tab 3744
```

- `A211384Certificate.good3768` · line 412 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3768 : A211384Partial.verifiedRows A211384Certificate.tab 3768
```

- `A211384Certificate.good3792` · line 413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3792 : A211384Partial.verifiedRows A211384Certificate.tab 3792
```

- `A211384Certificate.good3816` · line 414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3816 : A211384Partial.verifiedRows A211384Certificate.tab 3816
```

- `A211384Certificate.good3840` · line 415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3840 : A211384Partial.verifiedRows A211384Certificate.tab 3840
```

- `A211384Certificate.good3864` · line 416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3864 : A211384Partial.verifiedRows A211384Certificate.tab 3864
```

- `A211384Certificate.good3888` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3888 : A211384Partial.verifiedRows A211384Certificate.tab 3888
```

- `A211384Certificate.good3912` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3912 : A211384Partial.verifiedRows A211384Certificate.tab 3912
```

- `A211384Certificate.good3936` · line 419 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3936 : A211384Partial.verifiedRows A211384Certificate.tab 3936
```

- `A211384Certificate.good3960` · line 420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3960 : A211384Partial.verifiedRows A211384Certificate.tab 3960
```

- `A211384Certificate.good3984` · line 421 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3984 : A211384Partial.verifiedRows A211384Certificate.tab 3984
```

- `A211384Certificate.good4008` · line 422 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4008 : A211384Partial.verifiedRows A211384Certificate.tab 4008
```

- `A211384Certificate.good4032` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4032 : A211384Partial.verifiedRows A211384Certificate.tab 4032
```

- `A211384Certificate.good4056` · line 424 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4056 : A211384Partial.verifiedRows A211384Certificate.tab 4056
```

- `A211384Certificate.good4080` · line 425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4080 : A211384Partial.verifiedRows A211384Certificate.tab 4080
```

- `A211384Certificate.good4104` · line 426 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4104 : A211384Partial.verifiedRows A211384Certificate.tab 4104
```

- `A211384Certificate.good4128` · line 427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4128 : A211384Partial.verifiedRows A211384Certificate.tab 4128
```

- `A211384Certificate.good4152` · line 428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4152 : A211384Partial.verifiedRows A211384Certificate.tab 4152
```

- `A211384Certificate.good4176` · line 429 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4176 : A211384Partial.verifiedRows A211384Certificate.tab 4176
```

- `A211384Certificate.good4200` · line 430 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4200 : A211384Partial.verifiedRows A211384Certificate.tab 4200
```

- `A211384Certificate.good4224` · line 431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4224 : A211384Partial.verifiedRows A211384Certificate.tab 4224
```

- `A211384Certificate.good4248` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4248 : A211384Partial.verifiedRows A211384Certificate.tab 4248
```

- `A211384Certificate.good4272` · line 433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4272 : A211384Partial.verifiedRows A211384Certificate.tab 4272
```

- `A211384Certificate.good4296` · line 434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4296 : A211384Partial.verifiedRows A211384Certificate.tab 4296
```

- `A211384Certificate.good4320` · line 435 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4320 : A211384Partial.verifiedRows A211384Certificate.tab 4320
```

- `A211384Certificate.good4344` · line 436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4344 : A211384Partial.verifiedRows A211384Certificate.tab 4344
```

- `A211384Certificate.good4368` · line 437 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4368 : A211384Partial.verifiedRows A211384Certificate.tab 4368
```

- `A211384Certificate.good4392` · line 438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4392 : A211384Partial.verifiedRows A211384Certificate.tab 4392
```

- `A211384Certificate.good4416` · line 439 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4416 : A211384Partial.verifiedRows A211384Certificate.tab 4416
```

- `A211384Certificate.good4440` · line 440 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4440 : A211384Partial.verifiedRows A211384Certificate.tab 4440
```

- `A211384Certificate.good4464` · line 441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4464 : A211384Partial.verifiedRows A211384Certificate.tab 4464
```

- `A211384Certificate.good4488` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4488 : A211384Partial.verifiedRows A211384Certificate.tab 4488
```

- `A211384Certificate.good4512` · line 443 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4512 : A211384Partial.verifiedRows A211384Certificate.tab 4512
```

- `A211384Certificate.good4536` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4536 : A211384Partial.verifiedRows A211384Certificate.tab 4536
```

- `A211384Certificate.good4560` · line 445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4560 : A211384Partial.verifiedRows A211384Certificate.tab 4560
```

- `A211384Certificate.good4584` · line 446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4584 : A211384Partial.verifiedRows A211384Certificate.tab 4584
```

- `A211384Certificate.good4608` · line 447 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4608 : A211384Partial.verifiedRows A211384Certificate.tab 4608
```

- `A211384Certificate.good4632` · line 448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4632 : A211384Partial.verifiedRows A211384Certificate.tab 4632
```

- `A211384Certificate.good4656` · line 449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4656 : A211384Partial.verifiedRows A211384Certificate.tab 4656
```

- `A211384Certificate.good4680` · line 450 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4680 : A211384Partial.verifiedRows A211384Certificate.tab 4680
```

- `A211384Certificate.good4704` · line 451 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4704 : A211384Partial.verifiedRows A211384Certificate.tab 4704
```

- `A211384Certificate.good4728` · line 452 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4728 : A211384Partial.verifiedRows A211384Certificate.tab 4728
```

- `A211384Certificate.good4752` · line 453 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4752 : A211384Partial.verifiedRows A211384Certificate.tab 4752
```

- `A211384Certificate.good4776` · line 454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4776 : A211384Partial.verifiedRows A211384Certificate.tab 4776
```

- `A211384Certificate.good4800` · line 455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4800 : A211384Partial.verifiedRows A211384Certificate.tab 4800
```

- `A211384Certificate.good4824` · line 456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4824 : A211384Partial.verifiedRows A211384Certificate.tab 4824
```

- `A211384Certificate.good4848` · line 457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4848 : A211384Partial.verifiedRows A211384Certificate.tab 4848
```

- `A211384Certificate.good4872` · line 458 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4872 : A211384Partial.verifiedRows A211384Certificate.tab 4872
```

- `A211384Certificate.good4896` · line 459 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4896 : A211384Partial.verifiedRows A211384Certificate.tab 4896
```

- `A211384Certificate.good4920` · line 460 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4920 : A211384Partial.verifiedRows A211384Certificate.tab 4920
```

- `A211384Certificate.good4944` · line 461 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4944 : A211384Partial.verifiedRows A211384Certificate.tab 4944
```

- `A211384Certificate.good4968` · line 462 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4968 : A211384Partial.verifiedRows A211384Certificate.tab 4968
```

- `A211384Certificate.good4992` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4992 : A211384Partial.verifiedRows A211384Certificate.tab 4992
```

- `A211384Certificate.good5016` · line 464 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5016 : A211384Partial.verifiedRows A211384Certificate.tab 5016
```

- `A211384Certificate.good5040` · line 465 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5040 : A211384Partial.verifiedRows A211384Certificate.tab 5040
```

- `A211384Certificate.good5064` · line 466 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5064 : A211384Partial.verifiedRows A211384Certificate.tab 5064
```

- `A211384Certificate.good5088` · line 467 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5088 : A211384Partial.verifiedRows A211384Certificate.tab 5088
```

- `A211384Certificate.good5112` · line 468 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5112 : A211384Partial.verifiedRows A211384Certificate.tab 5112
```

- `A211384Certificate.good5136` · line 469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5136 : A211384Partial.verifiedRows A211384Certificate.tab 5136
```

- `A211384Certificate.good5160` · line 470 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5160 : A211384Partial.verifiedRows A211384Certificate.tab 5160
```

- `A211384Certificate.good5184` · line 471 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5184 : A211384Partial.verifiedRows A211384Certificate.tab 5184
```

- `A211384Certificate.good5208` · line 472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5208 : A211384Partial.verifiedRows A211384Certificate.tab 5208
```

- `A211384Certificate.good5232` · line 473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5232 : A211384Partial.verifiedRows A211384Certificate.tab 5232
```

- `A211384Certificate.good5256` · line 474 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5256 : A211384Partial.verifiedRows A211384Certificate.tab 5256
```

- `A211384Certificate.good5280` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5280 : A211384Partial.verifiedRows A211384Certificate.tab 5280
```

- `A211384Certificate.good5304` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5304 : A211384Partial.verifiedRows A211384Certificate.tab 5304
```

- `A211384Certificate.good5328` · line 477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5328 : A211384Partial.verifiedRows A211384Certificate.tab 5328
```

- `A211384Certificate.good5352` · line 478 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5352 : A211384Partial.verifiedRows A211384Certificate.tab 5352
```

- `A211384Certificate.good5376` · line 479 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5376 : A211384Partial.verifiedRows A211384Certificate.tab 5376
```

- `A211384Certificate.good5400` · line 480 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5400 : A211384Partial.verifiedRows A211384Certificate.tab 5400
```

- `A211384Certificate.good5424` · line 481 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5424 : A211384Partial.verifiedRows A211384Certificate.tab 5424
```

- `A211384Certificate.good5448` · line 482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5448 : A211384Partial.verifiedRows A211384Certificate.tab 5448
```

- `A211384Certificate.good5472` · line 483 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5472 : A211384Partial.verifiedRows A211384Certificate.tab 5472
```

- `A211384Certificate.good5496` · line 484 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5496 : A211384Partial.verifiedRows A211384Certificate.tab 5496
```

- `A211384Certificate.good5520` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5520 : A211384Partial.verifiedRows A211384Certificate.tab 5520
```

- `A211384Certificate.good5544` · line 486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5544 : A211384Partial.verifiedRows A211384Certificate.tab 5544
```

- `A211384Certificate.good5568` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5568 : A211384Partial.verifiedRows A211384Certificate.tab 5568
```

- `A211384Certificate.good5592` · line 488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5592 : A211384Partial.verifiedRows A211384Certificate.tab 5592
```

- `A211384Certificate.good5616` · line 489 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5616 : A211384Partial.verifiedRows A211384Certificate.tab 5616
```

- `A211384Certificate.good5640` · line 490 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5640 : A211384Partial.verifiedRows A211384Certificate.tab 5640
```

- `A211384Certificate.good5664` · line 491 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5664 : A211384Partial.verifiedRows A211384Certificate.tab 5664
```

- `A211384Certificate.good5688` · line 492 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5688 : A211384Partial.verifiedRows A211384Certificate.tab 5688
```

- `A211384Certificate.good5712` · line 493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5712 : A211384Partial.verifiedRows A211384Certificate.tab 5712
```

- `A211384Certificate.good5736` · line 494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5736 : A211384Partial.verifiedRows A211384Certificate.tab 5736
```

- `A211384Certificate.good5760` · line 495 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5760 : A211384Partial.verifiedRows A211384Certificate.tab 5760
```

- `A211384Certificate.good5784` · line 496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5784 : A211384Partial.verifiedRows A211384Certificate.tab 5784
```

- `A211384Certificate.good5808` · line 497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5808 : A211384Partial.verifiedRows A211384Certificate.tab 5808
```

- `A211384Certificate.good5832` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5832 : A211384Partial.verifiedRows A211384Certificate.tab 5832
```

- `A211384Certificate.good5856` · line 499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5856 : A211384Partial.verifiedRows A211384Certificate.tab 5856
```

- `A211384Certificate.good5880` · line 500 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5880 : A211384Partial.verifiedRows A211384Certificate.tab 5880
```

- `A211384Certificate.good5904` · line 501 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5904 : A211384Partial.verifiedRows A211384Certificate.tab 5904
```

- `A211384Certificate.good5928` · line 502 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5928 : A211384Partial.verifiedRows A211384Certificate.tab 5928
```

- `A211384Certificate.good5952` · line 503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5952 : A211384Partial.verifiedRows A211384Certificate.tab 5952
```

- `A211384Certificate.good5976` · line 504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5976 : A211384Partial.verifiedRows A211384Certificate.tab 5976
```

- `A211384Certificate.good6000` · line 505 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6000 : A211384Partial.verifiedRows A211384Certificate.tab 6000
```

- `A211384Certificate.good6024` · line 506 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6024 : A211384Partial.verifiedRows A211384Certificate.tab 6024
```

### [`BenchTree.lean`](lean/BenchTree.lean)

**verified (not standalone, imports `Tree.lean`).**

No named theorems or lemmas found.

### [`Blocks.lean`](lean/Blocks.lean)

**verified (not standalone, imports `Verify.lean`).**

- `A211384Partial.rows_zero` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows_zero (f : ℕ → ℕ) : A211384Partial.rowsGood f 0
```

- `A211384Partial.rows_extend` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows_extend {f : ℕ → ℕ} {start len : ℕ} (prev : A211384Partial.rowsGood f start)
  (h : A211384Partial.checkRows f start len = true) : A211384Partial.rowsGood f (start + len)
```

- `A211384Partial.rows_sound` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows_sound {f : ℕ → ℕ} {stop : ℕ} (h : A211384Partial.rowsGood f stop) {n : ℕ} (hn : n < stop) :
  f n = OMA.S_oeis_a211384.a n
```

### [`BoundedDivisors.lean`](lean/BoundedDivisors.lean)

**verified (not standalone, imports `Quotient.lean`).**

- `A211384Partial.prime_squares_avoiding_prefix` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.prime_squares_avoiding_prefix (B T : ℕ) :
  ∃ p > T,
    Nat.Prime p ∧
      ∀ (d : ℕ),
        0 < d →
          d ≤ B →
            OMA.S_oeis_a211384.a d ∣ OMA.S_oeis_a211384.a (p ^ 2 - 1) ∧
              (OMA.S_oeis_a211384.a p).Coprime (OMA.S_oeis_a211384.a d) ∧
                OMA.S_oeis_a211384.a (p ^ 2 - 1) + 1 ≡ OMA.S_oeis_a211384.a p [MOD OMA.S_oeis_a211384.a d]
```

### [`Certificate.lean`](lean/Certificate.lean)

**verified (not standalone, imports `Verify.lean`).**

- `A211384Partial.tab_checked` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.tab_checked : A211384Partial.checkThrough A211384Partial.tab 1126 = true
```

- `A211384Partial.tab_spec` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.tab_spec {i : ℕ} (hi : i ≤ 1126) : A211384Partial.tab i = OMA.S_oeis_a211384.a i
```

- `A211384Partial.checked_prefix` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.checked_prefix {n : ℕ} (h : n ≤ 1126) (h1 : 1 < n) (hc : ¬Nat.Prime n) :
  OMA.S_oeis_a211384.a n = OMA.S_oeis_a211384.a (n - 1) + 1 ↔ n = 10 ∨ n = 25
```

- `A211384Partial.three_at_625` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.three_at_625 : 3 ∣ OMA.S_oeis_a211384.a 625
```

### [`CertificateB.lean`](lean/CertificateB.lean)

**verified (not standalone, imports `Blocks.lean`).**

- `A211384Partial.rows0` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows0 : A211384Partial.rowsGood A211384Partial.tab 0
```

- `A211384Partial.rows32` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows32 : A211384Partial.rowsGood A211384Partial.tab 32
```

- `A211384Partial.rows64` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows64 : A211384Partial.rowsGood A211384Partial.tab 64
```

- `A211384Partial.rows96` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows96 : A211384Partial.rowsGood A211384Partial.tab 96
```

- `A211384Partial.rows128` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows128 : A211384Partial.rowsGood A211384Partial.tab 128
```

- `A211384Partial.rows160` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows160 : A211384Partial.rowsGood A211384Partial.tab 160
```

- `A211384Partial.rows192` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows192 : A211384Partial.rowsGood A211384Partial.tab 192
```

- `A211384Partial.rows224` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows224 : A211384Partial.rowsGood A211384Partial.tab 224
```

- `A211384Partial.rows256` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows256 : A211384Partial.rowsGood A211384Partial.tab 256
```

- `A211384Partial.rows288` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows288 : A211384Partial.rowsGood A211384Partial.tab 288
```

- `A211384Partial.rows320` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows320 : A211384Partial.rowsGood A211384Partial.tab 320
```

- `A211384Partial.rows352` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows352 : A211384Partial.rowsGood A211384Partial.tab 352
```

- `A211384Partial.rows384` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows384 : A211384Partial.rowsGood A211384Partial.tab 384
```

- `A211384Partial.rows416` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows416 : A211384Partial.rowsGood A211384Partial.tab 416
```

- `A211384Partial.rows448` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows448 : A211384Partial.rowsGood A211384Partial.tab 448
```

- `A211384Partial.rows480` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows480 : A211384Partial.rowsGood A211384Partial.tab 480
```

- `A211384Partial.rows512` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows512 : A211384Partial.rowsGood A211384Partial.tab 512
```

- `A211384Partial.rows544` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows544 : A211384Partial.rowsGood A211384Partial.tab 544
```

- `A211384Partial.rows576` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows576 : A211384Partial.rowsGood A211384Partial.tab 576
```

- `A211384Partial.rows608` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows608 : A211384Partial.rowsGood A211384Partial.tab 608
```

- `A211384Partial.rows640` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows640 : A211384Partial.rowsGood A211384Partial.tab 640
```

- `A211384Partial.rows672` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows672 : A211384Partial.rowsGood A211384Partial.tab 672
```

- `A211384Partial.rows704` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows704 : A211384Partial.rowsGood A211384Partial.tab 704
```

- `A211384Partial.rows736` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows736 : A211384Partial.rowsGood A211384Partial.tab 736
```

- `A211384Partial.rows768` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows768 : A211384Partial.rowsGood A211384Partial.tab 768
```

- `A211384Partial.rows800` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows800 : A211384Partial.rowsGood A211384Partial.tab 800
```

- `A211384Partial.rows832` · line 125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows832 : A211384Partial.rowsGood A211384Partial.tab 832
```

- `A211384Partial.rows864` · line 128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows864 : A211384Partial.rowsGood A211384Partial.tab 864
```

- `A211384Partial.rows896` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows896 : A211384Partial.rowsGood A211384Partial.tab 896
```

- `A211384Partial.rows928` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows928 : A211384Partial.rowsGood A211384Partial.tab 928
```

- `A211384Partial.rows960` · line 137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows960 : A211384Partial.rowsGood A211384Partial.tab 960
```

- `A211384Partial.rows992` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows992 : A211384Partial.rowsGood A211384Partial.tab 992
```

- `A211384Partial.rows1024` · line 143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows1024 : A211384Partial.rowsGood A211384Partial.tab 1024
```

- `A211384Partial.rows1056` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows1056 : A211384Partial.rowsGood A211384Partial.tab 1056
```

- `A211384Partial.rows1088` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows1088 : A211384Partial.rowsGood A211384Partial.tab 1088
```

- `A211384Partial.rows1120` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows1120 : A211384Partial.rowsGood A211384Partial.tab 1120
```

- `A211384Partial.rows1127` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows1127 : A211384Partial.rowsGood A211384Partial.tab 1127
```

- `A211384Partial.tab_spec` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.tab_spec {i : ℕ} (hi : i ≤ 1126) : A211384Partial.tab i = OMA.S_oeis_a211384.a i
```

- `A211384Partial.checked_prefix` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.checked_prefix {n : ℕ} (h : n ≤ 1126) (h1 : 1 < n) (hc : ¬Nat.Prime n) :
  OMA.S_oeis_a211384.a n = OMA.S_oeis_a211384.a (n - 1) + 1 ↔ n = 10 ∨ n = 25
```

- `A211384Partial.three_at_625` · line 168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.three_at_625 : 3 ∣ OMA.S_oeis_a211384.a 625
```

### [`CheckedBlocks.lean`](lean/CheckedBlocks.lean)

**verified (not standalone, imports `Blocks.lean`).**

- `A211384Partial.verified_zero` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.verified_zero (f : ℕ → ℕ) : A211384Partial.verifiedRows f 0
```

- `A211384Partial.verified_extend` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.verified_extend {f : ℕ → ℕ} {start len : ℕ} (prev : A211384Partial.verifiedRows f start)
  (h : A211384Partial.verifyBlock f start len = true) : A211384Partial.verifiedRows f (start + len)
```

- `A211384Partial.verified_values` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.verified_values {f : ℕ → ℕ} {s i : ℕ} (hv : A211384Partial.verifiedRows f s) (hi : i < s) :
  f i = OMA.S_oeis_a211384.a i
```

- `A211384Partial.verified_classification` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.verified_classification {f : ℕ → ℕ} {s n : ℕ} (hv : A211384Partial.verifiedRows f s) (hs : n < s)
  (hn : 1 < n) (hc : ¬Nat.Prime n) : OMA.S_oeis_a211384.a n = OMA.S_oeis_a211384.a (n - 1) + 1 ↔ n = 10 ∨ n = 25
```

### [`Cubic.lean`](lean/Cubic.lean)

**verified (not standalone, imports `Scale.lean`).**

- `A211384Partial.cube_at_scales` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.cube_at_scales (j : ℕ) : (1082 ^ j) ^ 3 ≤ OMA.S_oeis_a211384.a (1082 ^ j)
```

- `A211384Partial.cubic_lower` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.cubic_lower (n : ℕ) : n ^ 3 ≤ 1082 ^ 3 * OMA.S_oeis_a211384.a n
```

- `A211384Partial.large_cofactor` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.large_cofactor {n : ℕ} (hn : 1 < n) (hc : ¬Nat.Prime n) : ∃ d ∈ n.properDivisors, n ≤ d ^ 2
```

### [`Gaps.lean`](lean/Gaps.lean)

**verified (not standalone, imports `Quotient.lean`).**

- `A211384Partial.gap_le_lcm` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.gap_le_lcm {n : ℕ} (hn : 3 ≤ n) :
  OMA.S_oeis_a211384.a n - OMA.S_oeis_a211384.a (n - 1) ≤ n.properDivisors.lcm OMA.S_oeis_a211384.a
```

- `A211384Partial.positive_gap` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.positive_gap {n : ℕ} (hn : 0 < n) : 0 < OMA.S_oeis_a211384.a n - OMA.S_oeis_a211384.a (n - 1)
```

- `A211384Partial.positive_repr` · line 15 · verified · axioms `Quot.sound`, `propext`

```lean
A211384Partial.positive_repr {u v m : ℕ} (hgu : 0 < u) (hu : u ≤ m) (hv : 0 < v) (he : u ≡ v [MOD m]) :
  u = (v - 1) % m + 1
```

- `A211384Partial.square_gap` · line 25 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.square_gap {p : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) :
  OMA.S_oeis_a211384.a (p ^ 2) - OMA.S_oeis_a211384.a (p ^ 2 - 1) =
    (OMA.S_oeis_a211384.a (p ^ 2 - 1) / OMA.S_oeis_a211384.a (p - 1) - 1) % OMA.S_oeis_a211384.a p + 1
```

### [`Growth.lean`](lean/Growth.lean)

**verified (not standalone, imports `Obstruction.lean`).**

- `A211384Partial.term_pos` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.term_pos {n : ℕ} (hn : 0 < n) : 0 < OMA.S_oeis_a211384.a n
```

- `A211384Partial.term_strict` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.term_strict : StrictMono OMA.S_oeis_a211384.a
```

- `A211384Partial.multiple_lower` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.multiple_lower (k d : ℕ) : k * OMA.S_oeis_a211384.a d ≤ OMA.S_oeis_a211384.a (k * d)
```

- `A211384Partial.prime_step` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.prime_step {p : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) :
  OMA.S_oeis_a211384.a p = OMA.S_oeis_a211384.a (p - 1) + 1
```

- `A211384Partial.double_prime_lower` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.double_prime_lower {p : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) :
  3 * OMA.S_oeis_a211384.a p ≤ OMA.S_oeis_a211384.a (2 * p)
```

### [`LargeBench.lean`](lean/LargeBench.lean)

**verified (not standalone, imports `Blocks.lean`).**

No named theorems or lemmas found.

### [`LargeCert.lean`](lean/LargeCert.lean)

**verified (not standalone, imports `CheckedBlocks.lean`).**

- `A211384Certificate.good0` · line 255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good0 : A211384Partial.verifiedRows A211384Certificate.tab 0
```

- `A211384Certificate.good24` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24 : A211384Partial.verifiedRows A211384Certificate.tab 24
```

- `A211384Certificate.good48` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good48 : A211384Partial.verifiedRows A211384Certificate.tab 48
```

- `A211384Certificate.good72` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good72 : A211384Partial.verifiedRows A211384Certificate.tab 72
```

- `A211384Certificate.good96` · line 259 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good96 : A211384Partial.verifiedRows A211384Certificate.tab 96
```

- `A211384Certificate.good120` · line 260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good120 : A211384Partial.verifiedRows A211384Certificate.tab 120
```

- `A211384Certificate.good144` · line 261 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good144 : A211384Partial.verifiedRows A211384Certificate.tab 144
```

- `A211384Certificate.good168` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good168 : A211384Partial.verifiedRows A211384Certificate.tab 168
```

- `A211384Certificate.good192` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good192 : A211384Partial.verifiedRows A211384Certificate.tab 192
```

- `A211384Certificate.good216` · line 264 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good216 : A211384Partial.verifiedRows A211384Certificate.tab 216
```

- `A211384Certificate.good240` · line 265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good240 : A211384Partial.verifiedRows A211384Certificate.tab 240
```

- `A211384Certificate.good264` · line 266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good264 : A211384Partial.verifiedRows A211384Certificate.tab 264
```

- `A211384Certificate.good288` · line 267 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good288 : A211384Partial.verifiedRows A211384Certificate.tab 288
```

- `A211384Certificate.good312` · line 268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good312 : A211384Partial.verifiedRows A211384Certificate.tab 312
```

- `A211384Certificate.good336` · line 269 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good336 : A211384Partial.verifiedRows A211384Certificate.tab 336
```

- `A211384Certificate.good360` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good360 : A211384Partial.verifiedRows A211384Certificate.tab 360
```

- `A211384Certificate.good384` · line 271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good384 : A211384Partial.verifiedRows A211384Certificate.tab 384
```

- `A211384Certificate.good408` · line 272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good408 : A211384Partial.verifiedRows A211384Certificate.tab 408
```

- `A211384Certificate.good432` · line 273 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good432 : A211384Partial.verifiedRows A211384Certificate.tab 432
```

- `A211384Certificate.good456` · line 274 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good456 : A211384Partial.verifiedRows A211384Certificate.tab 456
```

- `A211384Certificate.good480` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good480 : A211384Partial.verifiedRows A211384Certificate.tab 480
```

- `A211384Certificate.good504` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good504 : A211384Partial.verifiedRows A211384Certificate.tab 504
```

- `A211384Certificate.good528` · line 277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good528 : A211384Partial.verifiedRows A211384Certificate.tab 528
```

- `A211384Certificate.good552` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good552 : A211384Partial.verifiedRows A211384Certificate.tab 552
```

- `A211384Certificate.good576` · line 279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good576 : A211384Partial.verifiedRows A211384Certificate.tab 576
```

- `A211384Certificate.good600` · line 280 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good600 : A211384Partial.verifiedRows A211384Certificate.tab 600
```

- `A211384Certificate.good624` · line 281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good624 : A211384Partial.verifiedRows A211384Certificate.tab 624
```

- `A211384Certificate.good648` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good648 : A211384Partial.verifiedRows A211384Certificate.tab 648
```

- `A211384Certificate.good672` · line 283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good672 : A211384Partial.verifiedRows A211384Certificate.tab 672
```

- `A211384Certificate.good696` · line 284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good696 : A211384Partial.verifiedRows A211384Certificate.tab 696
```

- `A211384Certificate.good720` · line 285 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good720 : A211384Partial.verifiedRows A211384Certificate.tab 720
```

- `A211384Certificate.good744` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good744 : A211384Partial.verifiedRows A211384Certificate.tab 744
```

- `A211384Certificate.good768` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good768 : A211384Partial.verifiedRows A211384Certificate.tab 768
```

- `A211384Certificate.good792` · line 288 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good792 : A211384Partial.verifiedRows A211384Certificate.tab 792
```

- `A211384Certificate.good816` · line 289 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good816 : A211384Partial.verifiedRows A211384Certificate.tab 816
```

- `A211384Certificate.good840` · line 290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good840 : A211384Partial.verifiedRows A211384Certificate.tab 840
```

- `A211384Certificate.good864` · line 291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good864 : A211384Partial.verifiedRows A211384Certificate.tab 864
```

- `A211384Certificate.good888` · line 292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good888 : A211384Partial.verifiedRows A211384Certificate.tab 888
```

- `A211384Certificate.good912` · line 293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good912 : A211384Partial.verifiedRows A211384Certificate.tab 912
```

- `A211384Certificate.good936` · line 294 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good936 : A211384Partial.verifiedRows A211384Certificate.tab 936
```

- `A211384Certificate.good960` · line 295 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good960 : A211384Partial.verifiedRows A211384Certificate.tab 960
```

- `A211384Certificate.good984` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good984 : A211384Partial.verifiedRows A211384Certificate.tab 984
```

- `A211384Certificate.good1008` · line 297 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1008 : A211384Partial.verifiedRows A211384Certificate.tab 1008
```

- `A211384Certificate.good1032` · line 298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1032 : A211384Partial.verifiedRows A211384Certificate.tab 1032
```

- `A211384Certificate.good1056` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1056 : A211384Partial.verifiedRows A211384Certificate.tab 1056
```

- `A211384Certificate.good1080` · line 300 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1080 : A211384Partial.verifiedRows A211384Certificate.tab 1080
```

- `A211384Certificate.good1104` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1104 : A211384Partial.verifiedRows A211384Certificate.tab 1104
```

- `A211384Certificate.good1128` · line 302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1128 : A211384Partial.verifiedRows A211384Certificate.tab 1128
```

- `A211384Certificate.good1152` · line 303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1152 : A211384Partial.verifiedRows A211384Certificate.tab 1152
```

- `A211384Certificate.good1176` · line 304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1176 : A211384Partial.verifiedRows A211384Certificate.tab 1176
```

- `A211384Certificate.good1200` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1200 : A211384Partial.verifiedRows A211384Certificate.tab 1200
```

- `A211384Certificate.good1224` · line 306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1224 : A211384Partial.verifiedRows A211384Certificate.tab 1224
```

- `A211384Certificate.good1248` · line 307 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1248 : A211384Partial.verifiedRows A211384Certificate.tab 1248
```

- `A211384Certificate.good1272` · line 308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1272 : A211384Partial.verifiedRows A211384Certificate.tab 1272
```

- `A211384Certificate.good1296` · line 309 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1296 : A211384Partial.verifiedRows A211384Certificate.tab 1296
```

- `A211384Certificate.good1320` · line 310 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1320 : A211384Partial.verifiedRows A211384Certificate.tab 1320
```

- `A211384Certificate.good1344` · line 311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1344 : A211384Partial.verifiedRows A211384Certificate.tab 1344
```

- `A211384Certificate.good1368` · line 312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1368 : A211384Partial.verifiedRows A211384Certificate.tab 1368
```

- `A211384Certificate.good1392` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1392 : A211384Partial.verifiedRows A211384Certificate.tab 1392
```

- `A211384Certificate.good1416` · line 314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1416 : A211384Partial.verifiedRows A211384Certificate.tab 1416
```

- `A211384Certificate.good1440` · line 315 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1440 : A211384Partial.verifiedRows A211384Certificate.tab 1440
```

- `A211384Certificate.good1464` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1464 : A211384Partial.verifiedRows A211384Certificate.tab 1464
```

- `A211384Certificate.good1488` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1488 : A211384Partial.verifiedRows A211384Certificate.tab 1488
```

- `A211384Certificate.good1512` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1512 : A211384Partial.verifiedRows A211384Certificate.tab 1512
```

- `A211384Certificate.good1536` · line 319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1536 : A211384Partial.verifiedRows A211384Certificate.tab 1536
```

- `A211384Certificate.good1560` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1560 : A211384Partial.verifiedRows A211384Certificate.tab 1560
```

- `A211384Certificate.good1584` · line 321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1584 : A211384Partial.verifiedRows A211384Certificate.tab 1584
```

- `A211384Certificate.good1608` · line 322 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1608 : A211384Partial.verifiedRows A211384Certificate.tab 1608
```

- `A211384Certificate.good1632` · line 323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1632 : A211384Partial.verifiedRows A211384Certificate.tab 1632
```

- `A211384Certificate.good1656` · line 324 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1656 : A211384Partial.verifiedRows A211384Certificate.tab 1656
```

- `A211384Certificate.good1680` · line 325 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1680 : A211384Partial.verifiedRows A211384Certificate.tab 1680
```

- `A211384Certificate.good1704` · line 326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1704 : A211384Partial.verifiedRows A211384Certificate.tab 1704
```

- `A211384Certificate.good1728` · line 327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1728 : A211384Partial.verifiedRows A211384Certificate.tab 1728
```

- `A211384Certificate.good1752` · line 328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1752 : A211384Partial.verifiedRows A211384Certificate.tab 1752
```

- `A211384Certificate.good1776` · line 329 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1776 : A211384Partial.verifiedRows A211384Certificate.tab 1776
```

- `A211384Certificate.good1800` · line 330 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1800 : A211384Partial.verifiedRows A211384Certificate.tab 1800
```

- `A211384Certificate.good1824` · line 331 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1824 : A211384Partial.verifiedRows A211384Certificate.tab 1824
```

- `A211384Certificate.good1848` · line 332 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1848 : A211384Partial.verifiedRows A211384Certificate.tab 1848
```

- `A211384Certificate.good1872` · line 333 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1872 : A211384Partial.verifiedRows A211384Certificate.tab 1872
```

- `A211384Certificate.good1896` · line 334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1896 : A211384Partial.verifiedRows A211384Certificate.tab 1896
```

- `A211384Certificate.good1920` · line 335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1920 : A211384Partial.verifiedRows A211384Certificate.tab 1920
```

- `A211384Certificate.good1944` · line 336 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1944 : A211384Partial.verifiedRows A211384Certificate.tab 1944
```

- `A211384Certificate.good1968` · line 337 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1968 : A211384Partial.verifiedRows A211384Certificate.tab 1968
```

- `A211384Certificate.good1992` · line 338 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1992 : A211384Partial.verifiedRows A211384Certificate.tab 1992
```

- `A211384Certificate.good2016` · line 339 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2016 : A211384Partial.verifiedRows A211384Certificate.tab 2016
```

- `A211384Certificate.good2040` · line 340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2040 : A211384Partial.verifiedRows A211384Certificate.tab 2040
```

- `A211384Certificate.good2064` · line 341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2064 : A211384Partial.verifiedRows A211384Certificate.tab 2064
```

- `A211384Certificate.good2088` · line 342 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2088 : A211384Partial.verifiedRows A211384Certificate.tab 2088
```

- `A211384Certificate.good2112` · line 343 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2112 : A211384Partial.verifiedRows A211384Certificate.tab 2112
```

- `A211384Certificate.good2136` · line 344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2136 : A211384Partial.verifiedRows A211384Certificate.tab 2136
```

- `A211384Certificate.good2160` · line 345 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2160 : A211384Partial.verifiedRows A211384Certificate.tab 2160
```

- `A211384Certificate.good2184` · line 346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2184 : A211384Partial.verifiedRows A211384Certificate.tab 2184
```

- `A211384Certificate.good2208` · line 347 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2208 : A211384Partial.verifiedRows A211384Certificate.tab 2208
```

- `A211384Certificate.good2232` · line 348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2232 : A211384Partial.verifiedRows A211384Certificate.tab 2232
```

- `A211384Certificate.good2256` · line 349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2256 : A211384Partial.verifiedRows A211384Certificate.tab 2256
```

- `A211384Certificate.good2280` · line 350 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2280 : A211384Partial.verifiedRows A211384Certificate.tab 2280
```

- `A211384Certificate.good2304` · line 351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2304 : A211384Partial.verifiedRows A211384Certificate.tab 2304
```

- `A211384Certificate.good2328` · line 352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2328 : A211384Partial.verifiedRows A211384Certificate.tab 2328
```

- `A211384Certificate.good2352` · line 353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2352 : A211384Partial.verifiedRows A211384Certificate.tab 2352
```

- `A211384Certificate.good2376` · line 354 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2376 : A211384Partial.verifiedRows A211384Certificate.tab 2376
```

- `A211384Certificate.good2400` · line 355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2400 : A211384Partial.verifiedRows A211384Certificate.tab 2400
```

- `A211384Certificate.good2424` · line 356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2424 : A211384Partial.verifiedRows A211384Certificate.tab 2424
```

- `A211384Certificate.good2448` · line 357 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2448 : A211384Partial.verifiedRows A211384Certificate.tab 2448
```

- `A211384Certificate.good2472` · line 358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2472 : A211384Partial.verifiedRows A211384Certificate.tab 2472
```

- `A211384Certificate.good2496` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2496 : A211384Partial.verifiedRows A211384Certificate.tab 2496
```

- `A211384Certificate.good2520` · line 360 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2520 : A211384Partial.verifiedRows A211384Certificate.tab 2520
```

- `A211384Certificate.good2544` · line 361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2544 : A211384Partial.verifiedRows A211384Certificate.tab 2544
```

- `A211384Certificate.good2568` · line 362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2568 : A211384Partial.verifiedRows A211384Certificate.tab 2568
```

- `A211384Certificate.good2592` · line 363 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2592 : A211384Partial.verifiedRows A211384Certificate.tab 2592
```

- `A211384Certificate.good2616` · line 364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2616 : A211384Partial.verifiedRows A211384Certificate.tab 2616
```

- `A211384Certificate.good2640` · line 365 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2640 : A211384Partial.verifiedRows A211384Certificate.tab 2640
```

- `A211384Certificate.good2664` · line 366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2664 : A211384Partial.verifiedRows A211384Certificate.tab 2664
```

- `A211384Certificate.good2688` · line 367 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2688 : A211384Partial.verifiedRows A211384Certificate.tab 2688
```

- `A211384Certificate.good2712` · line 368 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2712 : A211384Partial.verifiedRows A211384Certificate.tab 2712
```

- `A211384Certificate.good2736` · line 369 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2736 : A211384Partial.verifiedRows A211384Certificate.tab 2736
```

- `A211384Certificate.good2760` · line 370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2760 : A211384Partial.verifiedRows A211384Certificate.tab 2760
```

- `A211384Certificate.good2784` · line 371 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2784 : A211384Partial.verifiedRows A211384Certificate.tab 2784
```

- `A211384Certificate.good2808` · line 372 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2808 : A211384Partial.verifiedRows A211384Certificate.tab 2808
```

- `A211384Certificate.good2832` · line 373 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2832 : A211384Partial.verifiedRows A211384Certificate.tab 2832
```

- `A211384Certificate.good2856` · line 374 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2856 : A211384Partial.verifiedRows A211384Certificate.tab 2856
```

- `A211384Certificate.good2880` · line 375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2880 : A211384Partial.verifiedRows A211384Certificate.tab 2880
```

- `A211384Certificate.good2904` · line 376 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2904 : A211384Partial.verifiedRows A211384Certificate.tab 2904
```

- `A211384Certificate.good2928` · line 377 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2928 : A211384Partial.verifiedRows A211384Certificate.tab 2928
```

- `A211384Certificate.good2952` · line 378 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2952 : A211384Partial.verifiedRows A211384Certificate.tab 2952
```

- `A211384Certificate.good2976` · line 379 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2976 : A211384Partial.verifiedRows A211384Certificate.tab 2976
```

- `A211384Certificate.good3000` · line 380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3000 : A211384Partial.verifiedRows A211384Certificate.tab 3000
```

- `A211384Certificate.good3024` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3024 : A211384Partial.verifiedRows A211384Certificate.tab 3024
```

- `A211384Certificate.good3048` · line 382 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3048 : A211384Partial.verifiedRows A211384Certificate.tab 3048
```

- `A211384Certificate.good3072` · line 383 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3072 : A211384Partial.verifiedRows A211384Certificate.tab 3072
```

- `A211384Certificate.good3096` · line 384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3096 : A211384Partial.verifiedRows A211384Certificate.tab 3096
```

- `A211384Certificate.good3120` · line 385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3120 : A211384Partial.verifiedRows A211384Certificate.tab 3120
```

- `A211384Certificate.good3144` · line 386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3144 : A211384Partial.verifiedRows A211384Certificate.tab 3144
```

- `A211384Certificate.good3168` · line 387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3168 : A211384Partial.verifiedRows A211384Certificate.tab 3168
```

- `A211384Certificate.good3192` · line 388 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3192 : A211384Partial.verifiedRows A211384Certificate.tab 3192
```

- `A211384Certificate.good3216` · line 389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3216 : A211384Partial.verifiedRows A211384Certificate.tab 3216
```

- `A211384Certificate.good3240` · line 390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3240 : A211384Partial.verifiedRows A211384Certificate.tab 3240
```

- `A211384Certificate.good3264` · line 391 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3264 : A211384Partial.verifiedRows A211384Certificate.tab 3264
```

- `A211384Certificate.good3288` · line 392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3288 : A211384Partial.verifiedRows A211384Certificate.tab 3288
```

- `A211384Certificate.good3312` · line 393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3312 : A211384Partial.verifiedRows A211384Certificate.tab 3312
```

- `A211384Certificate.good3336` · line 394 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3336 : A211384Partial.verifiedRows A211384Certificate.tab 3336
```

- `A211384Certificate.good3360` · line 395 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3360 : A211384Partial.verifiedRows A211384Certificate.tab 3360
```

- `A211384Certificate.good3384` · line 396 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3384 : A211384Partial.verifiedRows A211384Certificate.tab 3384
```

- `A211384Certificate.good3408` · line 397 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3408 : A211384Partial.verifiedRows A211384Certificate.tab 3408
```

- `A211384Certificate.good3432` · line 398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3432 : A211384Partial.verifiedRows A211384Certificate.tab 3432
```

- `A211384Certificate.good3456` · line 399 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3456 : A211384Partial.verifiedRows A211384Certificate.tab 3456
```

- `A211384Certificate.good3480` · line 400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3480 : A211384Partial.verifiedRows A211384Certificate.tab 3480
```

- `A211384Certificate.good3504` · line 401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3504 : A211384Partial.verifiedRows A211384Certificate.tab 3504
```

- `A211384Certificate.good3528` · line 402 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3528 : A211384Partial.verifiedRows A211384Certificate.tab 3528
```

- `A211384Certificate.good3552` · line 403 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3552 : A211384Partial.verifiedRows A211384Certificate.tab 3552
```

- `A211384Certificate.good3576` · line 404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3576 : A211384Partial.verifiedRows A211384Certificate.tab 3576
```

- `A211384Certificate.good3600` · line 405 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3600 : A211384Partial.verifiedRows A211384Certificate.tab 3600
```

- `A211384Certificate.good3624` · line 406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3624 : A211384Partial.verifiedRows A211384Certificate.tab 3624
```

- `A211384Certificate.good3648` · line 407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3648 : A211384Partial.verifiedRows A211384Certificate.tab 3648
```

- `A211384Certificate.good3672` · line 408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3672 : A211384Partial.verifiedRows A211384Certificate.tab 3672
```

- `A211384Certificate.good3696` · line 409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3696 : A211384Partial.verifiedRows A211384Certificate.tab 3696
```

- `A211384Certificate.good3720` · line 410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3720 : A211384Partial.verifiedRows A211384Certificate.tab 3720
```

- `A211384Certificate.good3744` · line 411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3744 : A211384Partial.verifiedRows A211384Certificate.tab 3744
```

- `A211384Certificate.good3768` · line 412 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3768 : A211384Partial.verifiedRows A211384Certificate.tab 3768
```

- `A211384Certificate.good3792` · line 413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3792 : A211384Partial.verifiedRows A211384Certificate.tab 3792
```

- `A211384Certificate.good3816` · line 414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3816 : A211384Partial.verifiedRows A211384Certificate.tab 3816
```

- `A211384Certificate.good3840` · line 415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3840 : A211384Partial.verifiedRows A211384Certificate.tab 3840
```

- `A211384Certificate.good3864` · line 416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3864 : A211384Partial.verifiedRows A211384Certificate.tab 3864
```

- `A211384Certificate.good3888` · line 417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3888 : A211384Partial.verifiedRows A211384Certificate.tab 3888
```

- `A211384Certificate.good3912` · line 418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3912 : A211384Partial.verifiedRows A211384Certificate.tab 3912
```

- `A211384Certificate.good3936` · line 419 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3936 : A211384Partial.verifiedRows A211384Certificate.tab 3936
```

- `A211384Certificate.good3960` · line 420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3960 : A211384Partial.verifiedRows A211384Certificate.tab 3960
```

- `A211384Certificate.good3984` · line 421 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3984 : A211384Partial.verifiedRows A211384Certificate.tab 3984
```

- `A211384Certificate.good4008` · line 422 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4008 : A211384Partial.verifiedRows A211384Certificate.tab 4008
```

- `A211384Certificate.good4032` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4032 : A211384Partial.verifiedRows A211384Certificate.tab 4032
```

- `A211384Certificate.good4056` · line 424 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4056 : A211384Partial.verifiedRows A211384Certificate.tab 4056
```

- `A211384Certificate.good4080` · line 425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4080 : A211384Partial.verifiedRows A211384Certificate.tab 4080
```

- `A211384Certificate.good4104` · line 426 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4104 : A211384Partial.verifiedRows A211384Certificate.tab 4104
```

- `A211384Certificate.good4128` · line 427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4128 : A211384Partial.verifiedRows A211384Certificate.tab 4128
```

- `A211384Certificate.good4152` · line 428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4152 : A211384Partial.verifiedRows A211384Certificate.tab 4152
```

- `A211384Certificate.good4176` · line 429 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4176 : A211384Partial.verifiedRows A211384Certificate.tab 4176
```

- `A211384Certificate.good4200` · line 430 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4200 : A211384Partial.verifiedRows A211384Certificate.tab 4200
```

- `A211384Certificate.good4224` · line 431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4224 : A211384Partial.verifiedRows A211384Certificate.tab 4224
```

- `A211384Certificate.good4248` · line 432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4248 : A211384Partial.verifiedRows A211384Certificate.tab 4248
```

- `A211384Certificate.good4272` · line 433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4272 : A211384Partial.verifiedRows A211384Certificate.tab 4272
```

- `A211384Certificate.good4296` · line 434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4296 : A211384Partial.verifiedRows A211384Certificate.tab 4296
```

- `A211384Certificate.good4320` · line 435 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4320 : A211384Partial.verifiedRows A211384Certificate.tab 4320
```

- `A211384Certificate.good4344` · line 436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4344 : A211384Partial.verifiedRows A211384Certificate.tab 4344
```

- `A211384Certificate.good4368` · line 437 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4368 : A211384Partial.verifiedRows A211384Certificate.tab 4368
```

- `A211384Certificate.good4392` · line 438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4392 : A211384Partial.verifiedRows A211384Certificate.tab 4392
```

- `A211384Certificate.good4416` · line 439 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4416 : A211384Partial.verifiedRows A211384Certificate.tab 4416
```

- `A211384Certificate.good4440` · line 440 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4440 : A211384Partial.verifiedRows A211384Certificate.tab 4440
```

- `A211384Certificate.good4464` · line 441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4464 : A211384Partial.verifiedRows A211384Certificate.tab 4464
```

- `A211384Certificate.good4488` · line 442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4488 : A211384Partial.verifiedRows A211384Certificate.tab 4488
```

- `A211384Certificate.good4512` · line 443 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4512 : A211384Partial.verifiedRows A211384Certificate.tab 4512
```

- `A211384Certificate.good4536` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4536 : A211384Partial.verifiedRows A211384Certificate.tab 4536
```

- `A211384Certificate.good4560` · line 445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4560 : A211384Partial.verifiedRows A211384Certificate.tab 4560
```

- `A211384Certificate.good4584` · line 446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4584 : A211384Partial.verifiedRows A211384Certificate.tab 4584
```

- `A211384Certificate.good4608` · line 447 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4608 : A211384Partial.verifiedRows A211384Certificate.tab 4608
```

- `A211384Certificate.good4632` · line 448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4632 : A211384Partial.verifiedRows A211384Certificate.tab 4632
```

- `A211384Certificate.good4656` · line 449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4656 : A211384Partial.verifiedRows A211384Certificate.tab 4656
```

- `A211384Certificate.good4680` · line 450 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4680 : A211384Partial.verifiedRows A211384Certificate.tab 4680
```

- `A211384Certificate.good4704` · line 451 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4704 : A211384Partial.verifiedRows A211384Certificate.tab 4704
```

- `A211384Certificate.good4728` · line 452 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4728 : A211384Partial.verifiedRows A211384Certificate.tab 4728
```

- `A211384Certificate.good4752` · line 453 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4752 : A211384Partial.verifiedRows A211384Certificate.tab 4752
```

- `A211384Certificate.good4776` · line 454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4776 : A211384Partial.verifiedRows A211384Certificate.tab 4776
```

- `A211384Certificate.good4800` · line 455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4800 : A211384Partial.verifiedRows A211384Certificate.tab 4800
```

- `A211384Certificate.good4824` · line 456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4824 : A211384Partial.verifiedRows A211384Certificate.tab 4824
```

- `A211384Certificate.good4848` · line 457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4848 : A211384Partial.verifiedRows A211384Certificate.tab 4848
```

- `A211384Certificate.good4872` · line 458 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4872 : A211384Partial.verifiedRows A211384Certificate.tab 4872
```

- `A211384Certificate.good4896` · line 459 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4896 : A211384Partial.verifiedRows A211384Certificate.tab 4896
```

- `A211384Certificate.good4920` · line 460 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4920 : A211384Partial.verifiedRows A211384Certificate.tab 4920
```

- `A211384Certificate.good4944` · line 461 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4944 : A211384Partial.verifiedRows A211384Certificate.tab 4944
```

- `A211384Certificate.good4968` · line 462 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4968 : A211384Partial.verifiedRows A211384Certificate.tab 4968
```

- `A211384Certificate.good4992` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4992 : A211384Partial.verifiedRows A211384Certificate.tab 4992
```

- `A211384Certificate.good5016` · line 464 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5016 : A211384Partial.verifiedRows A211384Certificate.tab 5016
```

- `A211384Certificate.good5040` · line 465 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5040 : A211384Partial.verifiedRows A211384Certificate.tab 5040
```

- `A211384Certificate.good5064` · line 466 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5064 : A211384Partial.verifiedRows A211384Certificate.tab 5064
```

- `A211384Certificate.good5088` · line 467 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5088 : A211384Partial.verifiedRows A211384Certificate.tab 5088
```

- `A211384Certificate.good5112` · line 468 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5112 : A211384Partial.verifiedRows A211384Certificate.tab 5112
```

- `A211384Certificate.good5136` · line 469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5136 : A211384Partial.verifiedRows A211384Certificate.tab 5136
```

- `A211384Certificate.good5160` · line 470 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5160 : A211384Partial.verifiedRows A211384Certificate.tab 5160
```

- `A211384Certificate.good5184` · line 471 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5184 : A211384Partial.verifiedRows A211384Certificate.tab 5184
```

- `A211384Certificate.good5208` · line 472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5208 : A211384Partial.verifiedRows A211384Certificate.tab 5208
```

- `A211384Certificate.good5232` · line 473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5232 : A211384Partial.verifiedRows A211384Certificate.tab 5232
```

- `A211384Certificate.good5256` · line 474 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5256 : A211384Partial.verifiedRows A211384Certificate.tab 5256
```

- `A211384Certificate.good5280` · line 475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5280 : A211384Partial.verifiedRows A211384Certificate.tab 5280
```

- `A211384Certificate.good5304` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5304 : A211384Partial.verifiedRows A211384Certificate.tab 5304
```

- `A211384Certificate.good5328` · line 477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5328 : A211384Partial.verifiedRows A211384Certificate.tab 5328
```

- `A211384Certificate.good5352` · line 478 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5352 : A211384Partial.verifiedRows A211384Certificate.tab 5352
```

- `A211384Certificate.good5376` · line 479 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5376 : A211384Partial.verifiedRows A211384Certificate.tab 5376
```

- `A211384Certificate.good5400` · line 480 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5400 : A211384Partial.verifiedRows A211384Certificate.tab 5400
```

- `A211384Certificate.good5424` · line 481 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5424 : A211384Partial.verifiedRows A211384Certificate.tab 5424
```

- `A211384Certificate.good5448` · line 482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5448 : A211384Partial.verifiedRows A211384Certificate.tab 5448
```

- `A211384Certificate.good5472` · line 483 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5472 : A211384Partial.verifiedRows A211384Certificate.tab 5472
```

- `A211384Certificate.good5496` · line 484 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5496 : A211384Partial.verifiedRows A211384Certificate.tab 5496
```

- `A211384Certificate.good5520` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5520 : A211384Partial.verifiedRows A211384Certificate.tab 5520
```

- `A211384Certificate.good5544` · line 486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5544 : A211384Partial.verifiedRows A211384Certificate.tab 5544
```

- `A211384Certificate.good5568` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5568 : A211384Partial.verifiedRows A211384Certificate.tab 5568
```

- `A211384Certificate.good5592` · line 488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5592 : A211384Partial.verifiedRows A211384Certificate.tab 5592
```

- `A211384Certificate.good5616` · line 489 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5616 : A211384Partial.verifiedRows A211384Certificate.tab 5616
```

- `A211384Certificate.good5640` · line 490 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5640 : A211384Partial.verifiedRows A211384Certificate.tab 5640
```

- `A211384Certificate.good5664` · line 491 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5664 : A211384Partial.verifiedRows A211384Certificate.tab 5664
```

- `A211384Certificate.good5688` · line 492 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5688 : A211384Partial.verifiedRows A211384Certificate.tab 5688
```

- `A211384Certificate.good5712` · line 493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5712 : A211384Partial.verifiedRows A211384Certificate.tab 5712
```

- `A211384Certificate.good5736` · line 494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5736 : A211384Partial.verifiedRows A211384Certificate.tab 5736
```

- `A211384Certificate.good5760` · line 495 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5760 : A211384Partial.verifiedRows A211384Certificate.tab 5760
```

- `A211384Certificate.good5784` · line 496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5784 : A211384Partial.verifiedRows A211384Certificate.tab 5784
```

- `A211384Certificate.good5808` · line 497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5808 : A211384Partial.verifiedRows A211384Certificate.tab 5808
```

- `A211384Certificate.good5832` · line 498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5832 : A211384Partial.verifiedRows A211384Certificate.tab 5832
```

- `A211384Certificate.good5856` · line 499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5856 : A211384Partial.verifiedRows A211384Certificate.tab 5856
```

- `A211384Certificate.good5880` · line 500 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5880 : A211384Partial.verifiedRows A211384Certificate.tab 5880
```

- `A211384Certificate.good5904` · line 501 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5904 : A211384Partial.verifiedRows A211384Certificate.tab 5904
```

- `A211384Certificate.good5928` · line 502 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5928 : A211384Partial.verifiedRows A211384Certificate.tab 5928
```

- `A211384Certificate.good5952` · line 503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5952 : A211384Partial.verifiedRows A211384Certificate.tab 5952
```

- `A211384Certificate.good5976` · line 504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5976 : A211384Partial.verifiedRows A211384Certificate.tab 5976
```

- `A211384Certificate.good6000` · line 505 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6000 : A211384Partial.verifiedRows A211384Certificate.tab 6000
```

- `A211384Certificate.good6024` · line 506 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6024 : A211384Partial.verifiedRows A211384Certificate.tab 6024
```

- `A211384Certificate.good6048` · line 507 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6048 : A211384Partial.verifiedRows A211384Certificate.tab 6048
```

- `A211384Certificate.good6072` · line 508 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6072 : A211384Partial.verifiedRows A211384Certificate.tab 6072
```

- `A211384Certificate.good6096` · line 509 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6096 : A211384Partial.verifiedRows A211384Certificate.tab 6096
```

- `A211384Certificate.good6120` · line 510 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6120 : A211384Partial.verifiedRows A211384Certificate.tab 6120
```

- `A211384Certificate.good6144` · line 511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6144 : A211384Partial.verifiedRows A211384Certificate.tab 6144
```

- `A211384Certificate.good6168` · line 512 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6168 : A211384Partial.verifiedRows A211384Certificate.tab 6168
```

- `A211384Certificate.good6192` · line 513 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6192 : A211384Partial.verifiedRows A211384Certificate.tab 6192
```

- `A211384Certificate.good6216` · line 514 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6216 : A211384Partial.verifiedRows A211384Certificate.tab 6216
```

- `A211384Certificate.good6240` · line 515 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6240 : A211384Partial.verifiedRows A211384Certificate.tab 6240
```

- `A211384Certificate.good6264` · line 516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6264 : A211384Partial.verifiedRows A211384Certificate.tab 6264
```

- `A211384Certificate.good6288` · line 517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6288 : A211384Partial.verifiedRows A211384Certificate.tab 6288
```

- `A211384Certificate.good6312` · line 518 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6312 : A211384Partial.verifiedRows A211384Certificate.tab 6312
```

- `A211384Certificate.good6336` · line 519 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6336 : A211384Partial.verifiedRows A211384Certificate.tab 6336
```

- `A211384Certificate.good6360` · line 520 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6360 : A211384Partial.verifiedRows A211384Certificate.tab 6360
```

- `A211384Certificate.good6384` · line 521 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6384 : A211384Partial.verifiedRows A211384Certificate.tab 6384
```

- `A211384Certificate.good6408` · line 522 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6408 : A211384Partial.verifiedRows A211384Certificate.tab 6408
```

- `A211384Certificate.good6432` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6432 : A211384Partial.verifiedRows A211384Certificate.tab 6432
```

- `A211384Certificate.good6456` · line 524 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6456 : A211384Partial.verifiedRows A211384Certificate.tab 6456
```

- `A211384Certificate.good6480` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6480 : A211384Partial.verifiedRows A211384Certificate.tab 6480
```

- `A211384Certificate.good6504` · line 526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6504 : A211384Partial.verifiedRows A211384Certificate.tab 6504
```

- `A211384Certificate.good6528` · line 527 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6528 : A211384Partial.verifiedRows A211384Certificate.tab 6528
```

- `A211384Certificate.good6552` · line 528 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6552 : A211384Partial.verifiedRows A211384Certificate.tab 6552
```

- `A211384Certificate.good6576` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6576 : A211384Partial.verifiedRows A211384Certificate.tab 6576
```

- `A211384Certificate.good6600` · line 530 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6600 : A211384Partial.verifiedRows A211384Certificate.tab 6600
```

- `A211384Certificate.good6624` · line 531 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6624 : A211384Partial.verifiedRows A211384Certificate.tab 6624
```

- `A211384Certificate.good6648` · line 532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6648 : A211384Partial.verifiedRows A211384Certificate.tab 6648
```

- `A211384Certificate.good6672` · line 533 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6672 : A211384Partial.verifiedRows A211384Certificate.tab 6672
```

- `A211384Certificate.good6696` · line 534 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6696 : A211384Partial.verifiedRows A211384Certificate.tab 6696
```

- `A211384Certificate.good6720` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6720 : A211384Partial.verifiedRows A211384Certificate.tab 6720
```

- `A211384Certificate.good6744` · line 536 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6744 : A211384Partial.verifiedRows A211384Certificate.tab 6744
```

- `A211384Certificate.good6768` · line 537 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6768 : A211384Partial.verifiedRows A211384Certificate.tab 6768
```

- `A211384Certificate.good6792` · line 538 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6792 : A211384Partial.verifiedRows A211384Certificate.tab 6792
```

- `A211384Certificate.good6816` · line 539 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6816 : A211384Partial.verifiedRows A211384Certificate.tab 6816
```

- `A211384Certificate.good6840` · line 540 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6840 : A211384Partial.verifiedRows A211384Certificate.tab 6840
```

- `A211384Certificate.good6864` · line 541 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6864 : A211384Partial.verifiedRows A211384Certificate.tab 6864
```

- `A211384Certificate.good6888` · line 542 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6888 : A211384Partial.verifiedRows A211384Certificate.tab 6888
```

- `A211384Certificate.good6912` · line 543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6912 : A211384Partial.verifiedRows A211384Certificate.tab 6912
```

- `A211384Certificate.good6936` · line 544 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6936 : A211384Partial.verifiedRows A211384Certificate.tab 6936
```

- `A211384Certificate.good6960` · line 545 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6960 : A211384Partial.verifiedRows A211384Certificate.tab 6960
```

- `A211384Certificate.good6984` · line 546 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6984 : A211384Partial.verifiedRows A211384Certificate.tab 6984
```

- `A211384Certificate.good7008` · line 547 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7008 : A211384Partial.verifiedRows A211384Certificate.tab 7008
```

- `A211384Certificate.good7032` · line 548 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7032 : A211384Partial.verifiedRows A211384Certificate.tab 7032
```

- `A211384Certificate.good7056` · line 549 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7056 : A211384Partial.verifiedRows A211384Certificate.tab 7056
```

- `A211384Certificate.good7080` · line 550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7080 : A211384Partial.verifiedRows A211384Certificate.tab 7080
```

- `A211384Certificate.good7104` · line 551 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7104 : A211384Partial.verifiedRows A211384Certificate.tab 7104
```

- `A211384Certificate.good7128` · line 552 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7128 : A211384Partial.verifiedRows A211384Certificate.tab 7128
```

- `A211384Certificate.good7152` · line 553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7152 : A211384Partial.verifiedRows A211384Certificate.tab 7152
```

- `A211384Certificate.good7176` · line 554 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7176 : A211384Partial.verifiedRows A211384Certificate.tab 7176
```

- `A211384Certificate.good7200` · line 555 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7200 : A211384Partial.verifiedRows A211384Certificate.tab 7200
```

- `A211384Certificate.good7224` · line 556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7224 : A211384Partial.verifiedRows A211384Certificate.tab 7224
```

- `A211384Certificate.good7248` · line 557 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7248 : A211384Partial.verifiedRows A211384Certificate.tab 7248
```

- `A211384Certificate.good7272` · line 558 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7272 : A211384Partial.verifiedRows A211384Certificate.tab 7272
```

- `A211384Certificate.good7296` · line 559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7296 : A211384Partial.verifiedRows A211384Certificate.tab 7296
```

- `A211384Certificate.good7320` · line 560 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7320 : A211384Partial.verifiedRows A211384Certificate.tab 7320
```

- `A211384Certificate.good7344` · line 561 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7344 : A211384Partial.verifiedRows A211384Certificate.tab 7344
```

- `A211384Certificate.good7368` · line 562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7368 : A211384Partial.verifiedRows A211384Certificate.tab 7368
```

- `A211384Certificate.good7392` · line 563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7392 : A211384Partial.verifiedRows A211384Certificate.tab 7392
```

- `A211384Certificate.good7416` · line 564 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7416 : A211384Partial.verifiedRows A211384Certificate.tab 7416
```

- `A211384Certificate.good7440` · line 565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7440 : A211384Partial.verifiedRows A211384Certificate.tab 7440
```

- `A211384Certificate.good7464` · line 566 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7464 : A211384Partial.verifiedRows A211384Certificate.tab 7464
```

- `A211384Certificate.good7488` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7488 : A211384Partial.verifiedRows A211384Certificate.tab 7488
```

- `A211384Certificate.good7512` · line 568 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7512 : A211384Partial.verifiedRows A211384Certificate.tab 7512
```

- `A211384Certificate.good7536` · line 569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7536 : A211384Partial.verifiedRows A211384Certificate.tab 7536
```

- `A211384Certificate.good7560` · line 570 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7560 : A211384Partial.verifiedRows A211384Certificate.tab 7560
```

- `A211384Certificate.good7584` · line 571 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7584 : A211384Partial.verifiedRows A211384Certificate.tab 7584
```

- `A211384Certificate.good7608` · line 572 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7608 : A211384Partial.verifiedRows A211384Certificate.tab 7608
```

- `A211384Certificate.good7632` · line 573 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7632 : A211384Partial.verifiedRows A211384Certificate.tab 7632
```

- `A211384Certificate.good7656` · line 574 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7656 : A211384Partial.verifiedRows A211384Certificate.tab 7656
```

- `A211384Certificate.good7680` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7680 : A211384Partial.verifiedRows A211384Certificate.tab 7680
```

- `A211384Certificate.good7704` · line 576 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7704 : A211384Partial.verifiedRows A211384Certificate.tab 7704
```

- `A211384Certificate.good7728` · line 577 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7728 : A211384Partial.verifiedRows A211384Certificate.tab 7728
```

- `A211384Certificate.good7752` · line 578 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7752 : A211384Partial.verifiedRows A211384Certificate.tab 7752
```

- `A211384Certificate.good7776` · line 579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7776 : A211384Partial.verifiedRows A211384Certificate.tab 7776
```

- `A211384Certificate.good7800` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7800 : A211384Partial.verifiedRows A211384Certificate.tab 7800
```

- `A211384Certificate.good7824` · line 581 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7824 : A211384Partial.verifiedRows A211384Certificate.tab 7824
```

- `A211384Certificate.good7848` · line 582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7848 : A211384Partial.verifiedRows A211384Certificate.tab 7848
```

- `A211384Certificate.good7872` · line 583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7872 : A211384Partial.verifiedRows A211384Certificate.tab 7872
```

- `A211384Certificate.good7896` · line 584 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7896 : A211384Partial.verifiedRows A211384Certificate.tab 7896
```

- `A211384Certificate.good7920` · line 585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7920 : A211384Partial.verifiedRows A211384Certificate.tab 7920
```

- `A211384Certificate.good7944` · line 586 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7944 : A211384Partial.verifiedRows A211384Certificate.tab 7944
```

- `A211384Certificate.good7968` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7968 : A211384Partial.verifiedRows A211384Certificate.tab 7968
```

- `A211384Certificate.good7992` · line 588 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7992 : A211384Partial.verifiedRows A211384Certificate.tab 7992
```

- `A211384Certificate.good8016` · line 589 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8016 : A211384Partial.verifiedRows A211384Certificate.tab 8016
```

- `A211384Certificate.good8040` · line 590 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8040 : A211384Partial.verifiedRows A211384Certificate.tab 8040
```

- `A211384Certificate.good8064` · line 591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8064 : A211384Partial.verifiedRows A211384Certificate.tab 8064
```

- `A211384Certificate.good8088` · line 592 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8088 : A211384Partial.verifiedRows A211384Certificate.tab 8088
```

- `A211384Certificate.good8112` · line 593 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8112 : A211384Partial.verifiedRows A211384Certificate.tab 8112
```

- `A211384Certificate.good8136` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8136 : A211384Partial.verifiedRows A211384Certificate.tab 8136
```

- `A211384Certificate.good8160` · line 595 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8160 : A211384Partial.verifiedRows A211384Certificate.tab 8160
```

- `A211384Certificate.good8184` · line 596 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8184 : A211384Partial.verifiedRows A211384Certificate.tab 8184
```

- `A211384Certificate.good8208` · line 597 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8208 : A211384Partial.verifiedRows A211384Certificate.tab 8208
```

- `A211384Certificate.good8232` · line 598 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8232 : A211384Partial.verifiedRows A211384Certificate.tab 8232
```

- `A211384Certificate.good8256` · line 599 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8256 : A211384Partial.verifiedRows A211384Certificate.tab 8256
```

- `A211384Certificate.good8280` · line 600 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8280 : A211384Partial.verifiedRows A211384Certificate.tab 8280
```

- `A211384Certificate.good8304` · line 601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8304 : A211384Partial.verifiedRows A211384Certificate.tab 8304
```

- `A211384Certificate.good8328` · line 602 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8328 : A211384Partial.verifiedRows A211384Certificate.tab 8328
```

- `A211384Certificate.good8352` · line 603 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8352 : A211384Partial.verifiedRows A211384Certificate.tab 8352
```

- `A211384Certificate.good8376` · line 604 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8376 : A211384Partial.verifiedRows A211384Certificate.tab 8376
```

- `A211384Certificate.good8400` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8400 : A211384Partial.verifiedRows A211384Certificate.tab 8400
```

- `A211384Certificate.good8424` · line 606 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8424 : A211384Partial.verifiedRows A211384Certificate.tab 8424
```

- `A211384Certificate.good8448` · line 607 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8448 : A211384Partial.verifiedRows A211384Certificate.tab 8448
```

- `A211384Certificate.good8472` · line 608 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8472 : A211384Partial.verifiedRows A211384Certificate.tab 8472
```

- `A211384Certificate.good8496` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8496 : A211384Partial.verifiedRows A211384Certificate.tab 8496
```

- `A211384Certificate.good8520` · line 610 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8520 : A211384Partial.verifiedRows A211384Certificate.tab 8520
```

- `A211384Certificate.good8544` · line 611 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8544 : A211384Partial.verifiedRows A211384Certificate.tab 8544
```

- `A211384Certificate.good8568` · line 612 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8568 : A211384Partial.verifiedRows A211384Certificate.tab 8568
```

- `A211384Certificate.good8592` · line 613 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8592 : A211384Partial.verifiedRows A211384Certificate.tab 8592
```

- `A211384Certificate.good8616` · line 614 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8616 : A211384Partial.verifiedRows A211384Certificate.tab 8616
```

- `A211384Certificate.good8640` · line 615 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8640 : A211384Partial.verifiedRows A211384Certificate.tab 8640
```

- `A211384Certificate.good8664` · line 616 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8664 : A211384Partial.verifiedRows A211384Certificate.tab 8664
```

- `A211384Certificate.good8688` · line 617 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8688 : A211384Partial.verifiedRows A211384Certificate.tab 8688
```

- `A211384Certificate.good8712` · line 618 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8712 : A211384Partial.verifiedRows A211384Certificate.tab 8712
```

- `A211384Certificate.good8736` · line 619 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8736 : A211384Partial.verifiedRows A211384Certificate.tab 8736
```

- `A211384Certificate.good8760` · line 620 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8760 : A211384Partial.verifiedRows A211384Certificate.tab 8760
```

- `A211384Certificate.good8784` · line 621 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8784 : A211384Partial.verifiedRows A211384Certificate.tab 8784
```

- `A211384Certificate.good8808` · line 622 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8808 : A211384Partial.verifiedRows A211384Certificate.tab 8808
```

- `A211384Certificate.good8832` · line 623 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8832 : A211384Partial.verifiedRows A211384Certificate.tab 8832
```

- `A211384Certificate.good8856` · line 624 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8856 : A211384Partial.verifiedRows A211384Certificate.tab 8856
```

- `A211384Certificate.good8880` · line 625 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8880 : A211384Partial.verifiedRows A211384Certificate.tab 8880
```

- `A211384Certificate.good8904` · line 626 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8904 : A211384Partial.verifiedRows A211384Certificate.tab 8904
```

- `A211384Certificate.good8928` · line 627 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8928 : A211384Partial.verifiedRows A211384Certificate.tab 8928
```

- `A211384Certificate.good8952` · line 628 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8952 : A211384Partial.verifiedRows A211384Certificate.tab 8952
```

- `A211384Certificate.good8976` · line 629 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8976 : A211384Partial.verifiedRows A211384Certificate.tab 8976
```

- `A211384Certificate.good9000` · line 630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9000 : A211384Partial.verifiedRows A211384Certificate.tab 9000
```

- `A211384Certificate.good9024` · line 631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9024 : A211384Partial.verifiedRows A211384Certificate.tab 9024
```

- `A211384Certificate.good9048` · line 632 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9048 : A211384Partial.verifiedRows A211384Certificate.tab 9048
```

- `A211384Certificate.good9072` · line 633 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9072 : A211384Partial.verifiedRows A211384Certificate.tab 9072
```

- `A211384Certificate.good9096` · line 634 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9096 : A211384Partial.verifiedRows A211384Certificate.tab 9096
```

- `A211384Certificate.good9120` · line 635 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9120 : A211384Partial.verifiedRows A211384Certificate.tab 9120
```

- `A211384Certificate.good9144` · line 636 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9144 : A211384Partial.verifiedRows A211384Certificate.tab 9144
```

- `A211384Certificate.good9168` · line 637 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9168 : A211384Partial.verifiedRows A211384Certificate.tab 9168
```

- `A211384Certificate.good9192` · line 638 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9192 : A211384Partial.verifiedRows A211384Certificate.tab 9192
```

- `A211384Certificate.good9216` · line 639 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9216 : A211384Partial.verifiedRows A211384Certificate.tab 9216
```

- `A211384Certificate.good9240` · line 640 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9240 : A211384Partial.verifiedRows A211384Certificate.tab 9240
```

- `A211384Certificate.good9264` · line 641 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9264 : A211384Partial.verifiedRows A211384Certificate.tab 9264
```

- `A211384Certificate.good9288` · line 642 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9288 : A211384Partial.verifiedRows A211384Certificate.tab 9288
```

- `A211384Certificate.good9312` · line 643 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9312 : A211384Partial.verifiedRows A211384Certificate.tab 9312
```

- `A211384Certificate.good9336` · line 644 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9336 : A211384Partial.verifiedRows A211384Certificate.tab 9336
```

- `A211384Certificate.good9360` · line 645 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9360 : A211384Partial.verifiedRows A211384Certificate.tab 9360
```

- `A211384Certificate.good9384` · line 646 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9384 : A211384Partial.verifiedRows A211384Certificate.tab 9384
```

- `A211384Certificate.good9408` · line 647 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9408 : A211384Partial.verifiedRows A211384Certificate.tab 9408
```

- `A211384Certificate.good9432` · line 648 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9432 : A211384Partial.verifiedRows A211384Certificate.tab 9432
```

- `A211384Certificate.good9456` · line 649 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9456 : A211384Partial.verifiedRows A211384Certificate.tab 9456
```

- `A211384Certificate.good9480` · line 650 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9480 : A211384Partial.verifiedRows A211384Certificate.tab 9480
```

- `A211384Certificate.good9504` · line 651 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9504 : A211384Partial.verifiedRows A211384Certificate.tab 9504
```

- `A211384Certificate.good9528` · line 652 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9528 : A211384Partial.verifiedRows A211384Certificate.tab 9528
```

- `A211384Certificate.good9552` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9552 : A211384Partial.verifiedRows A211384Certificate.tab 9552
```

- `A211384Certificate.good9576` · line 654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9576 : A211384Partial.verifiedRows A211384Certificate.tab 9576
```

- `A211384Certificate.good9600` · line 655 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9600 : A211384Partial.verifiedRows A211384Certificate.tab 9600
```

- `A211384Certificate.good9624` · line 656 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9624 : A211384Partial.verifiedRows A211384Certificate.tab 9624
```

- `A211384Certificate.good9648` · line 657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9648 : A211384Partial.verifiedRows A211384Certificate.tab 9648
```

- `A211384Certificate.good9672` · line 658 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9672 : A211384Partial.verifiedRows A211384Certificate.tab 9672
```

- `A211384Certificate.good9696` · line 659 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9696 : A211384Partial.verifiedRows A211384Certificate.tab 9696
```

- `A211384Certificate.good9720` · line 660 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9720 : A211384Partial.verifiedRows A211384Certificate.tab 9720
```

- `A211384Certificate.good9744` · line 661 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9744 : A211384Partial.verifiedRows A211384Certificate.tab 9744
```

- `A211384Certificate.good9768` · line 662 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9768 : A211384Partial.verifiedRows A211384Certificate.tab 9768
```

- `A211384Certificate.good9792` · line 663 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9792 : A211384Partial.verifiedRows A211384Certificate.tab 9792
```

- `A211384Certificate.good9816` · line 664 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9816 : A211384Partial.verifiedRows A211384Certificate.tab 9816
```

- `A211384Certificate.good9840` · line 665 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9840 : A211384Partial.verifiedRows A211384Certificate.tab 9840
```

- `A211384Certificate.good9864` · line 666 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9864 : A211384Partial.verifiedRows A211384Certificate.tab 9864
```

- `A211384Certificate.good9888` · line 667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9888 : A211384Partial.verifiedRows A211384Certificate.tab 9888
```

- `A211384Certificate.good9912` · line 668 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9912 : A211384Partial.verifiedRows A211384Certificate.tab 9912
```

- `A211384Certificate.good9936` · line 669 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9936 : A211384Partial.verifiedRows A211384Certificate.tab 9936
```

- `A211384Certificate.good9960` · line 670 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9960 : A211384Partial.verifiedRows A211384Certificate.tab 9960
```

- `A211384Certificate.good9984` · line 671 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9984 : A211384Partial.verifiedRows A211384Certificate.tab 9984
```

- `A211384Certificate.good10008` · line 672 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10008 : A211384Partial.verifiedRows A211384Certificate.tab 10008
```

- `A211384Certificate.good10032` · line 673 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10032 : A211384Partial.verifiedRows A211384Certificate.tab 10032
```

- `A211384Certificate.good10056` · line 674 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10056 : A211384Partial.verifiedRows A211384Certificate.tab 10056
```

- `A211384Certificate.good10080` · line 675 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10080 : A211384Partial.verifiedRows A211384Certificate.tab 10080
```

- `A211384Certificate.good10104` · line 676 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10104 : A211384Partial.verifiedRows A211384Certificate.tab 10104
```

- `A211384Certificate.good10128` · line 677 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10128 : A211384Partial.verifiedRows A211384Certificate.tab 10128
```

- `A211384Certificate.good10152` · line 678 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10152 : A211384Partial.verifiedRows A211384Certificate.tab 10152
```

- `A211384Certificate.good10176` · line 679 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10176 : A211384Partial.verifiedRows A211384Certificate.tab 10176
```

- `A211384Certificate.good10200` · line 680 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10200 : A211384Partial.verifiedRows A211384Certificate.tab 10200
```

- `A211384Certificate.good10224` · line 681 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10224 : A211384Partial.verifiedRows A211384Certificate.tab 10224
```

- `A211384Certificate.good10248` · line 682 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10248 : A211384Partial.verifiedRows A211384Certificate.tab 10248
```

- `A211384Certificate.good10272` · line 683 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10272 : A211384Partial.verifiedRows A211384Certificate.tab 10272
```

- `A211384Certificate.good10296` · line 684 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10296 : A211384Partial.verifiedRows A211384Certificate.tab 10296
```

- `A211384Certificate.good10320` · line 685 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10320 : A211384Partial.verifiedRows A211384Certificate.tab 10320
```

- `A211384Certificate.good10344` · line 686 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10344 : A211384Partial.verifiedRows A211384Certificate.tab 10344
```

- `A211384Certificate.good10368` · line 687 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10368 : A211384Partial.verifiedRows A211384Certificate.tab 10368
```

- `A211384Certificate.good10392` · line 688 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10392 : A211384Partial.verifiedRows A211384Certificate.tab 10392
```

- `A211384Certificate.good10416` · line 689 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10416 : A211384Partial.verifiedRows A211384Certificate.tab 10416
```

- `A211384Certificate.good10440` · line 690 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10440 : A211384Partial.verifiedRows A211384Certificate.tab 10440
```

- `A211384Certificate.good10464` · line 691 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10464 : A211384Partial.verifiedRows A211384Certificate.tab 10464
```

- `A211384Certificate.good10488` · line 692 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10488 : A211384Partial.verifiedRows A211384Certificate.tab 10488
```

- `A211384Certificate.good10512` · line 693 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10512 : A211384Partial.verifiedRows A211384Certificate.tab 10512
```

- `A211384Certificate.good10536` · line 694 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10536 : A211384Partial.verifiedRows A211384Certificate.tab 10536
```

- `A211384Certificate.good10560` · line 695 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10560 : A211384Partial.verifiedRows A211384Certificate.tab 10560
```

- `A211384Certificate.good10584` · line 696 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10584 : A211384Partial.verifiedRows A211384Certificate.tab 10584
```

- `A211384Certificate.good10608` · line 697 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10608 : A211384Partial.verifiedRows A211384Certificate.tab 10608
```

- `A211384Certificate.good10632` · line 698 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10632 : A211384Partial.verifiedRows A211384Certificate.tab 10632
```

- `A211384Certificate.good10656` · line 699 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10656 : A211384Partial.verifiedRows A211384Certificate.tab 10656
```

- `A211384Certificate.good10680` · line 700 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10680 : A211384Partial.verifiedRows A211384Certificate.tab 10680
```

- `A211384Certificate.good10704` · line 701 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10704 : A211384Partial.verifiedRows A211384Certificate.tab 10704
```

- `A211384Certificate.good10728` · line 702 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10728 : A211384Partial.verifiedRows A211384Certificate.tab 10728
```

- `A211384Certificate.good10752` · line 703 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10752 : A211384Partial.verifiedRows A211384Certificate.tab 10752
```

- `A211384Certificate.good10776` · line 704 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10776 : A211384Partial.verifiedRows A211384Certificate.tab 10776
```

- `A211384Certificate.good10800` · line 705 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10800 : A211384Partial.verifiedRows A211384Certificate.tab 10800
```

- `A211384Certificate.good10824` · line 706 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10824 : A211384Partial.verifiedRows A211384Certificate.tab 10824
```

- `A211384Certificate.good10848` · line 707 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10848 : A211384Partial.verifiedRows A211384Certificate.tab 10848
```

- `A211384Certificate.good10872` · line 708 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10872 : A211384Partial.verifiedRows A211384Certificate.tab 10872
```

- `A211384Certificate.good10896` · line 709 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10896 : A211384Partial.verifiedRows A211384Certificate.tab 10896
```

- `A211384Certificate.good10920` · line 710 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10920 : A211384Partial.verifiedRows A211384Certificate.tab 10920
```

- `A211384Certificate.good10944` · line 711 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10944 : A211384Partial.verifiedRows A211384Certificate.tab 10944
```

- `A211384Certificate.good10968` · line 712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10968 : A211384Partial.verifiedRows A211384Certificate.tab 10968
```

- `A211384Certificate.good10992` · line 713 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10992 : A211384Partial.verifiedRows A211384Certificate.tab 10992
```

- `A211384Certificate.good11016` · line 714 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11016 : A211384Partial.verifiedRows A211384Certificate.tab 11016
```

- `A211384Certificate.good11040` · line 715 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11040 : A211384Partial.verifiedRows A211384Certificate.tab 11040
```

- `A211384Certificate.good11064` · line 716 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11064 : A211384Partial.verifiedRows A211384Certificate.tab 11064
```

- `A211384Certificate.good11088` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11088 : A211384Partial.verifiedRows A211384Certificate.tab 11088
```

- `A211384Certificate.good11112` · line 718 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11112 : A211384Partial.verifiedRows A211384Certificate.tab 11112
```

- `A211384Certificate.good11136` · line 719 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11136 : A211384Partial.verifiedRows A211384Certificate.tab 11136
```

- `A211384Certificate.good11160` · line 720 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11160 : A211384Partial.verifiedRows A211384Certificate.tab 11160
```

- `A211384Certificate.good11184` · line 721 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11184 : A211384Partial.verifiedRows A211384Certificate.tab 11184
```

- `A211384Certificate.good11208` · line 722 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11208 : A211384Partial.verifiedRows A211384Certificate.tab 11208
```

- `A211384Certificate.good11232` · line 723 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11232 : A211384Partial.verifiedRows A211384Certificate.tab 11232
```

- `A211384Certificate.good11256` · line 724 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11256 : A211384Partial.verifiedRows A211384Certificate.tab 11256
```

- `A211384Certificate.good11280` · line 725 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11280 : A211384Partial.verifiedRows A211384Certificate.tab 11280
```

- `A211384Certificate.good11304` · line 726 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11304 : A211384Partial.verifiedRows A211384Certificate.tab 11304
```

- `A211384Certificate.good11328` · line 727 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11328 : A211384Partial.verifiedRows A211384Certificate.tab 11328
```

- `A211384Certificate.good11352` · line 728 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11352 : A211384Partial.verifiedRows A211384Certificate.tab 11352
```

- `A211384Certificate.good11376` · line 729 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11376 : A211384Partial.verifiedRows A211384Certificate.tab 11376
```

- `A211384Certificate.good11400` · line 730 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11400 : A211384Partial.verifiedRows A211384Certificate.tab 11400
```

- `A211384Certificate.good11424` · line 731 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11424 : A211384Partial.verifiedRows A211384Certificate.tab 11424
```

- `A211384Certificate.good11448` · line 732 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11448 : A211384Partial.verifiedRows A211384Certificate.tab 11448
```

- `A211384Certificate.good11472` · line 733 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11472 : A211384Partial.verifiedRows A211384Certificate.tab 11472
```

- `A211384Certificate.good11496` · line 734 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11496 : A211384Partial.verifiedRows A211384Certificate.tab 11496
```

- `A211384Certificate.good11520` · line 735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11520 : A211384Partial.verifiedRows A211384Certificate.tab 11520
```

- `A211384Certificate.good11544` · line 736 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11544 : A211384Partial.verifiedRows A211384Certificate.tab 11544
```

- `A211384Certificate.good11568` · line 737 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11568 : A211384Partial.verifiedRows A211384Certificate.tab 11568
```

- `A211384Certificate.good11592` · line 738 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11592 : A211384Partial.verifiedRows A211384Certificate.tab 11592
```

- `A211384Certificate.good11616` · line 739 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11616 : A211384Partial.verifiedRows A211384Certificate.tab 11616
```

- `A211384Certificate.good11640` · line 740 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11640 : A211384Partial.verifiedRows A211384Certificate.tab 11640
```

- `A211384Certificate.good11664` · line 741 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11664 : A211384Partial.verifiedRows A211384Certificate.tab 11664
```

- `A211384Certificate.good11688` · line 742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11688 : A211384Partial.verifiedRows A211384Certificate.tab 11688
```

- `A211384Certificate.good11712` · line 743 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11712 : A211384Partial.verifiedRows A211384Certificate.tab 11712
```

- `A211384Certificate.good11736` · line 744 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11736 : A211384Partial.verifiedRows A211384Certificate.tab 11736
```

- `A211384Certificate.good11760` · line 745 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11760 : A211384Partial.verifiedRows A211384Certificate.tab 11760
```

- `A211384Certificate.good11784` · line 746 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11784 : A211384Partial.verifiedRows A211384Certificate.tab 11784
```

- `A211384Certificate.good11808` · line 747 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11808 : A211384Partial.verifiedRows A211384Certificate.tab 11808
```

- `A211384Certificate.good11832` · line 748 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11832 : A211384Partial.verifiedRows A211384Certificate.tab 11832
```

- `A211384Certificate.good11856` · line 749 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11856 : A211384Partial.verifiedRows A211384Certificate.tab 11856
```

- `A211384Certificate.good11880` · line 750 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11880 : A211384Partial.verifiedRows A211384Certificate.tab 11880
```

- `A211384Certificate.good11904` · line 751 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11904 : A211384Partial.verifiedRows A211384Certificate.tab 11904
```

- `A211384Certificate.good11928` · line 752 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11928 : A211384Partial.verifiedRows A211384Certificate.tab 11928
```

- `A211384Certificate.good11952` · line 753 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11952 : A211384Partial.verifiedRows A211384Certificate.tab 11952
```

- `A211384Certificate.good11976` · line 754 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11976 : A211384Partial.verifiedRows A211384Certificate.tab 11976
```

- `A211384Certificate.good12000` · line 755 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12000 : A211384Partial.verifiedRows A211384Certificate.tab 12000
```

- `A211384Certificate.good12024` · line 756 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12024 : A211384Partial.verifiedRows A211384Certificate.tab 12024
```

- `A211384Certificate.good12048` · line 757 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12048 : A211384Partial.verifiedRows A211384Certificate.tab 12048
```

- `A211384Certificate.good12072` · line 758 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12072 : A211384Partial.verifiedRows A211384Certificate.tab 12072
```

- `A211384Certificate.good12096` · line 759 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12096 : A211384Partial.verifiedRows A211384Certificate.tab 12096
```

- `A211384Certificate.good12120` · line 760 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12120 : A211384Partial.verifiedRows A211384Certificate.tab 12120
```

- `A211384Certificate.good12144` · line 761 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12144 : A211384Partial.verifiedRows A211384Certificate.tab 12144
```

- `A211384Certificate.good12168` · line 762 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12168 : A211384Partial.verifiedRows A211384Certificate.tab 12168
```

- `A211384Certificate.good12192` · line 763 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12192 : A211384Partial.verifiedRows A211384Certificate.tab 12192
```

- `A211384Certificate.good12216` · line 764 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12216 : A211384Partial.verifiedRows A211384Certificate.tab 12216
```

- `A211384Certificate.good12240` · line 765 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12240 : A211384Partial.verifiedRows A211384Certificate.tab 12240
```

- `A211384Certificate.good12264` · line 766 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12264 : A211384Partial.verifiedRows A211384Certificate.tab 12264
```

- `A211384Certificate.good12288` · line 767 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12288 : A211384Partial.verifiedRows A211384Certificate.tab 12288
```

- `A211384Certificate.good12312` · line 768 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12312 : A211384Partial.verifiedRows A211384Certificate.tab 12312
```

- `A211384Certificate.good12336` · line 769 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12336 : A211384Partial.verifiedRows A211384Certificate.tab 12336
```

- `A211384Certificate.good12360` · line 770 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12360 : A211384Partial.verifiedRows A211384Certificate.tab 12360
```

- `A211384Certificate.good12384` · line 771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12384 : A211384Partial.verifiedRows A211384Certificate.tab 12384
```

- `A211384Certificate.good12408` · line 772 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12408 : A211384Partial.verifiedRows A211384Certificate.tab 12408
```

- `A211384Certificate.good12432` · line 773 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12432 : A211384Partial.verifiedRows A211384Certificate.tab 12432
```

- `A211384Certificate.good12456` · line 774 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12456 : A211384Partial.verifiedRows A211384Certificate.tab 12456
```

- `A211384Certificate.good12480` · line 775 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12480 : A211384Partial.verifiedRows A211384Certificate.tab 12480
```

- `A211384Certificate.good12504` · line 776 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12504 : A211384Partial.verifiedRows A211384Certificate.tab 12504
```

- `A211384Certificate.good12528` · line 777 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12528 : A211384Partial.verifiedRows A211384Certificate.tab 12528
```

- `A211384Certificate.good12552` · line 778 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12552 : A211384Partial.verifiedRows A211384Certificate.tab 12552
```

- `A211384Certificate.good12576` · line 779 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12576 : A211384Partial.verifiedRows A211384Certificate.tab 12576
```

- `A211384Certificate.good12600` · line 780 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12600 : A211384Partial.verifiedRows A211384Certificate.tab 12600
```

- `A211384Certificate.good12624` · line 781 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12624 : A211384Partial.verifiedRows A211384Certificate.tab 12624
```

- `A211384Certificate.good12648` · line 782 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12648 : A211384Partial.verifiedRows A211384Certificate.tab 12648
```

- `A211384Certificate.good12672` · line 783 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12672 : A211384Partial.verifiedRows A211384Certificate.tab 12672
```

- `A211384Certificate.good12696` · line 784 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12696 : A211384Partial.verifiedRows A211384Certificate.tab 12696
```

- `A211384Certificate.good12720` · line 785 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12720 : A211384Partial.verifiedRows A211384Certificate.tab 12720
```

- `A211384Certificate.good12744` · line 786 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12744 : A211384Partial.verifiedRows A211384Certificate.tab 12744
```

- `A211384Certificate.good12768` · line 787 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12768 : A211384Partial.verifiedRows A211384Certificate.tab 12768
```

- `A211384Certificate.good12792` · line 788 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12792 : A211384Partial.verifiedRows A211384Certificate.tab 12792
```

- `A211384Certificate.good12816` · line 789 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12816 : A211384Partial.verifiedRows A211384Certificate.tab 12816
```

- `A211384Certificate.good12840` · line 790 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12840 : A211384Partial.verifiedRows A211384Certificate.tab 12840
```

- `A211384Certificate.good12864` · line 791 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12864 : A211384Partial.verifiedRows A211384Certificate.tab 12864
```

- `A211384Certificate.good12888` · line 792 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12888 : A211384Partial.verifiedRows A211384Certificate.tab 12888
```

- `A211384Certificate.good12912` · line 793 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12912 : A211384Partial.verifiedRows A211384Certificate.tab 12912
```

- `A211384Certificate.good12936` · line 794 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12936 : A211384Partial.verifiedRows A211384Certificate.tab 12936
```

- `A211384Certificate.good12960` · line 795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12960 : A211384Partial.verifiedRows A211384Certificate.tab 12960
```

- `A211384Certificate.good12984` · line 796 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12984 : A211384Partial.verifiedRows A211384Certificate.tab 12984
```

- `A211384Certificate.good13008` · line 797 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13008 : A211384Partial.verifiedRows A211384Certificate.tab 13008
```

- `A211384Certificate.good13032` · line 798 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13032 : A211384Partial.verifiedRows A211384Certificate.tab 13032
```

- `A211384Certificate.good13056` · line 799 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13056 : A211384Partial.verifiedRows A211384Certificate.tab 13056
```

- `A211384Certificate.good13080` · line 800 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13080 : A211384Partial.verifiedRows A211384Certificate.tab 13080
```

- `A211384Certificate.good13104` · line 801 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13104 : A211384Partial.verifiedRows A211384Certificate.tab 13104
```

- `A211384Certificate.good13128` · line 802 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13128 : A211384Partial.verifiedRows A211384Certificate.tab 13128
```

- `A211384Certificate.good13152` · line 803 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13152 : A211384Partial.verifiedRows A211384Certificate.tab 13152
```

- `A211384Certificate.good13176` · line 804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13176 : A211384Partial.verifiedRows A211384Certificate.tab 13176
```

- `A211384Certificate.good13200` · line 805 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13200 : A211384Partial.verifiedRows A211384Certificate.tab 13200
```

- `A211384Certificate.good13224` · line 806 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13224 : A211384Partial.verifiedRows A211384Certificate.tab 13224
```

- `A211384Certificate.good13248` · line 807 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13248 : A211384Partial.verifiedRows A211384Certificate.tab 13248
```

- `A211384Certificate.good13272` · line 808 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13272 : A211384Partial.verifiedRows A211384Certificate.tab 13272
```

- `A211384Certificate.good13296` · line 809 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13296 : A211384Partial.verifiedRows A211384Certificate.tab 13296
```

- `A211384Certificate.good13320` · line 810 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13320 : A211384Partial.verifiedRows A211384Certificate.tab 13320
```

- `A211384Certificate.good13344` · line 811 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13344 : A211384Partial.verifiedRows A211384Certificate.tab 13344
```

- `A211384Certificate.good13368` · line 812 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13368 : A211384Partial.verifiedRows A211384Certificate.tab 13368
```

- `A211384Certificate.good13392` · line 813 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13392 : A211384Partial.verifiedRows A211384Certificate.tab 13392
```

- `A211384Certificate.good13416` · line 814 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13416 : A211384Partial.verifiedRows A211384Certificate.tab 13416
```

- `A211384Certificate.good13440` · line 815 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13440 : A211384Partial.verifiedRows A211384Certificate.tab 13440
```

- `A211384Certificate.good13464` · line 816 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13464 : A211384Partial.verifiedRows A211384Certificate.tab 13464
```

- `A211384Certificate.good13488` · line 817 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13488 : A211384Partial.verifiedRows A211384Certificate.tab 13488
```

- `A211384Certificate.good13512` · line 818 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13512 : A211384Partial.verifiedRows A211384Certificate.tab 13512
```

- `A211384Certificate.good13536` · line 819 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13536 : A211384Partial.verifiedRows A211384Certificate.tab 13536
```

- `A211384Certificate.good13560` · line 820 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13560 : A211384Partial.verifiedRows A211384Certificate.tab 13560
```

- `A211384Certificate.good13584` · line 821 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13584 : A211384Partial.verifiedRows A211384Certificate.tab 13584
```

- `A211384Certificate.good13608` · line 822 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13608 : A211384Partial.verifiedRows A211384Certificate.tab 13608
```

- `A211384Certificate.good13632` · line 823 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13632 : A211384Partial.verifiedRows A211384Certificate.tab 13632
```

- `A211384Certificate.good13656` · line 824 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13656 : A211384Partial.verifiedRows A211384Certificate.tab 13656
```

- `A211384Certificate.good13680` · line 825 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13680 : A211384Partial.verifiedRows A211384Certificate.tab 13680
```

- `A211384Certificate.good13704` · line 826 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13704 : A211384Partial.verifiedRows A211384Certificate.tab 13704
```

- `A211384Certificate.good13728` · line 827 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13728 : A211384Partial.verifiedRows A211384Certificate.tab 13728
```

- `A211384Certificate.good13752` · line 828 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13752 : A211384Partial.verifiedRows A211384Certificate.tab 13752
```

- `A211384Certificate.good13776` · line 829 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13776 : A211384Partial.verifiedRows A211384Certificate.tab 13776
```

- `A211384Certificate.good13800` · line 830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13800 : A211384Partial.verifiedRows A211384Certificate.tab 13800
```

- `A211384Certificate.good13824` · line 831 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13824 : A211384Partial.verifiedRows A211384Certificate.tab 13824
```

- `A211384Certificate.good13848` · line 832 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13848 : A211384Partial.verifiedRows A211384Certificate.tab 13848
```

- `A211384Certificate.good13872` · line 833 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13872 : A211384Partial.verifiedRows A211384Certificate.tab 13872
```

- `A211384Certificate.good13896` · line 834 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13896 : A211384Partial.verifiedRows A211384Certificate.tab 13896
```

- `A211384Certificate.good13920` · line 835 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13920 : A211384Partial.verifiedRows A211384Certificate.tab 13920
```

- `A211384Certificate.good13944` · line 836 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13944 : A211384Partial.verifiedRows A211384Certificate.tab 13944
```

- `A211384Certificate.good13968` · line 837 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13968 : A211384Partial.verifiedRows A211384Certificate.tab 13968
```

- `A211384Certificate.good13992` · line 838 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13992 : A211384Partial.verifiedRows A211384Certificate.tab 13992
```

- `A211384Certificate.good14016` · line 839 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14016 : A211384Partial.verifiedRows A211384Certificate.tab 14016
```

- `A211384Certificate.good14040` · line 840 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14040 : A211384Partial.verifiedRows A211384Certificate.tab 14040
```

- `A211384Certificate.good14064` · line 841 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14064 : A211384Partial.verifiedRows A211384Certificate.tab 14064
```

- `A211384Certificate.good14088` · line 842 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14088 : A211384Partial.verifiedRows A211384Certificate.tab 14088
```

- `A211384Certificate.good14112` · line 843 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14112 : A211384Partial.verifiedRows A211384Certificate.tab 14112
```

- `A211384Certificate.good14136` · line 844 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14136 : A211384Partial.verifiedRows A211384Certificate.tab 14136
```

- `A211384Certificate.good14160` · line 845 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14160 : A211384Partial.verifiedRows A211384Certificate.tab 14160
```

- `A211384Certificate.good14184` · line 846 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14184 : A211384Partial.verifiedRows A211384Certificate.tab 14184
```

- `A211384Certificate.good14208` · line 847 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14208 : A211384Partial.verifiedRows A211384Certificate.tab 14208
```

- `A211384Certificate.good14232` · line 848 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14232 : A211384Partial.verifiedRows A211384Certificate.tab 14232
```

- `A211384Certificate.good14256` · line 849 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14256 : A211384Partial.verifiedRows A211384Certificate.tab 14256
```

- `A211384Certificate.good14280` · line 850 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14280 : A211384Partial.verifiedRows A211384Certificate.tab 14280
```

- `A211384Certificate.good14304` · line 851 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14304 : A211384Partial.verifiedRows A211384Certificate.tab 14304
```

- `A211384Certificate.good14328` · line 852 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14328 : A211384Partial.verifiedRows A211384Certificate.tab 14328
```

- `A211384Certificate.good14352` · line 853 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14352 : A211384Partial.verifiedRows A211384Certificate.tab 14352
```

- `A211384Certificate.good14376` · line 854 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14376 : A211384Partial.verifiedRows A211384Certificate.tab 14376
```

- `A211384Certificate.good14400` · line 855 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14400 : A211384Partial.verifiedRows A211384Certificate.tab 14400
```

- `A211384Certificate.good14424` · line 856 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14424 : A211384Partial.verifiedRows A211384Certificate.tab 14424
```

- `A211384Certificate.good14448` · line 857 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14448 : A211384Partial.verifiedRows A211384Certificate.tab 14448
```

- `A211384Certificate.good14472` · line 858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14472 : A211384Partial.verifiedRows A211384Certificate.tab 14472
```

- `A211384Certificate.good14496` · line 859 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14496 : A211384Partial.verifiedRows A211384Certificate.tab 14496
```

- `A211384Certificate.good14520` · line 860 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14520 : A211384Partial.verifiedRows A211384Certificate.tab 14520
```

- `A211384Certificate.good14544` · line 861 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14544 : A211384Partial.verifiedRows A211384Certificate.tab 14544
```

- `A211384Certificate.good14568` · line 862 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14568 : A211384Partial.verifiedRows A211384Certificate.tab 14568
```

- `A211384Certificate.good14592` · line 863 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14592 : A211384Partial.verifiedRows A211384Certificate.tab 14592
```

- `A211384Certificate.good14616` · line 864 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14616 : A211384Partial.verifiedRows A211384Certificate.tab 14616
```

- `A211384Certificate.good14640` · line 865 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14640 : A211384Partial.verifiedRows A211384Certificate.tab 14640
```

- `A211384Certificate.good14664` · line 866 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14664 : A211384Partial.verifiedRows A211384Certificate.tab 14664
```

- `A211384Certificate.good14688` · line 867 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14688 : A211384Partial.verifiedRows A211384Certificate.tab 14688
```

- `A211384Certificate.good14712` · line 868 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14712 : A211384Partial.verifiedRows A211384Certificate.tab 14712
```

- `A211384Certificate.good14736` · line 869 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14736 : A211384Partial.verifiedRows A211384Certificate.tab 14736
```

- `A211384Certificate.good14760` · line 870 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14760 : A211384Partial.verifiedRows A211384Certificate.tab 14760
```

- `A211384Certificate.good14784` · line 871 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14784 : A211384Partial.verifiedRows A211384Certificate.tab 14784
```

- `A211384Certificate.good14808` · line 872 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14808 : A211384Partial.verifiedRows A211384Certificate.tab 14808
```

- `A211384Certificate.good14832` · line 873 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14832 : A211384Partial.verifiedRows A211384Certificate.tab 14832
```

- `A211384Certificate.good14856` · line 874 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14856 : A211384Partial.verifiedRows A211384Certificate.tab 14856
```

- `A211384Certificate.good14880` · line 875 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14880 : A211384Partial.verifiedRows A211384Certificate.tab 14880
```

- `A211384Certificate.good14904` · line 876 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14904 : A211384Partial.verifiedRows A211384Certificate.tab 14904
```

- `A211384Certificate.good14928` · line 877 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14928 : A211384Partial.verifiedRows A211384Certificate.tab 14928
```

- `A211384Certificate.good14952` · line 878 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14952 : A211384Partial.verifiedRows A211384Certificate.tab 14952
```

- `A211384Certificate.good14976` · line 879 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14976 : A211384Partial.verifiedRows A211384Certificate.tab 14976
```

- `A211384Certificate.good15000` · line 880 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15000 : A211384Partial.verifiedRows A211384Certificate.tab 15000
```

- `A211384Certificate.good15024` · line 881 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15024 : A211384Partial.verifiedRows A211384Certificate.tab 15024
```

- `A211384Certificate.good15048` · line 882 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15048 : A211384Partial.verifiedRows A211384Certificate.tab 15048
```

- `A211384Certificate.good15072` · line 883 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15072 : A211384Partial.verifiedRows A211384Certificate.tab 15072
```

- `A211384Certificate.good15096` · line 884 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15096 : A211384Partial.verifiedRows A211384Certificate.tab 15096
```

- `A211384Certificate.good15120` · line 885 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15120 : A211384Partial.verifiedRows A211384Certificate.tab 15120
```

- `A211384Certificate.good15144` · line 886 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15144 : A211384Partial.verifiedRows A211384Certificate.tab 15144
```

- `A211384Certificate.good15168` · line 887 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15168 : A211384Partial.verifiedRows A211384Certificate.tab 15168
```

- `A211384Certificate.good15192` · line 888 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15192 : A211384Partial.verifiedRows A211384Certificate.tab 15192
```

- `A211384Certificate.good15216` · line 889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15216 : A211384Partial.verifiedRows A211384Certificate.tab 15216
```

- `A211384Certificate.good15240` · line 890 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15240 : A211384Partial.verifiedRows A211384Certificate.tab 15240
```

- `A211384Certificate.good15264` · line 891 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15264 : A211384Partial.verifiedRows A211384Certificate.tab 15264
```

- `A211384Certificate.good15288` · line 892 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15288 : A211384Partial.verifiedRows A211384Certificate.tab 15288
```

- `A211384Certificate.good15312` · line 893 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15312 : A211384Partial.verifiedRows A211384Certificate.tab 15312
```

- `A211384Certificate.good15336` · line 894 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15336 : A211384Partial.verifiedRows A211384Certificate.tab 15336
```

- `A211384Certificate.good15360` · line 895 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15360 : A211384Partial.verifiedRows A211384Certificate.tab 15360
```

- `A211384Certificate.good15384` · line 896 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15384 : A211384Partial.verifiedRows A211384Certificate.tab 15384
```

- `A211384Certificate.good15408` · line 897 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15408 : A211384Partial.verifiedRows A211384Certificate.tab 15408
```

- `A211384Certificate.good15432` · line 898 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15432 : A211384Partial.verifiedRows A211384Certificate.tab 15432
```

- `A211384Certificate.good15456` · line 899 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15456 : A211384Partial.verifiedRows A211384Certificate.tab 15456
```

- `A211384Certificate.good15480` · line 900 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15480 : A211384Partial.verifiedRows A211384Certificate.tab 15480
```

- `A211384Certificate.good15504` · line 901 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15504 : A211384Partial.verifiedRows A211384Certificate.tab 15504
```

- `A211384Certificate.good15528` · line 902 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15528 : A211384Partial.verifiedRows A211384Certificate.tab 15528
```

- `A211384Certificate.good15552` · line 903 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15552 : A211384Partial.verifiedRows A211384Certificate.tab 15552
```

- `A211384Certificate.good15576` · line 904 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15576 : A211384Partial.verifiedRows A211384Certificate.tab 15576
```

- `A211384Certificate.good15600` · line 905 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15600 : A211384Partial.verifiedRows A211384Certificate.tab 15600
```

- `A211384Certificate.good15624` · line 906 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15624 : A211384Partial.verifiedRows A211384Certificate.tab 15624
```

- `A211384Certificate.good15648` · line 907 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15648 : A211384Partial.verifiedRows A211384Certificate.tab 15648
```

- `A211384Certificate.good15672` · line 908 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15672 : A211384Partial.verifiedRows A211384Certificate.tab 15672
```

- `A211384Certificate.good15696` · line 909 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15696 : A211384Partial.verifiedRows A211384Certificate.tab 15696
```

- `A211384Certificate.good15720` · line 910 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15720 : A211384Partial.verifiedRows A211384Certificate.tab 15720
```

- `A211384Certificate.good15744` · line 911 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15744 : A211384Partial.verifiedRows A211384Certificate.tab 15744
```

- `A211384Certificate.good15768` · line 912 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15768 : A211384Partial.verifiedRows A211384Certificate.tab 15768
```

- `A211384Certificate.good15792` · line 913 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15792 : A211384Partial.verifiedRows A211384Certificate.tab 15792
```

- `A211384Certificate.good15816` · line 914 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15816 : A211384Partial.verifiedRows A211384Certificate.tab 15816
```

- `A211384Certificate.good15840` · line 915 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15840 : A211384Partial.verifiedRows A211384Certificate.tab 15840
```

- `A211384Certificate.good15864` · line 916 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15864 : A211384Partial.verifiedRows A211384Certificate.tab 15864
```

- `A211384Certificate.good15888` · line 917 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15888 : A211384Partial.verifiedRows A211384Certificate.tab 15888
```

- `A211384Certificate.good15912` · line 918 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15912 : A211384Partial.verifiedRows A211384Certificate.tab 15912
```

- `A211384Certificate.good15936` · line 919 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15936 : A211384Partial.verifiedRows A211384Certificate.tab 15936
```

- `A211384Certificate.good15960` · line 920 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15960 : A211384Partial.verifiedRows A211384Certificate.tab 15960
```

- `A211384Certificate.good15984` · line 921 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15984 : A211384Partial.verifiedRows A211384Certificate.tab 15984
```

- `A211384Certificate.good16008` · line 922 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16008 : A211384Partial.verifiedRows A211384Certificate.tab 16008
```

- `A211384Certificate.good16032` · line 923 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16032 : A211384Partial.verifiedRows A211384Certificate.tab 16032
```

- `A211384Certificate.good16056` · line 924 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16056 : A211384Partial.verifiedRows A211384Certificate.tab 16056
```

- `A211384Certificate.good16080` · line 925 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16080 : A211384Partial.verifiedRows A211384Certificate.tab 16080
```

- `A211384Certificate.good16104` · line 926 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16104 : A211384Partial.verifiedRows A211384Certificate.tab 16104
```

- `A211384Certificate.good16128` · line 927 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16128 : A211384Partial.verifiedRows A211384Certificate.tab 16128
```

- `A211384Certificate.good16152` · line 928 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16152 : A211384Partial.verifiedRows A211384Certificate.tab 16152
```

- `A211384Certificate.good16176` · line 929 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16176 : A211384Partial.verifiedRows A211384Certificate.tab 16176
```

- `A211384Certificate.good16200` · line 930 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16200 : A211384Partial.verifiedRows A211384Certificate.tab 16200
```

- `A211384Certificate.good16224` · line 931 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16224 : A211384Partial.verifiedRows A211384Certificate.tab 16224
```

- `A211384Certificate.good16248` · line 932 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16248 : A211384Partial.verifiedRows A211384Certificate.tab 16248
```

- `A211384Certificate.good16272` · line 933 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16272 : A211384Partial.verifiedRows A211384Certificate.tab 16272
```

- `A211384Certificate.good16296` · line 934 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16296 : A211384Partial.verifiedRows A211384Certificate.tab 16296
```

- `A211384Certificate.good16320` · line 935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16320 : A211384Partial.verifiedRows A211384Certificate.tab 16320
```

- `A211384Certificate.good16344` · line 936 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16344 : A211384Partial.verifiedRows A211384Certificate.tab 16344
```

- `A211384Certificate.good16368` · line 937 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16368 : A211384Partial.verifiedRows A211384Certificate.tab 16368
```

- `A211384Certificate.good16392` · line 938 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16392 : A211384Partial.verifiedRows A211384Certificate.tab 16392
```

- `A211384Certificate.good16416` · line 939 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16416 : A211384Partial.verifiedRows A211384Certificate.tab 16416
```

- `A211384Certificate.good16440` · line 940 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16440 : A211384Partial.verifiedRows A211384Certificate.tab 16440
```

- `A211384Certificate.good16464` · line 941 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16464 : A211384Partial.verifiedRows A211384Certificate.tab 16464
```

- `A211384Certificate.good16488` · line 942 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16488 : A211384Partial.verifiedRows A211384Certificate.tab 16488
```

- `A211384Certificate.good16512` · line 943 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16512 : A211384Partial.verifiedRows A211384Certificate.tab 16512
```

- `A211384Certificate.good16536` · line 944 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16536 : A211384Partial.verifiedRows A211384Certificate.tab 16536
```

- `A211384Certificate.good16560` · line 945 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16560 : A211384Partial.verifiedRows A211384Certificate.tab 16560
```

- `A211384Certificate.good16584` · line 946 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16584 : A211384Partial.verifiedRows A211384Certificate.tab 16584
```

- `A211384Certificate.good16608` · line 947 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16608 : A211384Partial.verifiedRows A211384Certificate.tab 16608
```

- `A211384Certificate.good16632` · line 948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16632 : A211384Partial.verifiedRows A211384Certificate.tab 16632
```

- `A211384Certificate.good16656` · line 949 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16656 : A211384Partial.verifiedRows A211384Certificate.tab 16656
```

- `A211384Certificate.good16680` · line 950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16680 : A211384Partial.verifiedRows A211384Certificate.tab 16680
```

- `A211384Certificate.good16704` · line 951 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16704 : A211384Partial.verifiedRows A211384Certificate.tab 16704
```

- `A211384Certificate.good16728` · line 952 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16728 : A211384Partial.verifiedRows A211384Certificate.tab 16728
```

- `A211384Certificate.good16752` · line 953 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16752 : A211384Partial.verifiedRows A211384Certificate.tab 16752
```

- `A211384Certificate.good16776` · line 954 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16776 : A211384Partial.verifiedRows A211384Certificate.tab 16776
```

- `A211384Certificate.good16800` · line 955 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16800 : A211384Partial.verifiedRows A211384Certificate.tab 16800
```

- `A211384Certificate.good16824` · line 956 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16824 : A211384Partial.verifiedRows A211384Certificate.tab 16824
```

- `A211384Certificate.good16848` · line 957 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16848 : A211384Partial.verifiedRows A211384Certificate.tab 16848
```

- `A211384Certificate.good16872` · line 958 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16872 : A211384Partial.verifiedRows A211384Certificate.tab 16872
```

- `A211384Certificate.good16896` · line 959 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16896 : A211384Partial.verifiedRows A211384Certificate.tab 16896
```

- `A211384Certificate.good16920` · line 960 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16920 : A211384Partial.verifiedRows A211384Certificate.tab 16920
```

- `A211384Certificate.good16944` · line 961 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16944 : A211384Partial.verifiedRows A211384Certificate.tab 16944
```

- `A211384Certificate.good16968` · line 962 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16968 : A211384Partial.verifiedRows A211384Certificate.tab 16968
```

- `A211384Certificate.good16992` · line 963 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16992 : A211384Partial.verifiedRows A211384Certificate.tab 16992
```

- `A211384Certificate.good17016` · line 964 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17016 : A211384Partial.verifiedRows A211384Certificate.tab 17016
```

- `A211384Certificate.good17040` · line 965 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17040 : A211384Partial.verifiedRows A211384Certificate.tab 17040
```

- `A211384Certificate.good17064` · line 966 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17064 : A211384Partial.verifiedRows A211384Certificate.tab 17064
```

- `A211384Certificate.good17088` · line 967 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17088 : A211384Partial.verifiedRows A211384Certificate.tab 17088
```

- `A211384Certificate.good17112` · line 968 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17112 : A211384Partial.verifiedRows A211384Certificate.tab 17112
```

- `A211384Certificate.good17136` · line 969 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17136 : A211384Partial.verifiedRows A211384Certificate.tab 17136
```

- `A211384Certificate.good17160` · line 970 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17160 : A211384Partial.verifiedRows A211384Certificate.tab 17160
```

- `A211384Certificate.good17184` · line 971 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17184 : A211384Partial.verifiedRows A211384Certificate.tab 17184
```

- `A211384Certificate.good17208` · line 972 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17208 : A211384Partial.verifiedRows A211384Certificate.tab 17208
```

- `A211384Certificate.good17232` · line 973 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17232 : A211384Partial.verifiedRows A211384Certificate.tab 17232
```

- `A211384Certificate.good17256` · line 974 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17256 : A211384Partial.verifiedRows A211384Certificate.tab 17256
```

- `A211384Certificate.good17280` · line 975 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17280 : A211384Partial.verifiedRows A211384Certificate.tab 17280
```

- `A211384Certificate.good17304` · line 976 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17304 : A211384Partial.verifiedRows A211384Certificate.tab 17304
```

- `A211384Certificate.good17328` · line 977 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17328 : A211384Partial.verifiedRows A211384Certificate.tab 17328
```

- `A211384Certificate.good17352` · line 978 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17352 : A211384Partial.verifiedRows A211384Certificate.tab 17352
```

- `A211384Certificate.good17376` · line 979 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17376 : A211384Partial.verifiedRows A211384Certificate.tab 17376
```

- `A211384Certificate.good17400` · line 980 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17400 : A211384Partial.verifiedRows A211384Certificate.tab 17400
```

- `A211384Certificate.good17424` · line 981 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17424 : A211384Partial.verifiedRows A211384Certificate.tab 17424
```

- `A211384Certificate.good17448` · line 982 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17448 : A211384Partial.verifiedRows A211384Certificate.tab 17448
```

- `A211384Certificate.good17472` · line 983 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17472 : A211384Partial.verifiedRows A211384Certificate.tab 17472
```

- `A211384Certificate.good17496` · line 984 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17496 : A211384Partial.verifiedRows A211384Certificate.tab 17496
```

- `A211384Certificate.good17520` · line 985 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17520 : A211384Partial.verifiedRows A211384Certificate.tab 17520
```

- `A211384Certificate.good17544` · line 986 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17544 : A211384Partial.verifiedRows A211384Certificate.tab 17544
```

- `A211384Certificate.good17568` · line 987 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17568 : A211384Partial.verifiedRows A211384Certificate.tab 17568
```

- `A211384Certificate.good17592` · line 988 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17592 : A211384Partial.verifiedRows A211384Certificate.tab 17592
```

- `A211384Certificate.good17616` · line 989 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17616 : A211384Partial.verifiedRows A211384Certificate.tab 17616
```

- `A211384Certificate.good17640` · line 990 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17640 : A211384Partial.verifiedRows A211384Certificate.tab 17640
```

- `A211384Certificate.good17664` · line 991 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17664 : A211384Partial.verifiedRows A211384Certificate.tab 17664
```

- `A211384Certificate.good17688` · line 992 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17688 : A211384Partial.verifiedRows A211384Certificate.tab 17688
```

- `A211384Certificate.good17712` · line 993 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17712 : A211384Partial.verifiedRows A211384Certificate.tab 17712
```

- `A211384Certificate.good17736` · line 994 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17736 : A211384Partial.verifiedRows A211384Certificate.tab 17736
```

- `A211384Certificate.good17760` · line 995 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17760 : A211384Partial.verifiedRows A211384Certificate.tab 17760
```

- `A211384Certificate.good17784` · line 996 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17784 : A211384Partial.verifiedRows A211384Certificate.tab 17784
```

- `A211384Certificate.good17808` · line 997 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17808 : A211384Partial.verifiedRows A211384Certificate.tab 17808
```

- `A211384Certificate.good17832` · line 998 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17832 : A211384Partial.verifiedRows A211384Certificate.tab 17832
```

- `A211384Certificate.good17856` · line 999 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17856 : A211384Partial.verifiedRows A211384Certificate.tab 17856
```

- `A211384Certificate.good17880` · line 1000 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17880 : A211384Partial.verifiedRows A211384Certificate.tab 17880
```

- `A211384Certificate.good17904` · line 1001 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17904 : A211384Partial.verifiedRows A211384Certificate.tab 17904
```

- `A211384Certificate.good17928` · line 1002 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17928 : A211384Partial.verifiedRows A211384Certificate.tab 17928
```

- `A211384Certificate.good17952` · line 1003 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17952 : A211384Partial.verifiedRows A211384Certificate.tab 17952
```

- `A211384Certificate.good17976` · line 1004 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17976 : A211384Partial.verifiedRows A211384Certificate.tab 17976
```

- `A211384Certificate.good18000` · line 1005 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18000 : A211384Partial.verifiedRows A211384Certificate.tab 18000
```

- `A211384Certificate.good18024` · line 1006 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18024 : A211384Partial.verifiedRows A211384Certificate.tab 18024
```

- `A211384Certificate.good18048` · line 1007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18048 : A211384Partial.verifiedRows A211384Certificate.tab 18048
```

- `A211384Certificate.good18072` · line 1008 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18072 : A211384Partial.verifiedRows A211384Certificate.tab 18072
```

- `A211384Certificate.good18096` · line 1009 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18096 : A211384Partial.verifiedRows A211384Certificate.tab 18096
```

- `A211384Certificate.good18120` · line 1010 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18120 : A211384Partial.verifiedRows A211384Certificate.tab 18120
```

- `A211384Certificate.good18144` · line 1011 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18144 : A211384Partial.verifiedRows A211384Certificate.tab 18144
```

- `A211384Certificate.good18168` · line 1012 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18168 : A211384Partial.verifiedRows A211384Certificate.tab 18168
```

- `A211384Certificate.good18192` · line 1013 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18192 : A211384Partial.verifiedRows A211384Certificate.tab 18192
```

- `A211384Certificate.good18216` · line 1014 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18216 : A211384Partial.verifiedRows A211384Certificate.tab 18216
```

- `A211384Certificate.good18240` · line 1015 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18240 : A211384Partial.verifiedRows A211384Certificate.tab 18240
```

- `A211384Certificate.good18264` · line 1016 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18264 : A211384Partial.verifiedRows A211384Certificate.tab 18264
```

- `A211384Certificate.good18288` · line 1017 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18288 : A211384Partial.verifiedRows A211384Certificate.tab 18288
```

- `A211384Certificate.good18312` · line 1018 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18312 : A211384Partial.verifiedRows A211384Certificate.tab 18312
```

- `A211384Certificate.good18336` · line 1019 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18336 : A211384Partial.verifiedRows A211384Certificate.tab 18336
```

- `A211384Certificate.good18360` · line 1020 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18360 : A211384Partial.verifiedRows A211384Certificate.tab 18360
```

- `A211384Certificate.good18384` · line 1021 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18384 : A211384Partial.verifiedRows A211384Certificate.tab 18384
```

- `A211384Certificate.good18408` · line 1022 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18408 : A211384Partial.verifiedRows A211384Certificate.tab 18408
```

- `A211384Certificate.good18432` · line 1023 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18432 : A211384Partial.verifiedRows A211384Certificate.tab 18432
```

- `A211384Certificate.good18456` · line 1024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18456 : A211384Partial.verifiedRows A211384Certificate.tab 18456
```

- `A211384Certificate.good18480` · line 1025 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18480 : A211384Partial.verifiedRows A211384Certificate.tab 18480
```

- `A211384Certificate.good18504` · line 1026 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18504 : A211384Partial.verifiedRows A211384Certificate.tab 18504
```

- `A211384Certificate.good18528` · line 1027 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18528 : A211384Partial.verifiedRows A211384Certificate.tab 18528
```

- `A211384Certificate.good18552` · line 1028 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18552 : A211384Partial.verifiedRows A211384Certificate.tab 18552
```

- `A211384Certificate.good18576` · line 1029 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18576 : A211384Partial.verifiedRows A211384Certificate.tab 18576
```

- `A211384Certificate.good18600` · line 1030 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18600 : A211384Partial.verifiedRows A211384Certificate.tab 18600
```

- `A211384Certificate.good18624` · line 1031 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18624 : A211384Partial.verifiedRows A211384Certificate.tab 18624
```

- `A211384Certificate.good18648` · line 1032 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18648 : A211384Partial.verifiedRows A211384Certificate.tab 18648
```

- `A211384Certificate.good18672` · line 1033 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18672 : A211384Partial.verifiedRows A211384Certificate.tab 18672
```

- `A211384Certificate.good18696` · line 1034 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18696 : A211384Partial.verifiedRows A211384Certificate.tab 18696
```

- `A211384Certificate.good18720` · line 1035 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18720 : A211384Partial.verifiedRows A211384Certificate.tab 18720
```

- `A211384Certificate.good18744` · line 1036 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18744 : A211384Partial.verifiedRows A211384Certificate.tab 18744
```

- `A211384Certificate.good18768` · line 1037 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18768 : A211384Partial.verifiedRows A211384Certificate.tab 18768
```

- `A211384Certificate.good18792` · line 1038 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18792 : A211384Partial.verifiedRows A211384Certificate.tab 18792
```

- `A211384Certificate.good18816` · line 1039 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18816 : A211384Partial.verifiedRows A211384Certificate.tab 18816
```

- `A211384Certificate.good18840` · line 1040 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18840 : A211384Partial.verifiedRows A211384Certificate.tab 18840
```

- `A211384Certificate.good18864` · line 1041 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18864 : A211384Partial.verifiedRows A211384Certificate.tab 18864
```

- `A211384Certificate.good18888` · line 1042 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18888 : A211384Partial.verifiedRows A211384Certificate.tab 18888
```

- `A211384Certificate.good18912` · line 1043 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18912 : A211384Partial.verifiedRows A211384Certificate.tab 18912
```

- `A211384Certificate.good18936` · line 1044 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18936 : A211384Partial.verifiedRows A211384Certificate.tab 18936
```

- `A211384Certificate.good18960` · line 1045 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18960 : A211384Partial.verifiedRows A211384Certificate.tab 18960
```

- `A211384Certificate.good18984` · line 1046 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18984 : A211384Partial.verifiedRows A211384Certificate.tab 18984
```

- `A211384Certificate.good19008` · line 1047 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19008 : A211384Partial.verifiedRows A211384Certificate.tab 19008
```

- `A211384Certificate.good19032` · line 1048 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19032 : A211384Partial.verifiedRows A211384Certificate.tab 19032
```

- `A211384Certificate.good19056` · line 1049 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19056 : A211384Partial.verifiedRows A211384Certificate.tab 19056
```

- `A211384Certificate.good19080` · line 1050 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19080 : A211384Partial.verifiedRows A211384Certificate.tab 19080
```

- `A211384Certificate.good19104` · line 1051 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19104 : A211384Partial.verifiedRows A211384Certificate.tab 19104
```

- `A211384Certificate.good19128` · line 1052 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19128 : A211384Partial.verifiedRows A211384Certificate.tab 19128
```

- `A211384Certificate.good19152` · line 1053 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19152 : A211384Partial.verifiedRows A211384Certificate.tab 19152
```

- `A211384Certificate.good19176` · line 1054 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19176 : A211384Partial.verifiedRows A211384Certificate.tab 19176
```

- `A211384Certificate.good19200` · line 1055 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19200 : A211384Partial.verifiedRows A211384Certificate.tab 19200
```

- `A211384Certificate.good19224` · line 1056 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19224 : A211384Partial.verifiedRows A211384Certificate.tab 19224
```

- `A211384Certificate.good19248` · line 1057 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19248 : A211384Partial.verifiedRows A211384Certificate.tab 19248
```

- `A211384Certificate.good19272` · line 1058 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19272 : A211384Partial.verifiedRows A211384Certificate.tab 19272
```

- `A211384Certificate.good19296` · line 1059 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19296 : A211384Partial.verifiedRows A211384Certificate.tab 19296
```

- `A211384Certificate.good19320` · line 1060 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19320 : A211384Partial.verifiedRows A211384Certificate.tab 19320
```

- `A211384Certificate.good19344` · line 1061 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19344 : A211384Partial.verifiedRows A211384Certificate.tab 19344
```

- `A211384Certificate.good19368` · line 1062 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19368 : A211384Partial.verifiedRows A211384Certificate.tab 19368
```

- `A211384Certificate.good19392` · line 1063 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19392 : A211384Partial.verifiedRows A211384Certificate.tab 19392
```

- `A211384Certificate.good19416` · line 1064 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19416 : A211384Partial.verifiedRows A211384Certificate.tab 19416
```

- `A211384Certificate.good19440` · line 1065 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19440 : A211384Partial.verifiedRows A211384Certificate.tab 19440
```

- `A211384Certificate.good19464` · line 1066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19464 : A211384Partial.verifiedRows A211384Certificate.tab 19464
```

- `A211384Certificate.good19488` · line 1067 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19488 : A211384Partial.verifiedRows A211384Certificate.tab 19488
```

- `A211384Certificate.good19512` · line 1068 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19512 : A211384Partial.verifiedRows A211384Certificate.tab 19512
```

- `A211384Certificate.good19536` · line 1069 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19536 : A211384Partial.verifiedRows A211384Certificate.tab 19536
```

- `A211384Certificate.good19560` · line 1070 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19560 : A211384Partial.verifiedRows A211384Certificate.tab 19560
```

- `A211384Certificate.good19584` · line 1071 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19584 : A211384Partial.verifiedRows A211384Certificate.tab 19584
```

- `A211384Certificate.good19608` · line 1072 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19608 : A211384Partial.verifiedRows A211384Certificate.tab 19608
```

- `A211384Certificate.good19632` · line 1073 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19632 : A211384Partial.verifiedRows A211384Certificate.tab 19632
```

- `A211384Certificate.good19656` · line 1074 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19656 : A211384Partial.verifiedRows A211384Certificate.tab 19656
```

- `A211384Certificate.good19680` · line 1075 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19680 : A211384Partial.verifiedRows A211384Certificate.tab 19680
```

- `A211384Certificate.good19704` · line 1076 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19704 : A211384Partial.verifiedRows A211384Certificate.tab 19704
```

- `A211384Certificate.good19728` · line 1077 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19728 : A211384Partial.verifiedRows A211384Certificate.tab 19728
```

- `A211384Certificate.good19752` · line 1078 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19752 : A211384Partial.verifiedRows A211384Certificate.tab 19752
```

- `A211384Certificate.good19776` · line 1079 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19776 : A211384Partial.verifiedRows A211384Certificate.tab 19776
```

- `A211384Certificate.good19800` · line 1080 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19800 : A211384Partial.verifiedRows A211384Certificate.tab 19800
```

- `A211384Certificate.good19824` · line 1081 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19824 : A211384Partial.verifiedRows A211384Certificate.tab 19824
```

- `A211384Certificate.good19848` · line 1082 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19848 : A211384Partial.verifiedRows A211384Certificate.tab 19848
```

- `A211384Certificate.good19872` · line 1083 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19872 : A211384Partial.verifiedRows A211384Certificate.tab 19872
```

- `A211384Certificate.good19896` · line 1084 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19896 : A211384Partial.verifiedRows A211384Certificate.tab 19896
```

- `A211384Certificate.good19920` · line 1085 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19920 : A211384Partial.verifiedRows A211384Certificate.tab 19920
```

- `A211384Certificate.good19944` · line 1086 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19944 : A211384Partial.verifiedRows A211384Certificate.tab 19944
```

- `A211384Certificate.good19968` · line 1087 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19968 : A211384Partial.verifiedRows A211384Certificate.tab 19968
```

- `A211384Certificate.good19992` · line 1088 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19992 : A211384Partial.verifiedRows A211384Certificate.tab 19992
```

- `A211384Certificate.good20016` · line 1089 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20016 : A211384Partial.verifiedRows A211384Certificate.tab 20016
```

- `A211384Certificate.good20040` · line 1090 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20040 : A211384Partial.verifiedRows A211384Certificate.tab 20040
```

- `A211384Certificate.good20064` · line 1091 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20064 : A211384Partial.verifiedRows A211384Certificate.tab 20064
```

- `A211384Certificate.good20088` · line 1092 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20088 : A211384Partial.verifiedRows A211384Certificate.tab 20088
```

- `A211384Certificate.good20112` · line 1093 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20112 : A211384Partial.verifiedRows A211384Certificate.tab 20112
```

- `A211384Certificate.good20136` · line 1094 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20136 : A211384Partial.verifiedRows A211384Certificate.tab 20136
```

- `A211384Certificate.good20160` · line 1095 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20160 : A211384Partial.verifiedRows A211384Certificate.tab 20160
```

- `A211384Certificate.good20184` · line 1096 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20184 : A211384Partial.verifiedRows A211384Certificate.tab 20184
```

- `A211384Certificate.good20208` · line 1097 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20208 : A211384Partial.verifiedRows A211384Certificate.tab 20208
```

- `A211384Certificate.good20232` · line 1098 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20232 : A211384Partial.verifiedRows A211384Certificate.tab 20232
```

- `A211384Certificate.good20256` · line 1099 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20256 : A211384Partial.verifiedRows A211384Certificate.tab 20256
```

- `A211384Certificate.good20280` · line 1100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20280 : A211384Partial.verifiedRows A211384Certificate.tab 20280
```

- `A211384Certificate.good20304` · line 1101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20304 : A211384Partial.verifiedRows A211384Certificate.tab 20304
```

- `A211384Certificate.good20328` · line 1102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20328 : A211384Partial.verifiedRows A211384Certificate.tab 20328
```

- `A211384Certificate.good20352` · line 1103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20352 : A211384Partial.verifiedRows A211384Certificate.tab 20352
```

- `A211384Certificate.good20376` · line 1104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20376 : A211384Partial.verifiedRows A211384Certificate.tab 20376
```

- `A211384Certificate.good20400` · line 1105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20400 : A211384Partial.verifiedRows A211384Certificate.tab 20400
```

- `A211384Certificate.good20424` · line 1106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20424 : A211384Partial.verifiedRows A211384Certificate.tab 20424
```

- `A211384Certificate.good20448` · line 1107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20448 : A211384Partial.verifiedRows A211384Certificate.tab 20448
```

- `A211384Certificate.good20472` · line 1108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20472 : A211384Partial.verifiedRows A211384Certificate.tab 20472
```

- `A211384Certificate.good20496` · line 1109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20496 : A211384Partial.verifiedRows A211384Certificate.tab 20496
```

- `A211384Certificate.good20520` · line 1110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20520 : A211384Partial.verifiedRows A211384Certificate.tab 20520
```

- `A211384Certificate.good20544` · line 1111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20544 : A211384Partial.verifiedRows A211384Certificate.tab 20544
```

- `A211384Certificate.good20568` · line 1112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20568 : A211384Partial.verifiedRows A211384Certificate.tab 20568
```

- `A211384Certificate.good20592` · line 1113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20592 : A211384Partial.verifiedRows A211384Certificate.tab 20592
```

- `A211384Certificate.good20616` · line 1114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20616 : A211384Partial.verifiedRows A211384Certificate.tab 20616
```

- `A211384Certificate.good20640` · line 1115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20640 : A211384Partial.verifiedRows A211384Certificate.tab 20640
```

- `A211384Certificate.good20664` · line 1116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20664 : A211384Partial.verifiedRows A211384Certificate.tab 20664
```

- `A211384Certificate.good20688` · line 1117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20688 : A211384Partial.verifiedRows A211384Certificate.tab 20688
```

- `A211384Certificate.good20712` · line 1118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20712 : A211384Partial.verifiedRows A211384Certificate.tab 20712
```

- `A211384Certificate.good20736` · line 1119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20736 : A211384Partial.verifiedRows A211384Certificate.tab 20736
```

- `A211384Certificate.good20760` · line 1120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20760 : A211384Partial.verifiedRows A211384Certificate.tab 20760
```

- `A211384Certificate.good20784` · line 1121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20784 : A211384Partial.verifiedRows A211384Certificate.tab 20784
```

- `A211384Certificate.good20808` · line 1122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20808 : A211384Partial.verifiedRows A211384Certificate.tab 20808
```

- `A211384Certificate.good20832` · line 1123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20832 : A211384Partial.verifiedRows A211384Certificate.tab 20832
```

- `A211384Certificate.good20856` · line 1124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20856 : A211384Partial.verifiedRows A211384Certificate.tab 20856
```

- `A211384Certificate.good20880` · line 1125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20880 : A211384Partial.verifiedRows A211384Certificate.tab 20880
```

- `A211384Certificate.good20904` · line 1126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20904 : A211384Partial.verifiedRows A211384Certificate.tab 20904
```

- `A211384Certificate.good20928` · line 1127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20928 : A211384Partial.verifiedRows A211384Certificate.tab 20928
```

- `A211384Certificate.good20952` · line 1128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20952 : A211384Partial.verifiedRows A211384Certificate.tab 20952
```

- `A211384Certificate.good20976` · line 1129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20976 : A211384Partial.verifiedRows A211384Certificate.tab 20976
```

- `A211384Certificate.good21000` · line 1130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21000 : A211384Partial.verifiedRows A211384Certificate.tab 21000
```

- `A211384Certificate.good21024` · line 1131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21024 : A211384Partial.verifiedRows A211384Certificate.tab 21024
```

- `A211384Certificate.good21048` · line 1132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21048 : A211384Partial.verifiedRows A211384Certificate.tab 21048
```

- `A211384Certificate.good21072` · line 1133 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21072 : A211384Partial.verifiedRows A211384Certificate.tab 21072
```

- `A211384Certificate.good21096` · line 1134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21096 : A211384Partial.verifiedRows A211384Certificate.tab 21096
```

- `A211384Certificate.good21120` · line 1135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21120 : A211384Partial.verifiedRows A211384Certificate.tab 21120
```

- `A211384Certificate.good21144` · line 1136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21144 : A211384Partial.verifiedRows A211384Certificate.tab 21144
```

- `A211384Certificate.good21168` · line 1137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21168 : A211384Partial.verifiedRows A211384Certificate.tab 21168
```

- `A211384Certificate.good21192` · line 1138 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21192 : A211384Partial.verifiedRows A211384Certificate.tab 21192
```

- `A211384Certificate.good21216` · line 1139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21216 : A211384Partial.verifiedRows A211384Certificate.tab 21216
```

- `A211384Certificate.good21240` · line 1140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21240 : A211384Partial.verifiedRows A211384Certificate.tab 21240
```

- `A211384Certificate.good21264` · line 1141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21264 : A211384Partial.verifiedRows A211384Certificate.tab 21264
```

- `A211384Certificate.good21288` · line 1142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21288 : A211384Partial.verifiedRows A211384Certificate.tab 21288
```

- `A211384Certificate.good21312` · line 1143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21312 : A211384Partial.verifiedRows A211384Certificate.tab 21312
```

- `A211384Certificate.good21336` · line 1144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21336 : A211384Partial.verifiedRows A211384Certificate.tab 21336
```

- `A211384Certificate.good21360` · line 1145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21360 : A211384Partial.verifiedRows A211384Certificate.tab 21360
```

- `A211384Certificate.good21384` · line 1146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21384 : A211384Partial.verifiedRows A211384Certificate.tab 21384
```

- `A211384Certificate.good21408` · line 1147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21408 : A211384Partial.verifiedRows A211384Certificate.tab 21408
```

- `A211384Certificate.good21432` · line 1148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21432 : A211384Partial.verifiedRows A211384Certificate.tab 21432
```

- `A211384Certificate.good21456` · line 1149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21456 : A211384Partial.verifiedRows A211384Certificate.tab 21456
```

- `A211384Certificate.good21480` · line 1150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21480 : A211384Partial.verifiedRows A211384Certificate.tab 21480
```

- `A211384Certificate.good21504` · line 1151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21504 : A211384Partial.verifiedRows A211384Certificate.tab 21504
```

- `A211384Certificate.good21528` · line 1152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21528 : A211384Partial.verifiedRows A211384Certificate.tab 21528
```

- `A211384Certificate.good21552` · line 1153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21552 : A211384Partial.verifiedRows A211384Certificate.tab 21552
```

- `A211384Certificate.good21576` · line 1154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21576 : A211384Partial.verifiedRows A211384Certificate.tab 21576
```

- `A211384Certificate.good21600` · line 1155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21600 : A211384Partial.verifiedRows A211384Certificate.tab 21600
```

- `A211384Certificate.good21624` · line 1156 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21624 : A211384Partial.verifiedRows A211384Certificate.tab 21624
```

- `A211384Certificate.good21648` · line 1157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21648 : A211384Partial.verifiedRows A211384Certificate.tab 21648
```

- `A211384Certificate.good21672` · line 1158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21672 : A211384Partial.verifiedRows A211384Certificate.tab 21672
```

- `A211384Certificate.good21696` · line 1159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21696 : A211384Partial.verifiedRows A211384Certificate.tab 21696
```

- `A211384Certificate.good21720` · line 1160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21720 : A211384Partial.verifiedRows A211384Certificate.tab 21720
```

- `A211384Certificate.good21744` · line 1161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21744 : A211384Partial.verifiedRows A211384Certificate.tab 21744
```

- `A211384Certificate.good21768` · line 1162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21768 : A211384Partial.verifiedRows A211384Certificate.tab 21768
```

- `A211384Certificate.good21792` · line 1163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21792 : A211384Partial.verifiedRows A211384Certificate.tab 21792
```

- `A211384Certificate.good21816` · line 1164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21816 : A211384Partial.verifiedRows A211384Certificate.tab 21816
```

- `A211384Certificate.good21840` · line 1165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21840 : A211384Partial.verifiedRows A211384Certificate.tab 21840
```

- `A211384Certificate.good21864` · line 1166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21864 : A211384Partial.verifiedRows A211384Certificate.tab 21864
```

- `A211384Certificate.good21888` · line 1167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21888 : A211384Partial.verifiedRows A211384Certificate.tab 21888
```

- `A211384Certificate.good21912` · line 1168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21912 : A211384Partial.verifiedRows A211384Certificate.tab 21912
```

- `A211384Certificate.good21936` · line 1169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21936 : A211384Partial.verifiedRows A211384Certificate.tab 21936
```

- `A211384Certificate.good21960` · line 1170 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21960 : A211384Partial.verifiedRows A211384Certificate.tab 21960
```

- `A211384Certificate.good21984` · line 1171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21984 : A211384Partial.verifiedRows A211384Certificate.tab 21984
```

- `A211384Certificate.good22008` · line 1172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22008 : A211384Partial.verifiedRows A211384Certificate.tab 22008
```

- `A211384Certificate.good22032` · line 1173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22032 : A211384Partial.verifiedRows A211384Certificate.tab 22032
```

- `A211384Certificate.good22056` · line 1174 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22056 : A211384Partial.verifiedRows A211384Certificate.tab 22056
```

- `A211384Certificate.good22080` · line 1175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22080 : A211384Partial.verifiedRows A211384Certificate.tab 22080
```

- `A211384Certificate.good22104` · line 1176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22104 : A211384Partial.verifiedRows A211384Certificate.tab 22104
```

- `A211384Certificate.good22128` · line 1177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22128 : A211384Partial.verifiedRows A211384Certificate.tab 22128
```

- `A211384Certificate.good22152` · line 1178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22152 : A211384Partial.verifiedRows A211384Certificate.tab 22152
```

- `A211384Certificate.good22176` · line 1179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22176 : A211384Partial.verifiedRows A211384Certificate.tab 22176
```

- `A211384Certificate.good22200` · line 1180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22200 : A211384Partial.verifiedRows A211384Certificate.tab 22200
```

- `A211384Certificate.good22224` · line 1181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22224 : A211384Partial.verifiedRows A211384Certificate.tab 22224
```

- `A211384Certificate.good22248` · line 1182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22248 : A211384Partial.verifiedRows A211384Certificate.tab 22248
```

- `A211384Certificate.good22272` · line 1183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22272 : A211384Partial.verifiedRows A211384Certificate.tab 22272
```

- `A211384Certificate.good22296` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22296 : A211384Partial.verifiedRows A211384Certificate.tab 22296
```

- `A211384Certificate.good22320` · line 1185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22320 : A211384Partial.verifiedRows A211384Certificate.tab 22320
```

- `A211384Certificate.good22344` · line 1186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22344 : A211384Partial.verifiedRows A211384Certificate.tab 22344
```

- `A211384Certificate.good22368` · line 1187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22368 : A211384Partial.verifiedRows A211384Certificate.tab 22368
```

- `A211384Certificate.good22392` · line 1188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22392 : A211384Partial.verifiedRows A211384Certificate.tab 22392
```

- `A211384Certificate.good22416` · line 1189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22416 : A211384Partial.verifiedRows A211384Certificate.tab 22416
```

- `A211384Certificate.good22440` · line 1190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22440 : A211384Partial.verifiedRows A211384Certificate.tab 22440
```

- `A211384Certificate.good22464` · line 1191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22464 : A211384Partial.verifiedRows A211384Certificate.tab 22464
```

- `A211384Certificate.good22488` · line 1192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22488 : A211384Partial.verifiedRows A211384Certificate.tab 22488
```

- `A211384Certificate.good22512` · line 1193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22512 : A211384Partial.verifiedRows A211384Certificate.tab 22512
```

- `A211384Certificate.good22536` · line 1194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22536 : A211384Partial.verifiedRows A211384Certificate.tab 22536
```

- `A211384Certificate.good22560` · line 1195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22560 : A211384Partial.verifiedRows A211384Certificate.tab 22560
```

- `A211384Certificate.good22584` · line 1196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22584 : A211384Partial.verifiedRows A211384Certificate.tab 22584
```

- `A211384Certificate.good22608` · line 1197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22608 : A211384Partial.verifiedRows A211384Certificate.tab 22608
```

- `A211384Certificate.good22632` · line 1198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22632 : A211384Partial.verifiedRows A211384Certificate.tab 22632
```

- `A211384Certificate.good22656` · line 1199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22656 : A211384Partial.verifiedRows A211384Certificate.tab 22656
```

- `A211384Certificate.good22680` · line 1200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22680 : A211384Partial.verifiedRows A211384Certificate.tab 22680
```

- `A211384Certificate.good22704` · line 1201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22704 : A211384Partial.verifiedRows A211384Certificate.tab 22704
```

- `A211384Certificate.good22728` · line 1202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22728 : A211384Partial.verifiedRows A211384Certificate.tab 22728
```

- `A211384Certificate.good22752` · line 1203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22752 : A211384Partial.verifiedRows A211384Certificate.tab 22752
```

- `A211384Certificate.good22776` · line 1204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22776 : A211384Partial.verifiedRows A211384Certificate.tab 22776
```

- `A211384Certificate.good22800` · line 1205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22800 : A211384Partial.verifiedRows A211384Certificate.tab 22800
```

- `A211384Certificate.good22824` · line 1206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22824 : A211384Partial.verifiedRows A211384Certificate.tab 22824
```

- `A211384Certificate.good22848` · line 1207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22848 : A211384Partial.verifiedRows A211384Certificate.tab 22848
```

- `A211384Certificate.good22872` · line 1208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22872 : A211384Partial.verifiedRows A211384Certificate.tab 22872
```

- `A211384Certificate.good22896` · line 1209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22896 : A211384Partial.verifiedRows A211384Certificate.tab 22896
```

- `A211384Certificate.good22920` · line 1210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22920 : A211384Partial.verifiedRows A211384Certificate.tab 22920
```

- `A211384Certificate.good22944` · line 1211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22944 : A211384Partial.verifiedRows A211384Certificate.tab 22944
```

- `A211384Certificate.good22968` · line 1212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22968 : A211384Partial.verifiedRows A211384Certificate.tab 22968
```

- `A211384Certificate.good22992` · line 1213 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22992 : A211384Partial.verifiedRows A211384Certificate.tab 22992
```

- `A211384Certificate.good23016` · line 1214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23016 : A211384Partial.verifiedRows A211384Certificate.tab 23016
```

- `A211384Certificate.good23040` · line 1215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23040 : A211384Partial.verifiedRows A211384Certificate.tab 23040
```

- `A211384Certificate.good23064` · line 1216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23064 : A211384Partial.verifiedRows A211384Certificate.tab 23064
```

- `A211384Certificate.good23088` · line 1217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23088 : A211384Partial.verifiedRows A211384Certificate.tab 23088
```

- `A211384Certificate.good23112` · line 1218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23112 : A211384Partial.verifiedRows A211384Certificate.tab 23112
```

- `A211384Certificate.good23136` · line 1219 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23136 : A211384Partial.verifiedRows A211384Certificate.tab 23136
```

- `A211384Certificate.good23160` · line 1220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23160 : A211384Partial.verifiedRows A211384Certificate.tab 23160
```

- `A211384Certificate.good23184` · line 1221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23184 : A211384Partial.verifiedRows A211384Certificate.tab 23184
```

- `A211384Certificate.good23208` · line 1222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23208 : A211384Partial.verifiedRows A211384Certificate.tab 23208
```

- `A211384Certificate.good23232` · line 1223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23232 : A211384Partial.verifiedRows A211384Certificate.tab 23232
```

- `A211384Certificate.good23256` · line 1224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23256 : A211384Partial.verifiedRows A211384Certificate.tab 23256
```

- `A211384Certificate.good23280` · line 1225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23280 : A211384Partial.verifiedRows A211384Certificate.tab 23280
```

- `A211384Certificate.good23304` · line 1226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23304 : A211384Partial.verifiedRows A211384Certificate.tab 23304
```

- `A211384Certificate.good23328` · line 1227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23328 : A211384Partial.verifiedRows A211384Certificate.tab 23328
```

- `A211384Certificate.good23352` · line 1228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23352 : A211384Partial.verifiedRows A211384Certificate.tab 23352
```

- `A211384Certificate.good23376` · line 1229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23376 : A211384Partial.verifiedRows A211384Certificate.tab 23376
```

- `A211384Certificate.good23400` · line 1230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23400 : A211384Partial.verifiedRows A211384Certificate.tab 23400
```

- `A211384Certificate.good23424` · line 1231 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23424 : A211384Partial.verifiedRows A211384Certificate.tab 23424
```

- `A211384Certificate.good23448` · line 1232 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23448 : A211384Partial.verifiedRows A211384Certificate.tab 23448
```

- `A211384Certificate.good23472` · line 1233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23472 : A211384Partial.verifiedRows A211384Certificate.tab 23472
```

- `A211384Certificate.good23496` · line 1234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23496 : A211384Partial.verifiedRows A211384Certificate.tab 23496
```

- `A211384Certificate.good23520` · line 1235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23520 : A211384Partial.verifiedRows A211384Certificate.tab 23520
```

- `A211384Certificate.good23544` · line 1236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23544 : A211384Partial.verifiedRows A211384Certificate.tab 23544
```

- `A211384Certificate.good23568` · line 1237 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23568 : A211384Partial.verifiedRows A211384Certificate.tab 23568
```

- `A211384Certificate.good23592` · line 1238 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23592 : A211384Partial.verifiedRows A211384Certificate.tab 23592
```

- `A211384Certificate.good23616` · line 1239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23616 : A211384Partial.verifiedRows A211384Certificate.tab 23616
```

- `A211384Certificate.good23640` · line 1240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23640 : A211384Partial.verifiedRows A211384Certificate.tab 23640
```

- `A211384Certificate.good23664` · line 1241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23664 : A211384Partial.verifiedRows A211384Certificate.tab 23664
```

- `A211384Certificate.good23688` · line 1242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23688 : A211384Partial.verifiedRows A211384Certificate.tab 23688
```

- `A211384Certificate.good23712` · line 1243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23712 : A211384Partial.verifiedRows A211384Certificate.tab 23712
```

- `A211384Certificate.good23736` · line 1244 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23736 : A211384Partial.verifiedRows A211384Certificate.tab 23736
```

- `A211384Certificate.good23760` · line 1245 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23760 : A211384Partial.verifiedRows A211384Certificate.tab 23760
```

- `A211384Certificate.good23784` · line 1246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23784 : A211384Partial.verifiedRows A211384Certificate.tab 23784
```

- `A211384Certificate.good23808` · line 1247 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23808 : A211384Partial.verifiedRows A211384Certificate.tab 23808
```

- `A211384Certificate.good23832` · line 1248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23832 : A211384Partial.verifiedRows A211384Certificate.tab 23832
```

- `A211384Certificate.good23856` · line 1249 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23856 : A211384Partial.verifiedRows A211384Certificate.tab 23856
```

- `A211384Certificate.good23880` · line 1250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23880 : A211384Partial.verifiedRows A211384Certificate.tab 23880
```

- `A211384Certificate.good23904` · line 1251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23904 : A211384Partial.verifiedRows A211384Certificate.tab 23904
```

- `A211384Certificate.good23928` · line 1252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23928 : A211384Partial.verifiedRows A211384Certificate.tab 23928
```

- `A211384Certificate.good23952` · line 1253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23952 : A211384Partial.verifiedRows A211384Certificate.tab 23952
```

- `A211384Certificate.good23976` · line 1254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23976 : A211384Partial.verifiedRows A211384Certificate.tab 23976
```

- `A211384Certificate.good24000` · line 1255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24000 : A211384Partial.verifiedRows A211384Certificate.tab 24000
```

- `A211384Certificate.good24024` · line 1256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24024 : A211384Partial.verifiedRows A211384Certificate.tab 24024
```

- `A211384Certificate.good24048` · line 1257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24048 : A211384Partial.verifiedRows A211384Certificate.tab 24048
```

- `A211384Certificate.good24072` · line 1258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24072 : A211384Partial.verifiedRows A211384Certificate.tab 24072
```

- `A211384Certificate.good24096` · line 1259 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24096 : A211384Partial.verifiedRows A211384Certificate.tab 24096
```

- `A211384Certificate.good24120` · line 1260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24120 : A211384Partial.verifiedRows A211384Certificate.tab 24120
```

- `A211384Certificate.good24144` · line 1261 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24144 : A211384Partial.verifiedRows A211384Certificate.tab 24144
```

- `A211384Certificate.good24168` · line 1262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24168 : A211384Partial.verifiedRows A211384Certificate.tab 24168
```

- `A211384Certificate.good24192` · line 1263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24192 : A211384Partial.verifiedRows A211384Certificate.tab 24192
```

- `A211384Certificate.good24216` · line 1264 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24216 : A211384Partial.verifiedRows A211384Certificate.tab 24216
```

- `A211384Certificate.good24240` · line 1265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24240 : A211384Partial.verifiedRows A211384Certificate.tab 24240
```

- `A211384Certificate.good24264` · line 1266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24264 : A211384Partial.verifiedRows A211384Certificate.tab 24264
```

- `A211384Certificate.good24288` · line 1267 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24288 : A211384Partial.verifiedRows A211384Certificate.tab 24288
```

- `A211384Certificate.good24312` · line 1268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24312 : A211384Partial.verifiedRows A211384Certificate.tab 24312
```

- `A211384Certificate.good24336` · line 1269 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24336 : A211384Partial.verifiedRows A211384Certificate.tab 24336
```

- `A211384Certificate.good24360` · line 1270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24360 : A211384Partial.verifiedRows A211384Certificate.tab 24360
```

- `A211384Certificate.good24384` · line 1271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24384 : A211384Partial.verifiedRows A211384Certificate.tab 24384
```

- `A211384Certificate.good24408` · line 1272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24408 : A211384Partial.verifiedRows A211384Certificate.tab 24408
```

- `A211384Certificate.good24432` · line 1273 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24432 : A211384Partial.verifiedRows A211384Certificate.tab 24432
```

- `A211384Certificate.good24456` · line 1274 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24456 : A211384Partial.verifiedRows A211384Certificate.tab 24456
```

- `A211384Certificate.good24480` · line 1275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24480 : A211384Partial.verifiedRows A211384Certificate.tab 24480
```

- `A211384Certificate.good24504` · line 1276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24504 : A211384Partial.verifiedRows A211384Certificate.tab 24504
```

- `A211384Certificate.good24528` · line 1277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24528 : A211384Partial.verifiedRows A211384Certificate.tab 24528
```

- `A211384Certificate.good24552` · line 1278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24552 : A211384Partial.verifiedRows A211384Certificate.tab 24552
```

- `A211384Certificate.good24576` · line 1279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24576 : A211384Partial.verifiedRows A211384Certificate.tab 24576
```

- `A211384Certificate.good24600` · line 1280 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24600 : A211384Partial.verifiedRows A211384Certificate.tab 24600
```

- `A211384Certificate.good24624` · line 1281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24624 : A211384Partial.verifiedRows A211384Certificate.tab 24624
```

- `A211384Certificate.good24648` · line 1282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24648 : A211384Partial.verifiedRows A211384Certificate.tab 24648
```

- `A211384Certificate.good24672` · line 1283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24672 : A211384Partial.verifiedRows A211384Certificate.tab 24672
```

- `A211384Certificate.good24696` · line 1284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24696 : A211384Partial.verifiedRows A211384Certificate.tab 24696
```

- `A211384Certificate.good24720` · line 1285 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24720 : A211384Partial.verifiedRows A211384Certificate.tab 24720
```

- `A211384Certificate.good24744` · line 1286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24744 : A211384Partial.verifiedRows A211384Certificate.tab 24744
```

- `A211384Certificate.good24768` · line 1287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24768 : A211384Partial.verifiedRows A211384Certificate.tab 24768
```

- `A211384Certificate.good24792` · line 1288 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24792 : A211384Partial.verifiedRows A211384Certificate.tab 24792
```

- `A211384Certificate.good24816` · line 1289 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24816 : A211384Partial.verifiedRows A211384Certificate.tab 24816
```

- `A211384Certificate.good24840` · line 1290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24840 : A211384Partial.verifiedRows A211384Certificate.tab 24840
```

- `A211384Certificate.good24864` · line 1291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24864 : A211384Partial.verifiedRows A211384Certificate.tab 24864
```

- `A211384Certificate.good24888` · line 1292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24888 : A211384Partial.verifiedRows A211384Certificate.tab 24888
```

- `A211384Certificate.good24912` · line 1293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24912 : A211384Partial.verifiedRows A211384Certificate.tab 24912
```

- `A211384Certificate.good24936` · line 1294 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24936 : A211384Partial.verifiedRows A211384Certificate.tab 24936
```

- `A211384Certificate.good24960` · line 1295 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24960 : A211384Partial.verifiedRows A211384Certificate.tab 24960
```

- `A211384Certificate.good24984` · line 1296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24984 : A211384Partial.verifiedRows A211384Certificate.tab 24984
```

- `A211384Certificate.good25008` · line 1297 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25008 : A211384Partial.verifiedRows A211384Certificate.tab 25008
```

- `A211384Certificate.good25032` · line 1298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25032 : A211384Partial.verifiedRows A211384Certificate.tab 25032
```

- `A211384Certificate.good25056` · line 1299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25056 : A211384Partial.verifiedRows A211384Certificate.tab 25056
```

- `A211384Certificate.good25080` · line 1300 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25080 : A211384Partial.verifiedRows A211384Certificate.tab 25080
```

- `A211384Certificate.good25104` · line 1301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25104 : A211384Partial.verifiedRows A211384Certificate.tab 25104
```

- `A211384Certificate.good25128` · line 1302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25128 : A211384Partial.verifiedRows A211384Certificate.tab 25128
```

- `A211384Certificate.good25152` · line 1303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25152 : A211384Partial.verifiedRows A211384Certificate.tab 25152
```

- `A211384Certificate.good25176` · line 1304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25176 : A211384Partial.verifiedRows A211384Certificate.tab 25176
```

- `A211384Certificate.good25200` · line 1305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25200 : A211384Partial.verifiedRows A211384Certificate.tab 25200
```

- `A211384Certificate.good25224` · line 1306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25224 : A211384Partial.verifiedRows A211384Certificate.tab 25224
```

- `A211384Certificate.good25248` · line 1307 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25248 : A211384Partial.verifiedRows A211384Certificate.tab 25248
```

- `A211384Certificate.good25272` · line 1308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25272 : A211384Partial.verifiedRows A211384Certificate.tab 25272
```

- `A211384Certificate.good25296` · line 1309 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25296 : A211384Partial.verifiedRows A211384Certificate.tab 25296
```

- `A211384Certificate.good25320` · line 1310 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25320 : A211384Partial.verifiedRows A211384Certificate.tab 25320
```

- `A211384Certificate.good25344` · line 1311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25344 : A211384Partial.verifiedRows A211384Certificate.tab 25344
```

- `A211384Certificate.good25368` · line 1312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25368 : A211384Partial.verifiedRows A211384Certificate.tab 25368
```

- `A211384Certificate.good25392` · line 1313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25392 : A211384Partial.verifiedRows A211384Certificate.tab 25392
```

- `A211384Certificate.good25416` · line 1314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25416 : A211384Partial.verifiedRows A211384Certificate.tab 25416
```

- `A211384Certificate.good25440` · line 1315 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25440 : A211384Partial.verifiedRows A211384Certificate.tab 25440
```

- `A211384Certificate.good25464` · line 1316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25464 : A211384Partial.verifiedRows A211384Certificate.tab 25464
```

- `A211384Certificate.good25488` · line 1317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25488 : A211384Partial.verifiedRows A211384Certificate.tab 25488
```

- `A211384Certificate.good25512` · line 1318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25512 : A211384Partial.verifiedRows A211384Certificate.tab 25512
```

- `A211384Certificate.good25536` · line 1319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25536 : A211384Partial.verifiedRows A211384Certificate.tab 25536
```

- `A211384Certificate.good25560` · line 1320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25560 : A211384Partial.verifiedRows A211384Certificate.tab 25560
```

- `A211384Certificate.good25584` · line 1321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25584 : A211384Partial.verifiedRows A211384Certificate.tab 25584
```

- `A211384Certificate.good25608` · line 1322 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25608 : A211384Partial.verifiedRows A211384Certificate.tab 25608
```

- `A211384Certificate.good25632` · line 1323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25632 : A211384Partial.verifiedRows A211384Certificate.tab 25632
```

- `A211384Certificate.good25656` · line 1324 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25656 : A211384Partial.verifiedRows A211384Certificate.tab 25656
```

- `A211384Certificate.good25680` · line 1325 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25680 : A211384Partial.verifiedRows A211384Certificate.tab 25680
```

- `A211384Certificate.good25704` · line 1326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25704 : A211384Partial.verifiedRows A211384Certificate.tab 25704
```

- `A211384Certificate.good25728` · line 1327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25728 : A211384Partial.verifiedRows A211384Certificate.tab 25728
```

- `A211384Certificate.good25752` · line 1328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25752 : A211384Partial.verifiedRows A211384Certificate.tab 25752
```

- `A211384Certificate.good25776` · line 1329 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25776 : A211384Partial.verifiedRows A211384Certificate.tab 25776
```

- `A211384Certificate.good25800` · line 1330 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25800 : A211384Partial.verifiedRows A211384Certificate.tab 25800
```

- `A211384Certificate.good25824` · line 1331 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25824 : A211384Partial.verifiedRows A211384Certificate.tab 25824
```

- `A211384Certificate.good25848` · line 1332 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25848 : A211384Partial.verifiedRows A211384Certificate.tab 25848
```

- `A211384Certificate.good25872` · line 1333 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25872 : A211384Partial.verifiedRows A211384Certificate.tab 25872
```

- `A211384Certificate.good25896` · line 1334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25896 : A211384Partial.verifiedRows A211384Certificate.tab 25896
```

- `A211384Certificate.good25920` · line 1335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25920 : A211384Partial.verifiedRows A211384Certificate.tab 25920
```

- `A211384Certificate.good25944` · line 1336 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25944 : A211384Partial.verifiedRows A211384Certificate.tab 25944
```

- `A211384Certificate.good25968` · line 1337 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25968 : A211384Partial.verifiedRows A211384Certificate.tab 25968
```

- `A211384Certificate.good25992` · line 1338 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25992 : A211384Partial.verifiedRows A211384Certificate.tab 25992
```

- `A211384Certificate.good26016` · line 1339 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26016 : A211384Partial.verifiedRows A211384Certificate.tab 26016
```

- `A211384Certificate.good26040` · line 1340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26040 : A211384Partial.verifiedRows A211384Certificate.tab 26040
```

- `A211384Certificate.good26064` · line 1341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26064 : A211384Partial.verifiedRows A211384Certificate.tab 26064
```

- `A211384Certificate.good26088` · line 1342 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26088 : A211384Partial.verifiedRows A211384Certificate.tab 26088
```

- `A211384Certificate.good26112` · line 1343 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26112 : A211384Partial.verifiedRows A211384Certificate.tab 26112
```

- `A211384Certificate.good26136` · line 1344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26136 : A211384Partial.verifiedRows A211384Certificate.tab 26136
```

- `A211384Certificate.good26160` · line 1345 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26160 : A211384Partial.verifiedRows A211384Certificate.tab 26160
```

- `A211384Certificate.good26184` · line 1346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26184 : A211384Partial.verifiedRows A211384Certificate.tab 26184
```

- `A211384Certificate.good26208` · line 1347 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26208 : A211384Partial.verifiedRows A211384Certificate.tab 26208
```

- `A211384Certificate.good26232` · line 1348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26232 : A211384Partial.verifiedRows A211384Certificate.tab 26232
```

- `A211384Certificate.good26256` · line 1349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26256 : A211384Partial.verifiedRows A211384Certificate.tab 26256
```

- `A211384Certificate.good26280` · line 1350 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26280 : A211384Partial.verifiedRows A211384Certificate.tab 26280
```

- `A211384Certificate.good26304` · line 1351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26304 : A211384Partial.verifiedRows A211384Certificate.tab 26304
```

- `A211384Certificate.good26328` · line 1352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26328 : A211384Partial.verifiedRows A211384Certificate.tab 26328
```

- `A211384Certificate.good26352` · line 1353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26352 : A211384Partial.verifiedRows A211384Certificate.tab 26352
```

- `A211384Certificate.good26376` · line 1354 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26376 : A211384Partial.verifiedRows A211384Certificate.tab 26376
```

- `A211384Certificate.good26400` · line 1355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26400 : A211384Partial.verifiedRows A211384Certificate.tab 26400
```

- `A211384Certificate.good26424` · line 1356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26424 : A211384Partial.verifiedRows A211384Certificate.tab 26424
```

- `A211384Certificate.good26448` · line 1357 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26448 : A211384Partial.verifiedRows A211384Certificate.tab 26448
```

- `A211384Certificate.good26472` · line 1358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26472 : A211384Partial.verifiedRows A211384Certificate.tab 26472
```

- `A211384Certificate.good26496` · line 1359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26496 : A211384Partial.verifiedRows A211384Certificate.tab 26496
```

- `A211384Certificate.good26520` · line 1360 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26520 : A211384Partial.verifiedRows A211384Certificate.tab 26520
```

- `A211384Certificate.good26544` · line 1361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26544 : A211384Partial.verifiedRows A211384Certificate.tab 26544
```

- `A211384Certificate.good26568` · line 1362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26568 : A211384Partial.verifiedRows A211384Certificate.tab 26568
```

- `A211384Certificate.good26592` · line 1363 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26592 : A211384Partial.verifiedRows A211384Certificate.tab 26592
```

- `A211384Certificate.good26616` · line 1364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26616 : A211384Partial.verifiedRows A211384Certificate.tab 26616
```

- `A211384Certificate.good26640` · line 1365 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26640 : A211384Partial.verifiedRows A211384Certificate.tab 26640
```

- `A211384Certificate.good26664` · line 1366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26664 : A211384Partial.verifiedRows A211384Certificate.tab 26664
```

- `A211384Certificate.good26688` · line 1367 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26688 : A211384Partial.verifiedRows A211384Certificate.tab 26688
```

- `A211384Certificate.good26712` · line 1368 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26712 : A211384Partial.verifiedRows A211384Certificate.tab 26712
```

- `A211384Certificate.good26736` · line 1369 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26736 : A211384Partial.verifiedRows A211384Certificate.tab 26736
```

- `A211384Certificate.good26760` · line 1370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26760 : A211384Partial.verifiedRows A211384Certificate.tab 26760
```

- `A211384Certificate.good26784` · line 1371 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26784 : A211384Partial.verifiedRows A211384Certificate.tab 26784
```

- `A211384Certificate.good26808` · line 1372 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26808 : A211384Partial.verifiedRows A211384Certificate.tab 26808
```

- `A211384Certificate.good26832` · line 1373 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26832 : A211384Partial.verifiedRows A211384Certificate.tab 26832
```

- `A211384Certificate.good26856` · line 1374 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26856 : A211384Partial.verifiedRows A211384Certificate.tab 26856
```

- `A211384Certificate.good26880` · line 1375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26880 : A211384Partial.verifiedRows A211384Certificate.tab 26880
```

- `A211384Certificate.good26904` · line 1376 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26904 : A211384Partial.verifiedRows A211384Certificate.tab 26904
```

- `A211384Certificate.good26928` · line 1377 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26928 : A211384Partial.verifiedRows A211384Certificate.tab 26928
```

- `A211384Certificate.good26952` · line 1378 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26952 : A211384Partial.verifiedRows A211384Certificate.tab 26952
```

- `A211384Certificate.good26976` · line 1379 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26976 : A211384Partial.verifiedRows A211384Certificate.tab 26976
```

- `A211384Certificate.good27000` · line 1380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27000 : A211384Partial.verifiedRows A211384Certificate.tab 27000
```

- `A211384Certificate.good27024` · line 1381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27024 : A211384Partial.verifiedRows A211384Certificate.tab 27024
```

- `A211384Certificate.good27048` · line 1382 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27048 : A211384Partial.verifiedRows A211384Certificate.tab 27048
```

- `A211384Certificate.good27072` · line 1383 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27072 : A211384Partial.verifiedRows A211384Certificate.tab 27072
```

- `A211384Certificate.good27096` · line 1384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27096 : A211384Partial.verifiedRows A211384Certificate.tab 27096
```

- `A211384Certificate.good27120` · line 1385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27120 : A211384Partial.verifiedRows A211384Certificate.tab 27120
```

- `A211384Certificate.good27144` · line 1386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27144 : A211384Partial.verifiedRows A211384Certificate.tab 27144
```

- `A211384Certificate.good27168` · line 1387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27168 : A211384Partial.verifiedRows A211384Certificate.tab 27168
```

- `A211384Certificate.good27192` · line 1388 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27192 : A211384Partial.verifiedRows A211384Certificate.tab 27192
```

- `A211384Certificate.good27216` · line 1389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27216 : A211384Partial.verifiedRows A211384Certificate.tab 27216
```

- `A211384Certificate.good27240` · line 1390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27240 : A211384Partial.verifiedRows A211384Certificate.tab 27240
```

- `A211384Certificate.good27264` · line 1391 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27264 : A211384Partial.verifiedRows A211384Certificate.tab 27264
```

- `A211384Certificate.good27288` · line 1392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27288 : A211384Partial.verifiedRows A211384Certificate.tab 27288
```

- `A211384Certificate.good27312` · line 1393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27312 : A211384Partial.verifiedRows A211384Certificate.tab 27312
```

- `A211384Certificate.good27336` · line 1394 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27336 : A211384Partial.verifiedRows A211384Certificate.tab 27336
```

- `A211384Certificate.good27360` · line 1395 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27360 : A211384Partial.verifiedRows A211384Certificate.tab 27360
```

- `A211384Certificate.good27384` · line 1396 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27384 : A211384Partial.verifiedRows A211384Certificate.tab 27384
```

- `A211384Certificate.good27408` · line 1397 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27408 : A211384Partial.verifiedRows A211384Certificate.tab 27408
```

- `A211384Certificate.good27432` · line 1398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27432 : A211384Partial.verifiedRows A211384Certificate.tab 27432
```

- `A211384Certificate.good27456` · line 1399 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27456 : A211384Partial.verifiedRows A211384Certificate.tab 27456
```

- `A211384Certificate.good27480` · line 1400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27480 : A211384Partial.verifiedRows A211384Certificate.tab 27480
```

- `A211384Certificate.good27504` · line 1401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27504 : A211384Partial.verifiedRows A211384Certificate.tab 27504
```

- `A211384Certificate.good27528` · line 1402 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27528 : A211384Partial.verifiedRows A211384Certificate.tab 27528
```

- `A211384Certificate.good27552` · line 1403 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27552 : A211384Partial.verifiedRows A211384Certificate.tab 27552
```

- `A211384Certificate.good27576` · line 1404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27576 : A211384Partial.verifiedRows A211384Certificate.tab 27576
```

- `A211384Certificate.good27600` · line 1405 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27600 : A211384Partial.verifiedRows A211384Certificate.tab 27600
```

- `A211384Certificate.good27624` · line 1406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27624 : A211384Partial.verifiedRows A211384Certificate.tab 27624
```

- `A211384Certificate.good27648` · line 1407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27648 : A211384Partial.verifiedRows A211384Certificate.tab 27648
```

- `A211384Certificate.good27672` · line 1408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27672 : A211384Partial.verifiedRows A211384Certificate.tab 27672
```

- `A211384Certificate.good27696` · line 1409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27696 : A211384Partial.verifiedRows A211384Certificate.tab 27696
```

- `A211384Certificate.good27720` · line 1410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27720 : A211384Partial.verifiedRows A211384Certificate.tab 27720
```

- `A211384Certificate.good27744` · line 1411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27744 : A211384Partial.verifiedRows A211384Certificate.tab 27744
```

- `A211384Certificate.good27768` · line 1412 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27768 : A211384Partial.verifiedRows A211384Certificate.tab 27768
```

- `A211384Certificate.good27792` · line 1413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27792 : A211384Partial.verifiedRows A211384Certificate.tab 27792
```

- `A211384Certificate.good27816` · line 1414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27816 : A211384Partial.verifiedRows A211384Certificate.tab 27816
```

- `A211384Certificate.good27840` · line 1415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27840 : A211384Partial.verifiedRows A211384Certificate.tab 27840
```

- `A211384Certificate.good27864` · line 1416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27864 : A211384Partial.verifiedRows A211384Certificate.tab 27864
```

- `A211384Certificate.good27888` · line 1417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27888 : A211384Partial.verifiedRows A211384Certificate.tab 27888
```

- `A211384Certificate.good27912` · line 1418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27912 : A211384Partial.verifiedRows A211384Certificate.tab 27912
```

- `A211384Certificate.good27936` · line 1419 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27936 : A211384Partial.verifiedRows A211384Certificate.tab 27936
```

- `A211384Certificate.good27960` · line 1420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27960 : A211384Partial.verifiedRows A211384Certificate.tab 27960
```

- `A211384Certificate.good27984` · line 1421 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27984 : A211384Partial.verifiedRows A211384Certificate.tab 27984
```

- `A211384Certificate.good28008` · line 1422 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28008 : A211384Partial.verifiedRows A211384Certificate.tab 28008
```

- `A211384Certificate.good28032` · line 1423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28032 : A211384Partial.verifiedRows A211384Certificate.tab 28032
```

- `A211384Certificate.good28056` · line 1424 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28056 : A211384Partial.verifiedRows A211384Certificate.tab 28056
```

- `A211384Certificate.good28080` · line 1425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28080 : A211384Partial.verifiedRows A211384Certificate.tab 28080
```

- `A211384Certificate.good28104` · line 1426 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28104 : A211384Partial.verifiedRows A211384Certificate.tab 28104
```

- `A211384Certificate.good28128` · line 1427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28128 : A211384Partial.verifiedRows A211384Certificate.tab 28128
```

- `A211384Certificate.good28152` · line 1428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28152 : A211384Partial.verifiedRows A211384Certificate.tab 28152
```

- `A211384Certificate.good28176` · line 1429 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28176 : A211384Partial.verifiedRows A211384Certificate.tab 28176
```

- `A211384Certificate.good28200` · line 1430 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28200 : A211384Partial.verifiedRows A211384Certificate.tab 28200
```

- `A211384Certificate.good28224` · line 1431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28224 : A211384Partial.verifiedRows A211384Certificate.tab 28224
```

- `A211384Certificate.good28248` · line 1432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28248 : A211384Partial.verifiedRows A211384Certificate.tab 28248
```

- `A211384Certificate.good28272` · line 1433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28272 : A211384Partial.verifiedRows A211384Certificate.tab 28272
```

- `A211384Certificate.good28296` · line 1434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28296 : A211384Partial.verifiedRows A211384Certificate.tab 28296
```

- `A211384Certificate.good28320` · line 1435 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28320 : A211384Partial.verifiedRows A211384Certificate.tab 28320
```

- `A211384Certificate.good28344` · line 1436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28344 : A211384Partial.verifiedRows A211384Certificate.tab 28344
```

- `A211384Certificate.good28368` · line 1437 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28368 : A211384Partial.verifiedRows A211384Certificate.tab 28368
```

- `A211384Certificate.good28392` · line 1438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28392 : A211384Partial.verifiedRows A211384Certificate.tab 28392
```

- `A211384Certificate.good28416` · line 1439 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28416 : A211384Partial.verifiedRows A211384Certificate.tab 28416
```

- `A211384Certificate.good28440` · line 1440 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28440 : A211384Partial.verifiedRows A211384Certificate.tab 28440
```

- `A211384Certificate.good28464` · line 1441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28464 : A211384Partial.verifiedRows A211384Certificate.tab 28464
```

- `A211384Certificate.good28488` · line 1442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28488 : A211384Partial.verifiedRows A211384Certificate.tab 28488
```

- `A211384Certificate.good28512` · line 1443 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28512 : A211384Partial.verifiedRows A211384Certificate.tab 28512
```

- `A211384Certificate.good28536` · line 1444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28536 : A211384Partial.verifiedRows A211384Certificate.tab 28536
```

- `A211384Certificate.good28560` · line 1445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28560 : A211384Partial.verifiedRows A211384Certificate.tab 28560
```

- `A211384Certificate.good28584` · line 1446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28584 : A211384Partial.verifiedRows A211384Certificate.tab 28584
```

- `A211384Certificate.good28608` · line 1447 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28608 : A211384Partial.verifiedRows A211384Certificate.tab 28608
```

- `A211384Certificate.good28632` · line 1448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28632 : A211384Partial.verifiedRows A211384Certificate.tab 28632
```

- `A211384Certificate.good28656` · line 1449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28656 : A211384Partial.verifiedRows A211384Certificate.tab 28656
```

- `A211384Certificate.good28680` · line 1450 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28680 : A211384Partial.verifiedRows A211384Certificate.tab 28680
```

- `A211384Certificate.good28704` · line 1451 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28704 : A211384Partial.verifiedRows A211384Certificate.tab 28704
```

- `A211384Certificate.good28728` · line 1452 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28728 : A211384Partial.verifiedRows A211384Certificate.tab 28728
```

- `A211384Certificate.good28752` · line 1453 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28752 : A211384Partial.verifiedRows A211384Certificate.tab 28752
```

- `A211384Certificate.good28776` · line 1454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28776 : A211384Partial.verifiedRows A211384Certificate.tab 28776
```

- `A211384Certificate.good28800` · line 1455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28800 : A211384Partial.verifiedRows A211384Certificate.tab 28800
```

- `A211384Certificate.good28824` · line 1456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28824 : A211384Partial.verifiedRows A211384Certificate.tab 28824
```

- `A211384Certificate.good28848` · line 1457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28848 : A211384Partial.verifiedRows A211384Certificate.tab 28848
```

- `A211384Certificate.good28872` · line 1458 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28872 : A211384Partial.verifiedRows A211384Certificate.tab 28872
```

- `A211384Certificate.good28896` · line 1459 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28896 : A211384Partial.verifiedRows A211384Certificate.tab 28896
```

- `A211384Certificate.good28920` · line 1460 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28920 : A211384Partial.verifiedRows A211384Certificate.tab 28920
```

- `A211384Certificate.good28944` · line 1461 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28944 : A211384Partial.verifiedRows A211384Certificate.tab 28944
```

- `A211384Certificate.good28968` · line 1462 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28968 : A211384Partial.verifiedRows A211384Certificate.tab 28968
```

- `A211384Certificate.good28992` · line 1463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28992 : A211384Partial.verifiedRows A211384Certificate.tab 28992
```

- `A211384Certificate.good29016` · line 1464 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29016 : A211384Partial.verifiedRows A211384Certificate.tab 29016
```

- `A211384Certificate.good29040` · line 1465 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29040 : A211384Partial.verifiedRows A211384Certificate.tab 29040
```

- `A211384Certificate.good29064` · line 1466 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29064 : A211384Partial.verifiedRows A211384Certificate.tab 29064
```

- `A211384Certificate.good29088` · line 1467 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29088 : A211384Partial.verifiedRows A211384Certificate.tab 29088
```

- `A211384Certificate.good29112` · line 1468 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29112 : A211384Partial.verifiedRows A211384Certificate.tab 29112
```

- `A211384Certificate.good29136` · line 1469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29136 : A211384Partial.verifiedRows A211384Certificate.tab 29136
```

- `A211384Certificate.good29160` · line 1470 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29160 : A211384Partial.verifiedRows A211384Certificate.tab 29160
```

- `A211384Certificate.good29184` · line 1471 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29184 : A211384Partial.verifiedRows A211384Certificate.tab 29184
```

- `A211384Certificate.good29208` · line 1472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29208 : A211384Partial.verifiedRows A211384Certificate.tab 29208
```

- `A211384Certificate.good29232` · line 1473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29232 : A211384Partial.verifiedRows A211384Certificate.tab 29232
```

- `A211384Certificate.good29256` · line 1474 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29256 : A211384Partial.verifiedRows A211384Certificate.tab 29256
```

- `A211384Certificate.good29280` · line 1475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29280 : A211384Partial.verifiedRows A211384Certificate.tab 29280
```

- `A211384Certificate.good29304` · line 1476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29304 : A211384Partial.verifiedRows A211384Certificate.tab 29304
```

- `A211384Certificate.good29328` · line 1477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29328 : A211384Partial.verifiedRows A211384Certificate.tab 29328
```

- `A211384Certificate.good29352` · line 1478 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29352 : A211384Partial.verifiedRows A211384Certificate.tab 29352
```

- `A211384Certificate.good29376` · line 1479 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29376 : A211384Partial.verifiedRows A211384Certificate.tab 29376
```

- `A211384Certificate.good29400` · line 1480 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29400 : A211384Partial.verifiedRows A211384Certificate.tab 29400
```

- `A211384Certificate.good29424` · line 1481 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29424 : A211384Partial.verifiedRows A211384Certificate.tab 29424
```

- `A211384Certificate.good29448` · line 1482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29448 : A211384Partial.verifiedRows A211384Certificate.tab 29448
```

- `A211384Certificate.good29472` · line 1483 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29472 : A211384Partial.verifiedRows A211384Certificate.tab 29472
```

- `A211384Certificate.good29496` · line 1484 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29496 : A211384Partial.verifiedRows A211384Certificate.tab 29496
```

- `A211384Certificate.good29520` · line 1485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29520 : A211384Partial.verifiedRows A211384Certificate.tab 29520
```

- `A211384Certificate.good29544` · line 1486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29544 : A211384Partial.verifiedRows A211384Certificate.tab 29544
```

- `A211384Certificate.good29568` · line 1487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29568 : A211384Partial.verifiedRows A211384Certificate.tab 29568
```

- `A211384Certificate.good29592` · line 1488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29592 : A211384Partial.verifiedRows A211384Certificate.tab 29592
```

- `A211384Certificate.good29616` · line 1489 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29616 : A211384Partial.verifiedRows A211384Certificate.tab 29616
```

- `A211384Certificate.good29640` · line 1490 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29640 : A211384Partial.verifiedRows A211384Certificate.tab 29640
```

- `A211384Certificate.good29664` · line 1491 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29664 : A211384Partial.verifiedRows A211384Certificate.tab 29664
```

- `A211384Certificate.good29688` · line 1492 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29688 : A211384Partial.verifiedRows A211384Certificate.tab 29688
```

- `A211384Certificate.good29712` · line 1493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29712 : A211384Partial.verifiedRows A211384Certificate.tab 29712
```

- `A211384Certificate.good29736` · line 1494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29736 : A211384Partial.verifiedRows A211384Certificate.tab 29736
```

- `A211384Certificate.good29760` · line 1495 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29760 : A211384Partial.verifiedRows A211384Certificate.tab 29760
```

- `A211384Certificate.good29784` · line 1496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29784 : A211384Partial.verifiedRows A211384Certificate.tab 29784
```

- `A211384Certificate.good29808` · line 1497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29808 : A211384Partial.verifiedRows A211384Certificate.tab 29808
```

- `A211384Certificate.good29832` · line 1498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29832 : A211384Partial.verifiedRows A211384Certificate.tab 29832
```

- `A211384Certificate.good29856` · line 1499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29856 : A211384Partial.verifiedRows A211384Certificate.tab 29856
```

- `A211384Certificate.good29880` · line 1500 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29880 : A211384Partial.verifiedRows A211384Certificate.tab 29880
```

- `A211384Certificate.good29904` · line 1501 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29904 : A211384Partial.verifiedRows A211384Certificate.tab 29904
```

- `A211384Certificate.good29928` · line 1502 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29928 : A211384Partial.verifiedRows A211384Certificate.tab 29928
```

- `A211384Certificate.good29952` · line 1503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29952 : A211384Partial.verifiedRows A211384Certificate.tab 29952
```

- `A211384Certificate.good29976` · line 1504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29976 : A211384Partial.verifiedRows A211384Certificate.tab 29976
```

- `A211384Certificate.good30000` · line 1505 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30000 : A211384Partial.verifiedRows A211384Certificate.tab 30000
```

- `A211384Certificate.good30024` · line 1506 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30024 : A211384Partial.verifiedRows A211384Certificate.tab 30024
```

- `A211384Certificate.good30048` · line 1507 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30048 : A211384Partial.verifiedRows A211384Certificate.tab 30048
```

- `A211384Certificate.good30072` · line 1508 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30072 : A211384Partial.verifiedRows A211384Certificate.tab 30072
```

- `A211384Certificate.good30096` · line 1509 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30096 : A211384Partial.verifiedRows A211384Certificate.tab 30096
```

- `A211384Certificate.good30120` · line 1510 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30120 : A211384Partial.verifiedRows A211384Certificate.tab 30120
```

- `A211384Certificate.good30144` · line 1511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30144 : A211384Partial.verifiedRows A211384Certificate.tab 30144
```

- `A211384Certificate.good30168` · line 1512 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30168 : A211384Partial.verifiedRows A211384Certificate.tab 30168
```

- `A211384Certificate.good30192` · line 1513 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30192 : A211384Partial.verifiedRows A211384Certificate.tab 30192
```

- `A211384Certificate.good30216` · line 1514 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30216 : A211384Partial.verifiedRows A211384Certificate.tab 30216
```

- `A211384Certificate.good30240` · line 1515 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30240 : A211384Partial.verifiedRows A211384Certificate.tab 30240
```

- `A211384Certificate.good30264` · line 1516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30264 : A211384Partial.verifiedRows A211384Certificate.tab 30264
```

- `A211384Certificate.good30288` · line 1517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30288 : A211384Partial.verifiedRows A211384Certificate.tab 30288
```

- `A211384Certificate.good30312` · line 1518 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30312 : A211384Partial.verifiedRows A211384Certificate.tab 30312
```

- `A211384Certificate.good30336` · line 1519 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30336 : A211384Partial.verifiedRows A211384Certificate.tab 30336
```

- `A211384Certificate.good30360` · line 1520 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30360 : A211384Partial.verifiedRows A211384Certificate.tab 30360
```

- `A211384Certificate.good30384` · line 1521 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30384 : A211384Partial.verifiedRows A211384Certificate.tab 30384
```

- `A211384Certificate.good30408` · line 1522 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30408 : A211384Partial.verifiedRows A211384Certificate.tab 30408
```

- `A211384Certificate.good30432` · line 1523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30432 : A211384Partial.verifiedRows A211384Certificate.tab 30432
```

- `A211384Certificate.good30456` · line 1524 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30456 : A211384Partial.verifiedRows A211384Certificate.tab 30456
```

- `A211384Certificate.good30480` · line 1525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30480 : A211384Partial.verifiedRows A211384Certificate.tab 30480
```

- `A211384Certificate.good30504` · line 1526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30504 : A211384Partial.verifiedRows A211384Certificate.tab 30504
```

- `A211384Certificate.good30528` · line 1527 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30528 : A211384Partial.verifiedRows A211384Certificate.tab 30528
```

- `A211384Certificate.good30552` · line 1528 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30552 : A211384Partial.verifiedRows A211384Certificate.tab 30552
```

- `A211384Certificate.good30576` · line 1529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30576 : A211384Partial.verifiedRows A211384Certificate.tab 30576
```

- `A211384Certificate.good30600` · line 1530 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30600 : A211384Partial.verifiedRows A211384Certificate.tab 30600
```

- `A211384Certificate.good30624` · line 1531 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30624 : A211384Partial.verifiedRows A211384Certificate.tab 30624
```

- `A211384Certificate.good30648` · line 1532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30648 : A211384Partial.verifiedRows A211384Certificate.tab 30648
```

- `A211384Certificate.good30672` · line 1533 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30672 : A211384Partial.verifiedRows A211384Certificate.tab 30672
```

- `A211384Certificate.good30696` · line 1534 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30696 : A211384Partial.verifiedRows A211384Certificate.tab 30696
```

- `A211384Certificate.good30720` · line 1535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30720 : A211384Partial.verifiedRows A211384Certificate.tab 30720
```

- `A211384Certificate.good30744` · line 1536 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30744 : A211384Partial.verifiedRows A211384Certificate.tab 30744
```

- `A211384Certificate.good30768` · line 1537 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30768 : A211384Partial.verifiedRows A211384Certificate.tab 30768
```

- `A211384Certificate.good30792` · line 1538 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30792 : A211384Partial.verifiedRows A211384Certificate.tab 30792
```

- `A211384Certificate.good30816` · line 1539 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30816 : A211384Partial.verifiedRows A211384Certificate.tab 30816
```

- `A211384Certificate.good30840` · line 1540 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30840 : A211384Partial.verifiedRows A211384Certificate.tab 30840
```

- `A211384Certificate.good30864` · line 1541 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30864 : A211384Partial.verifiedRows A211384Certificate.tab 30864
```

- `A211384Certificate.good30888` · line 1542 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30888 : A211384Partial.verifiedRows A211384Certificate.tab 30888
```

- `A211384Certificate.good30912` · line 1543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30912 : A211384Partial.verifiedRows A211384Certificate.tab 30912
```

- `A211384Certificate.good30936` · line 1544 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30936 : A211384Partial.verifiedRows A211384Certificate.tab 30936
```

- `A211384Certificate.good30960` · line 1545 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30960 : A211384Partial.verifiedRows A211384Certificate.tab 30960
```

- `A211384Certificate.good30984` · line 1546 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30984 : A211384Partial.verifiedRows A211384Certificate.tab 30984
```

- `A211384Certificate.good31008` · line 1547 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good31008 : A211384Partial.verifiedRows A211384Certificate.tab 31008
```

- `A211384Certificate.good31032` · line 1548 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good31032 : A211384Partial.verifiedRows A211384Certificate.tab 31032
```

- `A211384Certificate.good31056` · line 1549 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good31056 : A211384Partial.verifiedRows A211384Certificate.tab 31056
```

- `A211384Certificate.good31080` · line 1550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good31080 : A211384Partial.verifiedRows A211384Certificate.tab 31080
```

- `A211384Certificate.good31104` · line 1551 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good31104 : A211384Partial.verifiedRows A211384Certificate.tab 31104
```

- `A211384Certificate.good31128` · line 1552 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good31128 : A211384Partial.verifiedRows A211384Certificate.tab 31128
```

- `A211384Certificate.good31152` · line 1553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good31152 : A211384Partial.verifiedRows A211384Certificate.tab 31152
```

- `A211384Certificate.good31176` · line 1554 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good31176 : A211384Partial.verifiedRows A211384Certificate.tab 31176
```

- `A211384Certificate.good31200` · line 1555 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good31200 : A211384Partial.verifiedRows A211384Certificate.tab 31200
```

- `A211384Certificate.good31215` · line 1556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good31215 : A211384Partial.verifiedRows A211384Certificate.tab 31215
```

- `A211384Certificate.spec` · line 1558 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.spec {i : ℕ} (hi : i ≤ 31214) : A211384Certificate.tab i = OMA.S_oeis_a211384.a i
```

- `A211384Certificate.three_dvd_witness` · line 1561 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.three_dvd_witness {d : ℕ} (hd : d ∈ A211384Certificate.ds) : 3 ∣ OMA.S_oeis_a211384.a d
```

- `A211384Certificate.checked_through_31214` · line 1568 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.checked_through_31214 {n : ℕ} (h : n ≤ 31214) (hn : 1 < n) (hc : ¬Nat.Prime n) :
  OMA.S_oeis_a211384.a n = OMA.S_oeis_a211384.a (n - 1) + 1 ↔ n = 10 ∨ n = 25
```

### [`Moduli.lean`](lean/Moduli.lean)

**verified (not standalone, imports `Cubic.lean`).**

- `A211384Partial.modulus_lower` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.modulus_lower {n : ℕ} (hn : 1 < n) (hc : ¬Nat.Prime n) :
  ↑n ^ (3 / 2) ≤ 1082 ^ 3 * ↑(n.properDivisors.lcm OMA.S_oeis_a211384.a)
```

- `A211384Partial.summable_composite_reciprocal` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.summable_composite_reciprocal :
  Summable fun n => if 1 < n ∧ ¬Nat.Prime n then 1 / ↑(n.properDivisors.lcm OMA.S_oeis_a211384.a) else 0
```

### [`Obstruction.lean`](lean/Obstruction.lean)

**verified (not standalone, imports `Base.lean`).**

- `A211384Partial.no_unit_of_common_factor` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.no_unit_of_common_factor {m n d e c : ℕ} (hc : 1 < c) (hd : d ∣ m) (he : e ∣ n)
  (hcd : c ∣ OMA.S_oeis_a211384.a d) (hce : c ∣ OMA.S_oeis_a211384.a e) :
  OMA.S_oeis_a211384.a n ≠ OMA.S_oeis_a211384.a m + 1
```

- `A211384Partial.no_unit_power_of_common_factor` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.no_unit_power_of_common_factor {b j k c : ℕ} (hjk : j ≤ k) (hc : 1 < c)
  (h1 : c ∣ OMA.S_oeis_a211384.a (b ^ j)) (h2 : c ∣ OMA.S_oeis_a211384.a (b - 1)) :
  OMA.S_oeis_a211384.a (b ^ k) ≠ OMA.S_oeis_a211384.a (b ^ k - 1) + 1
```

- `A211384Partial.no_unit_around_odd_multiple` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.no_unit_around_odd_multiple {d m : ℕ} (hm : m % 2 = 1) (hd : d ∣ m) (ht : 3 ∣ OMA.S_oeis_a211384.a d) :
  OMA.S_oeis_a211384.a m ≠ OMA.S_oeis_a211384.a (m - 1) + 1 ∧ OMA.S_oeis_a211384.a (m + 1) ≠ OMA.S_oeis_a211384.a m + 1
```

### [`PrintGood.lean`](lean/PrintGood.lean)

**verified (not standalone, imports `CheckedBlocks.lean`).**

- `A211384Certificate.good0` · line 254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good0 : A211384Partial.verifiedRows A211384Certificate.tab 0
```

- `A211384Certificate.good24` · line 255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24 : A211384Partial.verifiedRows A211384Certificate.tab 24
```

- `A211384Certificate.good48` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good48 : A211384Partial.verifiedRows A211384Certificate.tab 48
```

- `A211384Certificate.good72` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good72 : A211384Partial.verifiedRows A211384Certificate.tab 72
```

- `A211384Certificate.good96` · line 258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good96 : A211384Partial.verifiedRows A211384Certificate.tab 96
```

### [`Quotient.lean`](lean/Quotient.lean)

**verified (not standalone, imports `Growth.lean`).**

- `A211384Partial.term_dvd_succ_iff_quotient` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.term_dvd_succ_iff_quotient {m d : ℕ} (hd : d - 1 ∣ m)
  (hu : OMA.S_oeis_a211384.a d = OMA.S_oeis_a211384.a (d - 1) + 1) :
  OMA.S_oeis_a211384.a d ∣ OMA.S_oeis_a211384.a m + 1 ↔
    OMA.S_oeis_a211384.a m / OMA.S_oeis_a211384.a (d - 1) ≡ 1 [MOD OMA.S_oeis_a211384.a d]
```

- `A211384Partial.square_unit_iff_quotient` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.square_unit_iff_quotient {p : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) :
  OMA.S_oeis_a211384.a (p ^ 2) = OMA.S_oeis_a211384.a (p ^ 2 - 1) + 1 ↔
    OMA.S_oeis_a211384.a (p ^ 2 - 1) / OMA.S_oeis_a211384.a (p - 1) ≡ 1 [MOD OMA.S_oeis_a211384.a p]
```

### [`Rounds.lean`](lean/Rounds.lean)

**verified (not standalone, imports `Gaps.lean`, `Verify.lean`).**

- `A211384Partial.roundTo_shift` · line 10 · verified · axioms `propext`

```lean
A211384Partial.roundTo_shift {m T : ℕ} (hp : 0 < m) (h : m ∣ T) (x : ℕ) :
  A211384Partial.roundTo m (x + T) = A211384Partial.roundTo m x + T
```

- `A211384Partial.sweep_shift` · line 19 · verified · axioms `propext`

```lean
A211384Partial.sweep_shift {T : ℕ} (ms : List ℕ) (x : ℕ) (h : ∀ m ∈ ms, 0 < m ∧ m ∣ T) :
  A211384Partial.sweep ms (x + T) = A211384Partial.sweep ms x + T
```

- `A211384Partial.seven_moduli` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.seven_moduli :
  A211384Partial.moduliAt [42, 43, 44, 45, 46, 47, 48, 49] = [156, 1, 198, 280, 597, 1, 216, 13]
```

- `A211384Partial.compatible_window_at_seven` · line 35 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.compatible_window_at_seven (B : ℕ) :
  ∃ x > B,
    (Nat.properDivisors 42).lcm OMA.S_oeis_a211384.a ∣ x ∧
      A211384Partial.sweep (A211384Partial.moduliAt [43, 44, 45, 46, 47, 48, 49]) x =
        A211384Partial.sweep (A211384Partial.moduliAt [43, 44, 45, 46, 47, 48]) x + 1
```

### [`Scale.lean`](lean/Scale.lean)

**verified (not standalone, imports `Growth.lean`, `Tree.lean`).**

- `A211384Partial.amplify_prime_value` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.amplify_prime_value {d x : ℕ} (hx : 2 ≤ x) (hd : Nat.Prime (OMA.S_oeis_a211384.a d)) :
  OMA.S_oeis_a211384.a d * OMA.S_oeis_a211384.a x ≤ OMA.S_oeis_a211384.a (2 * d * x)
```

- `A211384Partial.value_at_541` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.value_at_541 : OMA.S_oeis_a211384.a 541 = 1871251201
```

- `A211384Partial.prime_at_541` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.prime_at_541 : Nat.Prime (OMA.S_oeis_a211384.a 541)
```

- `A211384Partial.cubic_scale` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.cubic_scale {x : ℕ} (hx : 2 ≤ x) : 1082 ^ 3 * OMA.S_oeis_a211384.a x ≤ OMA.S_oeis_a211384.a (1082 * x)
```

### [`Slope.lean`](lean/Slope.lean)

**verified (not standalone, imports `Growth.lean`).**

- `A211384Partial.eventually_above_slope` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.eventually_above_slope {B d : ℕ} (hd : 0 < d) (hs : B * d < OMA.S_oeis_a211384.a d) :
  ∃ N, ∀ n ≥ N, B * n < OMA.S_oeis_a211384.a n
```

- `A211384Partial.superlinear` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.superlinear (B : ℕ) : ∃ N, ∀ n ≥ N, B * n < OMA.S_oeis_a211384.a n
```

### [`Smooth.lean`](lean/Smooth.lean)

**verified (not standalone, imports `Certificate.lean`).**

- `A211384Partial.unit_around_three_five` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.unit_around_three_five (i j n : ℕ) (hidx : n = 3 ^ i * 5 ^ j ∨ n = 3 ^ i * 5 ^ j + 1) (hn : 1 < n)
  (hc : ¬Nat.Prime n) : OMA.S_oeis_a211384.a n = OMA.S_oeis_a211384.a (n - 1) + 1 ↔ n = 10 ∨ n = 25
```

### [`Smooth13.lean`](lean/Smooth13.lean)

**verified (not standalone, imports `LargeCert.lean`, `SmoothCover.lean`).**

- `A211384Partial.classification_thirteen_smooth` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.classification_thirteen_smooth (i j k l h n : ℕ) (hn : 1 < n) (hc : ¬Nat.Prime n)
  (hi : n = 3 ^ i * 5 ^ j * 7 ^ k * 11 ^ l * 13 ^ h ∨ n = 3 ^ i * 5 ^ j * 7 ^ k * 11 ^ l * 13 ^ h + 1) :
  OMA.S_oeis_a211384.a n = OMA.S_oeis_a211384.a (n - 1) + 1 ↔ n = 10 ∨ n = 25
```

### [`SmoothCover.lean`](lean/SmoothCover.lean)

**verified (not standalone, imports `Obstruction.lean`).**

- `A211384Partial.smooth_cover` · line 12 · verified · axioms `Quot.sound`, `propext`

```lean
A211384Partial.smooth_cover (i j k l h : ℕ) :
  A211384Partial.smoothProduct i j k l h ≤ 31213 ∨
    ∃ d ∈ A211384Partial.smoothWitnesses, d ∣ A211384Partial.smoothProduct i j k l h
```

- `A211384Partial.smooth_classification_from_checks` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.smooth_classification_from_checks (hw : ∀ d ∈ A211384Partial.smoothWitnesses, 3 ∣ OMA.S_oeis_a211384.a d)
  (hb :
    ∀ n ≤ 31214, 1 < n → ¬Nat.Prime n → (OMA.S_oeis_a211384.a n = OMA.S_oeis_a211384.a (n - 1) + 1 ↔ n = 10 ∨ n = 25))
  (i j k l h n : ℕ) (hn : 1 < n) (hcomp : ¬Nat.Prime n)
  (hi : n = A211384Partial.smoothProduct i j k l h ∨ n = A211384Partial.smoothProduct i j k l h + 1) :
  OMA.S_oeis_a211384.a n = OMA.S_oeis_a211384.a (n - 1) + 1 ↔ n = 10 ∨ n = 25
```

### [`SmoothGeneral.lean`](lean/SmoothGeneral.lean)

**verified (not standalone, imports `Obstruction.lean`).**

- `A211384Partial.smooth_product_tail` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.smooth_product_tail (s : Finset ℕ) (e K : ℕ → ℕ) (hb : ∀ p ∈ s, 0 < p)
  (hw : ∀ p ∈ s, 3 ∣ OMA.S_oeis_a211384.a (p ^ (K p + 1))) (hodd : (∏ p ∈ s, p ^ e p) % 2 = 1)
  (hlarge : ∏ p ∈ s, p ^ K p < ∏ p ∈ s, p ^ e p) :
  have m := ∏ p ∈ s, p ^ e p;
  OMA.S_oeis_a211384.a m ≠ OMA.S_oeis_a211384.a (m - 1) + 1 ∧ OMA.S_oeis_a211384.a (m + 1) ≠ OMA.S_oeis_a211384.a m + 1
```

### [`Throughput.lean`](lean/Throughput.lean)

**verified (not standalone, imports `Blocks.lean`).**

No named theorems or lemmas found.

### [`Tree.lean`](lean/Tree.lean)

**verified (not standalone, imports `Verify.lean`).**

- `A211384Partial.ValueTree.read_leaf` · line 37 · verified · axioms `propext`

```lean
A211384Partial.ValueTree.read_leaf (k i v : ℕ) : A211384Partial.ValueTree.read k (A211384Partial.ValueTree.leaf v) i = v
```

- `A211384Partial.ValueTree.read_write` · line 42 · verified · axioms `Quot.sound`, `propext`

```lean
A211384Partial.ValueTree.read_write (k : ℕ) (tree : A211384Partial.ValueTree) (i j v : ℕ) (hi : i < 2 ^ k)
  (hj : j < 2 ^ k) :
  A211384Partial.ValueTree.read k (A211384Partial.ValueTree.write k tree i v) j =
    if j = i then v else A211384Partial.ValueTree.read k tree j
```

- `A211384Partial.ValueTree.compute_spec` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.ValueTree.compute_spec (k n : ℕ) (hn : n < 2 ^ k) {i : ℕ} (hi : i ≤ n) :
  A211384Partial.ValueTree.read k (A211384Partial.ValueTree.compute k n) i = OMA.S_oeis_a211384.a i
```

### [`TreePrefix.lean`](lean/TreePrefix.lean)

**verified (not standalone, imports `Tree.lean`).**

- `A211384Partial.smallTab_spec` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.smallTab_spec {i : ℕ} (hi : i ≤ 1126) : A211384Partial.smallTab i = OMA.S_oeis_a211384.a i
```

- `A211384Partial.tree_prefix` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.tree_prefix {n : ℕ} (h : n ≤ 1126) (h1 : 1 < n) (hc : ¬Nat.Prime n) :
  OMA.S_oeis_a211384.a n = OMA.S_oeis_a211384.a (n - 1) + 1 ↔ n = 10 ∨ n = 25
```

### [`Try.lean`](lean/Try.lean)

**verified.**

No named theorems or lemmas found.

### [`Verify.lean`](lean/Verify.lean)

**verified (not standalone, imports `Obstruction.lean`).**

- `A211384Partial.cofactorLcm_eq` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.cofactorLcm_eq {n : ℕ} (hn : 0 < n) :
  A211384Partial.cofactorLcm OMA.S_oeis_a211384.a n = n.properDivisors.lcm OMA.S_oeis_a211384.a
```

- `A211384Partial.valueFrom_correct` · line 34 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.valueFrom_correct {n : ℕ} {f : ℕ → ℕ} (h : ∀ d < n, f d = OMA.S_oeis_a211384.a d) :
  A211384Partial.valueFrom f n = OMA.S_oeis_a211384.a n
```

- `A211384Partial.checkThrough_sound` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.checkThrough_sound {f : ℕ → ℕ} {N : ℕ} (hc : A211384Partial.checkThrough f N = true) {n : ℕ}
  (hn : n ≤ N) : f n = OMA.S_oeis_a211384.a n
```

### [`Window.lean`](lean/Window.lean)

**verified (not standalone, imports `Gaps.lean`).**

- `A211384Partial.anchored_gap` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.anchored_gap {d m n : ℕ} (hd : d ∣ m) (he : d + 1 ∣ n) (hm : m ≤ n - 1)
  (hu : OMA.S_oeis_a211384.a n = OMA.S_oeis_a211384.a (n - 1) + 1) :
  OMA.S_oeis_a211384.a (n - 1) - OMA.S_oeis_a211384.a m + 1 ≡
    OMA.S_oeis_a211384.a m / OMA.S_oeis_a211384.a d * (OMA.S_oeis_a211384.a (d + 1) - OMA.S_oeis_a211384.a d) [MOD
    OMA.S_oeis_a211384.a (d + 1)]
```

- `A211384Partial.no_unit_at_double_of_window` · line 24 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.no_unit_at_double_of_window {d : ℕ} (hd : 0 < d)
  (hwindow :
    (2 * d + 1).properDivisors.lcm OMA.S_oeis_a211384.a + 1 <
      OMA.S_oeis_a211384.a (2 * d) / OMA.S_oeis_a211384.a d * (OMA.S_oeis_a211384.a (d + 1) - OMA.S_oeis_a211384.a d) %
        OMA.S_oeis_a211384.a (d + 1)) :
  OMA.S_oeis_a211384.a (2 * (d + 1)) ≠ OMA.S_oeis_a211384.a (2 * d + 1) + 1
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A211384Partial.table_size` · line 24 · verified · axioms `propext`

```lean
A211384Partial.table_size (s : ℕ) : (OMA.S_oeis_a211384.terms s).size = s + 3
```

- `A211384Partial.table_prefix` · line 30 · verified · axioms `Quot.sound`, `propext`

```lean
A211384Partial.table_prefix {i t s : ℕ} (h : t ≤ s) (hi : i < t + 3) :
  (OMA.S_oeis_a211384.terms s)[i]? = (OMA.S_oeis_a211384.terms t)[i]?
```

- `A211384Partial.table_entry` · line 40 · verified · axioms `Quot.sound`, `propext`

```lean
A211384Partial.table_entry {s i : ℕ} (hi : i < s + 3) : (OMA.S_oeis_a211384.terms s)[i]? = some (OMA.S_oeis_a211384.a i)
```

- `A211384Partial.recurrence` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.recurrence (n : ℕ) (hn : 3 ≤ n) :
  OMA.S_oeis_a211384.a n =
    (OMA.S_oeis_a211384.a (n - 1) / n.properDivisors.lcm OMA.S_oeis_a211384.a + 1) *
      n.properDivisors.lcm OMA.S_oeis_a211384.a
```

- `A211384Partial.term_dvd` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.term_dvd {d n : ℕ} (hd : d ∣ n) : OMA.S_oeis_a211384.a d ∣ OMA.S_oeis_a211384.a n
```

- `A211384Partial.unit_iff_lcm` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.unit_iff_lcm {n : ℕ} (hn : 3 ≤ n) :
  OMA.S_oeis_a211384.a n = OMA.S_oeis_a211384.a (n - 1) + 1 ↔
    n.properDivisors.lcm OMA.S_oeis_a211384.a ∣ OMA.S_oeis_a211384.a (n - 1) + 1
```

- `A211384Partial.prime_power_lcm` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.prime_power_lcm {p k : ℕ} (hp : Nat.Prime p) :
  (p ^ (k + 1)).properDivisors.lcm OMA.S_oeis_a211384.a = OMA.S_oeis_a211384.a (p ^ k)
```

- `A211384Partial.unit_iff_prime_power` · line 123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.unit_iff_prime_power {p k : ℕ} (hp : Nat.Prime p) (hn : 3 ≤ p ^ (k + 1)) :
  OMA.S_oeis_a211384.a (p ^ (k + 1)) = OMA.S_oeis_a211384.a (p ^ (k + 1) - 1) + 1 ↔
    OMA.S_oeis_a211384.a (p ^ k) ∣ OMA.S_oeis_a211384.a (p ^ (k + 1) - 1) + 1
```

- `A211384Partial.no_unit_of_common_factor` · line 133 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.no_unit_of_common_factor {m n d e c : ℕ} (hc : 1 < c) (hd : d ∣ m) (he : e ∣ n)
  (hcd : c ∣ OMA.S_oeis_a211384.a d) (hce : c ∣ OMA.S_oeis_a211384.a e) :
  OMA.S_oeis_a211384.a n ≠ OMA.S_oeis_a211384.a m + 1
```

- `A211384Partial.no_unit_power_of_common_factor` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.no_unit_power_of_common_factor {b j k c : ℕ} (hjk : j ≤ k) (hc : 1 < c)
  (h1 : c ∣ OMA.S_oeis_a211384.a (b ^ j)) (h2 : c ∣ OMA.S_oeis_a211384.a (b - 1)) :
  OMA.S_oeis_a211384.a (b ^ k) ≠ OMA.S_oeis_a211384.a (b ^ k - 1) + 1
```

- `A211384Partial.no_unit_around_odd_multiple` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.no_unit_around_odd_multiple {d m : ℕ} (hm : m % 2 = 1) (hd : d ∣ m) (ht : 3 ∣ OMA.S_oeis_a211384.a d) :
  OMA.S_oeis_a211384.a m ≠ OMA.S_oeis_a211384.a (m - 1) + 1 ∧ OMA.S_oeis_a211384.a (m + 1) ≠ OMA.S_oeis_a211384.a m + 1
```

- `A211384Partial.cofactorLcm_eq` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.cofactorLcm_eq {n : ℕ} (hn : 0 < n) :
  A211384Partial.cofactorLcm OMA.S_oeis_a211384.a n = n.properDivisors.lcm OMA.S_oeis_a211384.a
```

- `A211384Partial.valueFrom_correct` · line 188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.valueFrom_correct {n : ℕ} {f : ℕ → ℕ} (h : ∀ d < n, f d = OMA.S_oeis_a211384.a d) :
  A211384Partial.valueFrom f n = OMA.S_oeis_a211384.a n
```

- `A211384Partial.checkThrough_sound` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.checkThrough_sound {f : ℕ → ℕ} {N : ℕ} (hc : A211384Partial.checkThrough f N = true) {n : ℕ}
  (hn : n ≤ N) : f n = OMA.S_oeis_a211384.a n
```

- `A211384Partial.rows_zero` · line 220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows_zero (f : ℕ → ℕ) : A211384Partial.rowsGood f 0
```

- `A211384Partial.rows_extend` · line 222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows_extend {f : ℕ → ℕ} {start len : ℕ} (prev : A211384Partial.rowsGood f start)
  (h : A211384Partial.checkRows f start len = true) : A211384Partial.rowsGood f (start + len)
```

- `A211384Partial.rows_sound` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.rows_sound {f : ℕ → ℕ} {stop : ℕ} (h : A211384Partial.rowsGood f stop) {n : ℕ} (hn : n < stop) :
  f n = OMA.S_oeis_a211384.a n
```

- `A211384Partial.verified_zero` · line 255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.verified_zero (f : ℕ → ℕ) : A211384Partial.verifiedRows f 0
```

- `A211384Partial.verified_extend` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.verified_extend {f : ℕ → ℕ} {start len : ℕ} (prev : A211384Partial.verifiedRows f start)
  (h : A211384Partial.verifyBlock f start len = true) : A211384Partial.verifiedRows f (start + len)
```

- `A211384Partial.verified_values` · line 266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.verified_values {f : ℕ → ℕ} {s i : ℕ} (hv : A211384Partial.verifiedRows f s) (hi : i < s) :
  f i = OMA.S_oeis_a211384.a i
```

- `A211384Partial.verified_classification` · line 269 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.verified_classification {f : ℕ → ℕ} {s n : ℕ} (hv : A211384Partial.verifiedRows f s) (hs : n < s)
  (hn : 1 < n) (hc : ¬Nat.Prime n) : OMA.S_oeis_a211384.a n = OMA.S_oeis_a211384.a (n - 1) + 1 ↔ n = 10 ∨ n = 25
```

- `A211384Partial.term_pos` · line 279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.term_pos {n : ℕ} (hn : 0 < n) : 0 < OMA.S_oeis_a211384.a n
```

- `A211384Partial.term_strict` · line 291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.term_strict : StrictMono OMA.S_oeis_a211384.a
```

- `A211384Partial.multiple_lower` · line 302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.multiple_lower (k d : ℕ) : k * OMA.S_oeis_a211384.a d ≤ OMA.S_oeis_a211384.a (k * d)
```

- `A211384Partial.prime_step` · line 321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.prime_step {p : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) :
  OMA.S_oeis_a211384.a p = OMA.S_oeis_a211384.a (p - 1) + 1
```

- `A211384Partial.double_prime_lower` · line 325 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.double_prime_lower {p : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) :
  3 * OMA.S_oeis_a211384.a p ≤ OMA.S_oeis_a211384.a (2 * p)
```

- `A211384Partial.eventually_above_slope` · line 345 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.eventually_above_slope {B d : ℕ} (hd : 0 < d) (hs : B * d < OMA.S_oeis_a211384.a d) :
  ∃ N, ∀ n ≥ N, B * n < OMA.S_oeis_a211384.a n
```

- `A211384Partial.superlinear` · line 360 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.superlinear (B : ℕ) : ∃ N, ∀ n ≥ N, B * n < OMA.S_oeis_a211384.a n
```

- `A211384Partial.term_dvd_succ_iff_quotient` · line 381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.term_dvd_succ_iff_quotient {m d : ℕ} (hd : d - 1 ∣ m)
  (hu : OMA.S_oeis_a211384.a d = OMA.S_oeis_a211384.a (d - 1) + 1) :
  OMA.S_oeis_a211384.a d ∣ OMA.S_oeis_a211384.a m + 1 ↔
    OMA.S_oeis_a211384.a m / OMA.S_oeis_a211384.a (d - 1) ≡ 1 [MOD OMA.S_oeis_a211384.a d]
```

- `A211384Partial.square_unit_iff_quotient` · line 396 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.square_unit_iff_quotient {p : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) :
  OMA.S_oeis_a211384.a (p ^ 2) = OMA.S_oeis_a211384.a (p ^ 2 - 1) + 1 ↔
    OMA.S_oeis_a211384.a (p ^ 2 - 1) / OMA.S_oeis_a211384.a (p - 1) ≡ 1 [MOD OMA.S_oeis_a211384.a p]
```

- `A211384Partial.gap_le_lcm` · line 408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.gap_le_lcm {n : ℕ} (hn : 3 ≤ n) :
  OMA.S_oeis_a211384.a n - OMA.S_oeis_a211384.a (n - 1) ≤ n.properDivisors.lcm OMA.S_oeis_a211384.a
```

- `A211384Partial.positive_gap` · line 414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.positive_gap {n : ℕ} (hn : 0 < n) : 0 < OMA.S_oeis_a211384.a n - OMA.S_oeis_a211384.a (n - 1)
```

- `A211384Partial.positive_repr` · line 417 · verified · axioms `Quot.sound`, `propext`

```lean
A211384Partial.positive_repr {u v m : ℕ} (hgu : 0 < u) (hu : u ≤ m) (hv : 0 < v) (he : u ≡ v [MOD m]) :
  u = (v - 1) % m + 1
```

- `A211384Partial.square_gap` · line 427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.square_gap {p : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) :
  OMA.S_oeis_a211384.a (p ^ 2) - OMA.S_oeis_a211384.a (p ^ 2 - 1) =
    (OMA.S_oeis_a211384.a (p ^ 2 - 1) / OMA.S_oeis_a211384.a (p - 1) - 1) % OMA.S_oeis_a211384.a p + 1
```

- `A211384Partial.anchored_gap` · line 462 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.anchored_gap {d m n : ℕ} (hd : d ∣ m) (he : d + 1 ∣ n) (hm : m ≤ n - 1)
  (hu : OMA.S_oeis_a211384.a n = OMA.S_oeis_a211384.a (n - 1) + 1) :
  OMA.S_oeis_a211384.a (n - 1) - OMA.S_oeis_a211384.a m + 1 ≡
    OMA.S_oeis_a211384.a m / OMA.S_oeis_a211384.a d * (OMA.S_oeis_a211384.a (d + 1) - OMA.S_oeis_a211384.a d) [MOD
    OMA.S_oeis_a211384.a (d + 1)]
```

- `A211384Partial.no_unit_at_double_of_window` · line 480 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.no_unit_at_double_of_window {d : ℕ} (hd : 0 < d)
  (hwindow :
    (2 * d + 1).properDivisors.lcm OMA.S_oeis_a211384.a + 1 <
      OMA.S_oeis_a211384.a (2 * d) / OMA.S_oeis_a211384.a d * (OMA.S_oeis_a211384.a (d + 1) - OMA.S_oeis_a211384.a d) %
        OMA.S_oeis_a211384.a (d + 1)) :
  OMA.S_oeis_a211384.a (2 * (d + 1)) ≠ OMA.S_oeis_a211384.a (2 * d + 1) + 1
```

- `A211384Partial.prime_squares_avoiding_prefix` · line 500 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.prime_squares_avoiding_prefix (B T : ℕ) :
  ∃ p > T,
    Nat.Prime p ∧
      ∀ (d : ℕ),
        0 < d →
          d ≤ B →
            OMA.S_oeis_a211384.a d ∣ OMA.S_oeis_a211384.a (p ^ 2 - 1) ∧
              (OMA.S_oeis_a211384.a p).Coprime (OMA.S_oeis_a211384.a d) ∧
                OMA.S_oeis_a211384.a (p ^ 2 - 1) + 1 ≡ OMA.S_oeis_a211384.a p [MOD OMA.S_oeis_a211384.a d]
```

- `A211384Partial.roundTo_shift` · line 530 · verified · axioms `propext`

```lean
A211384Partial.roundTo_shift {m T : ℕ} (hp : 0 < m) (h : m ∣ T) (x : ℕ) :
  A211384Partial.roundTo m (x + T) = A211384Partial.roundTo m x + T
```

- `A211384Partial.sweep_shift` · line 539 · verified · axioms `propext`

```lean
A211384Partial.sweep_shift {T : ℕ} (ms : List ℕ) (x : ℕ) (h : ∀ m ∈ ms, 0 < m ∧ m ∣ T) :
  A211384Partial.sweep ms (x + T) = A211384Partial.sweep ms x + T
```

- `A211384Partial.seven_moduli` · line 551 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.seven_moduli :
  A211384Partial.moduliAt [42, 43, 44, 45, 46, 47, 48, 49] = [156, 1, 198, 280, 597, 1, 216, 13]
```

- `A211384Partial.compatible_window_at_seven` · line 555 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.compatible_window_at_seven (B : ℕ) :
  ∃ x > B,
    (Nat.properDivisors 42).lcm OMA.S_oeis_a211384.a ∣ x ∧
      A211384Partial.sweep (A211384Partial.moduliAt [43, 44, 45, 46, 47, 48, 49]) x =
        A211384Partial.sweep (A211384Partial.moduliAt [43, 44, 45, 46, 47, 48]) x + 1
```

- `A211384Partial.ValueTree.read_leaf` · line 622 · verified · axioms `propext`

```lean
A211384Partial.ValueTree.read_leaf (k i v : ℕ) : A211384Partial.ValueTree.read k (A211384Partial.ValueTree.leaf v) i = v
```

- `A211384Partial.ValueTree.read_write` · line 627 · verified · axioms `Quot.sound`, `propext`

```lean
A211384Partial.ValueTree.read_write (k : ℕ) (tree : A211384Partial.ValueTree) (i j v : ℕ) (hi : i < 2 ^ k)
  (hj : j < 2 ^ k) :
  A211384Partial.ValueTree.read k (A211384Partial.ValueTree.write k tree i v) j =
    if j = i then v else A211384Partial.ValueTree.read k tree j
```

- `A211384Partial.ValueTree.compute_spec` · line 651 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.ValueTree.compute_spec (k n : ℕ) (hn : n < 2 ^ k) {i : ℕ} (hi : i ≤ n) :
  A211384Partial.ValueTree.read k (A211384Partial.ValueTree.compute k n) i = OMA.S_oeis_a211384.a i
```

- `A211384Partial.smallTab_spec` · line 672 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.smallTab_spec {i : ℕ} (hi : i ≤ 1126) : A211384Partial.smallTab i = OMA.S_oeis_a211384.a i
```

- `A211384Partial.tree_prefix` · line 678 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.tree_prefix {n : ℕ} (h : n ≤ 1126) (h1 : 1 < n) (hc : ¬Nat.Prime n) :
  OMA.S_oeis_a211384.a n = OMA.S_oeis_a211384.a (n - 1) + 1 ↔ n = 10 ∨ n = 25
```

- `A211384Partial.amplify_prime_value` · line 691 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.amplify_prime_value {d x : ℕ} (hx : 2 ≤ x) (hd : Nat.Prime (OMA.S_oeis_a211384.a d)) :
  OMA.S_oeis_a211384.a d * OMA.S_oeis_a211384.a x ≤ OMA.S_oeis_a211384.a (2 * d * x)
```

- `A211384Partial.value_at_541` · line 714 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.value_at_541 : OMA.S_oeis_a211384.a 541 = 1871251201
```

- `A211384Partial.prime_at_541` · line 719 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.prime_at_541 : Nat.Prime (OMA.S_oeis_a211384.a 541)
```

- `A211384Partial.cubic_scale` · line 723 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.cubic_scale {x : ℕ} (hx : 2 ≤ x) : 1082 ^ 3 * OMA.S_oeis_a211384.a x ≤ OMA.S_oeis_a211384.a (1082 * x)
```

- `A211384Partial.cube_at_scales` · line 734 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.cube_at_scales (j : ℕ) : (1082 ^ j) ^ 3 ≤ OMA.S_oeis_a211384.a (1082 ^ j)
```

- `A211384Partial.cubic_lower` · line 753 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.cubic_lower (n : ℕ) : n ^ 3 ≤ 1082 ^ 3 * OMA.S_oeis_a211384.a n
```

- `A211384Partial.large_cofactor` · line 764 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.large_cofactor {n : ℕ} (hn : 1 < n) (hc : ¬Nat.Prime n) : ∃ d ∈ n.properDivisors, n ≤ d ^ 2
```

- `A211384Partial.modulus_lower` · line 783 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.modulus_lower {n : ℕ} (hn : 1 < n) (hc : ¬Nat.Prime n) :
  ↑n ^ (3 / 2) ≤ 1082 ^ 3 * ↑(n.properDivisors.lcm OMA.S_oeis_a211384.a)
```

- `A211384Partial.summable_composite_reciprocal` · line 798 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.summable_composite_reciprocal :
  Summable fun n => if 1 < n ∧ ¬Nat.Prime n then 1 / ↑(n.properDivisors.lcm OMA.S_oeis_a211384.a) else 0
```

- `A211384Partial.smooth_product_tail` · line 824 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.smooth_product_tail (s : Finset ℕ) (e K : ℕ → ℕ) (hb : ∀ p ∈ s, 0 < p)
  (hw : ∀ p ∈ s, 3 ∣ OMA.S_oeis_a211384.a (p ^ (K p + 1))) (hodd : (∏ p ∈ s, p ^ e p) % 2 = 1)
  (hlarge : ∏ p ∈ s, p ^ K p < ∏ p ∈ s, p ^ e p) :
  have m := ∏ p ∈ s, p ^ e p;
  OMA.S_oeis_a211384.a m ≠ OMA.S_oeis_a211384.a (m - 1) + 1 ∧ OMA.S_oeis_a211384.a (m + 1) ≠ OMA.S_oeis_a211384.a m + 1
```

- `A211384Partial.tab_checked` · line 850 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.tab_checked : A211384Partial.checkThrough A211384Partial.tab 1126 = true
```

- `A211384Partial.tab_spec` · line 852 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.tab_spec {i : ℕ} (hi : i ≤ 1126) : A211384Partial.tab i = OMA.S_oeis_a211384.a i
```

- `A211384Partial.checked_prefix` · line 855 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.checked_prefix {n : ℕ} (h : n ≤ 1126) (h1 : 1 < n) (hc : ¬Nat.Prime n) :
  OMA.S_oeis_a211384.a n = OMA.S_oeis_a211384.a (n - 1) + 1 ↔ n = 10 ∨ n = 25
```

- `A211384Partial.three_at_625` · line 863 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.three_at_625 : 3 ∣ OMA.S_oeis_a211384.a 625
```

- `A211384Partial.unit_around_three_five` · line 870 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.unit_around_three_five (i j n : ℕ) (hidx : n = 3 ^ i * 5 ^ j ∨ n = 3 ^ i * 5 ^ j + 1) (hn : 1 < n)
  (hc : ¬Nat.Prime n) : OMA.S_oeis_a211384.a n = OMA.S_oeis_a211384.a (n - 1) + 1 ↔ n = 10 ∨ n = 25
```

- `A211384Partial.smooth_cover` · line 906 · verified · axioms `Quot.sound`, `propext`

```lean
A211384Partial.smooth_cover (i j k l h : ℕ) :
  A211384Partial.smoothProduct i j k l h ≤ 31213 ∨
    ∃ d ∈ A211384Partial.smoothWitnesses, d ∣ A211384Partial.smoothProduct i j k l h
```

- `A211384Partial.smooth_classification_from_checks` · line 928 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.smooth_classification_from_checks (hw : ∀ d ∈ A211384Partial.smoothWitnesses, 3 ∣ OMA.S_oeis_a211384.a d)
  (hb :
    ∀ n ≤ 31214, 1 < n → ¬Nat.Prime n → (OMA.S_oeis_a211384.a n = OMA.S_oeis_a211384.a (n - 1) + 1 ↔ n = 10 ∨ n = 25))
  (i j k l h n : ℕ) (hn : 1 < n) (hcomp : ¬Nat.Prime n)
  (hi : n = A211384Partial.smoothProduct i j k l h ∨ n = A211384Partial.smoothProduct i j k l h + 1) :
  OMA.S_oeis_a211384.a n = OMA.S_oeis_a211384.a (n - 1) + 1 ↔ n = 10 ∨ n = 25
```

- `A211384Certificate.good0` · line 1197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good0 : A211384Partial.verifiedRows A211384Certificate.tab 0
```

- `A211384Certificate.good24` · line 1198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24 : A211384Partial.verifiedRows A211384Certificate.tab 24
```

- `A211384Certificate.good48` · line 1199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good48 : A211384Partial.verifiedRows A211384Certificate.tab 48
```

- `A211384Certificate.good72` · line 1200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good72 : A211384Partial.verifiedRows A211384Certificate.tab 72
```

- `A211384Certificate.good96` · line 1201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good96 : A211384Partial.verifiedRows A211384Certificate.tab 96
```

- `A211384Certificate.good120` · line 1202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good120 : A211384Partial.verifiedRows A211384Certificate.tab 120
```

- `A211384Certificate.good144` · line 1203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good144 : A211384Partial.verifiedRows A211384Certificate.tab 144
```

- `A211384Certificate.good168` · line 1204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good168 : A211384Partial.verifiedRows A211384Certificate.tab 168
```

- `A211384Certificate.good192` · line 1205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good192 : A211384Partial.verifiedRows A211384Certificate.tab 192
```

- `A211384Certificate.good216` · line 1206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good216 : A211384Partial.verifiedRows A211384Certificate.tab 216
```

- `A211384Certificate.good240` · line 1207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good240 : A211384Partial.verifiedRows A211384Certificate.tab 240
```

- `A211384Certificate.good264` · line 1208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good264 : A211384Partial.verifiedRows A211384Certificate.tab 264
```

- `A211384Certificate.good288` · line 1209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good288 : A211384Partial.verifiedRows A211384Certificate.tab 288
```

- `A211384Certificate.good312` · line 1210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good312 : A211384Partial.verifiedRows A211384Certificate.tab 312
```

- `A211384Certificate.good336` · line 1211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good336 : A211384Partial.verifiedRows A211384Certificate.tab 336
```

- `A211384Certificate.good360` · line 1212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good360 : A211384Partial.verifiedRows A211384Certificate.tab 360
```

- `A211384Certificate.good384` · line 1213 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good384 : A211384Partial.verifiedRows A211384Certificate.tab 384
```

- `A211384Certificate.good408` · line 1214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good408 : A211384Partial.verifiedRows A211384Certificate.tab 408
```

- `A211384Certificate.good432` · line 1215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good432 : A211384Partial.verifiedRows A211384Certificate.tab 432
```

- `A211384Certificate.good456` · line 1216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good456 : A211384Partial.verifiedRows A211384Certificate.tab 456
```

- `A211384Certificate.good480` · line 1217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good480 : A211384Partial.verifiedRows A211384Certificate.tab 480
```

- `A211384Certificate.good504` · line 1218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good504 : A211384Partial.verifiedRows A211384Certificate.tab 504
```

- `A211384Certificate.good528` · line 1219 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good528 : A211384Partial.verifiedRows A211384Certificate.tab 528
```

- `A211384Certificate.good552` · line 1220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good552 : A211384Partial.verifiedRows A211384Certificate.tab 552
```

- `A211384Certificate.good576` · line 1221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good576 : A211384Partial.verifiedRows A211384Certificate.tab 576
```

- `A211384Certificate.good600` · line 1222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good600 : A211384Partial.verifiedRows A211384Certificate.tab 600
```

- `A211384Certificate.good624` · line 1223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good624 : A211384Partial.verifiedRows A211384Certificate.tab 624
```

- `A211384Certificate.good648` · line 1224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good648 : A211384Partial.verifiedRows A211384Certificate.tab 648
```

- `A211384Certificate.good672` · line 1225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good672 : A211384Partial.verifiedRows A211384Certificate.tab 672
```

- `A211384Certificate.good696` · line 1226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good696 : A211384Partial.verifiedRows A211384Certificate.tab 696
```

- `A211384Certificate.good720` · line 1227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good720 : A211384Partial.verifiedRows A211384Certificate.tab 720
```

- `A211384Certificate.good744` · line 1228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good744 : A211384Partial.verifiedRows A211384Certificate.tab 744
```

- `A211384Certificate.good768` · line 1229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good768 : A211384Partial.verifiedRows A211384Certificate.tab 768
```

- `A211384Certificate.good792` · line 1230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good792 : A211384Partial.verifiedRows A211384Certificate.tab 792
```

- `A211384Certificate.good816` · line 1231 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good816 : A211384Partial.verifiedRows A211384Certificate.tab 816
```

- `A211384Certificate.good840` · line 1232 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good840 : A211384Partial.verifiedRows A211384Certificate.tab 840
```

- `A211384Certificate.good864` · line 1233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good864 : A211384Partial.verifiedRows A211384Certificate.tab 864
```

- `A211384Certificate.good888` · line 1234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good888 : A211384Partial.verifiedRows A211384Certificate.tab 888
```

- `A211384Certificate.good912` · line 1235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good912 : A211384Partial.verifiedRows A211384Certificate.tab 912
```

- `A211384Certificate.good936` · line 1236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good936 : A211384Partial.verifiedRows A211384Certificate.tab 936
```

- `A211384Certificate.good960` · line 1237 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good960 : A211384Partial.verifiedRows A211384Certificate.tab 960
```

- `A211384Certificate.good984` · line 1238 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good984 : A211384Partial.verifiedRows A211384Certificate.tab 984
```

- `A211384Certificate.good1008` · line 1239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1008 : A211384Partial.verifiedRows A211384Certificate.tab 1008
```

- `A211384Certificate.good1032` · line 1240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1032 : A211384Partial.verifiedRows A211384Certificate.tab 1032
```

- `A211384Certificate.good1056` · line 1241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1056 : A211384Partial.verifiedRows A211384Certificate.tab 1056
```

- `A211384Certificate.good1080` · line 1242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1080 : A211384Partial.verifiedRows A211384Certificate.tab 1080
```

- `A211384Certificate.good1104` · line 1243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1104 : A211384Partial.verifiedRows A211384Certificate.tab 1104
```

- `A211384Certificate.good1128` · line 1244 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1128 : A211384Partial.verifiedRows A211384Certificate.tab 1128
```

- `A211384Certificate.good1152` · line 1245 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1152 : A211384Partial.verifiedRows A211384Certificate.tab 1152
```

- `A211384Certificate.good1176` · line 1246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1176 : A211384Partial.verifiedRows A211384Certificate.tab 1176
```

- `A211384Certificate.good1200` · line 1247 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1200 : A211384Partial.verifiedRows A211384Certificate.tab 1200
```

- `A211384Certificate.good1224` · line 1248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1224 : A211384Partial.verifiedRows A211384Certificate.tab 1224
```

- `A211384Certificate.good1248` · line 1249 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1248 : A211384Partial.verifiedRows A211384Certificate.tab 1248
```

- `A211384Certificate.good1272` · line 1250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1272 : A211384Partial.verifiedRows A211384Certificate.tab 1272
```

- `A211384Certificate.good1296` · line 1251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1296 : A211384Partial.verifiedRows A211384Certificate.tab 1296
```

- `A211384Certificate.good1320` · line 1252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1320 : A211384Partial.verifiedRows A211384Certificate.tab 1320
```

- `A211384Certificate.good1344` · line 1253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1344 : A211384Partial.verifiedRows A211384Certificate.tab 1344
```

- `A211384Certificate.good1368` · line 1254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1368 : A211384Partial.verifiedRows A211384Certificate.tab 1368
```

- `A211384Certificate.good1392` · line 1255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1392 : A211384Partial.verifiedRows A211384Certificate.tab 1392
```

- `A211384Certificate.good1416` · line 1256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1416 : A211384Partial.verifiedRows A211384Certificate.tab 1416
```

- `A211384Certificate.good1440` · line 1257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1440 : A211384Partial.verifiedRows A211384Certificate.tab 1440
```

- `A211384Certificate.good1464` · line 1258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1464 : A211384Partial.verifiedRows A211384Certificate.tab 1464
```

- `A211384Certificate.good1488` · line 1259 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1488 : A211384Partial.verifiedRows A211384Certificate.tab 1488
```

- `A211384Certificate.good1512` · line 1260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1512 : A211384Partial.verifiedRows A211384Certificate.tab 1512
```

- `A211384Certificate.good1536` · line 1261 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1536 : A211384Partial.verifiedRows A211384Certificate.tab 1536
```

- `A211384Certificate.good1560` · line 1262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1560 : A211384Partial.verifiedRows A211384Certificate.tab 1560
```

- `A211384Certificate.good1584` · line 1263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1584 : A211384Partial.verifiedRows A211384Certificate.tab 1584
```

- `A211384Certificate.good1608` · line 1264 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1608 : A211384Partial.verifiedRows A211384Certificate.tab 1608
```

- `A211384Certificate.good1632` · line 1265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1632 : A211384Partial.verifiedRows A211384Certificate.tab 1632
```

- `A211384Certificate.good1656` · line 1266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1656 : A211384Partial.verifiedRows A211384Certificate.tab 1656
```

- `A211384Certificate.good1680` · line 1267 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1680 : A211384Partial.verifiedRows A211384Certificate.tab 1680
```

- `A211384Certificate.good1704` · line 1268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1704 : A211384Partial.verifiedRows A211384Certificate.tab 1704
```

- `A211384Certificate.good1728` · line 1269 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1728 : A211384Partial.verifiedRows A211384Certificate.tab 1728
```

- `A211384Certificate.good1752` · line 1270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1752 : A211384Partial.verifiedRows A211384Certificate.tab 1752
```

- `A211384Certificate.good1776` · line 1271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1776 : A211384Partial.verifiedRows A211384Certificate.tab 1776
```

- `A211384Certificate.good1800` · line 1272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1800 : A211384Partial.verifiedRows A211384Certificate.tab 1800
```

- `A211384Certificate.good1824` · line 1273 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1824 : A211384Partial.verifiedRows A211384Certificate.tab 1824
```

- `A211384Certificate.good1848` · line 1274 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1848 : A211384Partial.verifiedRows A211384Certificate.tab 1848
```

- `A211384Certificate.good1872` · line 1275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1872 : A211384Partial.verifiedRows A211384Certificate.tab 1872
```

- `A211384Certificate.good1896` · line 1276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1896 : A211384Partial.verifiedRows A211384Certificate.tab 1896
```

- `A211384Certificate.good1920` · line 1277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1920 : A211384Partial.verifiedRows A211384Certificate.tab 1920
```

- `A211384Certificate.good1944` · line 1278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1944 : A211384Partial.verifiedRows A211384Certificate.tab 1944
```

- `A211384Certificate.good1968` · line 1279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1968 : A211384Partial.verifiedRows A211384Certificate.tab 1968
```

- `A211384Certificate.good1992` · line 1280 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good1992 : A211384Partial.verifiedRows A211384Certificate.tab 1992
```

- `A211384Certificate.good2016` · line 1281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2016 : A211384Partial.verifiedRows A211384Certificate.tab 2016
```

- `A211384Certificate.good2040` · line 1282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2040 : A211384Partial.verifiedRows A211384Certificate.tab 2040
```

- `A211384Certificate.good2064` · line 1283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2064 : A211384Partial.verifiedRows A211384Certificate.tab 2064
```

- `A211384Certificate.good2088` · line 1284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2088 : A211384Partial.verifiedRows A211384Certificate.tab 2088
```

- `A211384Certificate.good2112` · line 1285 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2112 : A211384Partial.verifiedRows A211384Certificate.tab 2112
```

- `A211384Certificate.good2136` · line 1286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2136 : A211384Partial.verifiedRows A211384Certificate.tab 2136
```

- `A211384Certificate.good2160` · line 1287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2160 : A211384Partial.verifiedRows A211384Certificate.tab 2160
```

- `A211384Certificate.good2184` · line 1288 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2184 : A211384Partial.verifiedRows A211384Certificate.tab 2184
```

- `A211384Certificate.good2208` · line 1289 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2208 : A211384Partial.verifiedRows A211384Certificate.tab 2208
```

- `A211384Certificate.good2232` · line 1290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2232 : A211384Partial.verifiedRows A211384Certificate.tab 2232
```

- `A211384Certificate.good2256` · line 1291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2256 : A211384Partial.verifiedRows A211384Certificate.tab 2256
```

- `A211384Certificate.good2280` · line 1292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2280 : A211384Partial.verifiedRows A211384Certificate.tab 2280
```

- `A211384Certificate.good2304` · line 1293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2304 : A211384Partial.verifiedRows A211384Certificate.tab 2304
```

- `A211384Certificate.good2328` · line 1294 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2328 : A211384Partial.verifiedRows A211384Certificate.tab 2328
```

- `A211384Certificate.good2352` · line 1295 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2352 : A211384Partial.verifiedRows A211384Certificate.tab 2352
```

- `A211384Certificate.good2376` · line 1296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2376 : A211384Partial.verifiedRows A211384Certificate.tab 2376
```

- `A211384Certificate.good2400` · line 1297 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2400 : A211384Partial.verifiedRows A211384Certificate.tab 2400
```

- `A211384Certificate.good2424` · line 1298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2424 : A211384Partial.verifiedRows A211384Certificate.tab 2424
```

- `A211384Certificate.good2448` · line 1299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2448 : A211384Partial.verifiedRows A211384Certificate.tab 2448
```

- `A211384Certificate.good2472` · line 1300 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2472 : A211384Partial.verifiedRows A211384Certificate.tab 2472
```

- `A211384Certificate.good2496` · line 1301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2496 : A211384Partial.verifiedRows A211384Certificate.tab 2496
```

- `A211384Certificate.good2520` · line 1302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2520 : A211384Partial.verifiedRows A211384Certificate.tab 2520
```

- `A211384Certificate.good2544` · line 1303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2544 : A211384Partial.verifiedRows A211384Certificate.tab 2544
```

- `A211384Certificate.good2568` · line 1304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2568 : A211384Partial.verifiedRows A211384Certificate.tab 2568
```

- `A211384Certificate.good2592` · line 1305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2592 : A211384Partial.verifiedRows A211384Certificate.tab 2592
```

- `A211384Certificate.good2616` · line 1306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2616 : A211384Partial.verifiedRows A211384Certificate.tab 2616
```

- `A211384Certificate.good2640` · line 1307 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2640 : A211384Partial.verifiedRows A211384Certificate.tab 2640
```

- `A211384Certificate.good2664` · line 1308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2664 : A211384Partial.verifiedRows A211384Certificate.tab 2664
```

- `A211384Certificate.good2688` · line 1309 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2688 : A211384Partial.verifiedRows A211384Certificate.tab 2688
```

- `A211384Certificate.good2712` · line 1310 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2712 : A211384Partial.verifiedRows A211384Certificate.tab 2712
```

- `A211384Certificate.good2736` · line 1311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2736 : A211384Partial.verifiedRows A211384Certificate.tab 2736
```

- `A211384Certificate.good2760` · line 1312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2760 : A211384Partial.verifiedRows A211384Certificate.tab 2760
```

- `A211384Certificate.good2784` · line 1313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2784 : A211384Partial.verifiedRows A211384Certificate.tab 2784
```

- `A211384Certificate.good2808` · line 1314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2808 : A211384Partial.verifiedRows A211384Certificate.tab 2808
```

- `A211384Certificate.good2832` · line 1315 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2832 : A211384Partial.verifiedRows A211384Certificate.tab 2832
```

- `A211384Certificate.good2856` · line 1316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2856 : A211384Partial.verifiedRows A211384Certificate.tab 2856
```

- `A211384Certificate.good2880` · line 1317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2880 : A211384Partial.verifiedRows A211384Certificate.tab 2880
```

- `A211384Certificate.good2904` · line 1318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2904 : A211384Partial.verifiedRows A211384Certificate.tab 2904
```

- `A211384Certificate.good2928` · line 1319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2928 : A211384Partial.verifiedRows A211384Certificate.tab 2928
```

- `A211384Certificate.good2952` · line 1320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2952 : A211384Partial.verifiedRows A211384Certificate.tab 2952
```

- `A211384Certificate.good2976` · line 1321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good2976 : A211384Partial.verifiedRows A211384Certificate.tab 2976
```

- `A211384Certificate.good3000` · line 1322 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3000 : A211384Partial.verifiedRows A211384Certificate.tab 3000
```

- `A211384Certificate.good3024` · line 1323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3024 : A211384Partial.verifiedRows A211384Certificate.tab 3024
```

- `A211384Certificate.good3048` · line 1324 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3048 : A211384Partial.verifiedRows A211384Certificate.tab 3048
```

- `A211384Certificate.good3072` · line 1325 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3072 : A211384Partial.verifiedRows A211384Certificate.tab 3072
```

- `A211384Certificate.good3096` · line 1326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3096 : A211384Partial.verifiedRows A211384Certificate.tab 3096
```

- `A211384Certificate.good3120` · line 1327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3120 : A211384Partial.verifiedRows A211384Certificate.tab 3120
```

- `A211384Certificate.good3144` · line 1328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3144 : A211384Partial.verifiedRows A211384Certificate.tab 3144
```

- `A211384Certificate.good3168` · line 1329 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3168 : A211384Partial.verifiedRows A211384Certificate.tab 3168
```

- `A211384Certificate.good3192` · line 1330 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3192 : A211384Partial.verifiedRows A211384Certificate.tab 3192
```

- `A211384Certificate.good3216` · line 1331 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3216 : A211384Partial.verifiedRows A211384Certificate.tab 3216
```

- `A211384Certificate.good3240` · line 1332 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3240 : A211384Partial.verifiedRows A211384Certificate.tab 3240
```

- `A211384Certificate.good3264` · line 1333 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3264 : A211384Partial.verifiedRows A211384Certificate.tab 3264
```

- `A211384Certificate.good3288` · line 1334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3288 : A211384Partial.verifiedRows A211384Certificate.tab 3288
```

- `A211384Certificate.good3312` · line 1335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3312 : A211384Partial.verifiedRows A211384Certificate.tab 3312
```

- `A211384Certificate.good3336` · line 1336 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3336 : A211384Partial.verifiedRows A211384Certificate.tab 3336
```

- `A211384Certificate.good3360` · line 1337 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3360 : A211384Partial.verifiedRows A211384Certificate.tab 3360
```

- `A211384Certificate.good3384` · line 1338 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3384 : A211384Partial.verifiedRows A211384Certificate.tab 3384
```

- `A211384Certificate.good3408` · line 1339 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3408 : A211384Partial.verifiedRows A211384Certificate.tab 3408
```

- `A211384Certificate.good3432` · line 1340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3432 : A211384Partial.verifiedRows A211384Certificate.tab 3432
```

- `A211384Certificate.good3456` · line 1341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3456 : A211384Partial.verifiedRows A211384Certificate.tab 3456
```

- `A211384Certificate.good3480` · line 1342 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3480 : A211384Partial.verifiedRows A211384Certificate.tab 3480
```

- `A211384Certificate.good3504` · line 1343 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3504 : A211384Partial.verifiedRows A211384Certificate.tab 3504
```

- `A211384Certificate.good3528` · line 1344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3528 : A211384Partial.verifiedRows A211384Certificate.tab 3528
```

- `A211384Certificate.good3552` · line 1345 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3552 : A211384Partial.verifiedRows A211384Certificate.tab 3552
```

- `A211384Certificate.good3576` · line 1346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3576 : A211384Partial.verifiedRows A211384Certificate.tab 3576
```

- `A211384Certificate.good3600` · line 1347 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3600 : A211384Partial.verifiedRows A211384Certificate.tab 3600
```

- `A211384Certificate.good3624` · line 1348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3624 : A211384Partial.verifiedRows A211384Certificate.tab 3624
```

- `A211384Certificate.good3648` · line 1349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3648 : A211384Partial.verifiedRows A211384Certificate.tab 3648
```

- `A211384Certificate.good3672` · line 1350 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3672 : A211384Partial.verifiedRows A211384Certificate.tab 3672
```

- `A211384Certificate.good3696` · line 1351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3696 : A211384Partial.verifiedRows A211384Certificate.tab 3696
```

- `A211384Certificate.good3720` · line 1352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3720 : A211384Partial.verifiedRows A211384Certificate.tab 3720
```

- `A211384Certificate.good3744` · line 1353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3744 : A211384Partial.verifiedRows A211384Certificate.tab 3744
```

- `A211384Certificate.good3768` · line 1354 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3768 : A211384Partial.verifiedRows A211384Certificate.tab 3768
```

- `A211384Certificate.good3792` · line 1355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3792 : A211384Partial.verifiedRows A211384Certificate.tab 3792
```

- `A211384Certificate.good3816` · line 1356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3816 : A211384Partial.verifiedRows A211384Certificate.tab 3816
```

- `A211384Certificate.good3840` · line 1357 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3840 : A211384Partial.verifiedRows A211384Certificate.tab 3840
```

- `A211384Certificate.good3864` · line 1358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3864 : A211384Partial.verifiedRows A211384Certificate.tab 3864
```

- `A211384Certificate.good3888` · line 1359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3888 : A211384Partial.verifiedRows A211384Certificate.tab 3888
```

- `A211384Certificate.good3912` · line 1360 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3912 : A211384Partial.verifiedRows A211384Certificate.tab 3912
```

- `A211384Certificate.good3936` · line 1361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3936 : A211384Partial.verifiedRows A211384Certificate.tab 3936
```

- `A211384Certificate.good3960` · line 1362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3960 : A211384Partial.verifiedRows A211384Certificate.tab 3960
```

- `A211384Certificate.good3984` · line 1363 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good3984 : A211384Partial.verifiedRows A211384Certificate.tab 3984
```

- `A211384Certificate.good4008` · line 1364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4008 : A211384Partial.verifiedRows A211384Certificate.tab 4008
```

- `A211384Certificate.good4032` · line 1365 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4032 : A211384Partial.verifiedRows A211384Certificate.tab 4032
```

- `A211384Certificate.good4056` · line 1366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4056 : A211384Partial.verifiedRows A211384Certificate.tab 4056
```

- `A211384Certificate.good4080` · line 1367 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4080 : A211384Partial.verifiedRows A211384Certificate.tab 4080
```

- `A211384Certificate.good4104` · line 1368 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4104 : A211384Partial.verifiedRows A211384Certificate.tab 4104
```

- `A211384Certificate.good4128` · line 1369 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4128 : A211384Partial.verifiedRows A211384Certificate.tab 4128
```

- `A211384Certificate.good4152` · line 1370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4152 : A211384Partial.verifiedRows A211384Certificate.tab 4152
```

- `A211384Certificate.good4176` · line 1371 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4176 : A211384Partial.verifiedRows A211384Certificate.tab 4176
```

- `A211384Certificate.good4200` · line 1372 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4200 : A211384Partial.verifiedRows A211384Certificate.tab 4200
```

- `A211384Certificate.good4224` · line 1373 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4224 : A211384Partial.verifiedRows A211384Certificate.tab 4224
```

- `A211384Certificate.good4248` · line 1374 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4248 : A211384Partial.verifiedRows A211384Certificate.tab 4248
```

- `A211384Certificate.good4272` · line 1375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4272 : A211384Partial.verifiedRows A211384Certificate.tab 4272
```

- `A211384Certificate.good4296` · line 1376 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4296 : A211384Partial.verifiedRows A211384Certificate.tab 4296
```

- `A211384Certificate.good4320` · line 1377 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4320 : A211384Partial.verifiedRows A211384Certificate.tab 4320
```

- `A211384Certificate.good4344` · line 1378 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4344 : A211384Partial.verifiedRows A211384Certificate.tab 4344
```

- `A211384Certificate.good4368` · line 1379 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4368 : A211384Partial.verifiedRows A211384Certificate.tab 4368
```

- `A211384Certificate.good4392` · line 1380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4392 : A211384Partial.verifiedRows A211384Certificate.tab 4392
```

- `A211384Certificate.good4416` · line 1381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4416 : A211384Partial.verifiedRows A211384Certificate.tab 4416
```

- `A211384Certificate.good4440` · line 1382 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4440 : A211384Partial.verifiedRows A211384Certificate.tab 4440
```

- `A211384Certificate.good4464` · line 1383 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4464 : A211384Partial.verifiedRows A211384Certificate.tab 4464
```

- `A211384Certificate.good4488` · line 1384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4488 : A211384Partial.verifiedRows A211384Certificate.tab 4488
```

- `A211384Certificate.good4512` · line 1385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4512 : A211384Partial.verifiedRows A211384Certificate.tab 4512
```

- `A211384Certificate.good4536` · line 1386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4536 : A211384Partial.verifiedRows A211384Certificate.tab 4536
```

- `A211384Certificate.good4560` · line 1387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4560 : A211384Partial.verifiedRows A211384Certificate.tab 4560
```

- `A211384Certificate.good4584` · line 1388 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4584 : A211384Partial.verifiedRows A211384Certificate.tab 4584
```

- `A211384Certificate.good4608` · line 1389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4608 : A211384Partial.verifiedRows A211384Certificate.tab 4608
```

- `A211384Certificate.good4632` · line 1390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4632 : A211384Partial.verifiedRows A211384Certificate.tab 4632
```

- `A211384Certificate.good4656` · line 1391 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4656 : A211384Partial.verifiedRows A211384Certificate.tab 4656
```

- `A211384Certificate.good4680` · line 1392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4680 : A211384Partial.verifiedRows A211384Certificate.tab 4680
```

- `A211384Certificate.good4704` · line 1393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4704 : A211384Partial.verifiedRows A211384Certificate.tab 4704
```

- `A211384Certificate.good4728` · line 1394 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4728 : A211384Partial.verifiedRows A211384Certificate.tab 4728
```

- `A211384Certificate.good4752` · line 1395 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4752 : A211384Partial.verifiedRows A211384Certificate.tab 4752
```

- `A211384Certificate.good4776` · line 1396 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4776 : A211384Partial.verifiedRows A211384Certificate.tab 4776
```

- `A211384Certificate.good4800` · line 1397 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4800 : A211384Partial.verifiedRows A211384Certificate.tab 4800
```

- `A211384Certificate.good4824` · line 1398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4824 : A211384Partial.verifiedRows A211384Certificate.tab 4824
```

- `A211384Certificate.good4848` · line 1399 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4848 : A211384Partial.verifiedRows A211384Certificate.tab 4848
```

- `A211384Certificate.good4872` · line 1400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4872 : A211384Partial.verifiedRows A211384Certificate.tab 4872
```

- `A211384Certificate.good4896` · line 1401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4896 : A211384Partial.verifiedRows A211384Certificate.tab 4896
```

- `A211384Certificate.good4920` · line 1402 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4920 : A211384Partial.verifiedRows A211384Certificate.tab 4920
```

- `A211384Certificate.good4944` · line 1403 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4944 : A211384Partial.verifiedRows A211384Certificate.tab 4944
```

- `A211384Certificate.good4968` · line 1404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4968 : A211384Partial.verifiedRows A211384Certificate.tab 4968
```

- `A211384Certificate.good4992` · line 1405 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good4992 : A211384Partial.verifiedRows A211384Certificate.tab 4992
```

- `A211384Certificate.good5016` · line 1406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5016 : A211384Partial.verifiedRows A211384Certificate.tab 5016
```

- `A211384Certificate.good5040` · line 1407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5040 : A211384Partial.verifiedRows A211384Certificate.tab 5040
```

- `A211384Certificate.good5064` · line 1408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5064 : A211384Partial.verifiedRows A211384Certificate.tab 5064
```

- `A211384Certificate.good5088` · line 1409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5088 : A211384Partial.verifiedRows A211384Certificate.tab 5088
```

- `A211384Certificate.good5112` · line 1410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5112 : A211384Partial.verifiedRows A211384Certificate.tab 5112
```

- `A211384Certificate.good5136` · line 1411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5136 : A211384Partial.verifiedRows A211384Certificate.tab 5136
```

- `A211384Certificate.good5160` · line 1412 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5160 : A211384Partial.verifiedRows A211384Certificate.tab 5160
```

- `A211384Certificate.good5184` · line 1413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5184 : A211384Partial.verifiedRows A211384Certificate.tab 5184
```

- `A211384Certificate.good5208` · line 1414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5208 : A211384Partial.verifiedRows A211384Certificate.tab 5208
```

- `A211384Certificate.good5232` · line 1415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5232 : A211384Partial.verifiedRows A211384Certificate.tab 5232
```

- `A211384Certificate.good5256` · line 1416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5256 : A211384Partial.verifiedRows A211384Certificate.tab 5256
```

- `A211384Certificate.good5280` · line 1417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5280 : A211384Partial.verifiedRows A211384Certificate.tab 5280
```

- `A211384Certificate.good5304` · line 1418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5304 : A211384Partial.verifiedRows A211384Certificate.tab 5304
```

- `A211384Certificate.good5328` · line 1419 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5328 : A211384Partial.verifiedRows A211384Certificate.tab 5328
```

- `A211384Certificate.good5352` · line 1420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5352 : A211384Partial.verifiedRows A211384Certificate.tab 5352
```

- `A211384Certificate.good5376` · line 1421 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5376 : A211384Partial.verifiedRows A211384Certificate.tab 5376
```

- `A211384Certificate.good5400` · line 1422 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5400 : A211384Partial.verifiedRows A211384Certificate.tab 5400
```

- `A211384Certificate.good5424` · line 1423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5424 : A211384Partial.verifiedRows A211384Certificate.tab 5424
```

- `A211384Certificate.good5448` · line 1424 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5448 : A211384Partial.verifiedRows A211384Certificate.tab 5448
```

- `A211384Certificate.good5472` · line 1425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5472 : A211384Partial.verifiedRows A211384Certificate.tab 5472
```

- `A211384Certificate.good5496` · line 1426 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5496 : A211384Partial.verifiedRows A211384Certificate.tab 5496
```

- `A211384Certificate.good5520` · line 1427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5520 : A211384Partial.verifiedRows A211384Certificate.tab 5520
```

- `A211384Certificate.good5544` · line 1428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5544 : A211384Partial.verifiedRows A211384Certificate.tab 5544
```

- `A211384Certificate.good5568` · line 1429 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5568 : A211384Partial.verifiedRows A211384Certificate.tab 5568
```

- `A211384Certificate.good5592` · line 1430 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5592 : A211384Partial.verifiedRows A211384Certificate.tab 5592
```

- `A211384Certificate.good5616` · line 1431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5616 : A211384Partial.verifiedRows A211384Certificate.tab 5616
```

- `A211384Certificate.good5640` · line 1432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5640 : A211384Partial.verifiedRows A211384Certificate.tab 5640
```

- `A211384Certificate.good5664` · line 1433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5664 : A211384Partial.verifiedRows A211384Certificate.tab 5664
```

- `A211384Certificate.good5688` · line 1434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5688 : A211384Partial.verifiedRows A211384Certificate.tab 5688
```

- `A211384Certificate.good5712` · line 1435 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5712 : A211384Partial.verifiedRows A211384Certificate.tab 5712
```

- `A211384Certificate.good5736` · line 1436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5736 : A211384Partial.verifiedRows A211384Certificate.tab 5736
```

- `A211384Certificate.good5760` · line 1437 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5760 : A211384Partial.verifiedRows A211384Certificate.tab 5760
```

- `A211384Certificate.good5784` · line 1438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5784 : A211384Partial.verifiedRows A211384Certificate.tab 5784
```

- `A211384Certificate.good5808` · line 1439 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5808 : A211384Partial.verifiedRows A211384Certificate.tab 5808
```

- `A211384Certificate.good5832` · line 1440 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5832 : A211384Partial.verifiedRows A211384Certificate.tab 5832
```

- `A211384Certificate.good5856` · line 1441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5856 : A211384Partial.verifiedRows A211384Certificate.tab 5856
```

- `A211384Certificate.good5880` · line 1442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5880 : A211384Partial.verifiedRows A211384Certificate.tab 5880
```

- `A211384Certificate.good5904` · line 1443 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5904 : A211384Partial.verifiedRows A211384Certificate.tab 5904
```

- `A211384Certificate.good5928` · line 1444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5928 : A211384Partial.verifiedRows A211384Certificate.tab 5928
```

- `A211384Certificate.good5952` · line 1445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5952 : A211384Partial.verifiedRows A211384Certificate.tab 5952
```

- `A211384Certificate.good5976` · line 1446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good5976 : A211384Partial.verifiedRows A211384Certificate.tab 5976
```

- `A211384Certificate.good6000` · line 1447 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6000 : A211384Partial.verifiedRows A211384Certificate.tab 6000
```

- `A211384Certificate.good6024` · line 1448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6024 : A211384Partial.verifiedRows A211384Certificate.tab 6024
```

- `A211384Certificate.good6048` · line 1449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6048 : A211384Partial.verifiedRows A211384Certificate.tab 6048
```

- `A211384Certificate.good6072` · line 1450 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6072 : A211384Partial.verifiedRows A211384Certificate.tab 6072
```

- `A211384Certificate.good6096` · line 1451 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6096 : A211384Partial.verifiedRows A211384Certificate.tab 6096
```

- `A211384Certificate.good6120` · line 1452 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6120 : A211384Partial.verifiedRows A211384Certificate.tab 6120
```

- `A211384Certificate.good6144` · line 1453 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6144 : A211384Partial.verifiedRows A211384Certificate.tab 6144
```

- `A211384Certificate.good6168` · line 1454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6168 : A211384Partial.verifiedRows A211384Certificate.tab 6168
```

- `A211384Certificate.good6192` · line 1455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6192 : A211384Partial.verifiedRows A211384Certificate.tab 6192
```

- `A211384Certificate.good6216` · line 1456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6216 : A211384Partial.verifiedRows A211384Certificate.tab 6216
```

- `A211384Certificate.good6240` · line 1457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6240 : A211384Partial.verifiedRows A211384Certificate.tab 6240
```

- `A211384Certificate.good6264` · line 1458 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6264 : A211384Partial.verifiedRows A211384Certificate.tab 6264
```

- `A211384Certificate.good6288` · line 1459 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6288 : A211384Partial.verifiedRows A211384Certificate.tab 6288
```

- `A211384Certificate.good6312` · line 1460 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6312 : A211384Partial.verifiedRows A211384Certificate.tab 6312
```

- `A211384Certificate.good6336` · line 1461 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6336 : A211384Partial.verifiedRows A211384Certificate.tab 6336
```

- `A211384Certificate.good6360` · line 1462 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6360 : A211384Partial.verifiedRows A211384Certificate.tab 6360
```

- `A211384Certificate.good6384` · line 1463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6384 : A211384Partial.verifiedRows A211384Certificate.tab 6384
```

- `A211384Certificate.good6408` · line 1464 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6408 : A211384Partial.verifiedRows A211384Certificate.tab 6408
```

- `A211384Certificate.good6432` · line 1465 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6432 : A211384Partial.verifiedRows A211384Certificate.tab 6432
```

- `A211384Certificate.good6456` · line 1466 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6456 : A211384Partial.verifiedRows A211384Certificate.tab 6456
```

- `A211384Certificate.good6480` · line 1467 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6480 : A211384Partial.verifiedRows A211384Certificate.tab 6480
```

- `A211384Certificate.good6504` · line 1468 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6504 : A211384Partial.verifiedRows A211384Certificate.tab 6504
```

- `A211384Certificate.good6528` · line 1469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6528 : A211384Partial.verifiedRows A211384Certificate.tab 6528
```

- `A211384Certificate.good6552` · line 1470 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6552 : A211384Partial.verifiedRows A211384Certificate.tab 6552
```

- `A211384Certificate.good6576` · line 1471 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6576 : A211384Partial.verifiedRows A211384Certificate.tab 6576
```

- `A211384Certificate.good6600` · line 1472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6600 : A211384Partial.verifiedRows A211384Certificate.tab 6600
```

- `A211384Certificate.good6624` · line 1473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6624 : A211384Partial.verifiedRows A211384Certificate.tab 6624
```

- `A211384Certificate.good6648` · line 1474 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6648 : A211384Partial.verifiedRows A211384Certificate.tab 6648
```

- `A211384Certificate.good6672` · line 1475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6672 : A211384Partial.verifiedRows A211384Certificate.tab 6672
```

- `A211384Certificate.good6696` · line 1476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6696 : A211384Partial.verifiedRows A211384Certificate.tab 6696
```

- `A211384Certificate.good6720` · line 1477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6720 : A211384Partial.verifiedRows A211384Certificate.tab 6720
```

- `A211384Certificate.good6744` · line 1478 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6744 : A211384Partial.verifiedRows A211384Certificate.tab 6744
```

- `A211384Certificate.good6768` · line 1479 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6768 : A211384Partial.verifiedRows A211384Certificate.tab 6768
```

- `A211384Certificate.good6792` · line 1480 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6792 : A211384Partial.verifiedRows A211384Certificate.tab 6792
```

- `A211384Certificate.good6816` · line 1481 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6816 : A211384Partial.verifiedRows A211384Certificate.tab 6816
```

- `A211384Certificate.good6840` · line 1482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6840 : A211384Partial.verifiedRows A211384Certificate.tab 6840
```

- `A211384Certificate.good6864` · line 1483 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6864 : A211384Partial.verifiedRows A211384Certificate.tab 6864
```

- `A211384Certificate.good6888` · line 1484 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6888 : A211384Partial.verifiedRows A211384Certificate.tab 6888
```

- `A211384Certificate.good6912` · line 1485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6912 : A211384Partial.verifiedRows A211384Certificate.tab 6912
```

- `A211384Certificate.good6936` · line 1486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6936 : A211384Partial.verifiedRows A211384Certificate.tab 6936
```

- `A211384Certificate.good6960` · line 1487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6960 : A211384Partial.verifiedRows A211384Certificate.tab 6960
```

- `A211384Certificate.good6984` · line 1488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good6984 : A211384Partial.verifiedRows A211384Certificate.tab 6984
```

- `A211384Certificate.good7008` · line 1489 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7008 : A211384Partial.verifiedRows A211384Certificate.tab 7008
```

- `A211384Certificate.good7032` · line 1490 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7032 : A211384Partial.verifiedRows A211384Certificate.tab 7032
```

- `A211384Certificate.good7056` · line 1491 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7056 : A211384Partial.verifiedRows A211384Certificate.tab 7056
```

- `A211384Certificate.good7080` · line 1492 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7080 : A211384Partial.verifiedRows A211384Certificate.tab 7080
```

- `A211384Certificate.good7104` · line 1493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7104 : A211384Partial.verifiedRows A211384Certificate.tab 7104
```

- `A211384Certificate.good7128` · line 1494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7128 : A211384Partial.verifiedRows A211384Certificate.tab 7128
```

- `A211384Certificate.good7152` · line 1495 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7152 : A211384Partial.verifiedRows A211384Certificate.tab 7152
```

- `A211384Certificate.good7176` · line 1496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7176 : A211384Partial.verifiedRows A211384Certificate.tab 7176
```

- `A211384Certificate.good7200` · line 1497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7200 : A211384Partial.verifiedRows A211384Certificate.tab 7200
```

- `A211384Certificate.good7224` · line 1498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7224 : A211384Partial.verifiedRows A211384Certificate.tab 7224
```

- `A211384Certificate.good7248` · line 1499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7248 : A211384Partial.verifiedRows A211384Certificate.tab 7248
```

- `A211384Certificate.good7272` · line 1500 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7272 : A211384Partial.verifiedRows A211384Certificate.tab 7272
```

- `A211384Certificate.good7296` · line 1501 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7296 : A211384Partial.verifiedRows A211384Certificate.tab 7296
```

- `A211384Certificate.good7320` · line 1502 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7320 : A211384Partial.verifiedRows A211384Certificate.tab 7320
```

- `A211384Certificate.good7344` · line 1503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7344 : A211384Partial.verifiedRows A211384Certificate.tab 7344
```

- `A211384Certificate.good7368` · line 1504 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7368 : A211384Partial.verifiedRows A211384Certificate.tab 7368
```

- `A211384Certificate.good7392` · line 1505 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7392 : A211384Partial.verifiedRows A211384Certificate.tab 7392
```

- `A211384Certificate.good7416` · line 1506 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7416 : A211384Partial.verifiedRows A211384Certificate.tab 7416
```

- `A211384Certificate.good7440` · line 1507 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7440 : A211384Partial.verifiedRows A211384Certificate.tab 7440
```

- `A211384Certificate.good7464` · line 1508 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7464 : A211384Partial.verifiedRows A211384Certificate.tab 7464
```

- `A211384Certificate.good7488` · line 1509 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7488 : A211384Partial.verifiedRows A211384Certificate.tab 7488
```

- `A211384Certificate.good7512` · line 1510 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7512 : A211384Partial.verifiedRows A211384Certificate.tab 7512
```

- `A211384Certificate.good7536` · line 1511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7536 : A211384Partial.verifiedRows A211384Certificate.tab 7536
```

- `A211384Certificate.good7560` · line 1512 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7560 : A211384Partial.verifiedRows A211384Certificate.tab 7560
```

- `A211384Certificate.good7584` · line 1513 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7584 : A211384Partial.verifiedRows A211384Certificate.tab 7584
```

- `A211384Certificate.good7608` · line 1514 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7608 : A211384Partial.verifiedRows A211384Certificate.tab 7608
```

- `A211384Certificate.good7632` · line 1515 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7632 : A211384Partial.verifiedRows A211384Certificate.tab 7632
```

- `A211384Certificate.good7656` · line 1516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7656 : A211384Partial.verifiedRows A211384Certificate.tab 7656
```

- `A211384Certificate.good7680` · line 1517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7680 : A211384Partial.verifiedRows A211384Certificate.tab 7680
```

- `A211384Certificate.good7704` · line 1518 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7704 : A211384Partial.verifiedRows A211384Certificate.tab 7704
```

- `A211384Certificate.good7728` · line 1519 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7728 : A211384Partial.verifiedRows A211384Certificate.tab 7728
```

- `A211384Certificate.good7752` · line 1520 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7752 : A211384Partial.verifiedRows A211384Certificate.tab 7752
```

- `A211384Certificate.good7776` · line 1521 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7776 : A211384Partial.verifiedRows A211384Certificate.tab 7776
```

- `A211384Certificate.good7800` · line 1522 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7800 : A211384Partial.verifiedRows A211384Certificate.tab 7800
```

- `A211384Certificate.good7824` · line 1523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7824 : A211384Partial.verifiedRows A211384Certificate.tab 7824
```

- `A211384Certificate.good7848` · line 1524 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7848 : A211384Partial.verifiedRows A211384Certificate.tab 7848
```

- `A211384Certificate.good7872` · line 1525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7872 : A211384Partial.verifiedRows A211384Certificate.tab 7872
```

- `A211384Certificate.good7896` · line 1526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7896 : A211384Partial.verifiedRows A211384Certificate.tab 7896
```

- `A211384Certificate.good7920` · line 1527 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7920 : A211384Partial.verifiedRows A211384Certificate.tab 7920
```

- `A211384Certificate.good7944` · line 1528 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7944 : A211384Partial.verifiedRows A211384Certificate.tab 7944
```

- `A211384Certificate.good7968` · line 1529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7968 : A211384Partial.verifiedRows A211384Certificate.tab 7968
```

- `A211384Certificate.good7992` · line 1530 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good7992 : A211384Partial.verifiedRows A211384Certificate.tab 7992
```

- `A211384Certificate.good8016` · line 1531 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8016 : A211384Partial.verifiedRows A211384Certificate.tab 8016
```

- `A211384Certificate.good8040` · line 1532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8040 : A211384Partial.verifiedRows A211384Certificate.tab 8040
```

- `A211384Certificate.good8064` · line 1533 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8064 : A211384Partial.verifiedRows A211384Certificate.tab 8064
```

- `A211384Certificate.good8088` · line 1534 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8088 : A211384Partial.verifiedRows A211384Certificate.tab 8088
```

- `A211384Certificate.good8112` · line 1535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8112 : A211384Partial.verifiedRows A211384Certificate.tab 8112
```

- `A211384Certificate.good8136` · line 1536 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8136 : A211384Partial.verifiedRows A211384Certificate.tab 8136
```

- `A211384Certificate.good8160` · line 1537 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8160 : A211384Partial.verifiedRows A211384Certificate.tab 8160
```

- `A211384Certificate.good8184` · line 1538 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8184 : A211384Partial.verifiedRows A211384Certificate.tab 8184
```

- `A211384Certificate.good8208` · line 1539 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8208 : A211384Partial.verifiedRows A211384Certificate.tab 8208
```

- `A211384Certificate.good8232` · line 1540 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8232 : A211384Partial.verifiedRows A211384Certificate.tab 8232
```

- `A211384Certificate.good8256` · line 1541 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8256 : A211384Partial.verifiedRows A211384Certificate.tab 8256
```

- `A211384Certificate.good8280` · line 1542 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8280 : A211384Partial.verifiedRows A211384Certificate.tab 8280
```

- `A211384Certificate.good8304` · line 1543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8304 : A211384Partial.verifiedRows A211384Certificate.tab 8304
```

- `A211384Certificate.good8328` · line 1544 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8328 : A211384Partial.verifiedRows A211384Certificate.tab 8328
```

- `A211384Certificate.good8352` · line 1545 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8352 : A211384Partial.verifiedRows A211384Certificate.tab 8352
```

- `A211384Certificate.good8376` · line 1546 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8376 : A211384Partial.verifiedRows A211384Certificate.tab 8376
```

- `A211384Certificate.good8400` · line 1547 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8400 : A211384Partial.verifiedRows A211384Certificate.tab 8400
```

- `A211384Certificate.good8424` · line 1548 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8424 : A211384Partial.verifiedRows A211384Certificate.tab 8424
```

- `A211384Certificate.good8448` · line 1549 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8448 : A211384Partial.verifiedRows A211384Certificate.tab 8448
```

- `A211384Certificate.good8472` · line 1550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8472 : A211384Partial.verifiedRows A211384Certificate.tab 8472
```

- `A211384Certificate.good8496` · line 1551 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8496 : A211384Partial.verifiedRows A211384Certificate.tab 8496
```

- `A211384Certificate.good8520` · line 1552 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8520 : A211384Partial.verifiedRows A211384Certificate.tab 8520
```

- `A211384Certificate.good8544` · line 1553 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8544 : A211384Partial.verifiedRows A211384Certificate.tab 8544
```

- `A211384Certificate.good8568` · line 1554 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8568 : A211384Partial.verifiedRows A211384Certificate.tab 8568
```

- `A211384Certificate.good8592` · line 1555 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8592 : A211384Partial.verifiedRows A211384Certificate.tab 8592
```

- `A211384Certificate.good8616` · line 1556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8616 : A211384Partial.verifiedRows A211384Certificate.tab 8616
```

- `A211384Certificate.good8640` · line 1557 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8640 : A211384Partial.verifiedRows A211384Certificate.tab 8640
```

- `A211384Certificate.good8664` · line 1558 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8664 : A211384Partial.verifiedRows A211384Certificate.tab 8664
```

- `A211384Certificate.good8688` · line 1559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8688 : A211384Partial.verifiedRows A211384Certificate.tab 8688
```

- `A211384Certificate.good8712` · line 1560 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8712 : A211384Partial.verifiedRows A211384Certificate.tab 8712
```

- `A211384Certificate.good8736` · line 1561 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8736 : A211384Partial.verifiedRows A211384Certificate.tab 8736
```

- `A211384Certificate.good8760` · line 1562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8760 : A211384Partial.verifiedRows A211384Certificate.tab 8760
```

- `A211384Certificate.good8784` · line 1563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8784 : A211384Partial.verifiedRows A211384Certificate.tab 8784
```

- `A211384Certificate.good8808` · line 1564 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8808 : A211384Partial.verifiedRows A211384Certificate.tab 8808
```

- `A211384Certificate.good8832` · line 1565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8832 : A211384Partial.verifiedRows A211384Certificate.tab 8832
```

- `A211384Certificate.good8856` · line 1566 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8856 : A211384Partial.verifiedRows A211384Certificate.tab 8856
```

- `A211384Certificate.good8880` · line 1567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8880 : A211384Partial.verifiedRows A211384Certificate.tab 8880
```

- `A211384Certificate.good8904` · line 1568 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8904 : A211384Partial.verifiedRows A211384Certificate.tab 8904
```

- `A211384Certificate.good8928` · line 1569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8928 : A211384Partial.verifiedRows A211384Certificate.tab 8928
```

- `A211384Certificate.good8952` · line 1570 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8952 : A211384Partial.verifiedRows A211384Certificate.tab 8952
```

- `A211384Certificate.good8976` · line 1571 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good8976 : A211384Partial.verifiedRows A211384Certificate.tab 8976
```

- `A211384Certificate.good9000` · line 1572 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9000 : A211384Partial.verifiedRows A211384Certificate.tab 9000
```

- `A211384Certificate.good9024` · line 1573 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9024 : A211384Partial.verifiedRows A211384Certificate.tab 9024
```

- `A211384Certificate.good9048` · line 1574 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9048 : A211384Partial.verifiedRows A211384Certificate.tab 9048
```

- `A211384Certificate.good9072` · line 1575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9072 : A211384Partial.verifiedRows A211384Certificate.tab 9072
```

- `A211384Certificate.good9096` · line 1576 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9096 : A211384Partial.verifiedRows A211384Certificate.tab 9096
```

- `A211384Certificate.good9120` · line 1577 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9120 : A211384Partial.verifiedRows A211384Certificate.tab 9120
```

- `A211384Certificate.good9144` · line 1578 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9144 : A211384Partial.verifiedRows A211384Certificate.tab 9144
```

- `A211384Certificate.good9168` · line 1579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9168 : A211384Partial.verifiedRows A211384Certificate.tab 9168
```

- `A211384Certificate.good9192` · line 1580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9192 : A211384Partial.verifiedRows A211384Certificate.tab 9192
```

- `A211384Certificate.good9216` · line 1581 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9216 : A211384Partial.verifiedRows A211384Certificate.tab 9216
```

- `A211384Certificate.good9240` · line 1582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9240 : A211384Partial.verifiedRows A211384Certificate.tab 9240
```

- `A211384Certificate.good9264` · line 1583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9264 : A211384Partial.verifiedRows A211384Certificate.tab 9264
```

- `A211384Certificate.good9288` · line 1584 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9288 : A211384Partial.verifiedRows A211384Certificate.tab 9288
```

- `A211384Certificate.good9312` · line 1585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9312 : A211384Partial.verifiedRows A211384Certificate.tab 9312
```

- `A211384Certificate.good9336` · line 1586 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9336 : A211384Partial.verifiedRows A211384Certificate.tab 9336
```

- `A211384Certificate.good9360` · line 1587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9360 : A211384Partial.verifiedRows A211384Certificate.tab 9360
```

- `A211384Certificate.good9384` · line 1588 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9384 : A211384Partial.verifiedRows A211384Certificate.tab 9384
```

- `A211384Certificate.good9408` · line 1589 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9408 : A211384Partial.verifiedRows A211384Certificate.tab 9408
```

- `A211384Certificate.good9432` · line 1590 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9432 : A211384Partial.verifiedRows A211384Certificate.tab 9432
```

- `A211384Certificate.good9456` · line 1591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9456 : A211384Partial.verifiedRows A211384Certificate.tab 9456
```

- `A211384Certificate.good9480` · line 1592 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9480 : A211384Partial.verifiedRows A211384Certificate.tab 9480
```

- `A211384Certificate.good9504` · line 1593 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9504 : A211384Partial.verifiedRows A211384Certificate.tab 9504
```

- `A211384Certificate.good9528` · line 1594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9528 : A211384Partial.verifiedRows A211384Certificate.tab 9528
```

- `A211384Certificate.good9552` · line 1595 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9552 : A211384Partial.verifiedRows A211384Certificate.tab 9552
```

- `A211384Certificate.good9576` · line 1596 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9576 : A211384Partial.verifiedRows A211384Certificate.tab 9576
```

- `A211384Certificate.good9600` · line 1597 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9600 : A211384Partial.verifiedRows A211384Certificate.tab 9600
```

- `A211384Certificate.good9624` · line 1598 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9624 : A211384Partial.verifiedRows A211384Certificate.tab 9624
```

- `A211384Certificate.good9648` · line 1599 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9648 : A211384Partial.verifiedRows A211384Certificate.tab 9648
```

- `A211384Certificate.good9672` · line 1600 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9672 : A211384Partial.verifiedRows A211384Certificate.tab 9672
```

- `A211384Certificate.good9696` · line 1601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9696 : A211384Partial.verifiedRows A211384Certificate.tab 9696
```

- `A211384Certificate.good9720` · line 1602 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9720 : A211384Partial.verifiedRows A211384Certificate.tab 9720
```

- `A211384Certificate.good9744` · line 1603 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9744 : A211384Partial.verifiedRows A211384Certificate.tab 9744
```

- `A211384Certificate.good9768` · line 1604 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9768 : A211384Partial.verifiedRows A211384Certificate.tab 9768
```

- `A211384Certificate.good9792` · line 1605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9792 : A211384Partial.verifiedRows A211384Certificate.tab 9792
```

- `A211384Certificate.good9816` · line 1606 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9816 : A211384Partial.verifiedRows A211384Certificate.tab 9816
```

- `A211384Certificate.good9840` · line 1607 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9840 : A211384Partial.verifiedRows A211384Certificate.tab 9840
```

- `A211384Certificate.good9864` · line 1608 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9864 : A211384Partial.verifiedRows A211384Certificate.tab 9864
```

- `A211384Certificate.good9888` · line 1609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9888 : A211384Partial.verifiedRows A211384Certificate.tab 9888
```

- `A211384Certificate.good9912` · line 1610 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9912 : A211384Partial.verifiedRows A211384Certificate.tab 9912
```

- `A211384Certificate.good9936` · line 1611 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9936 : A211384Partial.verifiedRows A211384Certificate.tab 9936
```

- `A211384Certificate.good9960` · line 1612 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9960 : A211384Partial.verifiedRows A211384Certificate.tab 9960
```

- `A211384Certificate.good9984` · line 1613 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good9984 : A211384Partial.verifiedRows A211384Certificate.tab 9984
```

- `A211384Certificate.good10008` · line 1614 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10008 : A211384Partial.verifiedRows A211384Certificate.tab 10008
```

- `A211384Certificate.good10032` · line 1615 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10032 : A211384Partial.verifiedRows A211384Certificate.tab 10032
```

- `A211384Certificate.good10056` · line 1616 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10056 : A211384Partial.verifiedRows A211384Certificate.tab 10056
```

- `A211384Certificate.good10080` · line 1617 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10080 : A211384Partial.verifiedRows A211384Certificate.tab 10080
```

- `A211384Certificate.good10104` · line 1618 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10104 : A211384Partial.verifiedRows A211384Certificate.tab 10104
```

- `A211384Certificate.good10128` · line 1619 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10128 : A211384Partial.verifiedRows A211384Certificate.tab 10128
```

- `A211384Certificate.good10152` · line 1620 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10152 : A211384Partial.verifiedRows A211384Certificate.tab 10152
```

- `A211384Certificate.good10176` · line 1621 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10176 : A211384Partial.verifiedRows A211384Certificate.tab 10176
```

- `A211384Certificate.good10200` · line 1622 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10200 : A211384Partial.verifiedRows A211384Certificate.tab 10200
```

- `A211384Certificate.good10224` · line 1623 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10224 : A211384Partial.verifiedRows A211384Certificate.tab 10224
```

- `A211384Certificate.good10248` · line 1624 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10248 : A211384Partial.verifiedRows A211384Certificate.tab 10248
```

- `A211384Certificate.good10272` · line 1625 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10272 : A211384Partial.verifiedRows A211384Certificate.tab 10272
```

- `A211384Certificate.good10296` · line 1626 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10296 : A211384Partial.verifiedRows A211384Certificate.tab 10296
```

- `A211384Certificate.good10320` · line 1627 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10320 : A211384Partial.verifiedRows A211384Certificate.tab 10320
```

- `A211384Certificate.good10344` · line 1628 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10344 : A211384Partial.verifiedRows A211384Certificate.tab 10344
```

- `A211384Certificate.good10368` · line 1629 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10368 : A211384Partial.verifiedRows A211384Certificate.tab 10368
```

- `A211384Certificate.good10392` · line 1630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10392 : A211384Partial.verifiedRows A211384Certificate.tab 10392
```

- `A211384Certificate.good10416` · line 1631 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10416 : A211384Partial.verifiedRows A211384Certificate.tab 10416
```

- `A211384Certificate.good10440` · line 1632 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10440 : A211384Partial.verifiedRows A211384Certificate.tab 10440
```

- `A211384Certificate.good10464` · line 1633 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10464 : A211384Partial.verifiedRows A211384Certificate.tab 10464
```

- `A211384Certificate.good10488` · line 1634 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10488 : A211384Partial.verifiedRows A211384Certificate.tab 10488
```

- `A211384Certificate.good10512` · line 1635 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10512 : A211384Partial.verifiedRows A211384Certificate.tab 10512
```

- `A211384Certificate.good10536` · line 1636 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10536 : A211384Partial.verifiedRows A211384Certificate.tab 10536
```

- `A211384Certificate.good10560` · line 1637 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10560 : A211384Partial.verifiedRows A211384Certificate.tab 10560
```

- `A211384Certificate.good10584` · line 1638 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10584 : A211384Partial.verifiedRows A211384Certificate.tab 10584
```

- `A211384Certificate.good10608` · line 1639 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10608 : A211384Partial.verifiedRows A211384Certificate.tab 10608
```

- `A211384Certificate.good10632` · line 1640 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10632 : A211384Partial.verifiedRows A211384Certificate.tab 10632
```

- `A211384Certificate.good10656` · line 1641 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10656 : A211384Partial.verifiedRows A211384Certificate.tab 10656
```

- `A211384Certificate.good10680` · line 1642 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10680 : A211384Partial.verifiedRows A211384Certificate.tab 10680
```

- `A211384Certificate.good10704` · line 1643 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10704 : A211384Partial.verifiedRows A211384Certificate.tab 10704
```

- `A211384Certificate.good10728` · line 1644 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10728 : A211384Partial.verifiedRows A211384Certificate.tab 10728
```

- `A211384Certificate.good10752` · line 1645 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10752 : A211384Partial.verifiedRows A211384Certificate.tab 10752
```

- `A211384Certificate.good10776` · line 1646 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10776 : A211384Partial.verifiedRows A211384Certificate.tab 10776
```

- `A211384Certificate.good10800` · line 1647 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10800 : A211384Partial.verifiedRows A211384Certificate.tab 10800
```

- `A211384Certificate.good10824` · line 1648 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10824 : A211384Partial.verifiedRows A211384Certificate.tab 10824
```

- `A211384Certificate.good10848` · line 1649 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10848 : A211384Partial.verifiedRows A211384Certificate.tab 10848
```

- `A211384Certificate.good10872` · line 1650 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10872 : A211384Partial.verifiedRows A211384Certificate.tab 10872
```

- `A211384Certificate.good10896` · line 1651 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10896 : A211384Partial.verifiedRows A211384Certificate.tab 10896
```

- `A211384Certificate.good10920` · line 1652 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10920 : A211384Partial.verifiedRows A211384Certificate.tab 10920
```

- `A211384Certificate.good10944` · line 1653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10944 : A211384Partial.verifiedRows A211384Certificate.tab 10944
```

- `A211384Certificate.good10968` · line 1654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10968 : A211384Partial.verifiedRows A211384Certificate.tab 10968
```

- `A211384Certificate.good10992` · line 1655 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good10992 : A211384Partial.verifiedRows A211384Certificate.tab 10992
```

- `A211384Certificate.good11016` · line 1656 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11016 : A211384Partial.verifiedRows A211384Certificate.tab 11016
```

- `A211384Certificate.good11040` · line 1657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11040 : A211384Partial.verifiedRows A211384Certificate.tab 11040
```

- `A211384Certificate.good11064` · line 1658 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11064 : A211384Partial.verifiedRows A211384Certificate.tab 11064
```

- `A211384Certificate.good11088` · line 1659 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11088 : A211384Partial.verifiedRows A211384Certificate.tab 11088
```

- `A211384Certificate.good11112` · line 1660 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11112 : A211384Partial.verifiedRows A211384Certificate.tab 11112
```

- `A211384Certificate.good11136` · line 1661 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11136 : A211384Partial.verifiedRows A211384Certificate.tab 11136
```

- `A211384Certificate.good11160` · line 1662 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11160 : A211384Partial.verifiedRows A211384Certificate.tab 11160
```

- `A211384Certificate.good11184` · line 1663 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11184 : A211384Partial.verifiedRows A211384Certificate.tab 11184
```

- `A211384Certificate.good11208` · line 1664 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11208 : A211384Partial.verifiedRows A211384Certificate.tab 11208
```

- `A211384Certificate.good11232` · line 1665 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11232 : A211384Partial.verifiedRows A211384Certificate.tab 11232
```

- `A211384Certificate.good11256` · line 1666 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11256 : A211384Partial.verifiedRows A211384Certificate.tab 11256
```

- `A211384Certificate.good11280` · line 1667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11280 : A211384Partial.verifiedRows A211384Certificate.tab 11280
```

- `A211384Certificate.good11304` · line 1668 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11304 : A211384Partial.verifiedRows A211384Certificate.tab 11304
```

- `A211384Certificate.good11328` · line 1669 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11328 : A211384Partial.verifiedRows A211384Certificate.tab 11328
```

- `A211384Certificate.good11352` · line 1670 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11352 : A211384Partial.verifiedRows A211384Certificate.tab 11352
```

- `A211384Certificate.good11376` · line 1671 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11376 : A211384Partial.verifiedRows A211384Certificate.tab 11376
```

- `A211384Certificate.good11400` · line 1672 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11400 : A211384Partial.verifiedRows A211384Certificate.tab 11400
```

- `A211384Certificate.good11424` · line 1673 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11424 : A211384Partial.verifiedRows A211384Certificate.tab 11424
```

- `A211384Certificate.good11448` · line 1674 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11448 : A211384Partial.verifiedRows A211384Certificate.tab 11448
```

- `A211384Certificate.good11472` · line 1675 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11472 : A211384Partial.verifiedRows A211384Certificate.tab 11472
```

- `A211384Certificate.good11496` · line 1676 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11496 : A211384Partial.verifiedRows A211384Certificate.tab 11496
```

- `A211384Certificate.good11520` · line 1677 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11520 : A211384Partial.verifiedRows A211384Certificate.tab 11520
```

- `A211384Certificate.good11544` · line 1678 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11544 : A211384Partial.verifiedRows A211384Certificate.tab 11544
```

- `A211384Certificate.good11568` · line 1679 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11568 : A211384Partial.verifiedRows A211384Certificate.tab 11568
```

- `A211384Certificate.good11592` · line 1680 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11592 : A211384Partial.verifiedRows A211384Certificate.tab 11592
```

- `A211384Certificate.good11616` · line 1681 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11616 : A211384Partial.verifiedRows A211384Certificate.tab 11616
```

- `A211384Certificate.good11640` · line 1682 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11640 : A211384Partial.verifiedRows A211384Certificate.tab 11640
```

- `A211384Certificate.good11664` · line 1683 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11664 : A211384Partial.verifiedRows A211384Certificate.tab 11664
```

- `A211384Certificate.good11688` · line 1684 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11688 : A211384Partial.verifiedRows A211384Certificate.tab 11688
```

- `A211384Certificate.good11712` · line 1685 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11712 : A211384Partial.verifiedRows A211384Certificate.tab 11712
```

- `A211384Certificate.good11736` · line 1686 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11736 : A211384Partial.verifiedRows A211384Certificate.tab 11736
```

- `A211384Certificate.good11760` · line 1687 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11760 : A211384Partial.verifiedRows A211384Certificate.tab 11760
```

- `A211384Certificate.good11784` · line 1688 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11784 : A211384Partial.verifiedRows A211384Certificate.tab 11784
```

- `A211384Certificate.good11808` · line 1689 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11808 : A211384Partial.verifiedRows A211384Certificate.tab 11808
```

- `A211384Certificate.good11832` · line 1690 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11832 : A211384Partial.verifiedRows A211384Certificate.tab 11832
```

- `A211384Certificate.good11856` · line 1691 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11856 : A211384Partial.verifiedRows A211384Certificate.tab 11856
```

- `A211384Certificate.good11880` · line 1692 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11880 : A211384Partial.verifiedRows A211384Certificate.tab 11880
```

- `A211384Certificate.good11904` · line 1693 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11904 : A211384Partial.verifiedRows A211384Certificate.tab 11904
```

- `A211384Certificate.good11928` · line 1694 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11928 : A211384Partial.verifiedRows A211384Certificate.tab 11928
```

- `A211384Certificate.good11952` · line 1695 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11952 : A211384Partial.verifiedRows A211384Certificate.tab 11952
```

- `A211384Certificate.good11976` · line 1696 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good11976 : A211384Partial.verifiedRows A211384Certificate.tab 11976
```

- `A211384Certificate.good12000` · line 1697 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12000 : A211384Partial.verifiedRows A211384Certificate.tab 12000
```

- `A211384Certificate.good12024` · line 1698 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12024 : A211384Partial.verifiedRows A211384Certificate.tab 12024
```

- `A211384Certificate.good12048` · line 1699 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12048 : A211384Partial.verifiedRows A211384Certificate.tab 12048
```

- `A211384Certificate.good12072` · line 1700 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12072 : A211384Partial.verifiedRows A211384Certificate.tab 12072
```

- `A211384Certificate.good12096` · line 1701 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12096 : A211384Partial.verifiedRows A211384Certificate.tab 12096
```

- `A211384Certificate.good12120` · line 1702 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12120 : A211384Partial.verifiedRows A211384Certificate.tab 12120
```

- `A211384Certificate.good12144` · line 1703 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12144 : A211384Partial.verifiedRows A211384Certificate.tab 12144
```

- `A211384Certificate.good12168` · line 1704 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12168 : A211384Partial.verifiedRows A211384Certificate.tab 12168
```

- `A211384Certificate.good12192` · line 1705 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12192 : A211384Partial.verifiedRows A211384Certificate.tab 12192
```

- `A211384Certificate.good12216` · line 1706 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12216 : A211384Partial.verifiedRows A211384Certificate.tab 12216
```

- `A211384Certificate.good12240` · line 1707 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12240 : A211384Partial.verifiedRows A211384Certificate.tab 12240
```

- `A211384Certificate.good12264` · line 1708 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12264 : A211384Partial.verifiedRows A211384Certificate.tab 12264
```

- `A211384Certificate.good12288` · line 1709 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12288 : A211384Partial.verifiedRows A211384Certificate.tab 12288
```

- `A211384Certificate.good12312` · line 1710 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12312 : A211384Partial.verifiedRows A211384Certificate.tab 12312
```

- `A211384Certificate.good12336` · line 1711 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12336 : A211384Partial.verifiedRows A211384Certificate.tab 12336
```

- `A211384Certificate.good12360` · line 1712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12360 : A211384Partial.verifiedRows A211384Certificate.tab 12360
```

- `A211384Certificate.good12384` · line 1713 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12384 : A211384Partial.verifiedRows A211384Certificate.tab 12384
```

- `A211384Certificate.good12408` · line 1714 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12408 : A211384Partial.verifiedRows A211384Certificate.tab 12408
```

- `A211384Certificate.good12432` · line 1715 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12432 : A211384Partial.verifiedRows A211384Certificate.tab 12432
```

- `A211384Certificate.good12456` · line 1716 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12456 : A211384Partial.verifiedRows A211384Certificate.tab 12456
```

- `A211384Certificate.good12480` · line 1717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12480 : A211384Partial.verifiedRows A211384Certificate.tab 12480
```

- `A211384Certificate.good12504` · line 1718 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12504 : A211384Partial.verifiedRows A211384Certificate.tab 12504
```

- `A211384Certificate.good12528` · line 1719 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12528 : A211384Partial.verifiedRows A211384Certificate.tab 12528
```

- `A211384Certificate.good12552` · line 1720 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12552 : A211384Partial.verifiedRows A211384Certificate.tab 12552
```

- `A211384Certificate.good12576` · line 1721 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12576 : A211384Partial.verifiedRows A211384Certificate.tab 12576
```

- `A211384Certificate.good12600` · line 1722 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12600 : A211384Partial.verifiedRows A211384Certificate.tab 12600
```

- `A211384Certificate.good12624` · line 1723 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12624 : A211384Partial.verifiedRows A211384Certificate.tab 12624
```

- `A211384Certificate.good12648` · line 1724 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12648 : A211384Partial.verifiedRows A211384Certificate.tab 12648
```

- `A211384Certificate.good12672` · line 1725 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12672 : A211384Partial.verifiedRows A211384Certificate.tab 12672
```

- `A211384Certificate.good12696` · line 1726 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12696 : A211384Partial.verifiedRows A211384Certificate.tab 12696
```

- `A211384Certificate.good12720` · line 1727 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12720 : A211384Partial.verifiedRows A211384Certificate.tab 12720
```

- `A211384Certificate.good12744` · line 1728 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12744 : A211384Partial.verifiedRows A211384Certificate.tab 12744
```

- `A211384Certificate.good12768` · line 1729 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12768 : A211384Partial.verifiedRows A211384Certificate.tab 12768
```

- `A211384Certificate.good12792` · line 1730 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12792 : A211384Partial.verifiedRows A211384Certificate.tab 12792
```

- `A211384Certificate.good12816` · line 1731 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12816 : A211384Partial.verifiedRows A211384Certificate.tab 12816
```

- `A211384Certificate.good12840` · line 1732 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12840 : A211384Partial.verifiedRows A211384Certificate.tab 12840
```

- `A211384Certificate.good12864` · line 1733 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12864 : A211384Partial.verifiedRows A211384Certificate.tab 12864
```

- `A211384Certificate.good12888` · line 1734 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12888 : A211384Partial.verifiedRows A211384Certificate.tab 12888
```

- `A211384Certificate.good12912` · line 1735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12912 : A211384Partial.verifiedRows A211384Certificate.tab 12912
```

- `A211384Certificate.good12936` · line 1736 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12936 : A211384Partial.verifiedRows A211384Certificate.tab 12936
```

- `A211384Certificate.good12960` · line 1737 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12960 : A211384Partial.verifiedRows A211384Certificate.tab 12960
```

- `A211384Certificate.good12984` · line 1738 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good12984 : A211384Partial.verifiedRows A211384Certificate.tab 12984
```

- `A211384Certificate.good13008` · line 1739 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13008 : A211384Partial.verifiedRows A211384Certificate.tab 13008
```

- `A211384Certificate.good13032` · line 1740 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13032 : A211384Partial.verifiedRows A211384Certificate.tab 13032
```

- `A211384Certificate.good13056` · line 1741 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13056 : A211384Partial.verifiedRows A211384Certificate.tab 13056
```

- `A211384Certificate.good13080` · line 1742 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13080 : A211384Partial.verifiedRows A211384Certificate.tab 13080
```

- `A211384Certificate.good13104` · line 1743 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13104 : A211384Partial.verifiedRows A211384Certificate.tab 13104
```

- `A211384Certificate.good13128` · line 1744 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13128 : A211384Partial.verifiedRows A211384Certificate.tab 13128
```

- `A211384Certificate.good13152` · line 1745 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13152 : A211384Partial.verifiedRows A211384Certificate.tab 13152
```

- `A211384Certificate.good13176` · line 1746 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13176 : A211384Partial.verifiedRows A211384Certificate.tab 13176
```

- `A211384Certificate.good13200` · line 1747 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13200 : A211384Partial.verifiedRows A211384Certificate.tab 13200
```

- `A211384Certificate.good13224` · line 1748 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13224 : A211384Partial.verifiedRows A211384Certificate.tab 13224
```

- `A211384Certificate.good13248` · line 1749 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13248 : A211384Partial.verifiedRows A211384Certificate.tab 13248
```

- `A211384Certificate.good13272` · line 1750 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13272 : A211384Partial.verifiedRows A211384Certificate.tab 13272
```

- `A211384Certificate.good13296` · line 1751 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13296 : A211384Partial.verifiedRows A211384Certificate.tab 13296
```

- `A211384Certificate.good13320` · line 1752 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13320 : A211384Partial.verifiedRows A211384Certificate.tab 13320
```

- `A211384Certificate.good13344` · line 1753 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13344 : A211384Partial.verifiedRows A211384Certificate.tab 13344
```

- `A211384Certificate.good13368` · line 1754 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13368 : A211384Partial.verifiedRows A211384Certificate.tab 13368
```

- `A211384Certificate.good13392` · line 1755 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13392 : A211384Partial.verifiedRows A211384Certificate.tab 13392
```

- `A211384Certificate.good13416` · line 1756 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13416 : A211384Partial.verifiedRows A211384Certificate.tab 13416
```

- `A211384Certificate.good13440` · line 1757 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13440 : A211384Partial.verifiedRows A211384Certificate.tab 13440
```

- `A211384Certificate.good13464` · line 1758 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13464 : A211384Partial.verifiedRows A211384Certificate.tab 13464
```

- `A211384Certificate.good13488` · line 1759 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13488 : A211384Partial.verifiedRows A211384Certificate.tab 13488
```

- `A211384Certificate.good13512` · line 1760 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13512 : A211384Partial.verifiedRows A211384Certificate.tab 13512
```

- `A211384Certificate.good13536` · line 1761 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13536 : A211384Partial.verifiedRows A211384Certificate.tab 13536
```

- `A211384Certificate.good13560` · line 1762 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13560 : A211384Partial.verifiedRows A211384Certificate.tab 13560
```

- `A211384Certificate.good13584` · line 1763 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13584 : A211384Partial.verifiedRows A211384Certificate.tab 13584
```

- `A211384Certificate.good13608` · line 1764 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13608 : A211384Partial.verifiedRows A211384Certificate.tab 13608
```

- `A211384Certificate.good13632` · line 1765 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13632 : A211384Partial.verifiedRows A211384Certificate.tab 13632
```

- `A211384Certificate.good13656` · line 1766 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13656 : A211384Partial.verifiedRows A211384Certificate.tab 13656
```

- `A211384Certificate.good13680` · line 1767 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13680 : A211384Partial.verifiedRows A211384Certificate.tab 13680
```

- `A211384Certificate.good13704` · line 1768 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13704 : A211384Partial.verifiedRows A211384Certificate.tab 13704
```

- `A211384Certificate.good13728` · line 1769 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13728 : A211384Partial.verifiedRows A211384Certificate.tab 13728
```

- `A211384Certificate.good13752` · line 1770 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13752 : A211384Partial.verifiedRows A211384Certificate.tab 13752
```

- `A211384Certificate.good13776` · line 1771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13776 : A211384Partial.verifiedRows A211384Certificate.tab 13776
```

- `A211384Certificate.good13800` · line 1772 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13800 : A211384Partial.verifiedRows A211384Certificate.tab 13800
```

- `A211384Certificate.good13824` · line 1773 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13824 : A211384Partial.verifiedRows A211384Certificate.tab 13824
```

- `A211384Certificate.good13848` · line 1774 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13848 : A211384Partial.verifiedRows A211384Certificate.tab 13848
```

- `A211384Certificate.good13872` · line 1775 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13872 : A211384Partial.verifiedRows A211384Certificate.tab 13872
```

- `A211384Certificate.good13896` · line 1776 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13896 : A211384Partial.verifiedRows A211384Certificate.tab 13896
```

- `A211384Certificate.good13920` · line 1777 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13920 : A211384Partial.verifiedRows A211384Certificate.tab 13920
```

- `A211384Certificate.good13944` · line 1778 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13944 : A211384Partial.verifiedRows A211384Certificate.tab 13944
```

- `A211384Certificate.good13968` · line 1779 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13968 : A211384Partial.verifiedRows A211384Certificate.tab 13968
```

- `A211384Certificate.good13992` · line 1780 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good13992 : A211384Partial.verifiedRows A211384Certificate.tab 13992
```

- `A211384Certificate.good14016` · line 1781 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14016 : A211384Partial.verifiedRows A211384Certificate.tab 14016
```

- `A211384Certificate.good14040` · line 1782 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14040 : A211384Partial.verifiedRows A211384Certificate.tab 14040
```

- `A211384Certificate.good14064` · line 1783 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14064 : A211384Partial.verifiedRows A211384Certificate.tab 14064
```

- `A211384Certificate.good14088` · line 1784 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14088 : A211384Partial.verifiedRows A211384Certificate.tab 14088
```

- `A211384Certificate.good14112` · line 1785 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14112 : A211384Partial.verifiedRows A211384Certificate.tab 14112
```

- `A211384Certificate.good14136` · line 1786 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14136 : A211384Partial.verifiedRows A211384Certificate.tab 14136
```

- `A211384Certificate.good14160` · line 1787 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14160 : A211384Partial.verifiedRows A211384Certificate.tab 14160
```

- `A211384Certificate.good14184` · line 1788 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14184 : A211384Partial.verifiedRows A211384Certificate.tab 14184
```

- `A211384Certificate.good14208` · line 1789 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14208 : A211384Partial.verifiedRows A211384Certificate.tab 14208
```

- `A211384Certificate.good14232` · line 1790 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14232 : A211384Partial.verifiedRows A211384Certificate.tab 14232
```

- `A211384Certificate.good14256` · line 1791 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14256 : A211384Partial.verifiedRows A211384Certificate.tab 14256
```

- `A211384Certificate.good14280` · line 1792 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14280 : A211384Partial.verifiedRows A211384Certificate.tab 14280
```

- `A211384Certificate.good14304` · line 1793 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14304 : A211384Partial.verifiedRows A211384Certificate.tab 14304
```

- `A211384Certificate.good14328` · line 1794 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14328 : A211384Partial.verifiedRows A211384Certificate.tab 14328
```

- `A211384Certificate.good14352` · line 1795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14352 : A211384Partial.verifiedRows A211384Certificate.tab 14352
```

- `A211384Certificate.good14376` · line 1796 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14376 : A211384Partial.verifiedRows A211384Certificate.tab 14376
```

- `A211384Certificate.good14400` · line 1797 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14400 : A211384Partial.verifiedRows A211384Certificate.tab 14400
```

- `A211384Certificate.good14424` · line 1798 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14424 : A211384Partial.verifiedRows A211384Certificate.tab 14424
```

- `A211384Certificate.good14448` · line 1799 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14448 : A211384Partial.verifiedRows A211384Certificate.tab 14448
```

- `A211384Certificate.good14472` · line 1800 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14472 : A211384Partial.verifiedRows A211384Certificate.tab 14472
```

- `A211384Certificate.good14496` · line 1801 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14496 : A211384Partial.verifiedRows A211384Certificate.tab 14496
```

- `A211384Certificate.good14520` · line 1802 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14520 : A211384Partial.verifiedRows A211384Certificate.tab 14520
```

- `A211384Certificate.good14544` · line 1803 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14544 : A211384Partial.verifiedRows A211384Certificate.tab 14544
```

- `A211384Certificate.good14568` · line 1804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14568 : A211384Partial.verifiedRows A211384Certificate.tab 14568
```

- `A211384Certificate.good14592` · line 1805 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14592 : A211384Partial.verifiedRows A211384Certificate.tab 14592
```

- `A211384Certificate.good14616` · line 1806 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14616 : A211384Partial.verifiedRows A211384Certificate.tab 14616
```

- `A211384Certificate.good14640` · line 1807 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14640 : A211384Partial.verifiedRows A211384Certificate.tab 14640
```

- `A211384Certificate.good14664` · line 1808 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14664 : A211384Partial.verifiedRows A211384Certificate.tab 14664
```

- `A211384Certificate.good14688` · line 1809 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14688 : A211384Partial.verifiedRows A211384Certificate.tab 14688
```

- `A211384Certificate.good14712` · line 1810 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14712 : A211384Partial.verifiedRows A211384Certificate.tab 14712
```

- `A211384Certificate.good14736` · line 1811 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14736 : A211384Partial.verifiedRows A211384Certificate.tab 14736
```

- `A211384Certificate.good14760` · line 1812 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14760 : A211384Partial.verifiedRows A211384Certificate.tab 14760
```

- `A211384Certificate.good14784` · line 1813 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14784 : A211384Partial.verifiedRows A211384Certificate.tab 14784
```

- `A211384Certificate.good14808` · line 1814 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14808 : A211384Partial.verifiedRows A211384Certificate.tab 14808
```

- `A211384Certificate.good14832` · line 1815 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14832 : A211384Partial.verifiedRows A211384Certificate.tab 14832
```

- `A211384Certificate.good14856` · line 1816 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14856 : A211384Partial.verifiedRows A211384Certificate.tab 14856
```

- `A211384Certificate.good14880` · line 1817 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14880 : A211384Partial.verifiedRows A211384Certificate.tab 14880
```

- `A211384Certificate.good14904` · line 1818 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14904 : A211384Partial.verifiedRows A211384Certificate.tab 14904
```

- `A211384Certificate.good14928` · line 1819 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14928 : A211384Partial.verifiedRows A211384Certificate.tab 14928
```

- `A211384Certificate.good14952` · line 1820 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14952 : A211384Partial.verifiedRows A211384Certificate.tab 14952
```

- `A211384Certificate.good14976` · line 1821 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good14976 : A211384Partial.verifiedRows A211384Certificate.tab 14976
```

- `A211384Certificate.good15000` · line 1822 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15000 : A211384Partial.verifiedRows A211384Certificate.tab 15000
```

- `A211384Certificate.good15024` · line 1823 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15024 : A211384Partial.verifiedRows A211384Certificate.tab 15024
```

- `A211384Certificate.good15048` · line 1824 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15048 : A211384Partial.verifiedRows A211384Certificate.tab 15048
```

- `A211384Certificate.good15072` · line 1825 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15072 : A211384Partial.verifiedRows A211384Certificate.tab 15072
```

- `A211384Certificate.good15096` · line 1826 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15096 : A211384Partial.verifiedRows A211384Certificate.tab 15096
```

- `A211384Certificate.good15120` · line 1827 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15120 : A211384Partial.verifiedRows A211384Certificate.tab 15120
```

- `A211384Certificate.good15144` · line 1828 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15144 : A211384Partial.verifiedRows A211384Certificate.tab 15144
```

- `A211384Certificate.good15168` · line 1829 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15168 : A211384Partial.verifiedRows A211384Certificate.tab 15168
```

- `A211384Certificate.good15192` · line 1830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15192 : A211384Partial.verifiedRows A211384Certificate.tab 15192
```

- `A211384Certificate.good15216` · line 1831 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15216 : A211384Partial.verifiedRows A211384Certificate.tab 15216
```

- `A211384Certificate.good15240` · line 1832 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15240 : A211384Partial.verifiedRows A211384Certificate.tab 15240
```

- `A211384Certificate.good15264` · line 1833 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15264 : A211384Partial.verifiedRows A211384Certificate.tab 15264
```

- `A211384Certificate.good15288` · line 1834 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15288 : A211384Partial.verifiedRows A211384Certificate.tab 15288
```

- `A211384Certificate.good15312` · line 1835 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15312 : A211384Partial.verifiedRows A211384Certificate.tab 15312
```

- `A211384Certificate.good15336` · line 1836 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15336 : A211384Partial.verifiedRows A211384Certificate.tab 15336
```

- `A211384Certificate.good15360` · line 1837 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15360 : A211384Partial.verifiedRows A211384Certificate.tab 15360
```

- `A211384Certificate.good15384` · line 1838 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15384 : A211384Partial.verifiedRows A211384Certificate.tab 15384
```

- `A211384Certificate.good15408` · line 1839 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15408 : A211384Partial.verifiedRows A211384Certificate.tab 15408
```

- `A211384Certificate.good15432` · line 1840 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15432 : A211384Partial.verifiedRows A211384Certificate.tab 15432
```

- `A211384Certificate.good15456` · line 1841 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15456 : A211384Partial.verifiedRows A211384Certificate.tab 15456
```

- `A211384Certificate.good15480` · line 1842 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15480 : A211384Partial.verifiedRows A211384Certificate.tab 15480
```

- `A211384Certificate.good15504` · line 1843 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15504 : A211384Partial.verifiedRows A211384Certificate.tab 15504
```

- `A211384Certificate.good15528` · line 1844 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15528 : A211384Partial.verifiedRows A211384Certificate.tab 15528
```

- `A211384Certificate.good15552` · line 1845 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15552 : A211384Partial.verifiedRows A211384Certificate.tab 15552
```

- `A211384Certificate.good15576` · line 1846 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15576 : A211384Partial.verifiedRows A211384Certificate.tab 15576
```

- `A211384Certificate.good15600` · line 1847 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15600 : A211384Partial.verifiedRows A211384Certificate.tab 15600
```

- `A211384Certificate.good15624` · line 1848 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15624 : A211384Partial.verifiedRows A211384Certificate.tab 15624
```

- `A211384Certificate.good15648` · line 1849 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15648 : A211384Partial.verifiedRows A211384Certificate.tab 15648
```

- `A211384Certificate.good15672` · line 1850 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15672 : A211384Partial.verifiedRows A211384Certificate.tab 15672
```

- `A211384Certificate.good15696` · line 1851 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15696 : A211384Partial.verifiedRows A211384Certificate.tab 15696
```

- `A211384Certificate.good15720` · line 1852 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15720 : A211384Partial.verifiedRows A211384Certificate.tab 15720
```

- `A211384Certificate.good15744` · line 1853 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15744 : A211384Partial.verifiedRows A211384Certificate.tab 15744
```

- `A211384Certificate.good15768` · line 1854 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15768 : A211384Partial.verifiedRows A211384Certificate.tab 15768
```

- `A211384Certificate.good15792` · line 1855 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15792 : A211384Partial.verifiedRows A211384Certificate.tab 15792
```

- `A211384Certificate.good15816` · line 1856 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15816 : A211384Partial.verifiedRows A211384Certificate.tab 15816
```

- `A211384Certificate.good15840` · line 1857 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15840 : A211384Partial.verifiedRows A211384Certificate.tab 15840
```

- `A211384Certificate.good15864` · line 1858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15864 : A211384Partial.verifiedRows A211384Certificate.tab 15864
```

- `A211384Certificate.good15888` · line 1859 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15888 : A211384Partial.verifiedRows A211384Certificate.tab 15888
```

- `A211384Certificate.good15912` · line 1860 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15912 : A211384Partial.verifiedRows A211384Certificate.tab 15912
```

- `A211384Certificate.good15936` · line 1861 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15936 : A211384Partial.verifiedRows A211384Certificate.tab 15936
```

- `A211384Certificate.good15960` · line 1862 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15960 : A211384Partial.verifiedRows A211384Certificate.tab 15960
```

- `A211384Certificate.good15984` · line 1863 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good15984 : A211384Partial.verifiedRows A211384Certificate.tab 15984
```

- `A211384Certificate.good16008` · line 1864 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16008 : A211384Partial.verifiedRows A211384Certificate.tab 16008
```

- `A211384Certificate.good16032` · line 1865 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16032 : A211384Partial.verifiedRows A211384Certificate.tab 16032
```

- `A211384Certificate.good16056` · line 1866 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16056 : A211384Partial.verifiedRows A211384Certificate.tab 16056
```

- `A211384Certificate.good16080` · line 1867 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16080 : A211384Partial.verifiedRows A211384Certificate.tab 16080
```

- `A211384Certificate.good16104` · line 1868 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16104 : A211384Partial.verifiedRows A211384Certificate.tab 16104
```

- `A211384Certificate.good16128` · line 1869 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16128 : A211384Partial.verifiedRows A211384Certificate.tab 16128
```

- `A211384Certificate.good16152` · line 1870 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16152 : A211384Partial.verifiedRows A211384Certificate.tab 16152
```

- `A211384Certificate.good16176` · line 1871 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16176 : A211384Partial.verifiedRows A211384Certificate.tab 16176
```

- `A211384Certificate.good16200` · line 1872 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16200 : A211384Partial.verifiedRows A211384Certificate.tab 16200
```

- `A211384Certificate.good16224` · line 1873 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16224 : A211384Partial.verifiedRows A211384Certificate.tab 16224
```

- `A211384Certificate.good16248` · line 1874 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16248 : A211384Partial.verifiedRows A211384Certificate.tab 16248
```

- `A211384Certificate.good16272` · line 1875 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16272 : A211384Partial.verifiedRows A211384Certificate.tab 16272
```

- `A211384Certificate.good16296` · line 1876 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16296 : A211384Partial.verifiedRows A211384Certificate.tab 16296
```

- `A211384Certificate.good16320` · line 1877 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16320 : A211384Partial.verifiedRows A211384Certificate.tab 16320
```

- `A211384Certificate.good16344` · line 1878 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16344 : A211384Partial.verifiedRows A211384Certificate.tab 16344
```

- `A211384Certificate.good16368` · line 1879 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16368 : A211384Partial.verifiedRows A211384Certificate.tab 16368
```

- `A211384Certificate.good16392` · line 1880 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16392 : A211384Partial.verifiedRows A211384Certificate.tab 16392
```

- `A211384Certificate.good16416` · line 1881 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16416 : A211384Partial.verifiedRows A211384Certificate.tab 16416
```

- `A211384Certificate.good16440` · line 1882 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16440 : A211384Partial.verifiedRows A211384Certificate.tab 16440
```

- `A211384Certificate.good16464` · line 1883 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16464 : A211384Partial.verifiedRows A211384Certificate.tab 16464
```

- `A211384Certificate.good16488` · line 1884 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16488 : A211384Partial.verifiedRows A211384Certificate.tab 16488
```

- `A211384Certificate.good16512` · line 1885 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16512 : A211384Partial.verifiedRows A211384Certificate.tab 16512
```

- `A211384Certificate.good16536` · line 1886 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16536 : A211384Partial.verifiedRows A211384Certificate.tab 16536
```

- `A211384Certificate.good16560` · line 1887 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16560 : A211384Partial.verifiedRows A211384Certificate.tab 16560
```

- `A211384Certificate.good16584` · line 1888 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16584 : A211384Partial.verifiedRows A211384Certificate.tab 16584
```

- `A211384Certificate.good16608` · line 1889 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16608 : A211384Partial.verifiedRows A211384Certificate.tab 16608
```

- `A211384Certificate.good16632` · line 1890 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16632 : A211384Partial.verifiedRows A211384Certificate.tab 16632
```

- `A211384Certificate.good16656` · line 1891 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16656 : A211384Partial.verifiedRows A211384Certificate.tab 16656
```

- `A211384Certificate.good16680` · line 1892 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16680 : A211384Partial.verifiedRows A211384Certificate.tab 16680
```

- `A211384Certificate.good16704` · line 1893 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16704 : A211384Partial.verifiedRows A211384Certificate.tab 16704
```

- `A211384Certificate.good16728` · line 1894 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16728 : A211384Partial.verifiedRows A211384Certificate.tab 16728
```

- `A211384Certificate.good16752` · line 1895 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16752 : A211384Partial.verifiedRows A211384Certificate.tab 16752
```

- `A211384Certificate.good16776` · line 1896 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16776 : A211384Partial.verifiedRows A211384Certificate.tab 16776
```

- `A211384Certificate.good16800` · line 1897 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16800 : A211384Partial.verifiedRows A211384Certificate.tab 16800
```

- `A211384Certificate.good16824` · line 1898 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16824 : A211384Partial.verifiedRows A211384Certificate.tab 16824
```

- `A211384Certificate.good16848` · line 1899 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16848 : A211384Partial.verifiedRows A211384Certificate.tab 16848
```

- `A211384Certificate.good16872` · line 1900 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16872 : A211384Partial.verifiedRows A211384Certificate.tab 16872
```

- `A211384Certificate.good16896` · line 1901 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16896 : A211384Partial.verifiedRows A211384Certificate.tab 16896
```

- `A211384Certificate.good16920` · line 1902 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16920 : A211384Partial.verifiedRows A211384Certificate.tab 16920
```

- `A211384Certificate.good16944` · line 1903 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16944 : A211384Partial.verifiedRows A211384Certificate.tab 16944
```

- `A211384Certificate.good16968` · line 1904 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16968 : A211384Partial.verifiedRows A211384Certificate.tab 16968
```

- `A211384Certificate.good16992` · line 1905 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good16992 : A211384Partial.verifiedRows A211384Certificate.tab 16992
```

- `A211384Certificate.good17016` · line 1906 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17016 : A211384Partial.verifiedRows A211384Certificate.tab 17016
```

- `A211384Certificate.good17040` · line 1907 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17040 : A211384Partial.verifiedRows A211384Certificate.tab 17040
```

- `A211384Certificate.good17064` · line 1908 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17064 : A211384Partial.verifiedRows A211384Certificate.tab 17064
```

- `A211384Certificate.good17088` · line 1909 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17088 : A211384Partial.verifiedRows A211384Certificate.tab 17088
```

- `A211384Certificate.good17112` · line 1910 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17112 : A211384Partial.verifiedRows A211384Certificate.tab 17112
```

- `A211384Certificate.good17136` · line 1911 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17136 : A211384Partial.verifiedRows A211384Certificate.tab 17136
```

- `A211384Certificate.good17160` · line 1912 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17160 : A211384Partial.verifiedRows A211384Certificate.tab 17160
```

- `A211384Certificate.good17184` · line 1913 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17184 : A211384Partial.verifiedRows A211384Certificate.tab 17184
```

- `A211384Certificate.good17208` · line 1914 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17208 : A211384Partial.verifiedRows A211384Certificate.tab 17208
```

- `A211384Certificate.good17232` · line 1915 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17232 : A211384Partial.verifiedRows A211384Certificate.tab 17232
```

- `A211384Certificate.good17256` · line 1916 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17256 : A211384Partial.verifiedRows A211384Certificate.tab 17256
```

- `A211384Certificate.good17280` · line 1917 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17280 : A211384Partial.verifiedRows A211384Certificate.tab 17280
```

- `A211384Certificate.good17304` · line 1918 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17304 : A211384Partial.verifiedRows A211384Certificate.tab 17304
```

- `A211384Certificate.good17328` · line 1919 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17328 : A211384Partial.verifiedRows A211384Certificate.tab 17328
```

- `A211384Certificate.good17352` · line 1920 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17352 : A211384Partial.verifiedRows A211384Certificate.tab 17352
```

- `A211384Certificate.good17376` · line 1921 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17376 : A211384Partial.verifiedRows A211384Certificate.tab 17376
```

- `A211384Certificate.good17400` · line 1922 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17400 : A211384Partial.verifiedRows A211384Certificate.tab 17400
```

- `A211384Certificate.good17424` · line 1923 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17424 : A211384Partial.verifiedRows A211384Certificate.tab 17424
```

- `A211384Certificate.good17448` · line 1924 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17448 : A211384Partial.verifiedRows A211384Certificate.tab 17448
```

- `A211384Certificate.good17472` · line 1925 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17472 : A211384Partial.verifiedRows A211384Certificate.tab 17472
```

- `A211384Certificate.good17496` · line 1926 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17496 : A211384Partial.verifiedRows A211384Certificate.tab 17496
```

- `A211384Certificate.good17520` · line 1927 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17520 : A211384Partial.verifiedRows A211384Certificate.tab 17520
```

- `A211384Certificate.good17544` · line 1928 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17544 : A211384Partial.verifiedRows A211384Certificate.tab 17544
```

- `A211384Certificate.good17568` · line 1929 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17568 : A211384Partial.verifiedRows A211384Certificate.tab 17568
```

- `A211384Certificate.good17592` · line 1930 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17592 : A211384Partial.verifiedRows A211384Certificate.tab 17592
```

- `A211384Certificate.good17616` · line 1931 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17616 : A211384Partial.verifiedRows A211384Certificate.tab 17616
```

- `A211384Certificate.good17640` · line 1932 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17640 : A211384Partial.verifiedRows A211384Certificate.tab 17640
```

- `A211384Certificate.good17664` · line 1933 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17664 : A211384Partial.verifiedRows A211384Certificate.tab 17664
```

- `A211384Certificate.good17688` · line 1934 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17688 : A211384Partial.verifiedRows A211384Certificate.tab 17688
```

- `A211384Certificate.good17712` · line 1935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17712 : A211384Partial.verifiedRows A211384Certificate.tab 17712
```

- `A211384Certificate.good17736` · line 1936 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17736 : A211384Partial.verifiedRows A211384Certificate.tab 17736
```

- `A211384Certificate.good17760` · line 1937 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17760 : A211384Partial.verifiedRows A211384Certificate.tab 17760
```

- `A211384Certificate.good17784` · line 1938 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17784 : A211384Partial.verifiedRows A211384Certificate.tab 17784
```

- `A211384Certificate.good17808` · line 1939 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17808 : A211384Partial.verifiedRows A211384Certificate.tab 17808
```

- `A211384Certificate.good17832` · line 1940 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17832 : A211384Partial.verifiedRows A211384Certificate.tab 17832
```

- `A211384Certificate.good17856` · line 1941 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17856 : A211384Partial.verifiedRows A211384Certificate.tab 17856
```

- `A211384Certificate.good17880` · line 1942 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17880 : A211384Partial.verifiedRows A211384Certificate.tab 17880
```

- `A211384Certificate.good17904` · line 1943 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17904 : A211384Partial.verifiedRows A211384Certificate.tab 17904
```

- `A211384Certificate.good17928` · line 1944 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17928 : A211384Partial.verifiedRows A211384Certificate.tab 17928
```

- `A211384Certificate.good17952` · line 1945 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17952 : A211384Partial.verifiedRows A211384Certificate.tab 17952
```

- `A211384Certificate.good17976` · line 1946 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good17976 : A211384Partial.verifiedRows A211384Certificate.tab 17976
```

- `A211384Certificate.good18000` · line 1947 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18000 : A211384Partial.verifiedRows A211384Certificate.tab 18000
```

- `A211384Certificate.good18024` · line 1948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18024 : A211384Partial.verifiedRows A211384Certificate.tab 18024
```

- `A211384Certificate.good18048` · line 1949 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18048 : A211384Partial.verifiedRows A211384Certificate.tab 18048
```

- `A211384Certificate.good18072` · line 1950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18072 : A211384Partial.verifiedRows A211384Certificate.tab 18072
```

- `A211384Certificate.good18096` · line 1951 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18096 : A211384Partial.verifiedRows A211384Certificate.tab 18096
```

- `A211384Certificate.good18120` · line 1952 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18120 : A211384Partial.verifiedRows A211384Certificate.tab 18120
```

- `A211384Certificate.good18144` · line 1953 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18144 : A211384Partial.verifiedRows A211384Certificate.tab 18144
```

- `A211384Certificate.good18168` · line 1954 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18168 : A211384Partial.verifiedRows A211384Certificate.tab 18168
```

- `A211384Certificate.good18192` · line 1955 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18192 : A211384Partial.verifiedRows A211384Certificate.tab 18192
```

- `A211384Certificate.good18216` · line 1956 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18216 : A211384Partial.verifiedRows A211384Certificate.tab 18216
```

- `A211384Certificate.good18240` · line 1957 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18240 : A211384Partial.verifiedRows A211384Certificate.tab 18240
```

- `A211384Certificate.good18264` · line 1958 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18264 : A211384Partial.verifiedRows A211384Certificate.tab 18264
```

- `A211384Certificate.good18288` · line 1959 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18288 : A211384Partial.verifiedRows A211384Certificate.tab 18288
```

- `A211384Certificate.good18312` · line 1960 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18312 : A211384Partial.verifiedRows A211384Certificate.tab 18312
```

- `A211384Certificate.good18336` · line 1961 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18336 : A211384Partial.verifiedRows A211384Certificate.tab 18336
```

- `A211384Certificate.good18360` · line 1962 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18360 : A211384Partial.verifiedRows A211384Certificate.tab 18360
```

- `A211384Certificate.good18384` · line 1963 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18384 : A211384Partial.verifiedRows A211384Certificate.tab 18384
```

- `A211384Certificate.good18408` · line 1964 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18408 : A211384Partial.verifiedRows A211384Certificate.tab 18408
```

- `A211384Certificate.good18432` · line 1965 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18432 : A211384Partial.verifiedRows A211384Certificate.tab 18432
```

- `A211384Certificate.good18456` · line 1966 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18456 : A211384Partial.verifiedRows A211384Certificate.tab 18456
```

- `A211384Certificate.good18480` · line 1967 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18480 : A211384Partial.verifiedRows A211384Certificate.tab 18480
```

- `A211384Certificate.good18504` · line 1968 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18504 : A211384Partial.verifiedRows A211384Certificate.tab 18504
```

- `A211384Certificate.good18528` · line 1969 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18528 : A211384Partial.verifiedRows A211384Certificate.tab 18528
```

- `A211384Certificate.good18552` · line 1970 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18552 : A211384Partial.verifiedRows A211384Certificate.tab 18552
```

- `A211384Certificate.good18576` · line 1971 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18576 : A211384Partial.verifiedRows A211384Certificate.tab 18576
```

- `A211384Certificate.good18600` · line 1972 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18600 : A211384Partial.verifiedRows A211384Certificate.tab 18600
```

- `A211384Certificate.good18624` · line 1973 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18624 : A211384Partial.verifiedRows A211384Certificate.tab 18624
```

- `A211384Certificate.good18648` · line 1974 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18648 : A211384Partial.verifiedRows A211384Certificate.tab 18648
```

- `A211384Certificate.good18672` · line 1975 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18672 : A211384Partial.verifiedRows A211384Certificate.tab 18672
```

- `A211384Certificate.good18696` · line 1976 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18696 : A211384Partial.verifiedRows A211384Certificate.tab 18696
```

- `A211384Certificate.good18720` · line 1977 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18720 : A211384Partial.verifiedRows A211384Certificate.tab 18720
```

- `A211384Certificate.good18744` · line 1978 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18744 : A211384Partial.verifiedRows A211384Certificate.tab 18744
```

- `A211384Certificate.good18768` · line 1979 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18768 : A211384Partial.verifiedRows A211384Certificate.tab 18768
```

- `A211384Certificate.good18792` · line 1980 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18792 : A211384Partial.verifiedRows A211384Certificate.tab 18792
```

- `A211384Certificate.good18816` · line 1981 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18816 : A211384Partial.verifiedRows A211384Certificate.tab 18816
```

- `A211384Certificate.good18840` · line 1982 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18840 : A211384Partial.verifiedRows A211384Certificate.tab 18840
```

- `A211384Certificate.good18864` · line 1983 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18864 : A211384Partial.verifiedRows A211384Certificate.tab 18864
```

- `A211384Certificate.good18888` · line 1984 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18888 : A211384Partial.verifiedRows A211384Certificate.tab 18888
```

- `A211384Certificate.good18912` · line 1985 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18912 : A211384Partial.verifiedRows A211384Certificate.tab 18912
```

- `A211384Certificate.good18936` · line 1986 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18936 : A211384Partial.verifiedRows A211384Certificate.tab 18936
```

- `A211384Certificate.good18960` · line 1987 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18960 : A211384Partial.verifiedRows A211384Certificate.tab 18960
```

- `A211384Certificate.good18984` · line 1988 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good18984 : A211384Partial.verifiedRows A211384Certificate.tab 18984
```

- `A211384Certificate.good19008` · line 1989 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19008 : A211384Partial.verifiedRows A211384Certificate.tab 19008
```

- `A211384Certificate.good19032` · line 1990 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19032 : A211384Partial.verifiedRows A211384Certificate.tab 19032
```

- `A211384Certificate.good19056` · line 1991 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19056 : A211384Partial.verifiedRows A211384Certificate.tab 19056
```

- `A211384Certificate.good19080` · line 1992 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19080 : A211384Partial.verifiedRows A211384Certificate.tab 19080
```

- `A211384Certificate.good19104` · line 1993 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19104 : A211384Partial.verifiedRows A211384Certificate.tab 19104
```

- `A211384Certificate.good19128` · line 1994 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19128 : A211384Partial.verifiedRows A211384Certificate.tab 19128
```

- `A211384Certificate.good19152` · line 1995 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19152 : A211384Partial.verifiedRows A211384Certificate.tab 19152
```

- `A211384Certificate.good19176` · line 1996 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19176 : A211384Partial.verifiedRows A211384Certificate.tab 19176
```

- `A211384Certificate.good19200` · line 1997 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19200 : A211384Partial.verifiedRows A211384Certificate.tab 19200
```

- `A211384Certificate.good19224` · line 1998 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19224 : A211384Partial.verifiedRows A211384Certificate.tab 19224
```

- `A211384Certificate.good19248` · line 1999 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19248 : A211384Partial.verifiedRows A211384Certificate.tab 19248
```

- `A211384Certificate.good19272` · line 2000 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19272 : A211384Partial.verifiedRows A211384Certificate.tab 19272
```

- `A211384Certificate.good19296` · line 2001 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19296 : A211384Partial.verifiedRows A211384Certificate.tab 19296
```

- `A211384Certificate.good19320` · line 2002 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19320 : A211384Partial.verifiedRows A211384Certificate.tab 19320
```

- `A211384Certificate.good19344` · line 2003 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19344 : A211384Partial.verifiedRows A211384Certificate.tab 19344
```

- `A211384Certificate.good19368` · line 2004 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19368 : A211384Partial.verifiedRows A211384Certificate.tab 19368
```

- `A211384Certificate.good19392` · line 2005 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19392 : A211384Partial.verifiedRows A211384Certificate.tab 19392
```

- `A211384Certificate.good19416` · line 2006 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19416 : A211384Partial.verifiedRows A211384Certificate.tab 19416
```

- `A211384Certificate.good19440` · line 2007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19440 : A211384Partial.verifiedRows A211384Certificate.tab 19440
```

- `A211384Certificate.good19464` · line 2008 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19464 : A211384Partial.verifiedRows A211384Certificate.tab 19464
```

- `A211384Certificate.good19488` · line 2009 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19488 : A211384Partial.verifiedRows A211384Certificate.tab 19488
```

- `A211384Certificate.good19512` · line 2010 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19512 : A211384Partial.verifiedRows A211384Certificate.tab 19512
```

- `A211384Certificate.good19536` · line 2011 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19536 : A211384Partial.verifiedRows A211384Certificate.tab 19536
```

- `A211384Certificate.good19560` · line 2012 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19560 : A211384Partial.verifiedRows A211384Certificate.tab 19560
```

- `A211384Certificate.good19584` · line 2013 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19584 : A211384Partial.verifiedRows A211384Certificate.tab 19584
```

- `A211384Certificate.good19608` · line 2014 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19608 : A211384Partial.verifiedRows A211384Certificate.tab 19608
```

- `A211384Certificate.good19632` · line 2015 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19632 : A211384Partial.verifiedRows A211384Certificate.tab 19632
```

- `A211384Certificate.good19656` · line 2016 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19656 : A211384Partial.verifiedRows A211384Certificate.tab 19656
```

- `A211384Certificate.good19680` · line 2017 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19680 : A211384Partial.verifiedRows A211384Certificate.tab 19680
```

- `A211384Certificate.good19704` · line 2018 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19704 : A211384Partial.verifiedRows A211384Certificate.tab 19704
```

- `A211384Certificate.good19728` · line 2019 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19728 : A211384Partial.verifiedRows A211384Certificate.tab 19728
```

- `A211384Certificate.good19752` · line 2020 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19752 : A211384Partial.verifiedRows A211384Certificate.tab 19752
```

- `A211384Certificate.good19776` · line 2021 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19776 : A211384Partial.verifiedRows A211384Certificate.tab 19776
```

- `A211384Certificate.good19800` · line 2022 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19800 : A211384Partial.verifiedRows A211384Certificate.tab 19800
```

- `A211384Certificate.good19824` · line 2023 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19824 : A211384Partial.verifiedRows A211384Certificate.tab 19824
```

- `A211384Certificate.good19848` · line 2024 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19848 : A211384Partial.verifiedRows A211384Certificate.tab 19848
```

- `A211384Certificate.good19872` · line 2025 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19872 : A211384Partial.verifiedRows A211384Certificate.tab 19872
```

- `A211384Certificate.good19896` · line 2026 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19896 : A211384Partial.verifiedRows A211384Certificate.tab 19896
```

- `A211384Certificate.good19920` · line 2027 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19920 : A211384Partial.verifiedRows A211384Certificate.tab 19920
```

- `A211384Certificate.good19944` · line 2028 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19944 : A211384Partial.verifiedRows A211384Certificate.tab 19944
```

- `A211384Certificate.good19968` · line 2029 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19968 : A211384Partial.verifiedRows A211384Certificate.tab 19968
```

- `A211384Certificate.good19992` · line 2030 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good19992 : A211384Partial.verifiedRows A211384Certificate.tab 19992
```

- `A211384Certificate.good20016` · line 2031 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20016 : A211384Partial.verifiedRows A211384Certificate.tab 20016
```

- `A211384Certificate.good20040` · line 2032 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20040 : A211384Partial.verifiedRows A211384Certificate.tab 20040
```

- `A211384Certificate.good20064` · line 2033 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20064 : A211384Partial.verifiedRows A211384Certificate.tab 20064
```

- `A211384Certificate.good20088` · line 2034 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20088 : A211384Partial.verifiedRows A211384Certificate.tab 20088
```

- `A211384Certificate.good20112` · line 2035 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20112 : A211384Partial.verifiedRows A211384Certificate.tab 20112
```

- `A211384Certificate.good20136` · line 2036 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20136 : A211384Partial.verifiedRows A211384Certificate.tab 20136
```

- `A211384Certificate.good20160` · line 2037 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20160 : A211384Partial.verifiedRows A211384Certificate.tab 20160
```

- `A211384Certificate.good20184` · line 2038 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20184 : A211384Partial.verifiedRows A211384Certificate.tab 20184
```

- `A211384Certificate.good20208` · line 2039 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20208 : A211384Partial.verifiedRows A211384Certificate.tab 20208
```

- `A211384Certificate.good20232` · line 2040 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20232 : A211384Partial.verifiedRows A211384Certificate.tab 20232
```

- `A211384Certificate.good20256` · line 2041 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20256 : A211384Partial.verifiedRows A211384Certificate.tab 20256
```

- `A211384Certificate.good20280` · line 2042 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20280 : A211384Partial.verifiedRows A211384Certificate.tab 20280
```

- `A211384Certificate.good20304` · line 2043 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20304 : A211384Partial.verifiedRows A211384Certificate.tab 20304
```

- `A211384Certificate.good20328` · line 2044 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20328 : A211384Partial.verifiedRows A211384Certificate.tab 20328
```

- `A211384Certificate.good20352` · line 2045 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20352 : A211384Partial.verifiedRows A211384Certificate.tab 20352
```

- `A211384Certificate.good20376` · line 2046 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20376 : A211384Partial.verifiedRows A211384Certificate.tab 20376
```

- `A211384Certificate.good20400` · line 2047 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20400 : A211384Partial.verifiedRows A211384Certificate.tab 20400
```

- `A211384Certificate.good20424` · line 2048 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20424 : A211384Partial.verifiedRows A211384Certificate.tab 20424
```

- `A211384Certificate.good20448` · line 2049 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20448 : A211384Partial.verifiedRows A211384Certificate.tab 20448
```

- `A211384Certificate.good20472` · line 2050 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20472 : A211384Partial.verifiedRows A211384Certificate.tab 20472
```

- `A211384Certificate.good20496` · line 2051 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20496 : A211384Partial.verifiedRows A211384Certificate.tab 20496
```

- `A211384Certificate.good20520` · line 2052 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20520 : A211384Partial.verifiedRows A211384Certificate.tab 20520
```

- `A211384Certificate.good20544` · line 2053 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20544 : A211384Partial.verifiedRows A211384Certificate.tab 20544
```

- `A211384Certificate.good20568` · line 2054 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20568 : A211384Partial.verifiedRows A211384Certificate.tab 20568
```

- `A211384Certificate.good20592` · line 2055 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20592 : A211384Partial.verifiedRows A211384Certificate.tab 20592
```

- `A211384Certificate.good20616` · line 2056 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20616 : A211384Partial.verifiedRows A211384Certificate.tab 20616
```

- `A211384Certificate.good20640` · line 2057 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20640 : A211384Partial.verifiedRows A211384Certificate.tab 20640
```

- `A211384Certificate.good20664` · line 2058 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20664 : A211384Partial.verifiedRows A211384Certificate.tab 20664
```

- `A211384Certificate.good20688` · line 2059 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20688 : A211384Partial.verifiedRows A211384Certificate.tab 20688
```

- `A211384Certificate.good20712` · line 2060 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20712 : A211384Partial.verifiedRows A211384Certificate.tab 20712
```

- `A211384Certificate.good20736` · line 2061 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20736 : A211384Partial.verifiedRows A211384Certificate.tab 20736
```

- `A211384Certificate.good20760` · line 2062 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20760 : A211384Partial.verifiedRows A211384Certificate.tab 20760
```

- `A211384Certificate.good20784` · line 2063 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20784 : A211384Partial.verifiedRows A211384Certificate.tab 20784
```

- `A211384Certificate.good20808` · line 2064 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20808 : A211384Partial.verifiedRows A211384Certificate.tab 20808
```

- `A211384Certificate.good20832` · line 2065 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20832 : A211384Partial.verifiedRows A211384Certificate.tab 20832
```

- `A211384Certificate.good20856` · line 2066 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20856 : A211384Partial.verifiedRows A211384Certificate.tab 20856
```

- `A211384Certificate.good20880` · line 2067 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20880 : A211384Partial.verifiedRows A211384Certificate.tab 20880
```

- `A211384Certificate.good20904` · line 2068 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20904 : A211384Partial.verifiedRows A211384Certificate.tab 20904
```

- `A211384Certificate.good20928` · line 2069 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20928 : A211384Partial.verifiedRows A211384Certificate.tab 20928
```

- `A211384Certificate.good20952` · line 2070 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20952 : A211384Partial.verifiedRows A211384Certificate.tab 20952
```

- `A211384Certificate.good20976` · line 2071 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good20976 : A211384Partial.verifiedRows A211384Certificate.tab 20976
```

- `A211384Certificate.good21000` · line 2072 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21000 : A211384Partial.verifiedRows A211384Certificate.tab 21000
```

- `A211384Certificate.good21024` · line 2073 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21024 : A211384Partial.verifiedRows A211384Certificate.tab 21024
```

- `A211384Certificate.good21048` · line 2074 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21048 : A211384Partial.verifiedRows A211384Certificate.tab 21048
```

- `A211384Certificate.good21072` · line 2075 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21072 : A211384Partial.verifiedRows A211384Certificate.tab 21072
```

- `A211384Certificate.good21096` · line 2076 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21096 : A211384Partial.verifiedRows A211384Certificate.tab 21096
```

- `A211384Certificate.good21120` · line 2077 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21120 : A211384Partial.verifiedRows A211384Certificate.tab 21120
```

- `A211384Certificate.good21144` · line 2078 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21144 : A211384Partial.verifiedRows A211384Certificate.tab 21144
```

- `A211384Certificate.good21168` · line 2079 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21168 : A211384Partial.verifiedRows A211384Certificate.tab 21168
```

- `A211384Certificate.good21192` · line 2080 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21192 : A211384Partial.verifiedRows A211384Certificate.tab 21192
```

- `A211384Certificate.good21216` · line 2081 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21216 : A211384Partial.verifiedRows A211384Certificate.tab 21216
```

- `A211384Certificate.good21240` · line 2082 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21240 : A211384Partial.verifiedRows A211384Certificate.tab 21240
```

- `A211384Certificate.good21264` · line 2083 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21264 : A211384Partial.verifiedRows A211384Certificate.tab 21264
```

- `A211384Certificate.good21288` · line 2084 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21288 : A211384Partial.verifiedRows A211384Certificate.tab 21288
```

- `A211384Certificate.good21312` · line 2085 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21312 : A211384Partial.verifiedRows A211384Certificate.tab 21312
```

- `A211384Certificate.good21336` · line 2086 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21336 : A211384Partial.verifiedRows A211384Certificate.tab 21336
```

- `A211384Certificate.good21360` · line 2087 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21360 : A211384Partial.verifiedRows A211384Certificate.tab 21360
```

- `A211384Certificate.good21384` · line 2088 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21384 : A211384Partial.verifiedRows A211384Certificate.tab 21384
```

- `A211384Certificate.good21408` · line 2089 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21408 : A211384Partial.verifiedRows A211384Certificate.tab 21408
```

- `A211384Certificate.good21432` · line 2090 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21432 : A211384Partial.verifiedRows A211384Certificate.tab 21432
```

- `A211384Certificate.good21456` · line 2091 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21456 : A211384Partial.verifiedRows A211384Certificate.tab 21456
```

- `A211384Certificate.good21480` · line 2092 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21480 : A211384Partial.verifiedRows A211384Certificate.tab 21480
```

- `A211384Certificate.good21504` · line 2093 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21504 : A211384Partial.verifiedRows A211384Certificate.tab 21504
```

- `A211384Certificate.good21528` · line 2094 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21528 : A211384Partial.verifiedRows A211384Certificate.tab 21528
```

- `A211384Certificate.good21552` · line 2095 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21552 : A211384Partial.verifiedRows A211384Certificate.tab 21552
```

- `A211384Certificate.good21576` · line 2096 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21576 : A211384Partial.verifiedRows A211384Certificate.tab 21576
```

- `A211384Certificate.good21600` · line 2097 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21600 : A211384Partial.verifiedRows A211384Certificate.tab 21600
```

- `A211384Certificate.good21624` · line 2098 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21624 : A211384Partial.verifiedRows A211384Certificate.tab 21624
```

- `A211384Certificate.good21648` · line 2099 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21648 : A211384Partial.verifiedRows A211384Certificate.tab 21648
```

- `A211384Certificate.good21672` · line 2100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21672 : A211384Partial.verifiedRows A211384Certificate.tab 21672
```

- `A211384Certificate.good21696` · line 2101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21696 : A211384Partial.verifiedRows A211384Certificate.tab 21696
```

- `A211384Certificate.good21720` · line 2102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21720 : A211384Partial.verifiedRows A211384Certificate.tab 21720
```

- `A211384Certificate.good21744` · line 2103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21744 : A211384Partial.verifiedRows A211384Certificate.tab 21744
```

- `A211384Certificate.good21768` · line 2104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21768 : A211384Partial.verifiedRows A211384Certificate.tab 21768
```

- `A211384Certificate.good21792` · line 2105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21792 : A211384Partial.verifiedRows A211384Certificate.tab 21792
```

- `A211384Certificate.good21816` · line 2106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21816 : A211384Partial.verifiedRows A211384Certificate.tab 21816
```

- `A211384Certificate.good21840` · line 2107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21840 : A211384Partial.verifiedRows A211384Certificate.tab 21840
```

- `A211384Certificate.good21864` · line 2108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21864 : A211384Partial.verifiedRows A211384Certificate.tab 21864
```

- `A211384Certificate.good21888` · line 2109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21888 : A211384Partial.verifiedRows A211384Certificate.tab 21888
```

- `A211384Certificate.good21912` · line 2110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21912 : A211384Partial.verifiedRows A211384Certificate.tab 21912
```

- `A211384Certificate.good21936` · line 2111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21936 : A211384Partial.verifiedRows A211384Certificate.tab 21936
```

- `A211384Certificate.good21960` · line 2112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21960 : A211384Partial.verifiedRows A211384Certificate.tab 21960
```

- `A211384Certificate.good21984` · line 2113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good21984 : A211384Partial.verifiedRows A211384Certificate.tab 21984
```

- `A211384Certificate.good22008` · line 2114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22008 : A211384Partial.verifiedRows A211384Certificate.tab 22008
```

- `A211384Certificate.good22032` · line 2115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22032 : A211384Partial.verifiedRows A211384Certificate.tab 22032
```

- `A211384Certificate.good22056` · line 2116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22056 : A211384Partial.verifiedRows A211384Certificate.tab 22056
```

- `A211384Certificate.good22080` · line 2117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22080 : A211384Partial.verifiedRows A211384Certificate.tab 22080
```

- `A211384Certificate.good22104` · line 2118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22104 : A211384Partial.verifiedRows A211384Certificate.tab 22104
```

- `A211384Certificate.good22128` · line 2119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22128 : A211384Partial.verifiedRows A211384Certificate.tab 22128
```

- `A211384Certificate.good22152` · line 2120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22152 : A211384Partial.verifiedRows A211384Certificate.tab 22152
```

- `A211384Certificate.good22176` · line 2121 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22176 : A211384Partial.verifiedRows A211384Certificate.tab 22176
```

- `A211384Certificate.good22200` · line 2122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22200 : A211384Partial.verifiedRows A211384Certificate.tab 22200
```

- `A211384Certificate.good22224` · line 2123 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22224 : A211384Partial.verifiedRows A211384Certificate.tab 22224
```

- `A211384Certificate.good22248` · line 2124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22248 : A211384Partial.verifiedRows A211384Certificate.tab 22248
```

- `A211384Certificate.good22272` · line 2125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22272 : A211384Partial.verifiedRows A211384Certificate.tab 22272
```

- `A211384Certificate.good22296` · line 2126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22296 : A211384Partial.verifiedRows A211384Certificate.tab 22296
```

- `A211384Certificate.good22320` · line 2127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22320 : A211384Partial.verifiedRows A211384Certificate.tab 22320
```

- `A211384Certificate.good22344` · line 2128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22344 : A211384Partial.verifiedRows A211384Certificate.tab 22344
```

- `A211384Certificate.good22368` · line 2129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22368 : A211384Partial.verifiedRows A211384Certificate.tab 22368
```

- `A211384Certificate.good22392` · line 2130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22392 : A211384Partial.verifiedRows A211384Certificate.tab 22392
```

- `A211384Certificate.good22416` · line 2131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22416 : A211384Partial.verifiedRows A211384Certificate.tab 22416
```

- `A211384Certificate.good22440` · line 2132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22440 : A211384Partial.verifiedRows A211384Certificate.tab 22440
```

- `A211384Certificate.good22464` · line 2133 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22464 : A211384Partial.verifiedRows A211384Certificate.tab 22464
```

- `A211384Certificate.good22488` · line 2134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22488 : A211384Partial.verifiedRows A211384Certificate.tab 22488
```

- `A211384Certificate.good22512` · line 2135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22512 : A211384Partial.verifiedRows A211384Certificate.tab 22512
```

- `A211384Certificate.good22536` · line 2136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22536 : A211384Partial.verifiedRows A211384Certificate.tab 22536
```

- `A211384Certificate.good22560` · line 2137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22560 : A211384Partial.verifiedRows A211384Certificate.tab 22560
```

- `A211384Certificate.good22584` · line 2138 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22584 : A211384Partial.verifiedRows A211384Certificate.tab 22584
```

- `A211384Certificate.good22608` · line 2139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22608 : A211384Partial.verifiedRows A211384Certificate.tab 22608
```

- `A211384Certificate.good22632` · line 2140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22632 : A211384Partial.verifiedRows A211384Certificate.tab 22632
```

- `A211384Certificate.good22656` · line 2141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22656 : A211384Partial.verifiedRows A211384Certificate.tab 22656
```

- `A211384Certificate.good22680` · line 2142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22680 : A211384Partial.verifiedRows A211384Certificate.tab 22680
```

- `A211384Certificate.good22704` · line 2143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22704 : A211384Partial.verifiedRows A211384Certificate.tab 22704
```

- `A211384Certificate.good22728` · line 2144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22728 : A211384Partial.verifiedRows A211384Certificate.tab 22728
```

- `A211384Certificate.good22752` · line 2145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22752 : A211384Partial.verifiedRows A211384Certificate.tab 22752
```

- `A211384Certificate.good22776` · line 2146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22776 : A211384Partial.verifiedRows A211384Certificate.tab 22776
```

- `A211384Certificate.good22800` · line 2147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22800 : A211384Partial.verifiedRows A211384Certificate.tab 22800
```

- `A211384Certificate.good22824` · line 2148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22824 : A211384Partial.verifiedRows A211384Certificate.tab 22824
```

- `A211384Certificate.good22848` · line 2149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22848 : A211384Partial.verifiedRows A211384Certificate.tab 22848
```

- `A211384Certificate.good22872` · line 2150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22872 : A211384Partial.verifiedRows A211384Certificate.tab 22872
```

- `A211384Certificate.good22896` · line 2151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22896 : A211384Partial.verifiedRows A211384Certificate.tab 22896
```

- `A211384Certificate.good22920` · line 2152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22920 : A211384Partial.verifiedRows A211384Certificate.tab 22920
```

- `A211384Certificate.good22944` · line 2153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22944 : A211384Partial.verifiedRows A211384Certificate.tab 22944
```

- `A211384Certificate.good22968` · line 2154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22968 : A211384Partial.verifiedRows A211384Certificate.tab 22968
```

- `A211384Certificate.good22992` · line 2155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good22992 : A211384Partial.verifiedRows A211384Certificate.tab 22992
```

- `A211384Certificate.good23016` · line 2156 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23016 : A211384Partial.verifiedRows A211384Certificate.tab 23016
```

- `A211384Certificate.good23040` · line 2157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23040 : A211384Partial.verifiedRows A211384Certificate.tab 23040
```

- `A211384Certificate.good23064` · line 2158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23064 : A211384Partial.verifiedRows A211384Certificate.tab 23064
```

- `A211384Certificate.good23088` · line 2159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23088 : A211384Partial.verifiedRows A211384Certificate.tab 23088
```

- `A211384Certificate.good23112` · line 2160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23112 : A211384Partial.verifiedRows A211384Certificate.tab 23112
```

- `A211384Certificate.good23136` · line 2161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23136 : A211384Partial.verifiedRows A211384Certificate.tab 23136
```

- `A211384Certificate.good23160` · line 2162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23160 : A211384Partial.verifiedRows A211384Certificate.tab 23160
```

- `A211384Certificate.good23184` · line 2163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23184 : A211384Partial.verifiedRows A211384Certificate.tab 23184
```

- `A211384Certificate.good23208` · line 2164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23208 : A211384Partial.verifiedRows A211384Certificate.tab 23208
```

- `A211384Certificate.good23232` · line 2165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23232 : A211384Partial.verifiedRows A211384Certificate.tab 23232
```

- `A211384Certificate.good23256` · line 2166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23256 : A211384Partial.verifiedRows A211384Certificate.tab 23256
```

- `A211384Certificate.good23280` · line 2167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23280 : A211384Partial.verifiedRows A211384Certificate.tab 23280
```

- `A211384Certificate.good23304` · line 2168 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23304 : A211384Partial.verifiedRows A211384Certificate.tab 23304
```

- `A211384Certificate.good23328` · line 2169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23328 : A211384Partial.verifiedRows A211384Certificate.tab 23328
```

- `A211384Certificate.good23352` · line 2170 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23352 : A211384Partial.verifiedRows A211384Certificate.tab 23352
```

- `A211384Certificate.good23376` · line 2171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23376 : A211384Partial.verifiedRows A211384Certificate.tab 23376
```

- `A211384Certificate.good23400` · line 2172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23400 : A211384Partial.verifiedRows A211384Certificate.tab 23400
```

- `A211384Certificate.good23424` · line 2173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23424 : A211384Partial.verifiedRows A211384Certificate.tab 23424
```

- `A211384Certificate.good23448` · line 2174 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23448 : A211384Partial.verifiedRows A211384Certificate.tab 23448
```

- `A211384Certificate.good23472` · line 2175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23472 : A211384Partial.verifiedRows A211384Certificate.tab 23472
```

- `A211384Certificate.good23496` · line 2176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23496 : A211384Partial.verifiedRows A211384Certificate.tab 23496
```

- `A211384Certificate.good23520` · line 2177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23520 : A211384Partial.verifiedRows A211384Certificate.tab 23520
```

- `A211384Certificate.good23544` · line 2178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23544 : A211384Partial.verifiedRows A211384Certificate.tab 23544
```

- `A211384Certificate.good23568` · line 2179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23568 : A211384Partial.verifiedRows A211384Certificate.tab 23568
```

- `A211384Certificate.good23592` · line 2180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23592 : A211384Partial.verifiedRows A211384Certificate.tab 23592
```

- `A211384Certificate.good23616` · line 2181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23616 : A211384Partial.verifiedRows A211384Certificate.tab 23616
```

- `A211384Certificate.good23640` · line 2182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23640 : A211384Partial.verifiedRows A211384Certificate.tab 23640
```

- `A211384Certificate.good23664` · line 2183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23664 : A211384Partial.verifiedRows A211384Certificate.tab 23664
```

- `A211384Certificate.good23688` · line 2184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23688 : A211384Partial.verifiedRows A211384Certificate.tab 23688
```

- `A211384Certificate.good23712` · line 2185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23712 : A211384Partial.verifiedRows A211384Certificate.tab 23712
```

- `A211384Certificate.good23736` · line 2186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23736 : A211384Partial.verifiedRows A211384Certificate.tab 23736
```

- `A211384Certificate.good23760` · line 2187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23760 : A211384Partial.verifiedRows A211384Certificate.tab 23760
```

- `A211384Certificate.good23784` · line 2188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23784 : A211384Partial.verifiedRows A211384Certificate.tab 23784
```

- `A211384Certificate.good23808` · line 2189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23808 : A211384Partial.verifiedRows A211384Certificate.tab 23808
```

- `A211384Certificate.good23832` · line 2190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23832 : A211384Partial.verifiedRows A211384Certificate.tab 23832
```

- `A211384Certificate.good23856` · line 2191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23856 : A211384Partial.verifiedRows A211384Certificate.tab 23856
```

- `A211384Certificate.good23880` · line 2192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23880 : A211384Partial.verifiedRows A211384Certificate.tab 23880
```

- `A211384Certificate.good23904` · line 2193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23904 : A211384Partial.verifiedRows A211384Certificate.tab 23904
```

- `A211384Certificate.good23928` · line 2194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23928 : A211384Partial.verifiedRows A211384Certificate.tab 23928
```

- `A211384Certificate.good23952` · line 2195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23952 : A211384Partial.verifiedRows A211384Certificate.tab 23952
```

- `A211384Certificate.good23976` · line 2196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good23976 : A211384Partial.verifiedRows A211384Certificate.tab 23976
```

- `A211384Certificate.good24000` · line 2197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24000 : A211384Partial.verifiedRows A211384Certificate.tab 24000
```

- `A211384Certificate.good24024` · line 2198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24024 : A211384Partial.verifiedRows A211384Certificate.tab 24024
```

- `A211384Certificate.good24048` · line 2199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24048 : A211384Partial.verifiedRows A211384Certificate.tab 24048
```

- `A211384Certificate.good24072` · line 2200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24072 : A211384Partial.verifiedRows A211384Certificate.tab 24072
```

- `A211384Certificate.good24096` · line 2201 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24096 : A211384Partial.verifiedRows A211384Certificate.tab 24096
```

- `A211384Certificate.good24120` · line 2202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24120 : A211384Partial.verifiedRows A211384Certificate.tab 24120
```

- `A211384Certificate.good24144` · line 2203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24144 : A211384Partial.verifiedRows A211384Certificate.tab 24144
```

- `A211384Certificate.good24168` · line 2204 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24168 : A211384Partial.verifiedRows A211384Certificate.tab 24168
```

- `A211384Certificate.good24192` · line 2205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24192 : A211384Partial.verifiedRows A211384Certificate.tab 24192
```

- `A211384Certificate.good24216` · line 2206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24216 : A211384Partial.verifiedRows A211384Certificate.tab 24216
```

- `A211384Certificate.good24240` · line 2207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24240 : A211384Partial.verifiedRows A211384Certificate.tab 24240
```

- `A211384Certificate.good24264` · line 2208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24264 : A211384Partial.verifiedRows A211384Certificate.tab 24264
```

- `A211384Certificate.good24288` · line 2209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24288 : A211384Partial.verifiedRows A211384Certificate.tab 24288
```

- `A211384Certificate.good24312` · line 2210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24312 : A211384Partial.verifiedRows A211384Certificate.tab 24312
```

- `A211384Certificate.good24336` · line 2211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24336 : A211384Partial.verifiedRows A211384Certificate.tab 24336
```

- `A211384Certificate.good24360` · line 2212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24360 : A211384Partial.verifiedRows A211384Certificate.tab 24360
```

- `A211384Certificate.good24384` · line 2213 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24384 : A211384Partial.verifiedRows A211384Certificate.tab 24384
```

- `A211384Certificate.good24408` · line 2214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24408 : A211384Partial.verifiedRows A211384Certificate.tab 24408
```

- `A211384Certificate.good24432` · line 2215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24432 : A211384Partial.verifiedRows A211384Certificate.tab 24432
```

- `A211384Certificate.good24456` · line 2216 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24456 : A211384Partial.verifiedRows A211384Certificate.tab 24456
```

- `A211384Certificate.good24480` · line 2217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24480 : A211384Partial.verifiedRows A211384Certificate.tab 24480
```

- `A211384Certificate.good24504` · line 2218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24504 : A211384Partial.verifiedRows A211384Certificate.tab 24504
```

- `A211384Certificate.good24528` · line 2219 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24528 : A211384Partial.verifiedRows A211384Certificate.tab 24528
```

- `A211384Certificate.good24552` · line 2220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24552 : A211384Partial.verifiedRows A211384Certificate.tab 24552
```

- `A211384Certificate.good24576` · line 2221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24576 : A211384Partial.verifiedRows A211384Certificate.tab 24576
```

- `A211384Certificate.good24600` · line 2222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24600 : A211384Partial.verifiedRows A211384Certificate.tab 24600
```

- `A211384Certificate.good24624` · line 2223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24624 : A211384Partial.verifiedRows A211384Certificate.tab 24624
```

- `A211384Certificate.good24648` · line 2224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24648 : A211384Partial.verifiedRows A211384Certificate.tab 24648
```

- `A211384Certificate.good24672` · line 2225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24672 : A211384Partial.verifiedRows A211384Certificate.tab 24672
```

- `A211384Certificate.good24696` · line 2226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24696 : A211384Partial.verifiedRows A211384Certificate.tab 24696
```

- `A211384Certificate.good24720` · line 2227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24720 : A211384Partial.verifiedRows A211384Certificate.tab 24720
```

- `A211384Certificate.good24744` · line 2228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24744 : A211384Partial.verifiedRows A211384Certificate.tab 24744
```

- `A211384Certificate.good24768` · line 2229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24768 : A211384Partial.verifiedRows A211384Certificate.tab 24768
```

- `A211384Certificate.good24792` · line 2230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24792 : A211384Partial.verifiedRows A211384Certificate.tab 24792
```

- `A211384Certificate.good24816` · line 2231 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24816 : A211384Partial.verifiedRows A211384Certificate.tab 24816
```

- `A211384Certificate.good24840` · line 2232 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24840 : A211384Partial.verifiedRows A211384Certificate.tab 24840
```

- `A211384Certificate.good24864` · line 2233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24864 : A211384Partial.verifiedRows A211384Certificate.tab 24864
```

- `A211384Certificate.good24888` · line 2234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24888 : A211384Partial.verifiedRows A211384Certificate.tab 24888
```

- `A211384Certificate.good24912` · line 2235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24912 : A211384Partial.verifiedRows A211384Certificate.tab 24912
```

- `A211384Certificate.good24936` · line 2236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24936 : A211384Partial.verifiedRows A211384Certificate.tab 24936
```

- `A211384Certificate.good24960` · line 2237 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24960 : A211384Partial.verifiedRows A211384Certificate.tab 24960
```

- `A211384Certificate.good24984` · line 2238 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good24984 : A211384Partial.verifiedRows A211384Certificate.tab 24984
```

- `A211384Certificate.good25008` · line 2239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25008 : A211384Partial.verifiedRows A211384Certificate.tab 25008
```

- `A211384Certificate.good25032` · line 2240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25032 : A211384Partial.verifiedRows A211384Certificate.tab 25032
```

- `A211384Certificate.good25056` · line 2241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25056 : A211384Partial.verifiedRows A211384Certificate.tab 25056
```

- `A211384Certificate.good25080` · line 2242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25080 : A211384Partial.verifiedRows A211384Certificate.tab 25080
```

- `A211384Certificate.good25104` · line 2243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25104 : A211384Partial.verifiedRows A211384Certificate.tab 25104
```

- `A211384Certificate.good25128` · line 2244 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25128 : A211384Partial.verifiedRows A211384Certificate.tab 25128
```

- `A211384Certificate.good25152` · line 2245 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25152 : A211384Partial.verifiedRows A211384Certificate.tab 25152
```

- `A211384Certificate.good25176` · line 2246 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25176 : A211384Partial.verifiedRows A211384Certificate.tab 25176
```

- `A211384Certificate.good25200` · line 2247 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25200 : A211384Partial.verifiedRows A211384Certificate.tab 25200
```

- `A211384Certificate.good25224` · line 2248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25224 : A211384Partial.verifiedRows A211384Certificate.tab 25224
```

- `A211384Certificate.good25248` · line 2249 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25248 : A211384Partial.verifiedRows A211384Certificate.tab 25248
```

- `A211384Certificate.good25272` · line 2250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25272 : A211384Partial.verifiedRows A211384Certificate.tab 25272
```

- `A211384Certificate.good25296` · line 2251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25296 : A211384Partial.verifiedRows A211384Certificate.tab 25296
```

- `A211384Certificate.good25320` · line 2252 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25320 : A211384Partial.verifiedRows A211384Certificate.tab 25320
```

- `A211384Certificate.good25344` · line 2253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25344 : A211384Partial.verifiedRows A211384Certificate.tab 25344
```

- `A211384Certificate.good25368` · line 2254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25368 : A211384Partial.verifiedRows A211384Certificate.tab 25368
```

- `A211384Certificate.good25392` · line 2255 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25392 : A211384Partial.verifiedRows A211384Certificate.tab 25392
```

- `A211384Certificate.good25416` · line 2256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25416 : A211384Partial.verifiedRows A211384Certificate.tab 25416
```

- `A211384Certificate.good25440` · line 2257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25440 : A211384Partial.verifiedRows A211384Certificate.tab 25440
```

- `A211384Certificate.good25464` · line 2258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25464 : A211384Partial.verifiedRows A211384Certificate.tab 25464
```

- `A211384Certificate.good25488` · line 2259 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25488 : A211384Partial.verifiedRows A211384Certificate.tab 25488
```

- `A211384Certificate.good25512` · line 2260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25512 : A211384Partial.verifiedRows A211384Certificate.tab 25512
```

- `A211384Certificate.good25536` · line 2261 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25536 : A211384Partial.verifiedRows A211384Certificate.tab 25536
```

- `A211384Certificate.good25560` · line 2262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25560 : A211384Partial.verifiedRows A211384Certificate.tab 25560
```

- `A211384Certificate.good25584` · line 2263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25584 : A211384Partial.verifiedRows A211384Certificate.tab 25584
```

- `A211384Certificate.good25608` · line 2264 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25608 : A211384Partial.verifiedRows A211384Certificate.tab 25608
```

- `A211384Certificate.good25632` · line 2265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25632 : A211384Partial.verifiedRows A211384Certificate.tab 25632
```

- `A211384Certificate.good25656` · line 2266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25656 : A211384Partial.verifiedRows A211384Certificate.tab 25656
```

- `A211384Certificate.good25680` · line 2267 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25680 : A211384Partial.verifiedRows A211384Certificate.tab 25680
```

- `A211384Certificate.good25704` · line 2268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25704 : A211384Partial.verifiedRows A211384Certificate.tab 25704
```

- `A211384Certificate.good25728` · line 2269 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25728 : A211384Partial.verifiedRows A211384Certificate.tab 25728
```

- `A211384Certificate.good25752` · line 2270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25752 : A211384Partial.verifiedRows A211384Certificate.tab 25752
```

- `A211384Certificate.good25776` · line 2271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25776 : A211384Partial.verifiedRows A211384Certificate.tab 25776
```

- `A211384Certificate.good25800` · line 2272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25800 : A211384Partial.verifiedRows A211384Certificate.tab 25800
```

- `A211384Certificate.good25824` · line 2273 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25824 : A211384Partial.verifiedRows A211384Certificate.tab 25824
```

- `A211384Certificate.good25848` · line 2274 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25848 : A211384Partial.verifiedRows A211384Certificate.tab 25848
```

- `A211384Certificate.good25872` · line 2275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25872 : A211384Partial.verifiedRows A211384Certificate.tab 25872
```

- `A211384Certificate.good25896` · line 2276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25896 : A211384Partial.verifiedRows A211384Certificate.tab 25896
```

- `A211384Certificate.good25920` · line 2277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25920 : A211384Partial.verifiedRows A211384Certificate.tab 25920
```

- `A211384Certificate.good25944` · line 2278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25944 : A211384Partial.verifiedRows A211384Certificate.tab 25944
```

- `A211384Certificate.good25968` · line 2279 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25968 : A211384Partial.verifiedRows A211384Certificate.tab 25968
```

- `A211384Certificate.good25992` · line 2280 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good25992 : A211384Partial.verifiedRows A211384Certificate.tab 25992
```

- `A211384Certificate.good26016` · line 2281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26016 : A211384Partial.verifiedRows A211384Certificate.tab 26016
```

- `A211384Certificate.good26040` · line 2282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26040 : A211384Partial.verifiedRows A211384Certificate.tab 26040
```

- `A211384Certificate.good26064` · line 2283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26064 : A211384Partial.verifiedRows A211384Certificate.tab 26064
```

- `A211384Certificate.good26088` · line 2284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26088 : A211384Partial.verifiedRows A211384Certificate.tab 26088
```

- `A211384Certificate.good26112` · line 2285 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26112 : A211384Partial.verifiedRows A211384Certificate.tab 26112
```

- `A211384Certificate.good26136` · line 2286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26136 : A211384Partial.verifiedRows A211384Certificate.tab 26136
```

- `A211384Certificate.good26160` · line 2287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26160 : A211384Partial.verifiedRows A211384Certificate.tab 26160
```

- `A211384Certificate.good26184` · line 2288 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26184 : A211384Partial.verifiedRows A211384Certificate.tab 26184
```

- `A211384Certificate.good26208` · line 2289 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26208 : A211384Partial.verifiedRows A211384Certificate.tab 26208
```

- `A211384Certificate.good26232` · line 2290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26232 : A211384Partial.verifiedRows A211384Certificate.tab 26232
```

- `A211384Certificate.good26256` · line 2291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26256 : A211384Partial.verifiedRows A211384Certificate.tab 26256
```

- `A211384Certificate.good26280` · line 2292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26280 : A211384Partial.verifiedRows A211384Certificate.tab 26280
```

- `A211384Certificate.good26304` · line 2293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26304 : A211384Partial.verifiedRows A211384Certificate.tab 26304
```

- `A211384Certificate.good26328` · line 2294 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26328 : A211384Partial.verifiedRows A211384Certificate.tab 26328
```

- `A211384Certificate.good26352` · line 2295 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26352 : A211384Partial.verifiedRows A211384Certificate.tab 26352
```

- `A211384Certificate.good26376` · line 2296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26376 : A211384Partial.verifiedRows A211384Certificate.tab 26376
```

- `A211384Certificate.good26400` · line 2297 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26400 : A211384Partial.verifiedRows A211384Certificate.tab 26400
```

- `A211384Certificate.good26424` · line 2298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26424 : A211384Partial.verifiedRows A211384Certificate.tab 26424
```

- `A211384Certificate.good26448` · line 2299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26448 : A211384Partial.verifiedRows A211384Certificate.tab 26448
```

- `A211384Certificate.good26472` · line 2300 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26472 : A211384Partial.verifiedRows A211384Certificate.tab 26472
```

- `A211384Certificate.good26496` · line 2301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26496 : A211384Partial.verifiedRows A211384Certificate.tab 26496
```

- `A211384Certificate.good26520` · line 2302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26520 : A211384Partial.verifiedRows A211384Certificate.tab 26520
```

- `A211384Certificate.good26544` · line 2303 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26544 : A211384Partial.verifiedRows A211384Certificate.tab 26544
```

- `A211384Certificate.good26568` · line 2304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26568 : A211384Partial.verifiedRows A211384Certificate.tab 26568
```

- `A211384Certificate.good26592` · line 2305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26592 : A211384Partial.verifiedRows A211384Certificate.tab 26592
```

- `A211384Certificate.good26616` · line 2306 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26616 : A211384Partial.verifiedRows A211384Certificate.tab 26616
```

- `A211384Certificate.good26640` · line 2307 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26640 : A211384Partial.verifiedRows A211384Certificate.tab 26640
```

- `A211384Certificate.good26664` · line 2308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26664 : A211384Partial.verifiedRows A211384Certificate.tab 26664
```

- `A211384Certificate.good26688` · line 2309 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26688 : A211384Partial.verifiedRows A211384Certificate.tab 26688
```

- `A211384Certificate.good26712` · line 2310 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26712 : A211384Partial.verifiedRows A211384Certificate.tab 26712
```

- `A211384Certificate.good26736` · line 2311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26736 : A211384Partial.verifiedRows A211384Certificate.tab 26736
```

- `A211384Certificate.good26760` · line 2312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26760 : A211384Partial.verifiedRows A211384Certificate.tab 26760
```

- `A211384Certificate.good26784` · line 2313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26784 : A211384Partial.verifiedRows A211384Certificate.tab 26784
```

- `A211384Certificate.good26808` · line 2314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26808 : A211384Partial.verifiedRows A211384Certificate.tab 26808
```

- `A211384Certificate.good26832` · line 2315 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26832 : A211384Partial.verifiedRows A211384Certificate.tab 26832
```

- `A211384Certificate.good26856` · line 2316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26856 : A211384Partial.verifiedRows A211384Certificate.tab 26856
```

- `A211384Certificate.good26880` · line 2317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26880 : A211384Partial.verifiedRows A211384Certificate.tab 26880
```

- `A211384Certificate.good26904` · line 2318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26904 : A211384Partial.verifiedRows A211384Certificate.tab 26904
```

- `A211384Certificate.good26928` · line 2319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26928 : A211384Partial.verifiedRows A211384Certificate.tab 26928
```

- `A211384Certificate.good26952` · line 2320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26952 : A211384Partial.verifiedRows A211384Certificate.tab 26952
```

- `A211384Certificate.good26976` · line 2321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good26976 : A211384Partial.verifiedRows A211384Certificate.tab 26976
```

- `A211384Certificate.good27000` · line 2322 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27000 : A211384Partial.verifiedRows A211384Certificate.tab 27000
```

- `A211384Certificate.good27024` · line 2323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27024 : A211384Partial.verifiedRows A211384Certificate.tab 27024
```

- `A211384Certificate.good27048` · line 2324 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27048 : A211384Partial.verifiedRows A211384Certificate.tab 27048
```

- `A211384Certificate.good27072` · line 2325 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27072 : A211384Partial.verifiedRows A211384Certificate.tab 27072
```

- `A211384Certificate.good27096` · line 2326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27096 : A211384Partial.verifiedRows A211384Certificate.tab 27096
```

- `A211384Certificate.good27120` · line 2327 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27120 : A211384Partial.verifiedRows A211384Certificate.tab 27120
```

- `A211384Certificate.good27144` · line 2328 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27144 : A211384Partial.verifiedRows A211384Certificate.tab 27144
```

- `A211384Certificate.good27168` · line 2329 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27168 : A211384Partial.verifiedRows A211384Certificate.tab 27168
```

- `A211384Certificate.good27192` · line 2330 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27192 : A211384Partial.verifiedRows A211384Certificate.tab 27192
```

- `A211384Certificate.good27216` · line 2331 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27216 : A211384Partial.verifiedRows A211384Certificate.tab 27216
```

- `A211384Certificate.good27240` · line 2332 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27240 : A211384Partial.verifiedRows A211384Certificate.tab 27240
```

- `A211384Certificate.good27264` · line 2333 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27264 : A211384Partial.verifiedRows A211384Certificate.tab 27264
```

- `A211384Certificate.good27288` · line 2334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27288 : A211384Partial.verifiedRows A211384Certificate.tab 27288
```

- `A211384Certificate.good27312` · line 2335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27312 : A211384Partial.verifiedRows A211384Certificate.tab 27312
```

- `A211384Certificate.good27336` · line 2336 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27336 : A211384Partial.verifiedRows A211384Certificate.tab 27336
```

- `A211384Certificate.good27360` · line 2337 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27360 : A211384Partial.verifiedRows A211384Certificate.tab 27360
```

- `A211384Certificate.good27384` · line 2338 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27384 : A211384Partial.verifiedRows A211384Certificate.tab 27384
```

- `A211384Certificate.good27408` · line 2339 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27408 : A211384Partial.verifiedRows A211384Certificate.tab 27408
```

- `A211384Certificate.good27432` · line 2340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27432 : A211384Partial.verifiedRows A211384Certificate.tab 27432
```

- `A211384Certificate.good27456` · line 2341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27456 : A211384Partial.verifiedRows A211384Certificate.tab 27456
```

- `A211384Certificate.good27480` · line 2342 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27480 : A211384Partial.verifiedRows A211384Certificate.tab 27480
```

- `A211384Certificate.good27504` · line 2343 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27504 : A211384Partial.verifiedRows A211384Certificate.tab 27504
```

- `A211384Certificate.good27528` · line 2344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27528 : A211384Partial.verifiedRows A211384Certificate.tab 27528
```

- `A211384Certificate.good27552` · line 2345 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27552 : A211384Partial.verifiedRows A211384Certificate.tab 27552
```

- `A211384Certificate.good27576` · line 2346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27576 : A211384Partial.verifiedRows A211384Certificate.tab 27576
```

- `A211384Certificate.good27600` · line 2347 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27600 : A211384Partial.verifiedRows A211384Certificate.tab 27600
```

- `A211384Certificate.good27624` · line 2348 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27624 : A211384Partial.verifiedRows A211384Certificate.tab 27624
```

- `A211384Certificate.good27648` · line 2349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27648 : A211384Partial.verifiedRows A211384Certificate.tab 27648
```

- `A211384Certificate.good27672` · line 2350 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27672 : A211384Partial.verifiedRows A211384Certificate.tab 27672
```

- `A211384Certificate.good27696` · line 2351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27696 : A211384Partial.verifiedRows A211384Certificate.tab 27696
```

- `A211384Certificate.good27720` · line 2352 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27720 : A211384Partial.verifiedRows A211384Certificate.tab 27720
```

- `A211384Certificate.good27744` · line 2353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27744 : A211384Partial.verifiedRows A211384Certificate.tab 27744
```

- `A211384Certificate.good27768` · line 2354 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27768 : A211384Partial.verifiedRows A211384Certificate.tab 27768
```

- `A211384Certificate.good27792` · line 2355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27792 : A211384Partial.verifiedRows A211384Certificate.tab 27792
```

- `A211384Certificate.good27816` · line 2356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27816 : A211384Partial.verifiedRows A211384Certificate.tab 27816
```

- `A211384Certificate.good27840` · line 2357 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27840 : A211384Partial.verifiedRows A211384Certificate.tab 27840
```

- `A211384Certificate.good27864` · line 2358 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27864 : A211384Partial.verifiedRows A211384Certificate.tab 27864
```

- `A211384Certificate.good27888` · line 2359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27888 : A211384Partial.verifiedRows A211384Certificate.tab 27888
```

- `A211384Certificate.good27912` · line 2360 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27912 : A211384Partial.verifiedRows A211384Certificate.tab 27912
```

- `A211384Certificate.good27936` · line 2361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27936 : A211384Partial.verifiedRows A211384Certificate.tab 27936
```

- `A211384Certificate.good27960` · line 2362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27960 : A211384Partial.verifiedRows A211384Certificate.tab 27960
```

- `A211384Certificate.good27984` · line 2363 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good27984 : A211384Partial.verifiedRows A211384Certificate.tab 27984
```

- `A211384Certificate.good28008` · line 2364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28008 : A211384Partial.verifiedRows A211384Certificate.tab 28008
```

- `A211384Certificate.good28032` · line 2365 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28032 : A211384Partial.verifiedRows A211384Certificate.tab 28032
```

- `A211384Certificate.good28056` · line 2366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28056 : A211384Partial.verifiedRows A211384Certificate.tab 28056
```

- `A211384Certificate.good28080` · line 2367 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28080 : A211384Partial.verifiedRows A211384Certificate.tab 28080
```

- `A211384Certificate.good28104` · line 2368 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28104 : A211384Partial.verifiedRows A211384Certificate.tab 28104
```

- `A211384Certificate.good28128` · line 2369 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28128 : A211384Partial.verifiedRows A211384Certificate.tab 28128
```

- `A211384Certificate.good28152` · line 2370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28152 : A211384Partial.verifiedRows A211384Certificate.tab 28152
```

- `A211384Certificate.good28176` · line 2371 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28176 : A211384Partial.verifiedRows A211384Certificate.tab 28176
```

- `A211384Certificate.good28200` · line 2372 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28200 : A211384Partial.verifiedRows A211384Certificate.tab 28200
```

- `A211384Certificate.good28224` · line 2373 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28224 : A211384Partial.verifiedRows A211384Certificate.tab 28224
```

- `A211384Certificate.good28248` · line 2374 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28248 : A211384Partial.verifiedRows A211384Certificate.tab 28248
```

- `A211384Certificate.good28272` · line 2375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28272 : A211384Partial.verifiedRows A211384Certificate.tab 28272
```

- `A211384Certificate.good28296` · line 2376 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28296 : A211384Partial.verifiedRows A211384Certificate.tab 28296
```

- `A211384Certificate.good28320` · line 2377 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28320 : A211384Partial.verifiedRows A211384Certificate.tab 28320
```

- `A211384Certificate.good28344` · line 2378 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28344 : A211384Partial.verifiedRows A211384Certificate.tab 28344
```

- `A211384Certificate.good28368` · line 2379 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28368 : A211384Partial.verifiedRows A211384Certificate.tab 28368
```

- `A211384Certificate.good28392` · line 2380 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28392 : A211384Partial.verifiedRows A211384Certificate.tab 28392
```

- `A211384Certificate.good28416` · line 2381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28416 : A211384Partial.verifiedRows A211384Certificate.tab 28416
```

- `A211384Certificate.good28440` · line 2382 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28440 : A211384Partial.verifiedRows A211384Certificate.tab 28440
```

- `A211384Certificate.good28464` · line 2383 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28464 : A211384Partial.verifiedRows A211384Certificate.tab 28464
```

- `A211384Certificate.good28488` · line 2384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28488 : A211384Partial.verifiedRows A211384Certificate.tab 28488
```

- `A211384Certificate.good28512` · line 2385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28512 : A211384Partial.verifiedRows A211384Certificate.tab 28512
```

- `A211384Certificate.good28536` · line 2386 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28536 : A211384Partial.verifiedRows A211384Certificate.tab 28536
```

- `A211384Certificate.good28560` · line 2387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28560 : A211384Partial.verifiedRows A211384Certificate.tab 28560
```

- `A211384Certificate.good28584` · line 2388 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28584 : A211384Partial.verifiedRows A211384Certificate.tab 28584
```

- `A211384Certificate.good28608` · line 2389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28608 : A211384Partial.verifiedRows A211384Certificate.tab 28608
```

- `A211384Certificate.good28632` · line 2390 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28632 : A211384Partial.verifiedRows A211384Certificate.tab 28632
```

- `A211384Certificate.good28656` · line 2391 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28656 : A211384Partial.verifiedRows A211384Certificate.tab 28656
```

- `A211384Certificate.good28680` · line 2392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28680 : A211384Partial.verifiedRows A211384Certificate.tab 28680
```

- `A211384Certificate.good28704` · line 2393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28704 : A211384Partial.verifiedRows A211384Certificate.tab 28704
```

- `A211384Certificate.good28728` · line 2394 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28728 : A211384Partial.verifiedRows A211384Certificate.tab 28728
```

- `A211384Certificate.good28752` · line 2395 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28752 : A211384Partial.verifiedRows A211384Certificate.tab 28752
```

- `A211384Certificate.good28776` · line 2396 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28776 : A211384Partial.verifiedRows A211384Certificate.tab 28776
```

- `A211384Certificate.good28800` · line 2397 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28800 : A211384Partial.verifiedRows A211384Certificate.tab 28800
```

- `A211384Certificate.good28824` · line 2398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28824 : A211384Partial.verifiedRows A211384Certificate.tab 28824
```

- `A211384Certificate.good28848` · line 2399 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28848 : A211384Partial.verifiedRows A211384Certificate.tab 28848
```

- `A211384Certificate.good28872` · line 2400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28872 : A211384Partial.verifiedRows A211384Certificate.tab 28872
```

- `A211384Certificate.good28896` · line 2401 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28896 : A211384Partial.verifiedRows A211384Certificate.tab 28896
```

- `A211384Certificate.good28920` · line 2402 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28920 : A211384Partial.verifiedRows A211384Certificate.tab 28920
```

- `A211384Certificate.good28944` · line 2403 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28944 : A211384Partial.verifiedRows A211384Certificate.tab 28944
```

- `A211384Certificate.good28968` · line 2404 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28968 : A211384Partial.verifiedRows A211384Certificate.tab 28968
```

- `A211384Certificate.good28992` · line 2405 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good28992 : A211384Partial.verifiedRows A211384Certificate.tab 28992
```

- `A211384Certificate.good29016` · line 2406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29016 : A211384Partial.verifiedRows A211384Certificate.tab 29016
```

- `A211384Certificate.good29040` · line 2407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29040 : A211384Partial.verifiedRows A211384Certificate.tab 29040
```

- `A211384Certificate.good29064` · line 2408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29064 : A211384Partial.verifiedRows A211384Certificate.tab 29064
```

- `A211384Certificate.good29088` · line 2409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29088 : A211384Partial.verifiedRows A211384Certificate.tab 29088
```

- `A211384Certificate.good29112` · line 2410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29112 : A211384Partial.verifiedRows A211384Certificate.tab 29112
```

- `A211384Certificate.good29136` · line 2411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29136 : A211384Partial.verifiedRows A211384Certificate.tab 29136
```

- `A211384Certificate.good29160` · line 2412 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29160 : A211384Partial.verifiedRows A211384Certificate.tab 29160
```

- `A211384Certificate.good29184` · line 2413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29184 : A211384Partial.verifiedRows A211384Certificate.tab 29184
```

- `A211384Certificate.good29208` · line 2414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29208 : A211384Partial.verifiedRows A211384Certificate.tab 29208
```

- `A211384Certificate.good29232` · line 2415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29232 : A211384Partial.verifiedRows A211384Certificate.tab 29232
```

- `A211384Certificate.good29256` · line 2416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29256 : A211384Partial.verifiedRows A211384Certificate.tab 29256
```

- `A211384Certificate.good29280` · line 2417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29280 : A211384Partial.verifiedRows A211384Certificate.tab 29280
```

- `A211384Certificate.good29304` · line 2418 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29304 : A211384Partial.verifiedRows A211384Certificate.tab 29304
```

- `A211384Certificate.good29328` · line 2419 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29328 : A211384Partial.verifiedRows A211384Certificate.tab 29328
```

- `A211384Certificate.good29352` · line 2420 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29352 : A211384Partial.verifiedRows A211384Certificate.tab 29352
```

- `A211384Certificate.good29376` · line 2421 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29376 : A211384Partial.verifiedRows A211384Certificate.tab 29376
```

- `A211384Certificate.good29400` · line 2422 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29400 : A211384Partial.verifiedRows A211384Certificate.tab 29400
```

- `A211384Certificate.good29424` · line 2423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29424 : A211384Partial.verifiedRows A211384Certificate.tab 29424
```

- `A211384Certificate.good29448` · line 2424 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29448 : A211384Partial.verifiedRows A211384Certificate.tab 29448
```

- `A211384Certificate.good29472` · line 2425 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29472 : A211384Partial.verifiedRows A211384Certificate.tab 29472
```

- `A211384Certificate.good29496` · line 2426 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29496 : A211384Partial.verifiedRows A211384Certificate.tab 29496
```

- `A211384Certificate.good29520` · line 2427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29520 : A211384Partial.verifiedRows A211384Certificate.tab 29520
```

- `A211384Certificate.good29544` · line 2428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29544 : A211384Partial.verifiedRows A211384Certificate.tab 29544
```

- `A211384Certificate.good29568` · line 2429 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29568 : A211384Partial.verifiedRows A211384Certificate.tab 29568
```

- `A211384Certificate.good29592` · line 2430 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29592 : A211384Partial.verifiedRows A211384Certificate.tab 29592
```

- `A211384Certificate.good29616` · line 2431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29616 : A211384Partial.verifiedRows A211384Certificate.tab 29616
```

- `A211384Certificate.good29640` · line 2432 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29640 : A211384Partial.verifiedRows A211384Certificate.tab 29640
```

- `A211384Certificate.good29664` · line 2433 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29664 : A211384Partial.verifiedRows A211384Certificate.tab 29664
```

- `A211384Certificate.good29688` · line 2434 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29688 : A211384Partial.verifiedRows A211384Certificate.tab 29688
```

- `A211384Certificate.good29712` · line 2435 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29712 : A211384Partial.verifiedRows A211384Certificate.tab 29712
```

- `A211384Certificate.good29736` · line 2436 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29736 : A211384Partial.verifiedRows A211384Certificate.tab 29736
```

- `A211384Certificate.good29760` · line 2437 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29760 : A211384Partial.verifiedRows A211384Certificate.tab 29760
```

- `A211384Certificate.good29784` · line 2438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29784 : A211384Partial.verifiedRows A211384Certificate.tab 29784
```

- `A211384Certificate.good29808` · line 2439 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29808 : A211384Partial.verifiedRows A211384Certificate.tab 29808
```

- `A211384Certificate.good29832` · line 2440 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29832 : A211384Partial.verifiedRows A211384Certificate.tab 29832
```

- `A211384Certificate.good29856` · line 2441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29856 : A211384Partial.verifiedRows A211384Certificate.tab 29856
```

- `A211384Certificate.good29880` · line 2442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29880 : A211384Partial.verifiedRows A211384Certificate.tab 29880
```

- `A211384Certificate.good29904` · line 2443 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29904 : A211384Partial.verifiedRows A211384Certificate.tab 29904
```

- `A211384Certificate.good29928` · line 2444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29928 : A211384Partial.verifiedRows A211384Certificate.tab 29928
```

- `A211384Certificate.good29952` · line 2445 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29952 : A211384Partial.verifiedRows A211384Certificate.tab 29952
```

- `A211384Certificate.good29976` · line 2446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good29976 : A211384Partial.verifiedRows A211384Certificate.tab 29976
```

- `A211384Certificate.good30000` · line 2447 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30000 : A211384Partial.verifiedRows A211384Certificate.tab 30000
```

- `A211384Certificate.good30024` · line 2448 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30024 : A211384Partial.verifiedRows A211384Certificate.tab 30024
```

- `A211384Certificate.good30048` · line 2449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30048 : A211384Partial.verifiedRows A211384Certificate.tab 30048
```

- `A211384Certificate.good30072` · line 2450 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30072 : A211384Partial.verifiedRows A211384Certificate.tab 30072
```

- `A211384Certificate.good30096` · line 2451 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30096 : A211384Partial.verifiedRows A211384Certificate.tab 30096
```

- `A211384Certificate.good30120` · line 2452 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30120 : A211384Partial.verifiedRows A211384Certificate.tab 30120
```

- `A211384Certificate.good30144` · line 2453 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30144 : A211384Partial.verifiedRows A211384Certificate.tab 30144
```

- `A211384Certificate.good30168` · line 2454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30168 : A211384Partial.verifiedRows A211384Certificate.tab 30168
```

- `A211384Certificate.good30192` · line 2455 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30192 : A211384Partial.verifiedRows A211384Certificate.tab 30192
```

- `A211384Certificate.good30216` · line 2456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30216 : A211384Partial.verifiedRows A211384Certificate.tab 30216
```

- `A211384Certificate.good30240` · line 2457 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30240 : A211384Partial.verifiedRows A211384Certificate.tab 30240
```

- `A211384Certificate.good30264` · line 2458 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30264 : A211384Partial.verifiedRows A211384Certificate.tab 30264
```

- `A211384Certificate.good30288` · line 2459 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30288 : A211384Partial.verifiedRows A211384Certificate.tab 30288
```

- `A211384Certificate.good30312` · line 2460 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30312 : A211384Partial.verifiedRows A211384Certificate.tab 30312
```

- `A211384Certificate.good30336` · line 2461 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30336 : A211384Partial.verifiedRows A211384Certificate.tab 30336
```

- `A211384Certificate.good30360` · line 2462 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30360 : A211384Partial.verifiedRows A211384Certificate.tab 30360
```

- `A211384Certificate.good30384` · line 2463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30384 : A211384Partial.verifiedRows A211384Certificate.tab 30384
```

- `A211384Certificate.good30408` · line 2464 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30408 : A211384Partial.verifiedRows A211384Certificate.tab 30408
```

- `A211384Certificate.good30432` · line 2465 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30432 : A211384Partial.verifiedRows A211384Certificate.tab 30432
```

- `A211384Certificate.good30456` · line 2466 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30456 : A211384Partial.verifiedRows A211384Certificate.tab 30456
```

- `A211384Certificate.good30480` · line 2467 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30480 : A211384Partial.verifiedRows A211384Certificate.tab 30480
```

- `A211384Certificate.good30504` · line 2468 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30504 : A211384Partial.verifiedRows A211384Certificate.tab 30504
```

- `A211384Certificate.good30528` · line 2469 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30528 : A211384Partial.verifiedRows A211384Certificate.tab 30528
```

- `A211384Certificate.good30552` · line 2470 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30552 : A211384Partial.verifiedRows A211384Certificate.tab 30552
```

- `A211384Certificate.good30576` · line 2471 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30576 : A211384Partial.verifiedRows A211384Certificate.tab 30576
```

- `A211384Certificate.good30600` · line 2472 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30600 : A211384Partial.verifiedRows A211384Certificate.tab 30600
```

- `A211384Certificate.good30624` · line 2473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30624 : A211384Partial.verifiedRows A211384Certificate.tab 30624
```

- `A211384Certificate.good30648` · line 2474 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30648 : A211384Partial.verifiedRows A211384Certificate.tab 30648
```

- `A211384Certificate.good30672` · line 2475 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30672 : A211384Partial.verifiedRows A211384Certificate.tab 30672
```

- `A211384Certificate.good30696` · line 2476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30696 : A211384Partial.verifiedRows A211384Certificate.tab 30696
```

- `A211384Certificate.good30720` · line 2477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30720 : A211384Partial.verifiedRows A211384Certificate.tab 30720
```

- `A211384Certificate.good30744` · line 2478 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30744 : A211384Partial.verifiedRows A211384Certificate.tab 30744
```

- `A211384Certificate.good30768` · line 2479 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30768 : A211384Partial.verifiedRows A211384Certificate.tab 30768
```

- `A211384Certificate.good30792` · line 2480 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30792 : A211384Partial.verifiedRows A211384Certificate.tab 30792
```

- `A211384Certificate.good30816` · line 2481 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30816 : A211384Partial.verifiedRows A211384Certificate.tab 30816
```

- `A211384Certificate.good30840` · line 2482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30840 : A211384Partial.verifiedRows A211384Certificate.tab 30840
```

- `A211384Certificate.good30864` · line 2483 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30864 : A211384Partial.verifiedRows A211384Certificate.tab 30864
```

- `A211384Certificate.good30888` · line 2484 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30888 : A211384Partial.verifiedRows A211384Certificate.tab 30888
```

- `A211384Certificate.good30912` · line 2485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30912 : A211384Partial.verifiedRows A211384Certificate.tab 30912
```

- `A211384Certificate.good30936` · line 2486 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30936 : A211384Partial.verifiedRows A211384Certificate.tab 30936
```

- `A211384Certificate.good30960` · line 2487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30960 : A211384Partial.verifiedRows A211384Certificate.tab 30960
```

- `A211384Certificate.good30984` · line 2488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good30984 : A211384Partial.verifiedRows A211384Certificate.tab 30984
```

- `A211384Certificate.good31008` · line 2489 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good31008 : A211384Partial.verifiedRows A211384Certificate.tab 31008
```

- `A211384Certificate.good31032` · line 2490 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good31032 : A211384Partial.verifiedRows A211384Certificate.tab 31032
```

- `A211384Certificate.good31056` · line 2491 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good31056 : A211384Partial.verifiedRows A211384Certificate.tab 31056
```

- `A211384Certificate.good31080` · line 2492 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good31080 : A211384Partial.verifiedRows A211384Certificate.tab 31080
```

- `A211384Certificate.good31104` · line 2493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good31104 : A211384Partial.verifiedRows A211384Certificate.tab 31104
```

- `A211384Certificate.good31128` · line 2494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good31128 : A211384Partial.verifiedRows A211384Certificate.tab 31128
```

- `A211384Certificate.good31152` · line 2495 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good31152 : A211384Partial.verifiedRows A211384Certificate.tab 31152
```

- `A211384Certificate.good31176` · line 2496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good31176 : A211384Partial.verifiedRows A211384Certificate.tab 31176
```

- `A211384Certificate.good31200` · line 2497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good31200 : A211384Partial.verifiedRows A211384Certificate.tab 31200
```

- `A211384Certificate.good31215` · line 2498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.good31215 : A211384Partial.verifiedRows A211384Certificate.tab 31215
```

- `A211384Certificate.spec` · line 2500 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.spec {i : ℕ} (hi : i ≤ 31214) : A211384Certificate.tab i = OMA.S_oeis_a211384.a i
```

- `A211384Certificate.three_dvd_witness` · line 2503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.three_dvd_witness {d : ℕ} (hd : d ∈ A211384Certificate.ds) : 3 ∣ OMA.S_oeis_a211384.a d
```

- `A211384Certificate.checked_through_31214` · line 2510 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Certificate.checked_through_31214 {n : ℕ} (h : n ≤ 31214) (hn : 1 < n) (hc : ¬Nat.Prime n) :
  OMA.S_oeis_a211384.a n = OMA.S_oeis_a211384.a (n - 1) + 1 ↔ n = 10 ∨ n = 25
```

- `A211384Partial.classification_thirteen_smooth` · line 2519 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A211384Partial.classification_thirteen_smooth (i j k l h n : ℕ) (hn : 1 < n) (hc : ¬Nat.Prime n)
  (hi : n = 3 ^ i * 5 ^ j * 7 ^ k * 11 ^ l * 13 ^ h ∨ n = 3 ^ i * 5 ^ j * 7 ^ k * 11 ^ l * 13 ^ h + 1) :
  OMA.S_oeis_a211384.a n = OMA.S_oeis_a211384.a (n - 1) + 1 ↔ n = 10 ∨ n = 25
```

## Beaten and unfiled work

- [`oeis-a211384.lean`](unfiled/oeis-a211384.lean) · unfiled · Proof attempt for A211384: a(1) = 1, a(2) = 3; for n>2, a(n) = smallest number > a(n-1) such that a(n) is divisible by a(d) for all divisors d of n. · `type_of% @OMA.S_oeis_a211384.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms propext, sorryAx · Unknown (no submission recorded)
