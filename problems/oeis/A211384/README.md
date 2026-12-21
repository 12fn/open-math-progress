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

212 more declarations are in [`BenchNamed.lean`](lean/BenchNamed.lean).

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

1,265 more declarations are in [`LargeCert.lean`](lean/LargeCert.lean).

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

1,329 more declarations are in [`Salvage.lean`](lean/Salvage.lean).

## Beaten and unfiled work

- [`oeis-a211384.lean`](unfiled/oeis-a211384.lean) · unfiled · Proof attempt for A211384: a(1) = 1, a(2) = 3; for n>2, a(n) = smallest number > a(n-1) such that a(n) is divisible by a(d) for all divisors d of n. · `type_of% @OMA.S_oeis_a211384.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms propext, sorryAx · Unknown (no submission recorded)
