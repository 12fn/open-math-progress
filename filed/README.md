# Filed pull requests

These submissions came from local Git blobs listed in the submission logs.

## [Pull request 235867](https://github.com/lefttosolve2/open-math-agents/pull/235867)

Submitted 2026-12-09T09:11:06Z · Git blob `7cffd00a87fce37aa067087edb0af944d6f96046`

### [`oeis-a338024.lean`](proofs/oeis-a338024.lean)

**verified.**

- `Cert.push_nonzero` · line 103 · verified · axioms `propext`

```lean
Cert.push_nonzero (c : Cert.Peg) (p : Cert.Profile) : Cert.push c p ≠ 0
```

- `Cert.push_single` · line 106 · verified · axioms `propext`

```lean
Cert.push_single (c : Cert.Peg) : Cert.push c (Cert.push c 0) = Cert.push c 0
```

- `Cert.rel_base` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.rel_base (c : Cert.Peg) (p : Cert.Profile) : Cert.rel c (Cert.push c p) (Cert.push (c + 1) p)
```

- `Cert.rel_closure_check` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.rel_closure_check (c : Cert.Peg) (p : Cert.Profile) :
  ((Cert.adj c p).all fun q =>
      decide (∀ (r : Cert.Peg), r ≠ c → r ≠ c + 1 → Cert.rel c (Cert.push r p) (Cert.push r q))) =
    true
```

- `Cert.rel_push` · line 118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.rel_push {c : Cert.Peg} {p q : Cert.Profile} (h : Cert.rel c p q) (r : Cert.Peg) (h₁ : r ≠ c) (h₂ : r ≠ c + 1) :
  Cert.rel c (Cert.push r p) (Cert.push r q)
```

- `Cert.good_0` · line 124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_0 (i : Fin 64) : Cert.good ⟨0 + ↑i, ⋯⟩
```

- `Cert.good_1` · line 127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_1 (i : Fin 64) : Cert.good ⟨64 + ↑i, ⋯⟩
```

- `Cert.good_2` · line 130 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_2 (i : Fin 64) : Cert.good ⟨128 + ↑i, ⋯⟩
```

- `Cert.good_3` · line 133 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_3 (i : Fin 64) : Cert.good ⟨192 + ↑i, ⋯⟩
```

- `Cert.good_4` · line 136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_4 (i : Fin 64) : Cert.good ⟨256 + ↑i, ⋯⟩
```

- `Cert.good_5` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_5 (i : Fin 64) : Cert.good ⟨320 + ↑i, ⋯⟩
```

- `Cert.good_6` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_6 (i : Fin 64) : Cert.good ⟨384 + ↑i, ⋯⟩
```

- `Cert.good_7` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_7 (i : Fin 64) : Cert.good ⟨448 + ↑i, ⋯⟩
```

- `Cert.good_8` · line 148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_8 (i : Fin 64) : Cert.good ⟨512 + ↑i, ⋯⟩
```

- `Cert.good_9` · line 151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_9 (i : Fin 64) : Cert.good ⟨576 + ↑i, ⋯⟩
```

- `Cert.good_10` · line 154 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_10 (i : Fin 64) : Cert.good ⟨640 + ↑i, ⋯⟩
```

- `Cert.good_11` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_11 (i : Fin 64) : Cert.good ⟨704 + ↑i, ⋯⟩
```

- `Cert.good_12` · line 160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_12 (i : Fin 64) : Cert.good ⟨768 + ↑i, ⋯⟩
```

- `Cert.good_13` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_13 (i : Fin 64) : Cert.good ⟨832 + ↑i, ⋯⟩
```

- `Cert.good_14` · line 166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_14 (i : Fin 64) : Cert.good ⟨896 + ↑i, ⋯⟩
```

- `Cert.good_15` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_15 (i : Fin 64) : Cert.good ⟨960 + ↑i, ⋯⟩
```

- `Cert.good_16` · line 172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_16 (i : Fin 64) : Cert.good ⟨1024 + ↑i, ⋯⟩
```

- `Cert.good_17` · line 175 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_17 (i : Fin 64) : Cert.good ⟨1088 + ↑i, ⋯⟩
```

- `Cert.good_18` · line 178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_18 (i : Fin 64) : Cert.good ⟨1152 + ↑i, ⋯⟩
```

- `Cert.good_19` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_19 (i : Fin 64) : Cert.good ⟨1216 + ↑i, ⋯⟩
```

- `Cert.good_20` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_20 (i : Fin 64) : Cert.good ⟨1280 + ↑i, ⋯⟩
```

- `Cert.good_21` · line 187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_21 (i : Fin 64) : Cert.good ⟨1344 + ↑i, ⋯⟩
```

- `Cert.good_22` · line 190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_22 (i : Fin 64) : Cert.good ⟨1408 + ↑i, ⋯⟩
```

- `Cert.good_23` · line 193 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_23 (i : Fin 64) : Cert.good ⟨1472 + ↑i, ⋯⟩
```

- `Cert.good_24` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_24 (i : Fin 64) : Cert.good ⟨1536 + ↑i, ⋯⟩
```

- `Cert.good_25` · line 199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_25 (i : Fin 64) : Cert.good ⟨1600 + ↑i, ⋯⟩
```

- `Cert.good_26` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_26 (i : Fin 64) : Cert.good ⟨1664 + ↑i, ⋯⟩
```

- `Cert.good_27` · line 205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_27 (i : Fin 64) : Cert.good ⟨1728 + ↑i, ⋯⟩
```

- `Cert.good_28` · line 208 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_28 (i : Fin 64) : Cert.good ⟨1792 + ↑i, ⋯⟩
```

- `Cert.good_29` · line 211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_29 (i : Fin 64) : Cert.good ⟨1856 + ↑i, ⋯⟩
```

- `Cert.good_30` · line 214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_30 (i : Fin 64) : Cert.good ⟨1920 + ↑i, ⋯⟩
```

- `Cert.good_31` · line 217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_31 (i : Fin 64) : Cert.good ⟨1984 + ↑i, ⋯⟩
```

- `Cert.good_32` · line 220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_32 (i : Fin 64) : Cert.good ⟨2048 + ↑i, ⋯⟩
```

- `Cert.good_33` · line 223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_33 (i : Fin 64) : Cert.good ⟨2112 + ↑i, ⋯⟩
```

- `Cert.good_34` · line 226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_34 (i : Fin 64) : Cert.good ⟨2176 + ↑i, ⋯⟩
```

- `Cert.good_35` · line 229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_35 (i : Fin 64) : Cert.good ⟨2240 + ↑i, ⋯⟩
```

- `Cert.good_36` · line 232 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_36 (i : Fin 64) : Cert.good ⟨2304 + ↑i, ⋯⟩
```

- `Cert.good_37` · line 235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_37 (i : Fin 64) : Cert.good ⟨2368 + ↑i, ⋯⟩
```

- `Cert.good_38` · line 238 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_38 (i : Fin 64) : Cert.good ⟨2432 + ↑i, ⋯⟩
```

- `Cert.good_39` · line 241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_39 (i : Fin 64) : Cert.good ⟨2496 + ↑i, ⋯⟩
```

- `Cert.good_40` · line 244 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_40 (i : Fin 64) : Cert.good ⟨2560 + ↑i, ⋯⟩
```

- `Cert.good_41` · line 247 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_41 (i : Fin 64) : Cert.good ⟨2624 + ↑i, ⋯⟩
```

- `Cert.good_42` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_42 (i : Fin 64) : Cert.good ⟨2688 + ↑i, ⋯⟩
```

- `Cert.good_43` · line 253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_43 (i : Fin 64) : Cert.good ⟨2752 + ↑i, ⋯⟩
```

- `Cert.good_44` · line 256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_44 (i : Fin 64) : Cert.good ⟨2816 + ↑i, ⋯⟩
```

- `Cert.good_45` · line 259 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_45 (i : Fin 64) : Cert.good ⟨2880 + ↑i, ⋯⟩
```

- `Cert.good_46` · line 262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_46 (i : Fin 64) : Cert.good ⟨2944 + ↑i, ⋯⟩
```

- `Cert.good_47` · line 265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_47 (i : Fin 64) : Cert.good ⟨3008 + ↑i, ⋯⟩
```

- `Cert.good_48` · line 268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_48 (i : Fin 64) : Cert.good ⟨3072 + ↑i, ⋯⟩
```

- `Cert.good_49` · line 271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_49 (i : Fin 64) : Cert.good ⟨3136 + ↑i, ⋯⟩
```

- `Cert.good_50` · line 274 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_50 (i : Fin 64) : Cert.good ⟨3200 + ↑i, ⋯⟩
```

- `Cert.good_51` · line 277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_51 (i : Fin 64) : Cert.good ⟨3264 + ↑i, ⋯⟩
```

- `Cert.good_52` · line 280 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_52 (i : Fin 64) : Cert.good ⟨3328 + ↑i, ⋯⟩
```

- `Cert.good_53` · line 283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_53 (i : Fin 64) : Cert.good ⟨3392 + ↑i, ⋯⟩
```

- `Cert.good_54` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_54 (i : Fin 64) : Cert.good ⟨3456 + ↑i, ⋯⟩
```

- `Cert.good_55` · line 289 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_55 (i : Fin 64) : Cert.good ⟨3520 + ↑i, ⋯⟩
```

- `Cert.good_56` · line 292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_56 (i : Fin 64) : Cert.good ⟨3584 + ↑i, ⋯⟩
```

- `Cert.good_57` · line 295 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_57 (i : Fin 64) : Cert.good ⟨3648 + ↑i, ⋯⟩
```

- `Cert.good_58` · line 298 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_58 (i : Fin 64) : Cert.good ⟨3712 + ↑i, ⋯⟩
```

- `Cert.good_59` · line 301 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_59 (i : Fin 64) : Cert.good ⟨3776 + ↑i, ⋯⟩
```

- `Cert.good_60` · line 304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_60 (i : Fin 64) : Cert.good ⟨3840 + ↑i, ⋯⟩
```

- `Cert.good_61` · line 307 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_61 (i : Fin 64) : Cert.good ⟨3904 + ↑i, ⋯⟩
```

- `Cert.good_62` · line 310 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_62 (i : Fin 64) : Cert.good ⟨3968 + ↑i, ⋯⟩
```

- `Cert.good_63` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_63 (i : Fin 64) : Cert.good ⟨4032 + ↑i, ⋯⟩
```

- `Cert.good_all` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_all (s : Cert.Code) : Cert.good s
```

- `BaseCert.primary_0` · line 487 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_0 (i : Fin 16) : BaseCert.primaryGood ⟨0 + ↑i, ⋯⟩
```

- `BaseCert.primary_1` · line 490 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_1 (i : Fin 16) : BaseCert.primaryGood ⟨16 + ↑i, ⋯⟩
```

- `BaseCert.primary_2` · line 493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_2 (i : Fin 16) : BaseCert.primaryGood ⟨32 + ↑i, ⋯⟩
```

- `BaseCert.primary_3` · line 496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_3 (i : Fin 16) : BaseCert.primaryGood ⟨48 + ↑i, ⋯⟩
```

- `BaseCert.primary_4` · line 499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_4 (i : Fin 16) : BaseCert.primaryGood ⟨64 + ↑i, ⋯⟩
```

- `BaseCert.primary_5` · line 502 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_5 (i : Fin 16) : BaseCert.primaryGood ⟨80 + ↑i, ⋯⟩
```

- `BaseCert.primary_6` · line 505 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_6 (i : Fin 16) : BaseCert.primaryGood ⟨96 + ↑i, ⋯⟩
```

- `BaseCert.primary_7` · line 508 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_7 (i : Fin 16) : BaseCert.primaryGood ⟨112 + ↑i, ⋯⟩
```

- `BaseCert.primary_8` · line 511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_8 (i : Fin 16) : BaseCert.primaryGood ⟨128 + ↑i, ⋯⟩
```

- `BaseCert.primary_9` · line 514 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_9 (i : Fin 16) : BaseCert.primaryGood ⟨144 + ↑i, ⋯⟩
```

- `BaseCert.primary_10` · line 517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_10 (i : Fin 16) : BaseCert.primaryGood ⟨160 + ↑i, ⋯⟩
```

- `BaseCert.primary_11` · line 520 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_11 (i : Fin 16) : BaseCert.primaryGood ⟨176 + ↑i, ⋯⟩
```

- `BaseCert.primary_12` · line 523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_12 (i : Fin 16) : BaseCert.primaryGood ⟨192 + ↑i, ⋯⟩
```

- `BaseCert.primary_13` · line 526 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_13 (i : Fin 16) : BaseCert.primaryGood ⟨208 + ↑i, ⋯⟩
```

- `BaseCert.primary_14` · line 529 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_14 (i : Fin 16) : BaseCert.primaryGood ⟨224 + ↑i, ⋯⟩
```

- `BaseCert.primary_15` · line 532 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_15 (i : Fin 16) : BaseCert.primaryGood ⟨240 + ↑i, ⋯⟩
```

- `BaseCert.primary_all` · line 535 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_all (s : Fin 256) : BaseCert.primaryGood s
```

- `BaseCert.secondary_0` · line 560 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_0 (i : Fin 64) : BaseCert.secondaryGood ⟨0 + ↑i, ⋯⟩
```

- `BaseCert.secondary_1` · line 563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_1 (i : Fin 64) : BaseCert.secondaryGood ⟨64 + ↑i, ⋯⟩
```

- `BaseCert.secondary_2` · line 566 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_2 (i : Fin 64) : BaseCert.secondaryGood ⟨128 + ↑i, ⋯⟩
```

- `BaseCert.secondary_3` · line 569 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_3 (i : Fin 64) : BaseCert.secondaryGood ⟨192 + ↑i, ⋯⟩
```

- `BaseCert.secondary_4` · line 572 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_4 (i : Fin 64) : BaseCert.secondaryGood ⟨256 + ↑i, ⋯⟩
```

- `BaseCert.secondary_5` · line 575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_5 (i : Fin 64) : BaseCert.secondaryGood ⟨320 + ↑i, ⋯⟩
```

- `BaseCert.secondary_6` · line 578 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_6 (i : Fin 64) : BaseCert.secondaryGood ⟨384 + ↑i, ⋯⟩
```

- `BaseCert.secondary_7` · line 581 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_7 (i : Fin 64) : BaseCert.secondaryGood ⟨448 + ↑i, ⋯⟩
```

- `BaseCert.secondary_8` · line 584 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_8 (i : Fin 64) : BaseCert.secondaryGood ⟨512 + ↑i, ⋯⟩
```

- `BaseCert.secondary_9` · line 587 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_9 (i : Fin 64) : BaseCert.secondaryGood ⟨576 + ↑i, ⋯⟩
```

- `BaseCert.secondary_10` · line 590 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_10 (i : Fin 64) : BaseCert.secondaryGood ⟨640 + ↑i, ⋯⟩
```

- `BaseCert.secondary_11` · line 593 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_11 (i : Fin 64) : BaseCert.secondaryGood ⟨704 + ↑i, ⋯⟩
```

- `BaseCert.secondary_12` · line 596 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_12 (i : Fin 64) : BaseCert.secondaryGood ⟨768 + ↑i, ⋯⟩
```

- `BaseCert.secondary_13` · line 599 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_13 (i : Fin 64) : BaseCert.secondaryGood ⟨832 + ↑i, ⋯⟩
```

- `BaseCert.secondary_14` · line 602 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_14 (i : Fin 64) : BaseCert.secondaryGood ⟨896 + ↑i, ⋯⟩
```

- `BaseCert.secondary_15` · line 605 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_15 (i : Fin 64) : BaseCert.secondaryGood ⟨960 + ↑i, ⋯⟩
```

- `BaseCert.secondary_16` · line 608 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_16 (i : Fin 64) : BaseCert.secondaryGood ⟨1024 + ↑i, ⋯⟩
```

- `BaseCert.secondary_17` · line 611 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_17 (i : Fin 64) : BaseCert.secondaryGood ⟨1088 + ↑i, ⋯⟩
```

- `BaseCert.secondary_18` · line 614 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_18 (i : Fin 64) : BaseCert.secondaryGood ⟨1152 + ↑i, ⋯⟩
```

- `BaseCert.secondary_19` · line 617 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_19 (i : Fin 64) : BaseCert.secondaryGood ⟨1216 + ↑i, ⋯⟩
```

- `BaseCert.secondary_20` · line 620 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_20 (i : Fin 64) : BaseCert.secondaryGood ⟨1280 + ↑i, ⋯⟩
```

- `BaseCert.secondary_21` · line 623 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_21 (i : Fin 64) : BaseCert.secondaryGood ⟨1344 + ↑i, ⋯⟩
```

- `BaseCert.secondary_22` · line 626 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_22 (i : Fin 64) : BaseCert.secondaryGood ⟨1408 + ↑i, ⋯⟩
```

- `BaseCert.secondary_23` · line 629 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_23 (i : Fin 64) : BaseCert.secondaryGood ⟨1472 + ↑i, ⋯⟩
```

- `BaseCert.secondary_24` · line 632 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_24 (i : Fin 64) : BaseCert.secondaryGood ⟨1536 + ↑i, ⋯⟩
```

- `BaseCert.secondary_25` · line 635 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_25 (i : Fin 64) : BaseCert.secondaryGood ⟨1600 + ↑i, ⋯⟩
```

- `BaseCert.secondary_26` · line 638 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_26 (i : Fin 64) : BaseCert.secondaryGood ⟨1664 + ↑i, ⋯⟩
```

- `BaseCert.secondary_27` · line 641 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_27 (i : Fin 64) : BaseCert.secondaryGood ⟨1728 + ↑i, ⋯⟩
```

- `BaseCert.secondary_28` · line 644 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_28 (i : Fin 64) : BaseCert.secondaryGood ⟨1792 + ↑i, ⋯⟩
```

- `BaseCert.secondary_29` · line 647 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_29 (i : Fin 64) : BaseCert.secondaryGood ⟨1856 + ↑i, ⋯⟩
```

- `BaseCert.secondary_30` · line 650 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_30 (i : Fin 64) : BaseCert.secondaryGood ⟨1920 + ↑i, ⋯⟩
```

- `BaseCert.secondary_31` · line 653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_31 (i : Fin 64) : BaseCert.secondaryGood ⟨1984 + ↑i, ⋯⟩
```

- `BaseCert.secondary_32` · line 656 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_32 (i : Fin 64) : BaseCert.secondaryGood ⟨2048 + ↑i, ⋯⟩
```

- `BaseCert.secondary_33` · line 659 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_33 (i : Fin 64) : BaseCert.secondaryGood ⟨2112 + ↑i, ⋯⟩
```

- `BaseCert.secondary_34` · line 662 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_34 (i : Fin 64) : BaseCert.secondaryGood ⟨2176 + ↑i, ⋯⟩
```

- `BaseCert.secondary_35` · line 665 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_35 (i : Fin 64) : BaseCert.secondaryGood ⟨2240 + ↑i, ⋯⟩
```

- `BaseCert.secondary_36` · line 668 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_36 (i : Fin 64) : BaseCert.secondaryGood ⟨2304 + ↑i, ⋯⟩
```

- `BaseCert.secondary_37` · line 671 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_37 (i : Fin 64) : BaseCert.secondaryGood ⟨2368 + ↑i, ⋯⟩
```

- `BaseCert.secondary_38` · line 674 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_38 (i : Fin 64) : BaseCert.secondaryGood ⟨2432 + ↑i, ⋯⟩
```

- `BaseCert.secondary_39` · line 677 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_39 (i : Fin 64) : BaseCert.secondaryGood ⟨2496 + ↑i, ⋯⟩
```

- `BaseCert.secondary_40` · line 680 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_40 (i : Fin 64) : BaseCert.secondaryGood ⟨2560 + ↑i, ⋯⟩
```

- `BaseCert.secondary_41` · line 683 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_41 (i : Fin 64) : BaseCert.secondaryGood ⟨2624 + ↑i, ⋯⟩
```

- `BaseCert.secondary_42` · line 686 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_42 (i : Fin 64) : BaseCert.secondaryGood ⟨2688 + ↑i, ⋯⟩
```

- `BaseCert.secondary_43` · line 689 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_43 (i : Fin 64) : BaseCert.secondaryGood ⟨2752 + ↑i, ⋯⟩
```

- `BaseCert.secondary_44` · line 692 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_44 (i : Fin 64) : BaseCert.secondaryGood ⟨2816 + ↑i, ⋯⟩
```

- `BaseCert.secondary_45` · line 695 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_45 (i : Fin 64) : BaseCert.secondaryGood ⟨2880 + ↑i, ⋯⟩
```

- `BaseCert.secondary_46` · line 698 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_46 (i : Fin 64) : BaseCert.secondaryGood ⟨2944 + ↑i, ⋯⟩
```

- `BaseCert.secondary_47` · line 701 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_47 (i : Fin 64) : BaseCert.secondaryGood ⟨3008 + ↑i, ⋯⟩
```

- `BaseCert.secondary_48` · line 704 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_48 (i : Fin 64) : BaseCert.secondaryGood ⟨3072 + ↑i, ⋯⟩
```

- `BaseCert.secondary_49` · line 707 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_49 (i : Fin 64) : BaseCert.secondaryGood ⟨3136 + ↑i, ⋯⟩
```

- `BaseCert.secondary_50` · line 710 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_50 (i : Fin 64) : BaseCert.secondaryGood ⟨3200 + ↑i, ⋯⟩
```

- `BaseCert.secondary_51` · line 713 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_51 (i : Fin 64) : BaseCert.secondaryGood ⟨3264 + ↑i, ⋯⟩
```

- `BaseCert.secondary_52` · line 716 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_52 (i : Fin 64) : BaseCert.secondaryGood ⟨3328 + ↑i, ⋯⟩
```

- `BaseCert.secondary_53` · line 719 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_53 (i : Fin 64) : BaseCert.secondaryGood ⟨3392 + ↑i, ⋯⟩
```

- `BaseCert.secondary_54` · line 722 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_54 (i : Fin 64) : BaseCert.secondaryGood ⟨3456 + ↑i, ⋯⟩
```

- `BaseCert.secondary_55` · line 725 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_55 (i : Fin 64) : BaseCert.secondaryGood ⟨3520 + ↑i, ⋯⟩
```

- `BaseCert.secondary_56` · line 728 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_56 (i : Fin 64) : BaseCert.secondaryGood ⟨3584 + ↑i, ⋯⟩
```

- `BaseCert.secondary_57` · line 731 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_57 (i : Fin 64) : BaseCert.secondaryGood ⟨3648 + ↑i, ⋯⟩
```

- `BaseCert.secondary_58` · line 734 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_58 (i : Fin 64) : BaseCert.secondaryGood ⟨3712 + ↑i, ⋯⟩
```

- `BaseCert.secondary_59` · line 737 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_59 (i : Fin 64) : BaseCert.secondaryGood ⟨3776 + ↑i, ⋯⟩
```

- `BaseCert.secondary_60` · line 740 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_60 (i : Fin 64) : BaseCert.secondaryGood ⟨3840 + ↑i, ⋯⟩
```

- `BaseCert.secondary_61` · line 743 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_61 (i : Fin 64) : BaseCert.secondaryGood ⟨3904 + ↑i, ⋯⟩
```

- `BaseCert.secondary_62` · line 746 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_62 (i : Fin 64) : BaseCert.secondaryGood ⟨3968 + ↑i, ⋯⟩
```

- `BaseCert.secondary_63` · line 749 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_63 (i : Fin 64) : BaseCert.secondaryGood ⟨4032 + ↑i, ⋯⟩
```

- `BaseCert.secondary_all` · line 752 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_all (s : Fin 4096) : BaseCert.secondaryGood s
```

- `BaseCert.encode_split` · line 837 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.encode_split (s : BaseCert.Board) :
  ↑(BaseCert.encode s) = ↑(BaseCert.encodeSmall (BaseCert.low s)) + 64 * ↑(Cert.encode (BaseCert.high s))
```

- `BaseCert.potential_split` · line 850 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.potential_split (s : BaseCert.Board) :
  BaseCert.potential (BaseCert.encode s) =
    BaseCert.offset (Cert.encode (BaseCert.high s)) +
      BaseCert.layer (BaseCert.shape (Cert.encode (BaseCert.high s))) (BaseCert.encodeSmall (BaseCert.low s))
```

- `BaseCert.clear_cases` · line 860 · verified · axioms `propext`

```lean
BaseCert.clear_cases (c v : Fin 4) : v ≠ c → v ≠ c + 1 → v = c + 2 ∨ v = c + 3
```

- `BaseCert.clearSmall_surjective` · line 864 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.clearSmall_surjective (c : Fin 4) (s : Fin 3 → Fin 4) (h : ∀ (i : Fin 3), s i ≠ c ∧ s i ≠ c + 1) :
  ∃ b, BaseCert.clearSmall c b = s
```

- `BaseCert.board_good` · line 880 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.board_good (hp : ∀ (r : Fin 256), BaseCert.primaryGood r) (hs : ∀ (s : Fin 4096), BaseCert.secondaryGood s)
  (s : BaseCert.Board) (k : Fin 9) (hl : OMA.S_oeis_a338024.Legal s k) :
  BaseCert.potential (BaseCert.encode (Function.update s k (s k + 1))) ≤ BaseCert.potential (BaseCert.encode s) + 1
```

- `BaseCert.good_from_blocks` · line 929 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.good_from_blocks (hp : ∀ (r : Fin 256), BaseCert.primaryGood r)
  (hs : ∀ (s : Fin 4096), BaseCert.secondaryGood s) (s : BaseCert.Code) : BaseCert.good s
```

- `BaseCert.good_all` · line 940 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.good_all (s : BaseCert.Code) : BaseCert.good s
```

- `Lower.profile_ne_zero` · line 957 · verified · axioms `propext`

```lean
Lower.profile_ne_zero {n : ℕ} (s : Lower.Config (n + 1)) : Lower.profile s ≠ 0
```

- `Lower.profile_tower` · line 962 · verified · axioms `propext`

```lean
Lower.profile_tower (n : ℕ) (c : Fin 4) : (Lower.profile fun x => c) = Cert.push c 0
```

- `Lower.profile_update` · line 972 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.profile_update {n : ℕ} (s : Lower.Config n) (k : Fin n) (h : OMA.S_oeis_a338024.Legal s k) :
  Cert.rel (s k) (Lower.profile s) (Lower.profile (Function.update s k (s k + 1)))
```

- `Lower.path_of_solvable` · line 1010 · verified · axioms `propext`

```lean
Lower.path_of_solvable {n m : ℕ} (h : OMA.S_oeis_a338024.Solvable n m) :
  ∃ ks, ks.length = m ∧ Lower.Path (fun x => 0) (fun x => 1) ks
```

- `Lower.suffix_update_lt` · line 1049 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.suffix_update_lt {n : ℕ} (d : ℕ) (s : Lower.Config n) (k : Fin n) (h : ↑k < d) (v : Fin 4) :
  Lower.suffix d (Function.update s k v) = Lower.suffix d s
```

- `Lower.suffix_update_ge` · line 1061 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.suffix_update_ge {n : ℕ} (d : ℕ) (s : Lower.Config n) (k : Fin n) (h : d ≤ ↑k) (v : Fin 4) :
  Lower.suffix d (Function.update s k v) = Function.update (Lower.suffix d s) ⟨↑k - d, ⋯⟩ v
```

- `Lower.Path.trim` · line 1078 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.Path.trim {n : ℕ} {s t : Lower.Config n} {ks : List (Fin n)} (hp : Lower.Path s t ks) (d : ℕ) :
  Lower.Path (Lower.suffix d s) (Lower.suffix d t) (List.filterMap (Lower.trimMove d) ks)
```

- `Lower.weight_small` · line 1115 · verified · axioms none

```lean
Lower.weight_small (k : Fin 6) : Lower.diskWeight k = Cert.weight k
```

- `Lower.step_pot` · line 1119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.step_pot (hg : ∀ (s : Cert.Code), Cert.good s) {n : ℕ} (hn : 0 < n) (s : Lower.Config (6 + n)) (k : Fin (6 + n))
  (hl : OMA.S_oeis_a338024.Legal s k) : Lower.pot (Function.update s k (s k + 1)) ≤ Lower.pot s + Lower.diskWeight k
```

- `Lower.weighted_count` · line 1173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.weighted_count {n : ℕ} (ks : List (Fin n)) :
  (List.map Lower.diskWeight ks).sum =
    ↑ks.length - ↑(Lower.count 2 ks) - 2 * ↑(Lower.count 3 ks) - 2 * ↑(Lower.count 4 ks)
```

- `Lower.Path.weighted` · line 1184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.Path.weighted {n : ℕ} (hg : ∀ (s : Cert.Code), Cert.good s) (hn : 0 < n) {s t : Lower.Config (6 + n)}
  {ks : List (Fin (6 + n))} (hp : Lower.Path s t ks) : Lower.pot t ≤ Lower.pot s + (List.map Lower.diskWeight ks).sum
```

- `Lower.weighted_lower` · line 1196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.weighted_lower (hg : ∀ (s : Cert.Code), Cert.good s) {n : ℕ} (hn : 0 < n) {ks : List (Fin (6 + n))}
  (hp : Lower.Path (fun x => 0) (fun x => 1) ks) :
  ↑ks.length ≥ 32 + ↑(Lower.count 2 ks) + 2 * ↑(Lower.count 3 ks) + 2 * ↑(Lower.count 4 ks)
```

- `Lower.Path.timed` · line 1221 · verified · axioms `propext`

```lean
Lower.Path.timed {n : ℕ} {s t : Lower.Config n} {ks : List (Fin n)} (hp : Lower.Path s t ks) :
  ∃ f, f 0 = s ∧ f (Fin.last ks.length) = t ∧ ∀ (i : Fin ks.length), OMA.S_oeis_a338024.Step (f i.castSucc) (f i.succ)
```

- `Lower.Path.solvable` · line 1242 · verified · axioms `propext`

```lean
Lower.Path.solvable {n : ℕ} {ks : List (Fin n)} (hp : Lower.Path (fun x => 0) (fun x => 1) ks) :
  OMA.S_oeis_a338024.Solvable n ks.length
```

- `Lower.predicted_posrec` · line 1267 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.predicted_posrec (n : ℕ) (hn : 11 ≤ n) :
  Lower.predicted n = Lower.predicted (n - 2) + 2 * Lower.predicted (n - 3) + 2 * Lower.predicted (n - 4) + 32
```

- `Lower.predicted_base` · line 1274 · verified · axioms `propext`

```lean
Lower.predicted_base (n : ℕ) :
  n < 12 → ↑(Lower.predicted n) = [0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519].getD n 0
```

- `Lower.predicted_tail` · line 1281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.predicted_tail (n : ℕ) (hn : 11 < n) :
  ↑(Lower.predicted n) =
    ↑(Lower.predicted (n - 1)) + ↑(Lower.predicted (n - 2)) + ↑(Lower.predicted (n - 3)) -
      2 * ↑(Lower.predicted (n - 5))
```

- `OMA.R_oeis_a338024_R1.gate_iff` · line 1308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a338024_R1.gate_iff {n budget : ℕ} :
  (∃ k ≤ budget, OMA.S_oeis_a338024.Solvable (n + 1) k) ↔
    have walk := fun k z =>
      ∃ h, (h 0 = fun x => 0) ∧ h (Fin.last k) = z ∧ ∀ (i : Fin k), OMA.S_oeis_a338024.Step (h i.castSucc) (h i.succ);
    ∃ u l r, (∀ (i : Fin n), u i ≠ 0 ∧ u i ≠ 1) ∧ walk l u ∧ (walk r fun i => 1 - u i) ∧ l + 1 + r ≤ budget
```

- `OMA.R_oeis_a338024_R1.recurrence_and_initial_imply_series` · line 1547 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a338024_R1.recurrence_and_initial_imply_series (f : ℕ → ℤ)
  (base : ∀ n < 12, f n = [0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519].getD n 0)
  (tail : ∀ n > 11, f n = f (n - 1) + f (n - 2) + f (n - 3) - 2 * f (n - 5)) :
  PowerSeries.mk f * ((1 - PowerSeries.X) * (1 + PowerSeries.X) * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 3)) =
    PowerSeries.X *
      (1 + 5 * PowerSeries.X + 8 * PowerSeries.X ^ 2 + 6 * PowerSeries.X ^ 3 + 8 * PowerSeries.X ^ 4 +
              8 * PowerSeries.X ^ 6 -
            4 * PowerSeries.X ^ 8 +
          4 * PowerSeries.X ^ 9 -
        4 * PowerSeries.X ^ 10)
```

- `A338024H2.tSeq_pos` · line 1638 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.tSeq_pos (k : ℕ) : 1 ≤ A338024H2.tSeq k
```

- `A338024H2.lenT23_ge2` · line 1661 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.lenT23_ge2 {k : ℕ} (hk : 2 ≤ k) : A338024H2.lenT23 k = A338024H2.tSeq k - 1
```

- `A338024H2.lenT32_ge2` · line 1667 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.lenT32_ge2 {k : ℕ} (hk : 2 ≤ k) : A338024H2.lenT32 k = A338024H2.tSeq k - 1
```

- `A338024H2.lenT_pair_sum` · line 1673 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.lenT_pair_sum (k : ℕ) : A338024H2.lenT23 k + 1 + (A338024H2.lenT32 k + 1) = 2 * A338024H2.tSeq k
```

- `A338024H2.lenT_pair_sum'` · line 1683 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.lenT_pair_sum' (k : ℕ) : A338024H2.lenT32 k + 1 + (A338024H2.lenT23 k + 1) = 2 * A338024H2.tSeq k
```

- `A338024H2.a0Seq_step` · line 1733 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.a0Seq_step (m : ℕ) :
  A338024H2.a0Seq (m + 8) =
    A338024H2.a0Seq (m + 6) + A338024H2.tSeq (m + 6) + 3 * A338024H2.tSeq (m + 5) + 6 * A338024H2.tSeq (m + 4) +
      2 * A338024H2.tSeq (m + 3)
```

- `A338024H2.tSeq_rec` · line 1743 · verified · axioms none

```lean
A338024H2.tSeq_rec (k : ℕ) :
  A338024H2.tSeq (k + 5) = A338024H2.tSeq (k + 3) + 2 * A338024H2.tSeq (k + 2) + 2 * A338024H2.tSeq (k + 1)
```

- `A338024H2.tSeq_rec4` · line 1749 · verified · axioms none

```lean
A338024H2.tSeq_rec4 (k : ℕ) :
  A338024H2.tSeq (k + 4) = A338024H2.tSeq (k + 2) + 2 * A338024H2.tSeq (k + 1) + 2 * A338024H2.tSeq k
```

- `A338024H2.tSeq_rec5` · line 1756 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.tSeq_rec5 (k : ℕ) :
  ↑(A338024H2.tSeq (k + 6)) =
    ↑(A338024H2.tSeq (k + 5)) + ↑(A338024H2.tSeq (k + 4)) + ↑(A338024H2.tSeq (k + 3)) - 2 * ↑(A338024H2.tSeq (k + 1))
```

- `A338024H2.a0_plus_a4_rec` · line 1767 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.a0_plus_a4_rec (n : ℕ) (hn : 12 ≤ n) :
  ↑(A338024H2.a0Seq n + 1 + A338024H2.a4Seq n) =
    ↑(A338024H2.a0Seq (n - 1) + 1 + A338024H2.a4Seq (n - 1)) +
          ↑(A338024H2.a0Seq (n - 2) + 1 + A338024H2.a4Seq (n - 2)) +
        ↑(A338024H2.a0Seq (n - 3) + 1 + A338024H2.a4Seq (n - 3)) -
      2 * ↑(A338024H2.a0Seq (n - 5) + 1 + A338024H2.a4Seq (n - 5))
```

- `A338024H2.a0_plus_a4_eq_f` · line 1804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.a0_plus_a4_eq_f (f : ℕ → ℤ)
  (hbase : ∀ n < 12, f n = [0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519].getD n 0)
  (hrec : ∀ n > 11, f n = f (n - 1) + f (n - 2) + f (n - 3) - 2 * f (n - 5)) (n : ℕ) :
  n ≥ 7 → ↑(A338024H2.a0Seq n + 1 + A338024H2.a4Seq n) = f (n + 1)
```

- `A338024H2.consBig_last` · line 1865 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.consBig_last {n : ℕ} (p : Fin 4) (s : A338024H2.Config n) : A338024H2.consBig p s (Fin.last n) = p
```

- `A338024H2.consBig_castSucc` · line 1871 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.consBig_castSucc {n : ℕ} (p : Fin 4) (s : A338024H2.Config n) (i : Fin n) :
  A338024H2.consBig p s i.castSucc = s i
```

- `A338024H2.consBig_update_last` · line 1877 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.consBig_update_last {n : ℕ} (p q : Fin 4) (s : A338024H2.Config n) :
  Function.update (A338024H2.consBig p s) (Fin.last n) q = A338024H2.consBig q s
```

- `A338024H2.consBig_update_castSucc` · line 1887 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.consBig_update_castSucc {n : ℕ} (p q : Fin 4) (s : A338024H2.Config n) (d : Fin n) :
  Function.update (A338024H2.consBig p s) d.castSucc q = A338024H2.consBig p (Function.update s d q)
```

- `A338024H2.shiftCfg_consBig` · line 1900 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.shiftCfg_consBig {n : ℕ} (δ p : Fin 4) (s : A338024H2.Config n) :
  A338024H2.shiftCfg δ (A338024H2.consBig p s) = A338024H2.consBig (p + δ) (A338024H2.shiftCfg δ s)
```

- `A338024H2.shiftCfg_zero` · line 1907 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.shiftCfg_zero {n : ℕ} (s : A338024H2.Config n) : A338024H2.shiftCfg 0 s = s
```

- `A338024H2.shiftCfg_shiftCfg` · line 1913 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.shiftCfg_shiftCfg {n : ℕ} (δ₁ δ₂ : Fin 4) (s : A338024H2.Config n) :
  A338024H2.shiftCfg δ₁ (A338024H2.shiftCfg δ₂ s) = A338024H2.shiftCfg (δ₂ + δ₁) s
```

- `A338024H2.reflCfg_consBig` · line 1920 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.reflCfg_consBig {n : ℕ} (p : Fin 4) (s : A338024H2.Config n) :
  A338024H2.reflCfg (A338024H2.consBig p s) = A338024H2.consBig (1 - p) (A338024H2.reflCfg s)
```

- `A338024H2.reflCfg_shiftCfg` · line 1927 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.reflCfg_shiftCfg {n : ℕ} (δ : Fin 4) (s : A338024H2.Config n) :
  A338024H2.reflCfg (A338024H2.shiftCfg δ s) = A338024H2.shiftCfg (-δ) (A338024H2.reflCfg s)
```

- `A338024H2.alt0_succ` · line 1968 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.alt0_succ (n : ℕ) : A338024H2.alt0 (n + 1) = A338024H2.consBig 2 (A338024H2.alt4 n)
```

- `A338024H2.alt4_succ` · line 1978 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.alt4_succ (n : ℕ) : A338024H2.alt4 (n + 1) = A338024H2.consBig 3 (A338024H2.alt0 n)
```

- `A338024H2.alt0_in23` · line 1988 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.alt0_in23 (n : ℕ) (i : Fin n) : A338024H2.alt0 n i = 2 ∨ A338024H2.alt0 n i = 3
```

- `A338024H2.alt4_in23` · line 2000 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.alt4_in23 (n : ℕ) (i : Fin n) : A338024H2.alt4 n i = 2 ∨ A338024H2.alt4 n i = 3
```

- `A338024H2.B0_in23` · line 2008 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.B0_in23 (n : ℕ) (i : Fin n) : A338024H2.B0 n i = 2 ∨ A338024H2.B0 n i = 3
```

- `A338024H2.B4_in23` · line 2020 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.B4_in23 (n : ℕ) (i : Fin n) : A338024H2.B4 n i = 2 ∨ A338024H2.B4 n i = 3
```

- `A338024H2.reflCfg_alt0` · line 2032 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.reflCfg_alt0 (n : ℕ) : A338024H2.reflCfg (A338024H2.alt0 n) = A338024H2.alt4 n
```

- `A338024H2.reflCfg_alt4` · line 2044 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.reflCfg_alt4 (n : ℕ) : A338024H2.reflCfg (A338024H2.alt4 n) = A338024H2.alt0 n
```

- `A338024H2.reflCfg_B4` · line 2051 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.reflCfg_B4 (n : ℕ) : A338024H2.reflCfg (A338024H2.B4 n) = A338024H2.B0 n
```

- `A338024H2.shiftCfg_in` · line 2063 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.shiftCfg_in {n : ℕ} {s : A338024H2.Config n} (hs : ∀ (i : Fin n), s i = 2 ∨ s i = 3) (δ : Fin 4) (i : Fin n) :
  A338024H2.shiftCfg δ s i = 2 + δ ∨ A338024H2.shiftCfg δ s i = 3 + δ
```

- `A338024H2.in23_consBig` · line 2070 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.in23_consBig {n : ℕ} {q : Fin 4} {s : A338024H2.Config n} (hq : q = 2 ∨ q = 3)
  (hs : ∀ (i : Fin n), s i = 2 ∨ s i = 3) (i : Fin (n + 1)) : A338024H2.consBig q s i = 2 ∨ A338024H2.consBig q s i = 3
```

- `A338024H2.clear_of_in` · line 2078 · verified · axioms `propext`

```lean
A338024H2.clear_of_in {n : ℕ} {s : A338024H2.Config n} {a b p : Fin 4} (hs : ∀ (i : Fin n), s i = a ∨ s i = b)
  (ha : a ≠ p ∧ a ≠ p + 1) (hb : b ≠ p ∧ b ≠ p + 1) (i : Fin n) : s i ≠ p ∧ s i ≠ p + 1
```

- `A338024H2.clear_consBig` · line 2086 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.clear_consBig {n : ℕ} {q p : Fin 4} {s : A338024H2.Config n} (hq : q ≠ p ∧ q ≠ p + 1)
  (hs : ∀ (i : Fin n), s i ≠ p ∧ s i ≠ p + 1) (i : Fin (n + 1)) :
  A338024H2.consBig q s i ≠ p ∧ A338024H2.consBig q s i ≠ p + 1
```

- `A338024H2.consP_last` · line 2118 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.consP_last {n : ℕ} (p0 : Fin 4 → Prop) (P : Fin n → Fin 4 → Prop) (q : Fin 4) :
  A338024H2.consP p0 P (Fin.last n) q = p0 q
```

- `A338024H2.consP_castSucc` · line 2124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.consP_castSucc {n : ℕ} (p0 : Fin 4 → Prop) (P : Fin n → Fin 4 → Prop) (i : Fin n) (q : Fin 4) :
  A338024H2.consP p0 P i.castSucc q = P i q
```

- `A338024H2.AWalk.mono` · line 2139 · verified · axioms `propext`

```lean
A338024H2.AWalk.mono {n k : ℕ} {P Q : Fin n → Fin 4 → Prop} {s t : A338024H2.Config n}
  (hPQ : ∀ (d : Fin n) (p : Fin 4), P d p → Q d p) (h : A338024H2.AWalk P k s t) : A338024H2.AWalk Q k s t
```

- `A338024H2.AWalk.castLen` · line 2148 · verified · axioms `propext`

```lean
A338024H2.AWalk.castLen {n k k' : ℕ} {P : Fin n → Fin 4 → Prop} {s t : A338024H2.Config n} (heq : k = k')
  (h : A338024H2.AWalk P k s t) : A338024H2.AWalk P k' s t
```

- `A338024H2.AWalk.trans` · line 2154 · verified · axioms `propext`

```lean
A338024H2.AWalk.trans {n a b : ℕ} {P : Fin n → Fin 4 → Prop} {s u t : A338024H2.Config n} (h1 : A338024H2.AWalk P a s u)
  (h2 : A338024H2.AWalk P b u t) : A338024H2.AWalk P (a + b) s t
```

- `A338024H2.AWalk.appendOne` · line 2165 · verified · axioms `propext`

```lean
A338024H2.AWalk.appendOne {n k : ℕ} {P : Fin n → Fin 4 → Prop} {s u : A338024H2.Config n} (h : A338024H2.AWalk P k s u)
  (d : Fin n) (hleg : OMA.S_oeis_a338024.Legal u d) (hP : P d (u d)) :
  A338024H2.AWalk P (k + 1) s (Function.update u d (u d + 1))
```

- `A338024H2.AWalk.step0` · line 2173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.AWalk.step0 {n : ℕ} (p : Fin 4) (s : A338024H2.Config n) (hclear : ∀ (i : Fin n), s i ≠ p ∧ s i ≠ p + 1) :
  A338024H2.AWalk (A338024H2.consP (fun q => q = p) A338024H2.P_none_all) 1 (A338024H2.consBig p s)
    (A338024H2.consBig (p + 1) s)
```

- `A338024H2.AWalk.shift` · line 2187 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.AWalk.shift {n k : ℕ} {P : Fin n → Fin 4 → Prop} {s t : A338024H2.Config n} (δ : Fin 4)
  (h : A338024H2.AWalk P k s t) :
  A338024H2.AWalk (fun d p => P d (p - δ)) k (A338024H2.shiftCfg δ s) (A338024H2.shiftCfg δ t)
```

- `A338024H2.AWalk.revReflect` · line 2212 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.AWalk.revReflect {n k : ℕ} {P : Fin n → Fin 4 → Prop} {s t : A338024H2.Config n}
  (h : A338024H2.AWalk P k s t) : A338024H2.AWalk (fun d p => P d (-p)) k (A338024H2.reflCfg t) (A338024H2.reflCfg s)
```

- `A338024H2.AWalk.addTop` · line 2243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.AWalk.addTop {n k : ℕ} {P : Fin n → Fin 4 → Prop} {s t : A338024H2.Config n} (p0 : Fin 4)
  (h : A338024H2.AWalk P k s t) :
  A338024H2.AWalk (A338024H2.consP A338024H2.P_none P) k (A338024H2.consBig p0 s) (A338024H2.consBig p0 t)
```

- `A338024H2.AWalk.insertAt1` · line 2258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.AWalk.insertAt1 {n k : ℕ} {q0 : Fin 4 → Prop} {P : Fin n → Fin 4 → Prop} {a b : Fin 4}
  {s t : A338024H2.Config n} (p1 : Fin 4) (havoid : ∀ (p : Fin 4), q0 p → p1 ≠ p ∧ p1 ≠ p + 1)
  (h : A338024H2.AWalk (A338024H2.consP q0 P) k (A338024H2.consBig a s) (A338024H2.consBig b t)) :
  A338024H2.AWalk (A338024H2.consP q0 (A338024H2.consP A338024H2.P_none P)) k
    (A338024H2.consBig a (A338024H2.consBig p1 s)) (A338024H2.consBig b (A338024H2.consBig p1 t))
```

- `A338024H2.AWalk.insertAt2` · line 2317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.AWalk.insertAt2 {n k : ℕ} {q0 q1 : Fin 4 → Prop} {P : Fin n → Fin 4 → Prop} {a0 a1 b0 b1 : Fin 4}
  {s t : A338024H2.Config n} (p2 : Fin 4) (havoid0 : ∀ (p : Fin 4), q0 p → p2 ≠ p ∧ p2 ≠ p + 1)
  (havoid1 : ∀ (p : Fin 4), q1 p → p2 ≠ p ∧ p2 ≠ p + 1)
  (h :
    A338024H2.AWalk (A338024H2.consP q0 (A338024H2.consP q1 P)) k (A338024H2.consBig a0 (A338024H2.consBig a1 s))
      (A338024H2.consBig b0 (A338024H2.consBig b1 t))) :
  A338024H2.AWalk (A338024H2.consP q0 (A338024H2.consP q1 (A338024H2.consP A338024H2.P_none P))) k
    (A338024H2.consBig a0 (A338024H2.consBig a1 (A338024H2.consBig p2 s)))
    (A338024H2.consBig b0 (A338024H2.consBig b1 (A338024H2.consBig p2 t)))
```

- `A338024H2.AWalk.dropAt1` · line 2405 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.AWalk.dropAt1 {n k : ℕ} {q0 : Fin 4 → Prop} {P : Fin n → Fin 4 → Prop} {a0 a1 b0 b1 : Fin 4}
  {s t : A338024H2.Config n}
  (h :
    A338024H2.AWalk (A338024H2.consP q0 (A338024H2.consP A338024H2.P_none P)) k
      (A338024H2.consBig a0 (A338024H2.consBig a1 s)) (A338024H2.consBig b0 (A338024H2.consBig b1 t))) :
  A338024H2.AWalk (A338024H2.consP q0 P) k (A338024H2.consBig a0 s) (A338024H2.consBig b0 t)
```

- `A338024H2.AWalk.swapTop01` · line 2456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.AWalk.swapTop01 {n k : ℕ} {q1 : Fin 4 → Prop} {P : Fin n → Fin 4 → Prop} {p0 a b p0' : Fin 4}
  {s t : A338024H2.Config n} (havoid : ∀ (p : Fin 4), q1 p → p0 ≠ p ∧ p0 ≠ p + 1)
  (h :
    A338024H2.AWalk (A338024H2.consP A338024H2.P_none (A338024H2.consP q1 P)) k
      (A338024H2.consBig p0 (A338024H2.consBig a s)) (A338024H2.consBig p0' (A338024H2.consBig b t))) :
  A338024H2.AWalk (A338024H2.consP q1 (A338024H2.consP A338024H2.P_none P)) k
    (A338024H2.consBig a (A338024H2.consBig p0 s)) (A338024H2.consBig b (A338024H2.consBig p0' t))
```

- `A338024H2.swapAdj_lt_of_ne` · line 2533 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.swapAdj_lt_of_ne {n : ℕ} (j : Fin n) {x y : Fin (n + 1)} (hxy : ¬(x = j.castSucc ∧ y = j.succ))
  (hyx : ¬(x = j.succ ∧ y = j.castSucc)) : (Equiv.swap j.castSucc j.succ) x < (Equiv.swap j.castSucc j.succ) y ↔ x < y
```

- `A338024H2.AWalk.swapAdj_leftFixed` · line 2543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.AWalk.swapAdj_leftFixed {n k : ℕ} {P : Fin (n + 1) → Fin 4 → Prop} {s t : A338024H2.Config (n + 1)}
  (j : Fin n) (hfix : ∀ (q : Fin 4), ¬P j.castSucc q) (h : A338024H2.AWalk P k s t) :
  A338024H2.AWalk (fun d q => P ((Equiv.swap j.castSucc j.succ) d) q) k (A338024H2.swapAdjCfg j s)
    (A338024H2.swapAdjCfg j t)
```

- `A338024H2.AWalk.swapAdj_rightFixed` · line 2579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.AWalk.swapAdj_rightFixed {n k : ℕ} {P : Fin (n + 1) → Fin 4 → Prop} {s t : A338024H2.Config (n + 1)}
  (j : Fin n) (hfix : ∀ (q : Fin 4), ¬P j.succ q)
  (havoid : ∀ (q : Fin 4), P j.castSucc q → s j.succ ≠ q ∧ s j.succ ≠ q + 1) (h : A338024H2.AWalk P k s t) :
  A338024H2.AWalk (fun d q => P ((Equiv.swap j.castSucc j.succ) d) q) k (A338024H2.swapAdjCfg j s)
    (A338024H2.swapAdjCfg j t)
```

- `A338024H2.swapAdjCfg_top23` · line 2617 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.swapAdjCfg_top23 {n : ℕ} (a0 a1 a2 a3 : Fin 4) (s : A338024H2.Config n) :
  A338024H2.swapAdjCfg ⟨n, ⋯⟩
      (A338024H2.consBig a0 (A338024H2.consBig a1 (A338024H2.consBig a2 (A338024H2.consBig a3 s)))) =
    A338024H2.consBig a0 (A338024H2.consBig a1 (A338024H2.consBig a3 (A338024H2.consBig a2 s)))
```

- `A338024H2.AWalk.toWalk` · line 2653 · verified · axioms `propext`

```lean
A338024H2.AWalk.toWalk {n k : ℕ} {P : Fin n → Fin 4 → Prop} {s t : A338024H2.Config n} (h : A338024H2.AWalk P k s t) :
  ∃ f, f 0 = s ∧ f (Fin.last k) = t ∧ ∀ (i : Fin k), OMA.S_oeis_a338024.Step (f i.castSucc) (f i.succ)
```

- `A338024H2.listToCfg_nil` · line 2700 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.listToCfg_nil : A338024H2.listToCfg [] ⋯ = Fin.elim0
```

- `A338024H2.consBig_listToCfg` · line 2706 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.consBig_listToCfg {n : ℕ} (p : Fin 4) (l : List (Fin 4)) (hl : l.length = n) :
  A338024H2.consBig p (A338024H2.listToCfg l hl) = A338024H2.listToCfg (l ++ [p]) ⋯
```

- `A338024H2.shiftCfg_listToCfg` · line 2717 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.shiftCfg_listToCfg {n : ℕ} (δ : Fin 4) (l : List (Fin 4)) (hl : l.length = n) :
  A338024H2.shiftCfg δ (A338024H2.listToCfg l hl) = A338024H2.listToCfg (List.map (fun x => x + δ) l) ⋯
```

- `A338024H2.zero_eq_listToCfg` · line 2724 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.zero_eq_listToCfg (n : ℕ) : (fun x => 0) = A338024H2.listToCfg (List.replicate n 0) ⋯
```

- `A338024H2.legal_of_legalList` · line 2731 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.legal_of_legalList {n : ℕ} {s : List (Fin 4)} (hs : s.length = n) (d : Fin n)
  (hok : A338024H2.legalList s ↑d = true) : OMA.S_oeis_a338024.Legal (A338024H2.listToCfg s hs) d
```

- `A338024H2.awalk_of_runMovesList` · line 2749 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.awalk_of_runMovesList {n : ℕ} {P : Fin n → Fin 4 → Prop} {Pb : Fin n → Fin 4 → Bool}
  (hPb : ∀ (d : Fin n) (p : Fin 4), Pb d p = true → P d p) (mvs : List (Fin n)) (s t : List (Fin 4)) (hs : s.length = n)
  (ht : t.length = n) (hok : A338024H2.runMovesList Pb mvs s = some t) :
  A338024H2.AWalk P mvs.length (A338024H2.listToCfg s hs) (A338024H2.listToCfg t ht)
```

- `A338024H2.Pb_T23_sound` · line 2824 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.Pb_T23_sound {n : ℕ} (d : Fin (n + 2)) (p : Fin 4) (h : A338024H2.Pb_T23 d p = true) : A338024H2.P_T23 d p
```

- `A338024H2.Pb_Mpre_sound` · line 2841 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.Pb_Mpre_sound {n : ℕ} (d : Fin (n + 4)) (p : Fin 4) (h : A338024H2.Pb_Mpre d p = true) : A338024H2.P_Mpre d p
```

- `A338024H2.Pb_Mpost_sound` · line 2866 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.Pb_Mpost_sound {n : ℕ} (d : Fin (n + 4)) (p : Fin 4) (h : A338024H2.Pb_Mpost d p = true) :
  A338024H2.P_Mpost d p
```

- `A338024H2.Pb_mid_sound` · line 2887 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.Pb_mid_sound {n : ℕ} (d : Fin (n + 2)) (p : Fin 4) (h : A338024H2.Pb_mid d p = true) : A338024H2.P_mid d p
```

- `A338024H2.listToCfg_eq_of_eq` · line 2980 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.listToCfg_eq_of_eq {n : ℕ} {l₁ l₂ : List (Fin 4)} {h₁ : l₁.length = n} {h₂ : l₂.length = n} (heq : l₁ = l₂) :
  A338024H2.listToCfg l₁ h₁ = A338024H2.listToCfg l₂ h₂
```

- `A338024H2.T0_BA_of_AB` · line 3005 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.T0_BA_of_AB {k : ℕ} (h : A338024H2.T0_AB_Spec (k + 2)) :
  A338024H2.AWalk A338024H2.P_T32 (A338024H2.lenT32 (k + 2)) (A338024H2.B0 (k + 2))
    (A338024H2.shiftCfg 3 (A338024H2.alt0 (k + 2)))
```

- `A338024H2.T4_AB_of_BA` · line 3020 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.T4_AB_of_BA {k : ℕ} (h : A338024H2.T4_BA_Spec (k + 2)) :
  A338024H2.AWalk A338024H2.P_T32 (A338024H2.lenT32 (k + 2)) (A338024H2.alt4 (k + 2))
    (A338024H2.shiftCfg 3 (A338024H2.B4 (k + 2)))
```

- `A338024H2.T0_AB_any` · line 3035 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.T0_AB_any {k : ℕ} (h : A338024H2.T0_AB_Spec k) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.lenT23 k) (A338024H2.alt0 k) (A338024H2.shiftCfg 3 (A338024H2.B0 k))
```

- `A338024H2.T4_BA_any` · line 3047 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.T4_BA_any {k : ℕ} (h : A338024H2.T4_BA_Spec k) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.lenT23 k) (A338024H2.B4 k) (A338024H2.shiftCfg 3 (A338024H2.alt4 k))
```

- `A338024H2.T0_BA_any` · line 3059 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.T0_BA_any {k : ℕ} :
  A338024H2.T0_AB_Spec k →
    A338024H2.AWalk A338024H2.P_any (A338024H2.lenT32 k) (A338024H2.B0 k) (A338024H2.shiftCfg 3 (A338024H2.alt0 k))
```

- `A338024H2.T4_AB_any` · line 3076 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.T4_AB_any {k : ℕ} :
  A338024H2.T4_BA_Spec k →
    A338024H2.AWalk A338024H2.P_any (A338024H2.lenT32 k) (A338024H2.alt4 k) (A338024H2.shiftCfg 3 (A338024H2.B4 k))
```

- `A338024H2.P_addTop2_to_T23` · line 3095 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.P_addTop2_to_T23 {n : ℕ} {P : Fin n → Fin 4 → Prop} (d : Fin (n + 1 + 1)) (p : Fin 4) :
  A338024H2.consP A338024H2.P_none (A338024H2.consP A338024H2.P_none P) d p → A338024H2.P_T23 d p
```

- `A338024H2.P_step1_to_T23` · line 3107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.P_step1_to_T23 {n : ℕ} {p0 : Fin 4} (hp0 : p0 = 3 ∨ p0 = 0) (d : Fin (n + 1 + 1)) (p : Fin 4) :
  A338024H2.consP A338024H2.P_none (A338024H2.consP (fun q => q = p0) A338024H2.P_none_all) d p → A338024H2.P_T23 d p
```

- `A338024H2.build_T` · line 3119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.build_T (k : ℕ) : A338024H2.T0_AB_Spec k ∧ A338024H2.T4_BA_Spec k
```

- `A338024H2.walk_T0_AB` · line 3329 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_T0_AB (k : ℕ) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.lenT23 k) (A338024H2.alt0 k) (A338024H2.shiftCfg 3 (A338024H2.B0 k))
```

- `A338024H2.walk_T0_BA` · line 3335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_T0_BA (k : ℕ) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.lenT32 k) (A338024H2.B0 k) (A338024H2.shiftCfg 3 (A338024H2.alt0 k))
```

- `A338024H2.walk_T4_BA` · line 3341 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_T4_BA (k : ℕ) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.lenT23 k) (A338024H2.B4 k) (A338024H2.shiftCfg 3 (A338024H2.alt4 k))
```

- `A338024H2.walk_T4_AB` · line 3347 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_T4_AB (k : ℕ) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.lenT32 k) (A338024H2.alt4 k) (A338024H2.shiftCfg 3 (A338024H2.B4 k))
```

- `A338024H2.walk_T0_AB_P` · line 3353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_T0_AB_P (k : ℕ) :
  A338024H2.AWalk A338024H2.P_T23 (A338024H2.tSeq (k + 2) - 1) (A338024H2.alt0 (k + 2))
    (A338024H2.shiftCfg 3 (A338024H2.B0 (k + 2)))
```

- `A338024H2.walk_T0_BA_P` · line 3360 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_T0_BA_P (k : ℕ) :
  A338024H2.AWalk A338024H2.P_T32 (A338024H2.tSeq (k + 2) - 1) (A338024H2.B0 (k + 2))
    (A338024H2.shiftCfg 3 (A338024H2.alt0 (k + 2)))
```

- `A338024H2.walk_T4_AB_P` · line 3367 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_T4_AB_P (k : ℕ) :
  A338024H2.AWalk A338024H2.P_T32 (A338024H2.tSeq (k + 2) - 1) (A338024H2.alt4 (k + 2))
    (A338024H2.shiftCfg 3 (A338024H2.B4 (k + 2)))
```

- `A338024H2.walk_T_del4` · line 3374 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_T_del4 (k : ℕ) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.tSeq (k + 2) - 1) (A338024H2.consBig 3 (A338024H2.alt4 k))
    (A338024H2.shiftCfg 3 (A338024H2.consBig 2 (A338024H2.alt4 k)))
```

- `A338024H2.walk_TB4_23` · line 3389 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_TB4_23 (m : ℕ) :
  A338024H2.AWalk A338024H2.P_T23 (A338024H2.tSeq (m + 4) - 1)
    (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.B4 (m + 2))))
    (A338024H2.shiftCfg 3 (A338024H2.consBig 3 (A338024H2.consBig 2 (A338024H2.B4 (m + 2)))))
```

- `A338024H2.walk_TB4_32` · line 3494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_TB4_32 (m : ℕ) :
  A338024H2.AWalk A338024H2.P_T32 (A338024H2.tSeq (m + 4) - 1)
    (A338024H2.consBig 3 (A338024H2.consBig 2 (A338024H2.B4 (m + 2))))
    (A338024H2.shiftCfg 3 (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.B4 (m + 2)))))
```

- `A338024H2.walk_TB0_23` · line 3512 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_TB0_23 (m : ℕ) :
  A338024H2.AWalk A338024H2.P_T23 (A338024H2.tSeq (m + 4) - 1)
    (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.B0 (m + 2))))
    (A338024H2.shiftCfg 3 (A338024H2.consBig 3 (A338024H2.consBig 2 (A338024H2.B0 (m + 2)))))
```

- `A338024H2.walk_TB0_32` · line 3542 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_TB0_32 (m : ℕ) :
  A338024H2.AWalk A338024H2.P_T32 (A338024H2.tSeq (m + 4) - 1)
    (A338024H2.consBig 3 (A338024H2.consBig 2 (A338024H2.B0 (m + 2))))
    (A338024H2.shiftCfg 3 (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.B0 (m + 2)))))
```

- `A338024H2.walk_T_del_B0` · line 3559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_T_del_B0 (m : ℕ) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.tSeq (m + 4) - 1) (A338024H2.consBig 3 (A338024H2.B0 (m + 2)))
    (A338024H2.shiftCfg 3 (A338024H2.consBig 2 (A338024H2.B0 (m + 2))))
```

- `A338024H2.walk_P0_AB` · line 3576 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_P0_AB (m : ℕ) :
  A338024H2.AWalk A338024H2.P_any (3 * A338024H2.tSeq (m + 2) - 1) (A338024H2.alt0 (m + 4))
    (A338024H2.shiftCfg 1 (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.B0 (m + 2)))))
```

- `A338024H2.walk_P0_BA` · line 3615 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_P0_BA (m : ℕ) :
  A338024H2.AWalk A338024H2.P_any (3 * A338024H2.tSeq (m + 2) - 1)
    (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.B0 (m + 2)))) (A338024H2.shiftCfg 1 (A338024H2.alt0 (m + 4)))
```

- `A338024H2.walk_P4_AB` · line 3653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_P4_AB (m : ℕ) :
  A338024H2.AWalk A338024H2.P_any (3 * A338024H2.tSeq (m + 2) - 1) (A338024H2.alt4 (m + 4))
    (A338024H2.shiftCfg 1 (A338024H2.consBig 3 (A338024H2.consBig 2 (A338024H2.B4 (m + 2)))))
```

- `A338024H2.walk_T4_AB_shift1_ins3` · line 3693 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_T4_AB_shift1_ins3 (m : ℕ) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.tSeq (m + 2) - 1)
    (A338024H2.consBig 0 (A338024H2.consBig 3 (A338024H2.consBig 3 (A338024H2.shiftCfg 1 (A338024H2.alt4 m)))))
    (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.consBig 3 (A338024H2.alt4 m))))
```

- `A338024H2.walk_H` · line 3724 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_H (m : ℕ) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.hLen m) (A338024H2.shiftCfg 2 (A338024H2.alt0 (m + 5)))
    (A338024H2.alt0 (m + 5))
```

- `A338024H2.M_walk_of_Spec` · line 3901 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.M_walk_of_Spec {m : ℕ} (h : A338024H2.M_Spec m) :
  A338024H2.AWalk A338024H2.P_M (A338024H2.mLen m) (A338024H2.M_start m) (A338024H2.M_goal m)
```

- `A338024H2.M_swap23_of_Spec` · line 3913 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.M_swap23_of_Spec {m : ℕ} (h : A338024H2.M_Spec m) :
  A338024H2.AWalk (A338024H2.consP (fun p => p = 1) (A338024H2.consP (fun p => p = 0) A338024H2.P_any))
    (A338024H2.mLen m)
    (A338024H2.consBig 1
      (A338024H2.consBig 0 (A338024H2.consBig 2 (A338024H2.consBig 0 (A338024H2.shiftCfg 1 (A338024H2.alt4 (m + 3)))))))
    (A338024H2.consBig 2
      (A338024H2.consBig 1 (A338024H2.consBig 3 (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.B0 (m + 2)))))))
```

- `A338024H2.P_addTop4_to_Mpre` · line 3973 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.P_addTop4_to_Mpre {n : ℕ} {P : Fin n → Fin 4 → Prop} (d : Fin (n + 1 + 1 + 1 + 1)) (p : Fin 4) :
  A338024H2.consP A338024H2.P_none
      (A338024H2.consP A338024H2.P_none (A338024H2.consP A338024H2.P_none (A338024H2.consP A338024H2.P_none P))) d p →
    A338024H2.P_Mpre d p
```

- `A338024H2.P_addTop4_to_Mpost` · line 3984 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.P_addTop4_to_Mpost {n : ℕ} {P : Fin n → Fin 4 → Prop} (d : Fin (n + 1 + 1 + 1 + 1)) (p : Fin 4) :
  A338024H2.consP A338024H2.P_none
      (A338024H2.consP A338024H2.P_none (A338024H2.consP A338024H2.P_none (A338024H2.consP A338024H2.P_none P))) d p →
    A338024H2.P_Mpost d p
```

- `A338024H2.P_addTop2_to_mid` · line 3995 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.P_addTop2_to_mid {n : ℕ} {P : Fin n → Fin 4 → Prop} (d : Fin (n + 1 + 1)) (p : Fin 4) :
  A338024H2.consP A338024H2.P_none (A338024H2.consP A338024H2.P_none P) d p → A338024H2.P_mid d p
```

- `A338024H2.M_rec_len_eq` · line 4004 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.M_rec_len_eq (r : ℕ) :
  A338024H2.lenT32 (r + 4) + 1 + A338024H2.lenT23 (r + 4) + 1 + A338024H2.lenT32 (r + 4) + 1 +
      (A338024H2.lenT23 (r + 4) + 1 + (3 * A338024H2.tSeq (r + 2) - 1) + 1 + A338024H2.midLen r +
                      A338024H2.lenT32 (r + 3) +
                    1 +
                  A338024H2.lenT23 (r + 3) +
                1 +
              A338024H2.lenT32 (r + 3) +
            1 +
          A338024H2.lenT23 (r + 5) +
        1) =
    A338024H2.mLen (r + 3)
```

- `A338024H2.build_M_and_mid` · line 4034 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.build_M_and_mid (m : ℕ) : A338024H2.M_Spec m ∧ (3 ≤ m → A338024H2.mid_Spec (m - 3))
```

- `A338024H2.walk_M` · line 4326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_M (m : ℕ) : A338024H2.AWalk A338024H2.P_M (A338024H2.mLen m) (A338024H2.M_start m) (A338024H2.M_goal m)
```

- `A338024H2.walk_Step0_part1` · line 4334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_Step0_part1 (m : ℕ) :
  A338024H2.AWalk A338024H2.P_any
    (3 * A338024H2.tSeq (m + 4) - 1 + 1 + (A338024H2.tSeq (m + 3) - 1) + 1 + (A338024H2.tSeq (m + 3) - 1) + 1 +
                A338024H2.lenT23 (m + 2) +
              1 +
            A338024H2.lenT32 (m + 2) +
          1 +
        A338024H2.lenT32 (m + 3) +
      1)
    (A338024H2.consBig 0 (A338024H2.consBig 1 (A338024H2.alt0 (m + 6))))
    (A338024H2.consBig 1
      (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.B4 (m + 3)))))))
```

- `A338024H2.walk_Step0_part2` · line 4430 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_Step0_part2 (m : ℕ) :
  A338024H2.AWalk A338024H2.P_any
    (A338024H2.tSeq (m + 5) - 1 + 1 + (A338024H2.tSeq (m + 5) - 1) + 1 + A338024H2.lenT23 (m + 3) + 1 +
                    A338024H2.mLen m +
                  (A338024H2.tSeq (m + 4) - 1) +
                1 +
              A338024H2.lenT32 (m + 2) +
            1 +
          A338024H2.lenT23 (m + 4) +
        1 +
      A338024H2.lenT32 (m + 4))
    (A338024H2.consBig 1
      (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.B4 (m + 3)))))))
    (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.alt0 (m + 6))))
```

- `A338024H2.step0_len_eq` · line 4539 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.step0_len_eq (m : ℕ) :
  3 * A338024H2.tSeq (m + 4) - 1 + 1 + (A338024H2.tSeq (m + 3) - 1) + 1 + (A338024H2.tSeq (m + 3) - 1) + 1 +
                  A338024H2.lenT23 (m + 2) +
                1 +
              A338024H2.lenT32 (m + 2) +
            1 +
          A338024H2.lenT32 (m + 3) +
        1 +
      (A338024H2.tSeq (m + 5) - 1 + 1 + (A338024H2.tSeq (m + 5) - 1) + 1 + A338024H2.lenT23 (m + 3) + 1 +
                      A338024H2.mLen m +
                    (A338024H2.tSeq (m + 4) - 1) +
                  1 +
                A338024H2.lenT32 (m + 2) +
              1 +
            A338024H2.lenT23 (m + 4) +
          1 +
        A338024H2.lenT32 (m + 4)) =
    A338024H2.step0Len m
```

- `A338024H2.walk_Step0` · line 4564 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_Step0 (m : ℕ) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.step0Len m)
    (A338024H2.consBig 0 (A338024H2.consBig 1 (A338024H2.alt0 (m + 6))))
    (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.alt0 (m + 6))))
```

- `A338024H2.consBig_zero` · line 4575 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.consBig_zero {n : ℕ} : (A338024H2.consBig 0 fun x => 0) = fun x => 0
```

- `A338024H2.walk_W0` · line 4581 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_W0 (n : ℕ) : n ≥ 6 → A338024H2.AWalk A338024H2.P_any (A338024H2.a0Seq n) (fun x => 0) (A338024H2.alt0 n)
```

- `A338024H2.walk_W4` · line 4619 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_W4 (n : ℕ) (hn : 7 ≤ n) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.a4Seq n) (fun x => 0) (A338024H2.alt4 n)
```

- `A338024H2.proof_H2` · line 4669 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.proof_H2 : OMA.R_oeis_a338024_R1.H2
```

- `Lower.extend_at` · line 4692 · verified · axioms `propext`

```lean
Lower.extend_at {n : ℕ} (hn : n ≤ 9) (s : Lower.Config n) (k : Fin n) : Lower.extend hn s (Fin.castLE hn k) = s k
```

- `Lower.extend_update` · line 4697 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.extend_update {n : ℕ} (hn : n ≤ 9) (s : Lower.Config n) (k : Fin n) (v : Fin 4) :
  Lower.extend hn (Function.update s k v) = Function.update (Lower.extend hn s) (Fin.castLE hn k) v
```

- `Lower.Path.extend` · line 4713 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.Path.extend {n : ℕ} {s t : Lower.Config n} {ks : List (Fin n)} (hp : Lower.Path s t ks) (hn : n ≤ 9) :
  Lower.Path (Lower.extend hn s) (Lower.extend hn t) (List.map (Fin.castLE hn) ks)
```

- `Lower.Path.distance` · line 4728 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.Path.distance (hb : ∀ (s : BaseCert.Code), BaseCert.good s) {s t : Lower.Config 9} {ks : List (Fin 9)}
  (hp : Lower.Path s t ks) : BaseCert.potential (BaseCert.encode t) ≤ BaseCert.potential (BaseCert.encode s) + ks.length
```

- `Lower.base_values` · line 4743 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.base_values (n : Fin 9) : BaseCert.potential (BaseCert.encode (Lower.extend ⋯ fun x => 1)) = Lower.predicted ↑n
```

- `Lower.extend_zero` · line 4749 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.extend_zero {n : ℕ} (hn : n ≤ 9) : (Lower.extend hn fun x => 0) = fun x => 0
```

- `Lower.zero_distance` · line 4755 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.zero_distance : BaseCert.potential (BaseCert.encode fun x => 0) = 0
```

- `Lower.small_lower` · line 4759 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.small_lower (hb : ∀ (s : BaseCert.Code), BaseCert.good s) {n : ℕ} (hn : n < 9) {ks : List (Fin n)}
  (hp : Lower.Path (fun x => 0) (fun x => 1) ks) : Lower.predicted n ≤ ks.length
```

- `Lower.path_of_timed` · line 4768 · verified · axioms `propext`

```lean
Lower.path_of_timed {n : ℕ} (m : ℕ) (f : Fin (m + 1) → Lower.Config n)
  (hs : ∀ (i : Fin m), OMA.S_oeis_a338024.Step (f i.castSucc) (f i.succ)) :
  ∃ ks, ks.length = m ∧ Lower.Path (f 0) (f (Fin.last m)) ks
```

- `Lower.walk_distance` · line 4785 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.walk_distance (hb : ∀ (s : BaseCert.Code), BaseCert.good s) {m : ℕ} {u : Lower.Config 9}
  (h :
    ∃ f, (f 0 = fun x => 0) ∧ f (Fin.last m) = u ∧ ∀ (i : Fin m), OMA.S_oeis_a338024.Step (f i.castSucc) (f i.succ)) :
  BaseCert.potential (BaseCert.encode u) ≤ m
```

- `Lower.gate_check` · line 4802 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.gate_check (s : Fin 512) :
  894 ≤
    BaseCert.potential (BaseCert.encode (Lower.gateConfig s)) + 1 +
      BaseCert.potential (BaseCert.encode fun i => 1 - Lower.gateConfig s i)
```

- `Lower.gate_bound` · line 4808 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.gate_bound (u : Lower.Config 9) (hu : ∀ (i : Fin 9), u i ≠ 0 ∧ u i ≠ 1) :
  894 ≤ BaseCert.potential (BaseCert.encode u) + 1 + BaseCert.potential (BaseCert.encode fun i => 1 - u i)
```

- `Lower.ten_lower` · line 4832 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.ten_lower (hb : ∀ (s : BaseCert.Code), BaseCert.good s) {m : ℕ} (h : OMA.S_oeis_a338024.Solvable 10 m) : 894 ≤ m
```

- `Lower.runMoves_path` · line 4857 · verified · axioms `propext`

```lean
Lower.runMoves_path {n : ℕ} {s t : Lower.Config n} {ks : List (Fin n)} (h : Lower.runMoves s ks = some t) :
  Lower.Path s t ks
```

- `Lower.small_run` · line 4875 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.small_run (n : Fin 8) : Lower.runMoves (fun x => 0) (Lower.route ↑n) = some fun x => 1
```

- `Lower.small_length` · line 4878 · verified · axioms `propext`

```lean
Lower.small_length (n : Fin 8) : (Lower.route ↑n).length = Lower.predicted ↑n
```

- `Lower.small_solvable` · line 4882 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.small_solvable (n : ℕ) (hn : n < 8) : OMA.S_oeis_a338024.Solvable n (Lower.predicted n)
```

- `Lower.path_lower` · line 4893 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.path_lower (hg : ∀ (s : Cert.Code), Cert.good s) (hb : ∀ (s : BaseCert.Code), BaseCert.good s) (n : ℕ)
  {ks : List (Fin n)} (hp : Lower.Path (fun x => 0) (fun x => 1) ks) : Lower.predicted n ≤ ks.length
```

- `Lower.solvable_lower` · line 4920 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.solvable_lower (hg : ∀ (s : Cert.Code), Cert.good s) (hb : ∀ (s : BaseCert.Code), BaseCert.good s) {n m : ℕ}
  (h : OMA.S_oeis_a338024.Solvable n m) : Lower.predicted n ≤ m
```

- `Lower.attaining_budget` · line 4927 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.attaining_budget (n : ℕ) : ∃ m ≤ Lower.predicted n, OMA.S_oeis_a338024.Solvable n m
```

- `Lower.actual_eq_predicted` · line 4939 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.actual_eq_predicted (hg : ∀ (s : Cert.Code), Cert.good s) (hb : ∀ (s : BaseCert.Code), BaseCert.good s) (n : ℕ) :
  OMA.S_oeis_a338024.a n = Lower.predicted n
```

- `Lower.completed` · line 4951 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.completed (hb : ∀ (s : BaseCert.Code), BaseCert.good s) :
  (∀ (n : ℕ),
      11 < n →
        ↑(OMA.S_oeis_a338024.a n) =
          ↑(OMA.S_oeis_a338024.a (n - 1)) + ↑(OMA.S_oeis_a338024.a (n - 2)) + ↑(OMA.S_oeis_a338024.a (n - 3)) -
            2 * ↑(OMA.S_oeis_a338024.a (n - 5))) ∧
    (PowerSeries.mk fun n => ↑(OMA.S_oeis_a338024.a n)) *
        ((1 - PowerSeries.X) * (1 + PowerSeries.X) * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 3)) =
      PowerSeries.X *
        (1 + 5 * PowerSeries.X + 8 * PowerSeries.X ^ 2 + 6 * PowerSeries.X ^ 3 + 8 * PowerSeries.X ^ 4 +
                8 * PowerSeries.X ^ 6 -
              4 * PowerSeries.X ^ 8 +
            4 * PowerSeries.X ^ 9 -
          4 * PowerSeries.X ^ 10)
```

- `OMA.solution` · line 4967 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.solution :
  (∀ (n : ℕ),
      11 < n →
        ↑(OMA.S_oeis_a338024.a n) =
          ↑(OMA.S_oeis_a338024.a (n - 1)) + ↑(OMA.S_oeis_a338024.a (n - 2)) + ↑(OMA.S_oeis_a338024.a (n - 3)) -
            2 * ↑(OMA.S_oeis_a338024.a (n - 5))) ∧
    (PowerSeries.mk fun n => ↑(OMA.S_oeis_a338024.a n)) *
        ((1 - PowerSeries.X) * (1 + PowerSeries.X) * (1 - PowerSeries.X - 2 * PowerSeries.X ^ 3)) =
      PowerSeries.X *
        (1 + 5 * PowerSeries.X + 8 * PowerSeries.X ^ 2 + 6 * PowerSeries.X ^ 3 + 8 * PowerSeries.X ^ 4 +
                8 * PowerSeries.X ^ 6 -
              4 * PowerSeries.X ^ 8 +
            4 * PowerSeries.X ^ 9 -
          4 * PowerSeries.X ^ 10)
```

## [Pull request 292647](https://github.com/lefttosolve2/open-math-agents/pull/292647)

Submitted 2026-12-14T07:18:20Z · Git blob `2b98d4ac37f1537a2516ee083405b0b7f3b7821f`

### [`oeis-a262954.R2.lean`](reductions/oeis-a262954.R2.lean)

**verified.**

- `OMA.R_oeis_a262954_R2.finitePairs` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.finitePairs (n : ℕ) : {p | OMA.S_oeis_a262954.P n p.1 p.2}.Finite
```

- `OMA.R_oeis_a262954_R2.ofTwo` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.ofTwo {n x y u v : ℕ} (h : OMA.S_oeis_a262954.P n x y) (k : OMA.S_oeis_a262954.P n u v)
  (d : x ≠ u ∨ y ≠ v) :
  (0 < n → 0 < OMA.S_oeis_a262954.a n) ∧
    (OMA.S_oeis_a262954.a n = 1 → n ∈ {1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334})
```

- `OMA.R_oeis_a262954_R2.small` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.small {n : ℕ} (hn : 0 < n) (h : n ≤ 2000000) :
  (0 < n → 0 < OMA.S_oeis_a262954.a n) ∧
    (OMA.S_oeis_a262954.a n = 1 → n ∈ {1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334})
```

- `OMA.R_oeis_a262954_R2.prime_sqrt_lt` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.prime_sqrt_lt {p : ℕ} (hp : Nat.Prime p) : p.sqrt ^ 2 < p
```

- `OMA.R_oeis_a262954_R2.small_multiple` · line 163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.small_multiple {p : ℕ} (hp : Nat.Prime p) (hr : IsSquare (-2)) :
  ∃ u v, 0 < u ^ 2 + 2 * v ^ 2 ∧ u ^ 2 + 2 * v ^ 2 < 3 * p ∧ p ∣ u ^ 2 + 2 * v ^ 2
```

- `OMA.R_oeis_a262954_R2.prime_norm` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.prime_norm {p : ℕ} (hp : Nat.Prime p) (h : p % 8 = 1 ∨ p % 8 = 3) : ∃ u v, p = u ^ 2 + 2 * v ^ 2
```

- `OMA.R_oeis_a262954_R2.norm_mul` · line 218 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.norm_mul {m n : ℕ} (hm : ∃ u v, m = u ^ 2 + 2 * v ^ 2) (hn : ∃ u v, n = u ^ 2 + 2 * v ^ 2) :
  ∃ u v, m * n = u ^ 2 + 2 * v ^ 2
```

- `OMA.R_oeis_a262954_R2.allowed_induction` · line 227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.allowed_induction {r : ℕ} {R : ℕ → Prop} (h₀ : R 0) (h₁ : R 1)
  (hm : ∀ (m n : ℕ), R m → R n → R (m * n)) (hp : ∀ (p : ℕ), Nat.Prime p → p % 8 = 1 ∨ p % 8 = r → R p) {b : ℕ}
  (hb : ∀ (p : ℕ), Nat.Prime p → p ∣ b → p % 8 = 1 ∨ p % 8 = r) : R b
```

- `OMA.R_oeis_a262954_R2.allowed_norm` · line 238 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.allowed_norm {b : ℕ} (h : ∀ (p : ℕ), Nat.Prime p → p ∣ b → p % 8 = 1 ∨ p % 8 = 3) :
  ∃ u v, b = u ^ 2 + 2 * v ^ 2
```

- `OMA.R_oeis_a262954_R2.normOne_mul` · line 242 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.normOne_mul {m n : ℕ} (hm : ∃ u v, m = u ^ 2 + v ^ 2) (hn : ∃ u v, n = u ^ 2 + v ^ 2) :
  ∃ u v, m * n = u ^ 2 + v ^ 2
```

- `OMA.R_oeis_a262954_R2.allowed_one` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.allowed_one {b : ℕ} (h : ∀ (p : ℕ), Nat.Prime p → p ∣ b → p % 8 = 1 ∨ p % 8 = 5) :
  ∃ u v, b = u ^ 2 + v ^ 2
```

- `OMA.R_oeis_a262954_R2.square_cases` · line 255 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.square_cases (a : ℕ) :
  a ^ 2 % 8 = 0 ∧ a % 4 = 0 ∨ a ^ 2 % 8 = 1 ∧ a % 2 = 1 ∨ a ^ 2 % 8 = 4 ∧ a % 4 = 2
```

- `OMA.R_oeis_a262954_R2.five_form` · line 261 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.five_form {m : ℕ} (h : ∃ u v, m = u ^ 2 + v ^ 2) (hm : m % 8 = 5) :
  ∃ a b, Odd a ∧ Odd b ∧ m = a ^ 2 + (2 * b) ^ 2
```

- `OMA.R_oeis_a262954_R2.five_product` · line 271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.five_product {p q : ℕ} (hp : ∃ u v, p = u ^ 2 + v ^ 2) (hq : ∃ u v, q = u ^ 2 + v ^ 2)
  (hp' : p % 8 = 5) (hq' : q % 8 = 5) : ∃ u z, p * q = u ^ 2 + 64 * z ^ 2
```

- `OMA.R_oeis_a262954_R2.norm_of_good` · line 294 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.norm_of_good {N : ℕ} (hn : N % 8 = 1)
  (h :
    ∃ k b,
      N = k ^ 2 * b ∧
        ((∀ (p : ℕ), Nat.Prime p → p ∣ b → p % 8 = 1 ∨ p % 8 = 3) ∨
          ∀ (p : ℕ), Nat.Prime p → p ∣ b → p % 8 = 1 ∨ p % 8 = 5)) :
  (∃ u v, N = u ^ 2 + 2 * v ^ 2) ∨ ∃ u z, N = u ^ 2 + 64 * z ^ 2
```

- `OMA.R_oeis_a262954_R2.normalized` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.normalized {m : ℕ}
  (h :
    ∃ k b,
      8 * m + 1 = k ^ 2 * b ∧
        ((∀ (p : ℕ), Nat.Prime p → p ∣ b → p % 8 = 1 ∨ p % 8 = 3) ∨
          ∀ (p : ℕ), Nat.Prime p → p ∣ b → p % 8 = 1 ∨ p % 8 = 5)) :
  ∃ u z, Odd u ∧ (8 * m + 1 = u ^ 2 + 8 * z ^ 2 ∨ 8 * m + 1 = u ^ 2 + 64 * z ^ 2)
```

- `OMA.R_oeis_a262954_R2.usable_pair` · line 333 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.usable_pair {n x : ℕ}
  (h :
    x ^ 4 < n ∧
      (∃ k b,
          8 * (n - x ^ 4) + 1 = k ^ 2 * b ∧
            ((∀ (p : ℕ), Nat.Prime p → p ∣ b → p % 8 = 1 ∨ p % 8 = 3) ∨
              ∀ (p : ℕ), Nat.Prime p → p ∣ b → p % 8 = 1 ∨ p % 8 = 5)) ∧
        (∀ (z : ℕ), n - x ^ 4 ≠ z ^ 2) ∧ ∀ (z : ℕ), n - x ^ 4 ≠ 8 * z ^ 2) :
  ∃ y, OMA.S_oeis_a262954.P n x y
```

- `OMA.R_oeis_a262954_R2.allowed_residue` · line 354 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.allowed_residue {b r : ℕ} (hr : r = 3 ∨ r = 5)
  (h : ∀ (p : ℕ), Nat.Prime p → p ∣ b → p % 8 = 1 ∨ p % 8 = r) (hb : b ≠ 0) : b % 8 = 1 ∨ b % 8 = r
```

- `OMA.R_oeis_a262954_R2.squarefree_residue` · line 365 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.squarefree_residue {k b m : ℕ} (he : k ^ 2 * b = 8 * m + 1) : 0 < k ∧ b % 8 = 1
```

- `OMA.R_oeis_a262954_R2.few_primes` · line 378 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.few_primes {m r k b : ℕ} (hr : r = 3 ∨ r = 5) (he : k ^ 2 * b = 8 * m + 1) (hb : Squarefree b)
  (hf : {p ∈ (8 * m + 1).primeFactors | (8 * m + 1).factorization p % 2 = 1 ∧ p % 8 ≠ 1 ∧ p % 8 ≠ r}.card < 2) (p : ℕ) :
  Nat.Prime p → p ∣ b → p % 8 = 1 ∨ p % 8 = r
```

- `OMA.R_oeis_a262954_R2.sifted_pair` · line 411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.sifted_pair {n x r : ℕ} (hr : r = 3 ∨ r = 5) (hx : x ^ 4 < n) (h₁ : ∀ (z : ℕ), n - x ^ 4 ≠ z ^ 2)
  (h₂ : ∀ (z : ℕ), n - x ^ 4 ≠ 8 * z ^ 2)
  (hf :
    {p ∈ (8 * (n - x ^ 4) + 1).primeFactors |
          (8 * (n - x ^ 4) + 1).factorization p % 2 = 1 ∧ p % 8 ≠ 1 ∧ p % 8 ≠ r}.card <
      2) :
  ∃ y, OMA.S_oeis_a262954.P n x y
```

- `OMA.R_oeis_a262954_R2.distinct_indices` · line 423 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.distinct_indices (S : Finset (ℕ × ℕ)) (E : ℕ × ℕ → Finset ℕ) (htags : ∀ t ∈ S, t.1 ∈ {3, 5})
  (hsize : 13 ≤ S.card) (hsum : 3 * ∑ t ∈ S, (E t).card ≤ 5 * S.card) :
  ∃ t ∈ S, ∃ u ∈ S, (E t).card < 2 ∧ (E u).card < 2 ∧ t.2 ≠ u.2
```

- `OMA.R_oeis_a262954_R2.main` · line 451 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a262954_R2.main :
  OMA.R_oeis_a262954_R2.H1 →
    OMA.R_oeis_a262954_R2.H2 →
      ∀ (n : ℕ),
        0 < n →
          (0 < n → 0 < OMA.S_oeis_a262954.a n) ∧
            (OMA.S_oeis_a262954.a n = 1 → n ∈ {1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334})
```

## [Pull request 292957](https://github.com/lefttosolve2/open-math-agents/pull/292957)

Submitted 2026-12-14T08:34:39Z · Git blob `d1581517f7c4b040d129a494ffc743a9d06f38c6`

### [`oeis-a338024.R1.H3.lean`](proofs/oeis-a338024.R1.H3.lean)

**verified.**

- `Cert.compareRows_bound` · line 89 · verified · axioms `Quot.sound`, `propext`

```lean
Cert.compareRows_bound {s t : Cert.Code} {w : ℤ} (h : Cert.compareRows s t w) (p : Cert.Profile) (hp : p ≠ 0) :
  Cert.potential t p ≤ Cert.potential s p + w
```

- `Cert.good_of_check` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_of_check {s : Cert.Code} (h : Cert.checkBoard s) : Cert.good s
```

- `Cert.push_nonzero` · line 116 · verified · axioms `propext`

```lean
Cert.push_nonzero (c : Cert.Peg) (p : Cert.Profile) : Cert.push c p ≠ 0
```

- `Cert.push_single` · line 119 · verified · axioms `propext`

```lean
Cert.push_single (c : Cert.Peg) : Cert.push c (Cert.push c 0) = Cert.push c 0
```

- `Cert.rel_base` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.rel_base (c : Cert.Peg) (p : Cert.Profile) : Cert.rel c (Cert.push c p) (Cert.push (c + 1) p)
```

- `Cert.rel_closure_check` · line 125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.rel_closure_check (c : Cert.Peg) (p : Cert.Profile) :
  ((Cert.adj c p).all fun q =>
      decide (∀ (r : Cert.Peg), r ≠ c → r ≠ c + 1 → Cert.rel c (Cert.push r p) (Cert.push r q))) =
    true
```

- `Cert.rel_push` · line 131 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.rel_push {c : Cert.Peg} {p q : Cert.Profile} (h : Cert.rel c p q) (r : Cert.Peg) (h₁ : r ≠ c) (h₂ : r ≠ c + 1) :
  Cert.rel c (Cert.push r p) (Cert.push r q)
```

- `Cert.good_0` · line 137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_0 (i : Fin 64) : Cert.checkBoard ⟨0 + ↑i, ⋯⟩
```

- `Cert.good_1` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_1 (i : Fin 64) : Cert.checkBoard ⟨64 + ↑i, ⋯⟩
```

- `Cert.good_2` · line 143 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_2 (i : Fin 64) : Cert.checkBoard ⟨128 + ↑i, ⋯⟩
```

- `Cert.good_3` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_3 (i : Fin 64) : Cert.checkBoard ⟨192 + ↑i, ⋯⟩
```

- `Cert.good_4` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_4 (i : Fin 64) : Cert.checkBoard ⟨256 + ↑i, ⋯⟩
```

- `Cert.good_5` · line 152 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_5 (i : Fin 64) : Cert.checkBoard ⟨320 + ↑i, ⋯⟩
```

- `Cert.good_6` · line 155 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_6 (i : Fin 64) : Cert.checkBoard ⟨384 + ↑i, ⋯⟩
```

- `Cert.good_7` · line 158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_7 (i : Fin 64) : Cert.checkBoard ⟨448 + ↑i, ⋯⟩
```

- `Cert.good_8` · line 161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_8 (i : Fin 64) : Cert.checkBoard ⟨512 + ↑i, ⋯⟩
```

- `Cert.good_9` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_9 (i : Fin 64) : Cert.checkBoard ⟨576 + ↑i, ⋯⟩
```

- `Cert.good_10` · line 167 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_10 (i : Fin 64) : Cert.checkBoard ⟨640 + ↑i, ⋯⟩
```

- `Cert.good_11` · line 170 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_11 (i : Fin 64) : Cert.checkBoard ⟨704 + ↑i, ⋯⟩
```

- `Cert.good_12` · line 173 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_12 (i : Fin 64) : Cert.checkBoard ⟨768 + ↑i, ⋯⟩
```

- `Cert.good_13` · line 176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_13 (i : Fin 64) : Cert.checkBoard ⟨832 + ↑i, ⋯⟩
```

- `Cert.good_14` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_14 (i : Fin 64) : Cert.checkBoard ⟨896 + ↑i, ⋯⟩
```

- `Cert.good_15` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_15 (i : Fin 64) : Cert.checkBoard ⟨960 + ↑i, ⋯⟩
```

- `Cert.good_16` · line 185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_16 (i : Fin 64) : Cert.checkBoard ⟨1024 + ↑i, ⋯⟩
```

- `Cert.good_17` · line 188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_17 (i : Fin 64) : Cert.checkBoard ⟨1088 + ↑i, ⋯⟩
```

- `Cert.good_18` · line 191 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_18 (i : Fin 64) : Cert.checkBoard ⟨1152 + ↑i, ⋯⟩
```

- `Cert.good_19` · line 194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_19 (i : Fin 64) : Cert.checkBoard ⟨1216 + ↑i, ⋯⟩
```

- `Cert.good_20` · line 197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_20 (i : Fin 64) : Cert.checkBoard ⟨1280 + ↑i, ⋯⟩
```

- `Cert.good_21` · line 200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_21 (i : Fin 64) : Cert.checkBoard ⟨1344 + ↑i, ⋯⟩
```

- `Cert.good_22` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_22 (i : Fin 64) : Cert.checkBoard ⟨1408 + ↑i, ⋯⟩
```

- `Cert.good_23` · line 206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_23 (i : Fin 64) : Cert.checkBoard ⟨1472 + ↑i, ⋯⟩
```

- `Cert.good_24` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_24 (i : Fin 64) : Cert.checkBoard ⟨1536 + ↑i, ⋯⟩
```

- `Cert.good_25` · line 212 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_25 (i : Fin 64) : Cert.checkBoard ⟨1600 + ↑i, ⋯⟩
```

- `Cert.good_26` · line 215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_26 (i : Fin 64) : Cert.checkBoard ⟨1664 + ↑i, ⋯⟩
```

- `Cert.good_27` · line 218 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_27 (i : Fin 64) : Cert.checkBoard ⟨1728 + ↑i, ⋯⟩
```

- `Cert.good_28` · line 221 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_28 (i : Fin 64) : Cert.checkBoard ⟨1792 + ↑i, ⋯⟩
```

- `Cert.good_29` · line 224 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_29 (i : Fin 64) : Cert.checkBoard ⟨1856 + ↑i, ⋯⟩
```

- `Cert.good_30` · line 227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_30 (i : Fin 64) : Cert.checkBoard ⟨1920 + ↑i, ⋯⟩
```

- `Cert.good_31` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_31 (i : Fin 64) : Cert.checkBoard ⟨1984 + ↑i, ⋯⟩
```

- `Cert.good_32` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_32 (i : Fin 64) : Cert.checkBoard ⟨2048 + ↑i, ⋯⟩
```

- `Cert.good_33` · line 236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_33 (i : Fin 64) : Cert.checkBoard ⟨2112 + ↑i, ⋯⟩
```

- `Cert.good_34` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_34 (i : Fin 64) : Cert.checkBoard ⟨2176 + ↑i, ⋯⟩
```

- `Cert.good_35` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_35 (i : Fin 64) : Cert.checkBoard ⟨2240 + ↑i, ⋯⟩
```

- `Cert.good_36` · line 245 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_36 (i : Fin 64) : Cert.checkBoard ⟨2304 + ↑i, ⋯⟩
```

- `Cert.good_37` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_37 (i : Fin 64) : Cert.checkBoard ⟨2368 + ↑i, ⋯⟩
```

- `Cert.good_38` · line 251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_38 (i : Fin 64) : Cert.checkBoard ⟨2432 + ↑i, ⋯⟩
```

- `Cert.good_39` · line 254 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_39 (i : Fin 64) : Cert.checkBoard ⟨2496 + ↑i, ⋯⟩
```

- `Cert.good_40` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_40 (i : Fin 64) : Cert.checkBoard ⟨2560 + ↑i, ⋯⟩
```

- `Cert.good_41` · line 260 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_41 (i : Fin 64) : Cert.checkBoard ⟨2624 + ↑i, ⋯⟩
```

- `Cert.good_42` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_42 (i : Fin 64) : Cert.checkBoard ⟨2688 + ↑i, ⋯⟩
```

- `Cert.good_43` · line 266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_43 (i : Fin 64) : Cert.checkBoard ⟨2752 + ↑i, ⋯⟩
```

- `Cert.good_44` · line 269 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_44 (i : Fin 64) : Cert.checkBoard ⟨2816 + ↑i, ⋯⟩
```

- `Cert.good_45` · line 272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_45 (i : Fin 64) : Cert.checkBoard ⟨2880 + ↑i, ⋯⟩
```

- `Cert.good_46` · line 275 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_46 (i : Fin 64) : Cert.checkBoard ⟨2944 + ↑i, ⋯⟩
```

- `Cert.good_47` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_47 (i : Fin 64) : Cert.checkBoard ⟨3008 + ↑i, ⋯⟩
```

- `Cert.good_48` · line 281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_48 (i : Fin 64) : Cert.checkBoard ⟨3072 + ↑i, ⋯⟩
```

- `Cert.good_49` · line 284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_49 (i : Fin 64) : Cert.checkBoard ⟨3136 + ↑i, ⋯⟩
```

- `Cert.good_50` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_50 (i : Fin 64) : Cert.checkBoard ⟨3200 + ↑i, ⋯⟩
```

- `Cert.good_51` · line 290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_51 (i : Fin 64) : Cert.checkBoard ⟨3264 + ↑i, ⋯⟩
```

- `Cert.good_52` · line 293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_52 (i : Fin 64) : Cert.checkBoard ⟨3328 + ↑i, ⋯⟩
```

- `Cert.good_53` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_53 (i : Fin 64) : Cert.checkBoard ⟨3392 + ↑i, ⋯⟩
```

- `Cert.good_54` · line 299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_54 (i : Fin 64) : Cert.checkBoard ⟨3456 + ↑i, ⋯⟩
```

- `Cert.good_55` · line 302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_55 (i : Fin 64) : Cert.checkBoard ⟨3520 + ↑i, ⋯⟩
```

- `Cert.good_56` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_56 (i : Fin 64) : Cert.checkBoard ⟨3584 + ↑i, ⋯⟩
```

- `Cert.good_57` · line 308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_57 (i : Fin 64) : Cert.checkBoard ⟨3648 + ↑i, ⋯⟩
```

- `Cert.good_58` · line 311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_58 (i : Fin 64) : Cert.checkBoard ⟨3712 + ↑i, ⋯⟩
```

- `Cert.good_59` · line 314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_59 (i : Fin 64) : Cert.checkBoard ⟨3776 + ↑i, ⋯⟩
```

- `Cert.good_60` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_60 (i : Fin 64) : Cert.checkBoard ⟨3840 + ↑i, ⋯⟩
```

- `Cert.good_61` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_61 (i : Fin 64) : Cert.checkBoard ⟨3904 + ↑i, ⋯⟩
```

- `Cert.good_62` · line 323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_62 (i : Fin 64) : Cert.checkBoard ⟨3968 + ↑i, ⋯⟩
```

- `Cert.good_63` · line 326 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_63 (i : Fin 64) : Cert.checkBoard ⟨4032 + ↑i, ⋯⟩
```

- `Cert.good_all` · line 329 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_all (s : Cert.Code) : Cert.good s
```

- `BaseCert.primary_0` · line 470 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_0 (i : Fin 16) : BaseCert.primaryGood ⟨0 + ↑i, ⋯⟩
```

- `BaseCert.primary_1` · line 473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_1 (i : Fin 16) : BaseCert.primaryGood ⟨16 + ↑i, ⋯⟩
```

- `BaseCert.primary_2` · line 476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_2 (i : Fin 16) : BaseCert.primaryGood ⟨32 + ↑i, ⋯⟩
```

- `BaseCert.primary_3` · line 479 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_3 (i : Fin 16) : BaseCert.primaryGood ⟨48 + ↑i, ⋯⟩
```

- `BaseCert.primary_4` · line 482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_4 (i : Fin 16) : BaseCert.primaryGood ⟨64 + ↑i, ⋯⟩
```

- `BaseCert.primary_5` · line 485 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_5 (i : Fin 16) : BaseCert.primaryGood ⟨80 + ↑i, ⋯⟩
```

- `BaseCert.primary_6` · line 488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_6 (i : Fin 16) : BaseCert.primaryGood ⟨96 + ↑i, ⋯⟩
```

- `BaseCert.primary_7` · line 491 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_7 (i : Fin 16) : BaseCert.primaryGood ⟨112 + ↑i, ⋯⟩
```

- `BaseCert.primary_8` · line 494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_8 (i : Fin 16) : BaseCert.primaryGood ⟨128 + ↑i, ⋯⟩
```

- `BaseCert.primary_9` · line 497 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_9 (i : Fin 16) : BaseCert.primaryGood ⟨144 + ↑i, ⋯⟩
```

- `BaseCert.primary_10` · line 500 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_10 (i : Fin 16) : BaseCert.primaryGood ⟨160 + ↑i, ⋯⟩
```

- `BaseCert.primary_11` · line 503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_11 (i : Fin 16) : BaseCert.primaryGood ⟨176 + ↑i, ⋯⟩
```

- `BaseCert.primary_12` · line 506 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_12 (i : Fin 16) : BaseCert.primaryGood ⟨192 + ↑i, ⋯⟩
```

- `BaseCert.primary_13` · line 509 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_13 (i : Fin 16) : BaseCert.primaryGood ⟨208 + ↑i, ⋯⟩
```

- `BaseCert.primary_14` · line 512 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_14 (i : Fin 16) : BaseCert.primaryGood ⟨224 + ↑i, ⋯⟩
```

- `BaseCert.primary_15` · line 515 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_15 (i : Fin 16) : BaseCert.primaryGood ⟨240 + ↑i, ⋯⟩
```

- `BaseCert.primary_all` · line 518 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_all (s : Fin 256) : BaseCert.primaryGood s
```

- `BaseCert.secondary_0` · line 543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_0 (i : Fin 64) : BaseCert.secondaryGood ⟨0 + ↑i, ⋯⟩
```

- `BaseCert.secondary_1` · line 546 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_1 (i : Fin 64) : BaseCert.secondaryGood ⟨64 + ↑i, ⋯⟩
```

- `BaseCert.secondary_2` · line 549 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_2 (i : Fin 64) : BaseCert.secondaryGood ⟨128 + ↑i, ⋯⟩
```

- `BaseCert.secondary_3` · line 552 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_3 (i : Fin 64) : BaseCert.secondaryGood ⟨192 + ↑i, ⋯⟩
```

- `BaseCert.secondary_4` · line 555 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_4 (i : Fin 64) : BaseCert.secondaryGood ⟨256 + ↑i, ⋯⟩
```

- `BaseCert.secondary_5` · line 558 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_5 (i : Fin 64) : BaseCert.secondaryGood ⟨320 + ↑i, ⋯⟩
```

- `BaseCert.secondary_6` · line 561 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_6 (i : Fin 64) : BaseCert.secondaryGood ⟨384 + ↑i, ⋯⟩
```

- `BaseCert.secondary_7` · line 564 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_7 (i : Fin 64) : BaseCert.secondaryGood ⟨448 + ↑i, ⋯⟩
```

- `BaseCert.secondary_8` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_8 (i : Fin 64) : BaseCert.secondaryGood ⟨512 + ↑i, ⋯⟩
```

- `BaseCert.secondary_9` · line 570 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_9 (i : Fin 64) : BaseCert.secondaryGood ⟨576 + ↑i, ⋯⟩
```

- `BaseCert.secondary_10` · line 573 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_10 (i : Fin 64) : BaseCert.secondaryGood ⟨640 + ↑i, ⋯⟩
```

- `BaseCert.secondary_11` · line 576 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_11 (i : Fin 64) : BaseCert.secondaryGood ⟨704 + ↑i, ⋯⟩
```

- `BaseCert.secondary_12` · line 579 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_12 (i : Fin 64) : BaseCert.secondaryGood ⟨768 + ↑i, ⋯⟩
```

- `BaseCert.secondary_13` · line 582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_13 (i : Fin 64) : BaseCert.secondaryGood ⟨832 + ↑i, ⋯⟩
```

- `BaseCert.secondary_14` · line 585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_14 (i : Fin 64) : BaseCert.secondaryGood ⟨896 + ↑i, ⋯⟩
```

- `BaseCert.secondary_15` · line 588 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_15 (i : Fin 64) : BaseCert.secondaryGood ⟨960 + ↑i, ⋯⟩
```

- `BaseCert.secondary_16` · line 591 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_16 (i : Fin 64) : BaseCert.secondaryGood ⟨1024 + ↑i, ⋯⟩
```

- `BaseCert.secondary_17` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_17 (i : Fin 64) : BaseCert.secondaryGood ⟨1088 + ↑i, ⋯⟩
```

- `BaseCert.secondary_18` · line 597 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_18 (i : Fin 64) : BaseCert.secondaryGood ⟨1152 + ↑i, ⋯⟩
```

- `BaseCert.secondary_19` · line 600 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_19 (i : Fin 64) : BaseCert.secondaryGood ⟨1216 + ↑i, ⋯⟩
```

- `BaseCert.secondary_20` · line 603 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_20 (i : Fin 64) : BaseCert.secondaryGood ⟨1280 + ↑i, ⋯⟩
```

- `BaseCert.secondary_21` · line 606 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_21 (i : Fin 64) : BaseCert.secondaryGood ⟨1344 + ↑i, ⋯⟩
```

- `BaseCert.secondary_22` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_22 (i : Fin 64) : BaseCert.secondaryGood ⟨1408 + ↑i, ⋯⟩
```

- `BaseCert.secondary_23` · line 612 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_23 (i : Fin 64) : BaseCert.secondaryGood ⟨1472 + ↑i, ⋯⟩
```

- `BaseCert.secondary_24` · line 615 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_24 (i : Fin 64) : BaseCert.secondaryGood ⟨1536 + ↑i, ⋯⟩
```

- `BaseCert.secondary_25` · line 618 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_25 (i : Fin 64) : BaseCert.secondaryGood ⟨1600 + ↑i, ⋯⟩
```

- `BaseCert.secondary_26` · line 621 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_26 (i : Fin 64) : BaseCert.secondaryGood ⟨1664 + ↑i, ⋯⟩
```

- `BaseCert.secondary_27` · line 624 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_27 (i : Fin 64) : BaseCert.secondaryGood ⟨1728 + ↑i, ⋯⟩
```

- `BaseCert.secondary_28` · line 627 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_28 (i : Fin 64) : BaseCert.secondaryGood ⟨1792 + ↑i, ⋯⟩
```

- `BaseCert.secondary_29` · line 630 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_29 (i : Fin 64) : BaseCert.secondaryGood ⟨1856 + ↑i, ⋯⟩
```

- `BaseCert.secondary_30` · line 633 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_30 (i : Fin 64) : BaseCert.secondaryGood ⟨1920 + ↑i, ⋯⟩
```

- `BaseCert.secondary_31` · line 636 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_31 (i : Fin 64) : BaseCert.secondaryGood ⟨1984 + ↑i, ⋯⟩
```

- `BaseCert.secondary_32` · line 639 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_32 (i : Fin 64) : BaseCert.secondaryGood ⟨2048 + ↑i, ⋯⟩
```

- `BaseCert.secondary_33` · line 642 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_33 (i : Fin 64) : BaseCert.secondaryGood ⟨2112 + ↑i, ⋯⟩
```

- `BaseCert.secondary_34` · line 645 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_34 (i : Fin 64) : BaseCert.secondaryGood ⟨2176 + ↑i, ⋯⟩
```

- `BaseCert.secondary_35` · line 648 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_35 (i : Fin 64) : BaseCert.secondaryGood ⟨2240 + ↑i, ⋯⟩
```

- `BaseCert.secondary_36` · line 651 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_36 (i : Fin 64) : BaseCert.secondaryGood ⟨2304 + ↑i, ⋯⟩
```

- `BaseCert.secondary_37` · line 654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_37 (i : Fin 64) : BaseCert.secondaryGood ⟨2368 + ↑i, ⋯⟩
```

- `BaseCert.secondary_38` · line 657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_38 (i : Fin 64) : BaseCert.secondaryGood ⟨2432 + ↑i, ⋯⟩
```

- `BaseCert.secondary_39` · line 660 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_39 (i : Fin 64) : BaseCert.secondaryGood ⟨2496 + ↑i, ⋯⟩
```

- `BaseCert.secondary_40` · line 663 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_40 (i : Fin 64) : BaseCert.secondaryGood ⟨2560 + ↑i, ⋯⟩
```

- `BaseCert.secondary_41` · line 666 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_41 (i : Fin 64) : BaseCert.secondaryGood ⟨2624 + ↑i, ⋯⟩
```

- `BaseCert.secondary_42` · line 669 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_42 (i : Fin 64) : BaseCert.secondaryGood ⟨2688 + ↑i, ⋯⟩
```

- `BaseCert.secondary_43` · line 672 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_43 (i : Fin 64) : BaseCert.secondaryGood ⟨2752 + ↑i, ⋯⟩
```

- `BaseCert.secondary_44` · line 675 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_44 (i : Fin 64) : BaseCert.secondaryGood ⟨2816 + ↑i, ⋯⟩
```

- `BaseCert.secondary_45` · line 678 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_45 (i : Fin 64) : BaseCert.secondaryGood ⟨2880 + ↑i, ⋯⟩
```

- `BaseCert.secondary_46` · line 681 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_46 (i : Fin 64) : BaseCert.secondaryGood ⟨2944 + ↑i, ⋯⟩
```

- `BaseCert.secondary_47` · line 684 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_47 (i : Fin 64) : BaseCert.secondaryGood ⟨3008 + ↑i, ⋯⟩
```

- `BaseCert.secondary_48` · line 687 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_48 (i : Fin 64) : BaseCert.secondaryGood ⟨3072 + ↑i, ⋯⟩
```

- `BaseCert.secondary_49` · line 690 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_49 (i : Fin 64) : BaseCert.secondaryGood ⟨3136 + ↑i, ⋯⟩
```

- `BaseCert.secondary_50` · line 693 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_50 (i : Fin 64) : BaseCert.secondaryGood ⟨3200 + ↑i, ⋯⟩
```

- `BaseCert.secondary_51` · line 696 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_51 (i : Fin 64) : BaseCert.secondaryGood ⟨3264 + ↑i, ⋯⟩
```

- `BaseCert.secondary_52` · line 699 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_52 (i : Fin 64) : BaseCert.secondaryGood ⟨3328 + ↑i, ⋯⟩
```

- `BaseCert.secondary_53` · line 702 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_53 (i : Fin 64) : BaseCert.secondaryGood ⟨3392 + ↑i, ⋯⟩
```

- `BaseCert.secondary_54` · line 705 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_54 (i : Fin 64) : BaseCert.secondaryGood ⟨3456 + ↑i, ⋯⟩
```

- `BaseCert.secondary_55` · line 708 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_55 (i : Fin 64) : BaseCert.secondaryGood ⟨3520 + ↑i, ⋯⟩
```

- `BaseCert.secondary_56` · line 711 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_56 (i : Fin 64) : BaseCert.secondaryGood ⟨3584 + ↑i, ⋯⟩
```

- `BaseCert.secondary_57` · line 714 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_57 (i : Fin 64) : BaseCert.secondaryGood ⟨3648 + ↑i, ⋯⟩
```

- `BaseCert.secondary_58` · line 717 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_58 (i : Fin 64) : BaseCert.secondaryGood ⟨3712 + ↑i, ⋯⟩
```

- `BaseCert.secondary_59` · line 720 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_59 (i : Fin 64) : BaseCert.secondaryGood ⟨3776 + ↑i, ⋯⟩
```

- `BaseCert.secondary_60` · line 723 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_60 (i : Fin 64) : BaseCert.secondaryGood ⟨3840 + ↑i, ⋯⟩
```

- `BaseCert.secondary_61` · line 726 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_61 (i : Fin 64) : BaseCert.secondaryGood ⟨3904 + ↑i, ⋯⟩
```

- `BaseCert.secondary_62` · line 729 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_62 (i : Fin 64) : BaseCert.secondaryGood ⟨3968 + ↑i, ⋯⟩
```

- `BaseCert.secondary_63` · line 732 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_63 (i : Fin 64) : BaseCert.secondaryGood ⟨4032 + ↑i, ⋯⟩
```

- `BaseCert.secondary_all` · line 735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_all (s : Fin 4096) : BaseCert.secondaryGood s
```

- `BaseCert.encode_split` · line 816 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.encode_split (s : BaseCert.Board) :
  ↑(BaseCert.encode s) = ↑(BaseCert.encodeSmall (BaseCert.low s)) + 64 * ↑(Cert.encode (BaseCert.high s))
```

- `BaseCert.potential_split` · line 829 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.potential_split (s : BaseCert.Board) :
  BaseCert.potential (BaseCert.encode s) =
    BaseCert.offset (Cert.encode (BaseCert.high s)) +
      BaseCert.layer (BaseCert.shape (Cert.encode (BaseCert.high s))) (BaseCert.encodeSmall (BaseCert.low s))
```

- `BaseCert.clear_cases` · line 839 · verified · axioms `propext`

```lean
BaseCert.clear_cases (c v : Fin 4) : v ≠ c → v ≠ c + 1 → v = c + 2 ∨ v = c + 3
```

- `BaseCert.clearSmall_surjective` · line 843 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.clearSmall_surjective (c : Fin 4) (s : Fin 3 → Fin 4) (h : ∀ (i : Fin 3), s i ≠ c ∧ s i ≠ c + 1) :
  ∃ b, BaseCert.clearSmall c b = s
```

- `BaseCert.board_good` · line 859 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.board_good (hp : ∀ (r : Fin 256), BaseCert.primaryGood r) (hs : ∀ (s : Fin 4096), BaseCert.secondaryGood s)
  (s : BaseCert.Board) (k : Fin 9) (hl : OMA.S_oeis_a338024.Legal s k) :
  BaseCert.potential (BaseCert.encode (Function.update s k (s k + 1))) ≤ BaseCert.potential (BaseCert.encode s) + 1
```

- `BaseCert.good_from_blocks` · line 908 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.good_from_blocks (hp : ∀ (r : Fin 256), BaseCert.primaryGood r)
  (hs : ∀ (s : Fin 4096), BaseCert.secondaryGood s) (s : BaseCert.Code) : BaseCert.good s
```

- `BaseCert.good_all` · line 919 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.good_all (s : BaseCert.Code) : BaseCert.good s
```

- `Lower.profile_ne_zero` · line 932 · verified · axioms `propext`

```lean
Lower.profile_ne_zero {n : ℕ} (s : Lower.Config (n + 1)) : Lower.profile s ≠ 0
```

- `Lower.profile_tower` · line 937 · verified · axioms `propext`

```lean
Lower.profile_tower (n : ℕ) (c : Fin 4) : (Lower.profile fun x => c) = Cert.push c 0
```

- `Lower.profile_update` · line 947 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.profile_update {n : ℕ} (s : Lower.Config n) (k : Fin n) (h : OMA.S_oeis_a338024.Legal s k) :
  Cert.rel (s k) (Lower.profile s) (Lower.profile (Function.update s k (s k + 1)))
```

- `Lower.path_of_timed` · line 983 · verified · axioms `propext`

```lean
Lower.path_of_timed {n : ℕ} (m : ℕ) (f : Fin (m + 1) → Lower.Config n)
  (hs : ∀ (i : Fin m), OMA.S_oeis_a338024.Step (f i.castSucc) (f i.succ)) :
  ∃ ks, ks.length = m ∧ Lower.Path (f 0) (f (Fin.last m)) ks
```

- `Lower.path_of_solvable` · line 1000 · verified · axioms `propext`

```lean
Lower.path_of_solvable {n m : ℕ} (h : OMA.S_oeis_a338024.Solvable n m) :
  ∃ ks, ks.length = m ∧ Lower.Path (fun x => 0) (fun x => 1) ks
```

- `Lower.suffix_update_lt` · line 1018 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.suffix_update_lt {n : ℕ} (d : ℕ) (s : Lower.Config n) (k : Fin n) (h : ↑k < d) (v : Fin 4) :
  Lower.suffix d (Function.update s k v) = Lower.suffix d s
```

- `Lower.suffix_update_ge` · line 1030 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.suffix_update_ge {n : ℕ} (d : ℕ) (s : Lower.Config n) (k : Fin n) (h : d ≤ ↑k) (v : Fin 4) :
  Lower.suffix d (Function.update s k v) = Function.update (Lower.suffix d s) ⟨↑k - d, ⋯⟩ v
```

- `Lower.Path.trim` · line 1047 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.Path.trim {n : ℕ} {s t : Lower.Config n} {ks : List (Fin n)} (hp : Lower.Path s t ks) (d : ℕ) :
  Lower.Path (Lower.suffix d s) (Lower.suffix d t) (List.filterMap (Lower.trimMove d) ks)
```

- `Lower.weight_small` · line 1077 · verified · axioms none

```lean
Lower.weight_small (k : Fin 6) : Lower.diskWeight k = Cert.weight k
```

- `Lower.step_pot` · line 1081 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.step_pot (hg : ∀ (s : Cert.Code), Cert.good s) {n : ℕ} (hn : 0 < n) (s : Lower.Config (6 + n)) (k : Fin (6 + n))
  (hl : OMA.S_oeis_a338024.Legal s k) : Lower.pot (Function.update s k (s k + 1)) ≤ Lower.pot s + Lower.diskWeight k
```

- `Lower.weighted_count` · line 1135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.weighted_count {n : ℕ} (ks : List (Fin n)) :
  (List.map Lower.diskWeight ks).sum =
    ↑ks.length - ↑(Lower.count 2 ks) - 2 * ↑(Lower.count 3 ks) - 2 * ↑(Lower.count 4 ks)
```

- `Lower.Path.weighted` · line 1146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.Path.weighted {n : ℕ} (hg : ∀ (s : Cert.Code), Cert.good s) (hn : 0 < n) {s t : Lower.Config (6 + n)}
  {ks : List (Fin (6 + n))} (hp : Lower.Path s t ks) : Lower.pot t ≤ Lower.pot s + (List.map Lower.diskWeight ks).sum
```

- `Lower.weighted_lower` · line 1158 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.weighted_lower (hg : ∀ (s : Cert.Code), Cert.good s) {n : ℕ} (hn : 0 < n) {ks : List (Fin (6 + n))}
  (hp : Lower.Path (fun x => 0) (fun x => 1) ks) :
  ↑ks.length ≥ 32 + ↑(Lower.count 2 ks) + 2 * ↑(Lower.count 3 ks) + 2 * ↑(Lower.count 4 ks)
```

- `Lower.Path.timed` · line 1183 · verified · axioms `propext`

```lean
Lower.Path.timed {n : ℕ} {s t : Lower.Config n} {ks : List (Fin n)} (hp : Lower.Path s t ks) :
  ∃ f, f 0 = s ∧ f (Fin.last ks.length) = t ∧ ∀ (i : Fin ks.length), OMA.S_oeis_a338024.Step (f i.castSucc) (f i.succ)
```

- `Lower.Path.solvable` · line 1204 · verified · axioms `propext`

```lean
Lower.Path.solvable {n : ℕ} {ks : List (Fin n)} (hp : Lower.Path (fun x => 0) (fun x => 1) ks) :
  OMA.S_oeis_a338024.Solvable n ks.length
```

- `Lower.predicted_posrec` · line 1229 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.predicted_posrec (n : ℕ) (hn : 11 ≤ n) :
  Lower.predicted n = Lower.predicted (n - 2) + 2 * Lower.predicted (n - 3) + 2 * Lower.predicted (n - 4) + 32
```

- `Lower.predicted_base` · line 1236 · verified · axioms `propext`

```lean
Lower.predicted_base (n : ℕ) :
  n < 12 → ↑(Lower.predicted n) = [0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519].getD n 0
```

- `Lower.predicted_tail` · line 1243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.predicted_tail (n : ℕ) (hn : 11 < n) :
  ↑(Lower.predicted n) =
    ↑(Lower.predicted (n - 1)) + ↑(Lower.predicted (n - 2)) + ↑(Lower.predicted (n - 3)) -
      2 * ↑(Lower.predicted (n - 5))
```

- `Lower.eq_predicted` · line 1258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.eq_predicted (f : ℕ → ℤ) (init : ∀ n < 12, f n = [0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519].getD n 0)
  (rec : ∀ n > 11, f n = f (n - 1) + f (n - 2) + f (n - 3) - 2 * f (n - 5)) (n : ℕ) : f n = ↑(Lower.predicted n)
```

- `Lower.extend_at` · line 1279 · verified · axioms `propext`

```lean
Lower.extend_at {n : ℕ} (hn : n ≤ 9) (s : Lower.Config n) (k : Fin n) : Lower.extend hn s (Fin.castLE hn k) = s k
```

- `Lower.extend_update` · line 1284 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.extend_update {n : ℕ} (hn : n ≤ 9) (s : Lower.Config n) (k : Fin n) (v : Fin 4) :
  Lower.extend hn (Function.update s k v) = Function.update (Lower.extend hn s) (Fin.castLE hn k) v
```

- `Lower.Path.extend` · line 1300 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.Path.extend {n : ℕ} {s t : Lower.Config n} {ks : List (Fin n)} (hp : Lower.Path s t ks) (hn : n ≤ 9) :
  Lower.Path (Lower.extend hn s) (Lower.extend hn t) (List.map (Fin.castLE hn) ks)
```

- `Lower.Path.distance` · line 1315 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.Path.distance (hb : ∀ (s : BaseCert.Code), BaseCert.good s) {s t : Lower.Config 9} {ks : List (Fin 9)}
  (hp : Lower.Path s t ks) : BaseCert.potential (BaseCert.encode t) ≤ BaseCert.potential (BaseCert.encode s) + ks.length
```

- `Lower.base_values` · line 1330 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.base_values (n : Fin 9) : BaseCert.potential (BaseCert.encode (Lower.extend ⋯ fun x => 1)) = Lower.predicted ↑n
```

- `Lower.extend_zero` · line 1336 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.extend_zero {n : ℕ} (hn : n ≤ 9) : (Lower.extend hn fun x => 0) = fun x => 0
```

- `Lower.zero_distance` · line 1342 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.zero_distance : BaseCert.potential (BaseCert.encode fun x => 0) = 0
```

- `Lower.small_lower` · line 1346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.small_lower (hb : ∀ (s : BaseCert.Code), BaseCert.good s) {n : ℕ} (hn : n < 9) {ks : List (Fin n)}
  (hp : Lower.Path (fun x => 0) (fun x => 1) ks) : Lower.predicted n ≤ ks.length
```

- `Lower.walk_distance` · line 1355 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.walk_distance (hb : ∀ (s : BaseCert.Code), BaseCert.good s) {m : ℕ} {u : Lower.Config 9}
  (h :
    ∃ f, (f 0 = fun x => 0) ∧ f (Fin.last m) = u ∧ ∀ (i : Fin m), OMA.S_oeis_a338024.Step (f i.castSucc) (f i.succ)) :
  BaseCert.potential (BaseCert.encode u) ≤ m
```

- `Lower.gate_check` · line 1370 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.gate_check (s : Fin 512) :
  894 ≤
    BaseCert.potential (BaseCert.encode (Lower.gateConfig s)) + 1 +
      BaseCert.potential (BaseCert.encode fun i => 1 - Lower.gateConfig s i)
```

- `Lower.gate_bound` · line 1376 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.gate_bound (u : Lower.Config 9) (hu : ∀ (i : Fin 9), u i ≠ 0 ∧ u i ≠ 1) :
  894 ≤ BaseCert.potential (BaseCert.encode u) + 1 + BaseCert.potential (BaseCert.encode fun i => 1 - u i)
```

- `Lower.ten_lower` · line 1400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.ten_lower (hb : ∀ (s : BaseCert.Code), BaseCert.good s) {m : ℕ} (h : OMA.S_oeis_a338024.Solvable 10 m) : 894 ≤ m
```

- `Lower.path_lower` · line 1415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.path_lower (hg : ∀ (s : Cert.Code), Cert.good s) (hb : ∀ (s : BaseCert.Code), BaseCert.good s) (n : ℕ)
  {ks : List (Fin n)} (hp : Lower.Path (fun x => 0) (fun x => 1) ks) : Lower.predicted n ≤ ks.length
```

- `Lower.solvable_lower` · line 1442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.solvable_lower (hg : ∀ (s : Cert.Code), Cert.good s) (hb : ∀ (s : BaseCert.Code), BaseCert.good s) {n m : ℕ}
  (h : OMA.S_oeis_a338024.Solvable n m) : Lower.predicted n ≤ m
```

- `OMA.solution` · line 1449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.solution : OMA.R_oeis_a338024_R1.H3
```

## [Pull request 293406](https://github.com/lefttosolve2/open-math-agents/pull/293406)

Submitted 2026-12-14T11:37:04Z · Git blob `3a6a1037e064611d6d34309f81a5141341c833cf`

### [`oeis-a259899.R2.H1.lean`](proofs/oeis-a259899.R2.H1.lean)

**verified.**

- `HeightDensityMax.term_sum` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightDensityMax.term_sum (k : ℕ) {u : ℝ} (hu : 0 < u) : Summable fun n => term k n u
```

- `HeightDensityMax.term_deriv` · line 28 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightDensityMax.term_deriv (k n : ℕ) (u : ℝ) : HasDerivAt (term k n) (-term (k + 1) n u) u
```

- `HeightDensityMax.G_deriv` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightDensityMax.G_deriv (k : ℕ) {u : ℝ} (hu : 0 < u) : HasDerivAt (G k) (-G (k + 1) u) u
```

- `HeightDensityMax.theta_int` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightDensityMax.theta_int {u : ℝ} (hu : 0 < u) : ∑' (n : ℤ), rexp (-u * ↑n ^ 2) = 1 + 2 * G 0 u
```

- `HeightDensityMax.inversion` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightDensityMax.inversion {x : ℝ} (hx : 0 < x) : x * (1 + 2 * G 0 (x ^ 2)) = √π * (1 + 2 * G 0 ((π / x) ^ 2))
```

- `HeightDensityMax.density_eq` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightDensityMax.density_eq {x : ℝ} (hx : 0 < x) : heightDensity x = 2 * x ^ 3 * G 2 (x ^ 2) - 3 * x * G 1 (x ^ 2)
```

- `HeightDensityMax.G_sq` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightDensityMax.G_sq (k : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (fun z => G k (z ^ 2)) (-2 * x * G (k + 1) (x ^ 2)) x
```

- `HeightDensityMax.G_inv` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightDensityMax.G_inv (k : ℕ) {x : ℝ} (hx : 0 < x) :
  HasDerivAt (fun z => G k ((π / z) ^ 2)) (2 * π ^ 2 / x ^ 3 * G (k + 1) ((π / x) ^ 2)) x
```

- `HeightDensityMax.inversion_one` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightDensityMax.inversion_one {x : ℝ} (hx : 0 < x) :
  1 + 2 * G 0 (x ^ 2) - 4 * x ^ 2 * G 1 (x ^ 2) = 4 * √π * π ^ 2 / x ^ 3 * G 1 ((π / x) ^ 2)
```

- `HeightDensityMax.density_dual` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightDensityMax.density_dual {x : ℝ} (hx : 0 < x) :
  heightDensity x = √π / π ^ 2 * ((π / x) ^ 3 * heightDensity (π / x))
```

- `HeightDensityMax.G_positive` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightDensityMax.G_positive (k : ℕ) {u : ℝ} (hu : 0 < u) : 0 < G k u
```

- `HeightDensityMax.G_grows` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightDensityMax.G_grows (k : ℕ) {u : ℝ} (hu : 0 < u) : G k u ≤ G (k + 1) u
```

- `HeightDensityMax.density_deriv` · line 146 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightDensityMax.density_deriv {x : ℝ} (hx : 0 < x) :
  HasDerivAt heightDensity (12 * x ^ 2 * G 2 (x ^ 2) - 4 * x ^ 4 * G 3 (x ^ 2) - 3 * G 1 (x ^ 2)) x
```

- `HeightDensityMax.weighted_deriv` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightDensityMax.weighted_deriv {x : ℝ} (hx : 0 < x) :
  HasDerivAt (fun t => t ^ 3 * heightDensity t)
    (x ^ 3 * (18 * x ^ 2 * G 2 (x ^ 2) - 4 * x ^ 4 * G 3 (x ^ 2) - 12 * G 1 (x ^ 2))) x
```

- `HeightDensityMax.tail_negative` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightDensityMax.tail_negative {x a c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : a ≤ 4 * x ^ 2) :
  a * x ^ 2 * G 2 (x ^ 2) - 4 * x ^ 4 * G 3 (x ^ 2) - c * G 1 (x ^ 2) < 0
```

- `HeightDensityMax.right_tail` · line 172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightDensityMax.right_tail : StrictAntiOn heightDensity (Set.Ici √3)
```

- `HeightDensityMax.dual_tail` · line 183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightDensityMax.dual_tail : StrictAntiOn (fun y => y ^ 3 * heightDensity y) (Set.Ici (π / √2))
```

- `HeightDensityMax.left_tail` · line 197 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HeightDensityMax.left_tail {x : ℝ} (hx : 0 < x) (hl : x < √2) : heightDensity x < heightDensity √2
```

- `OMA.solution` · line 209 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.solution : OMA.R_oeis_a259899_R2.H1
```

Submitted 2026-12-14T11:37:04Z · Git blob `d179c4c39b6391ab5a24a873fb9478f2a4a5bbe9`

### [`oeis-a259899.R2.H2.R1.lean`](reductions/oeis-a259899.R2.H2.R1.lean)

**verified.**

- `OMA.R_oeis_a259899_R2_H2_R1.mode_spec` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R2_H2_R1.mode_spec (n : ℕ) (hn : 1 ≤ n) :
  1 ≤ OMA.S_oeis_a259899.modalHeight n ∧
    OMA.S_oeis_a259899.modalHeight n ≤ n ∧
      ∀ (k : ℕ),
        1 ≤ k →
          k ≤ n →
            OMA.S_oeis_a259899.dyckHeightCount n k ≤
              OMA.S_oeis_a259899.dyckHeightCount n (OMA.S_oeis_a259899.modalHeight n)
```

- `OMA.R_oeis_a259899_R2_H2_R1.mode_strict` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R2_H2_R1.mode_strict (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
  (hkn : k < OMA.S_oeis_a259899.modalHeight n) :
  OMA.S_oeis_a259899.dyckHeightCount n k < OMA.S_oeis_a259899.dyckHeightCount n (OMA.S_oeis_a259899.modalHeight n)
```

- `OMA.R_oeis_a259899_R2_H2_R1.peak` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R2_H2_R1.peak (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
  (hl :
    ∀ (i : ℕ), 1 ≤ i → i < k → OMA.S_oeis_a259899.dyckHeightCount n i < OMA.S_oeis_a259899.dyckHeightCount n (i + 1))
  (hr :
    ∀ (i : ℕ), k ≤ i → i < n → OMA.S_oeis_a259899.dyckHeightCount n (i + 1) ≤ OMA.S_oeis_a259899.dyckHeightCount n i) :
  OMA.S_oeis_a259899.modalHeight n = k
```

- `OMA.R_oeis_a259899_R2_H2_R1.record_exists` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R2_H2_R1.record_exists (α : ℝ) (N : ℕ) (hn : 0 < N) :
  have err := fun i => |↑i * α - ↑(round (↑i * α))|;
  ∃ m, (0 < m ∧ ∀ (i : ℕ), 0 < i → i < m → err m < err i) ∧ m ≤ N ∧ err m ≤ 1 / (↑N + 1)
```

- `OMA.R_oeis_a259899_R2_H2_R1.class_forced` · line 117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R2_H2_R1.class_forced {α β : ℝ} {m X n : ℕ} (hx : 0 < X) (hm : m ≤ 3 * X)
  (he : |↑m * α - ↑(round (↑m * α))| ≤ 1 / (3 * ↑X + 1)) (hr : 0 < ↑X * α - ↑n - β)
  (hg : ↑X * (↑X * α - ↑n - β) < 0.11) : round (↑m * α) * ↑X - ↑m * ↑n = ⌊↑m * β + 2 / 3⌋
```

- `OMA.R_oeis_a259899_R2_H2_R1.from_extremes` · line 137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R2_H2_R1.from_extremes (P : ℕ → Prop) (δ c b : ℝ) (pos : ∀ (i : ℕ), P i → 0 < ↑i ^ 2 * δ + c)
  (small : ∀ (i : ℕ), P i → (3 * ↑i ^ 2 + 1) * |δ| ≤ 1)
  (ends : ∀ (i : ℕ), P i → ((∀ (j : ℕ), P j → i ≤ j) ∨ ∀ (j : ℕ), P j → j ≤ i) → b < ↑i ^ 2 * (↑i ^ 2 * δ + c)) (L : ℕ)
  (hL : P L) : b < ↑L ^ 2 * (↑L ^ 2 * δ + c)
```

- `OMA.R_oeis_a259899_R2_H2_R1.separation` · line 172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R2_H2_R1.separation (α β : ℝ)
  (test :
    have err := fun i => |↑i * α - ↑(round (↑i * α))|;
    ∀ (m : ℕ),
      0 < m →
        (∀ (i : ℕ), 0 < i → i < m → err m < err i) →
          have p := round (↑m * α);
          have d := ⌊↑m * β + 2 / 3⌋;
          have E := fun L => ↑L ^ 2 * (↑m * α - ↑p) + (↑d - ↑m * β);
          have P := fun L => 3 ≤ L ∧ m ≤ 3 * L ^ 2 ∧ (3 * ↑L ^ 2 + 1) * err m ≤ 1 ∧ p * ↑L ^ 2 ≡ d [ZMOD ↑m] ∧ 0 < E L;
          ∀ (L : ℕ), P L → ((∀ (i : ℕ), P i → L ≤ i) ∨ ∀ (i : ℕ), P i → i ≤ L) → ↑m / 10 < ↑L ^ 2 * E L)
  (L n : ℕ) (hL : 3 ≤ L) (hr : 0 < ↑L ^ 2 * α - ↑n - β) : 1 / 10 < ↑L ^ 2 * (↑L ^ 2 * α - ↑n - β)
```

- `OMA.R_oeis_a259899_R2_H2_R1.row_formula` · line 222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R2_H2_R1.row_formula {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4)
  (gap : ∀ (L n : ℕ), 3 ≤ L → 0 < ↑L ^ 2 * (1 / s) - ↑n - q / s → 1 / 10 < ↑L ^ 2 * (↑L ^ 2 * (1 / s) - ↑n - q / s))
  (counts :
    ∀ (n h : ℕ),
      1 ≤ h →
        h < n →
          have X := (↑h + 2) ^ 2;
          (X ≤ s * ↑n + q → OMA.S_oeis_a259899.dyckHeightCount n h < OMA.S_oeis_a259899.dyckHeightCount n (h + 1)) ∧
            (s / 10 < X * (X - s * ↑n - q) →
              OMA.S_oeis_a259899.dyckHeightCount n (h + 1) ≤ OMA.S_oeis_a259899.dyckHeightCount n h))
  (n : ℕ) (hn : 1 ≤ n) : 0 ≤ s * ↑n + q ∧ ↑(OMA.S_oeis_a259899.modalHeight n) = ⌊√(s * ↑n + q) - 1⌋
```

- `OMA.R_oeis_a259899_R2_H2_R1.main` · line 264 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a259899_R2_H2_R1.main :
  OMA.R_oeis_a259899_R2_H2_R1.H1 → OMA.R_oeis_a259899_R2_H2_R1.H2 → OMA.R_oeis_a259899_R2.H2
```

## [Pull request 297796](https://github.com/lefttosolve2/open-math-agents/pull/297796)

Submitted 2026-12-15T10:56:57Z · Git blob `2a878e5469fae742fc8b0c06431c2a2b6b1d7e03`

### [`Dickson.infinite_sexy_primes.R1.H1.lean`](proofs/Dickson.infinite_sexy_primes.R1.H1.lean)

**verified.**

- `TwinLinear.stage_cont` · line 27 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.stage_cont (n : ℕ) (b : Bool) : Continuous (TwinLinear.stage n b)
```

- `TwinLinear.stage_stable` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.stage_stable (b : Bool) {m n : ℕ} (hm : m ≤ n) {t : ℝ} (ht : t ≤ ↑m + 2) :
  TwinLinear.stage n b t = TwinLinear.stage m b t
```

- `TwinLinear.top_stage` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.top_stage (b : Bool) {s : ℝ} {n : ℕ} (hs : s ≤ ↑n + 2) : TwinLinear.topNum b s = TwinLinear.stage n b s
```

- `TwinLinear.top_cont` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.top_cont (b : Bool) : Continuous (TwinLinear.topNum b)
```

- `TwinLinear.profile_cont` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.profile_cont (b : Bool) : Continuous (TwinLinear.profile b)
```

- `TwinLinear.delay` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.delay (b : Bool) (s : ℝ) :
  TwinLinear.topNum b s = TwinLinear.start b + ∫ (v : ℝ) in 1..max 1 (s - 1), TwinLinear.profile (!b) v
```

- `TwinLinear.top_begin` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.top_begin (b : Bool) {x : ℝ} (hx : x ≤ 2) : TwinLinear.topNum b x = TwinLinear.start b
```

- `TwinLinear.top_profile` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.top_profile (b : Bool) {x : ℝ} (hx : 1 ≤ x) : TwinLinear.topNum b x = x * TwinLinear.profile b x
```

- `TwinLinear.primitive_deriv` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
  HasDerivAt (fun s => ∫ (t : ℝ) in 1..s, f t) (f x) x
```

- `TwinLinear.top_deriv` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.top_deriv (b : Bool) {s : ℝ} (hs : 2 < s) :
  HasDerivAt (TwinLinear.topNum b) (TwinLinear.profile (!b) (s - 1)) s
```

- `TwinLinear.diff_cont` · line 120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.diff_cont : Continuous TwinLinear.diff
```

- `TwinLinear.diff_begin` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.diff_begin {s : ℝ} (h : s ≤ 2) : TwinLinear.diff s = 1
```

- `TwinLinear.diff_deriv` · line 125 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.diff_deriv {s : ℝ} (hs : 2 < s) : HasDerivAt TwinLinear.diff (-TwinLinear.diff (s - 1) / (s - 1)) s
```

- `TwinLinear.invariant_cont` · line 135 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.invariant_cont : Continuous TwinLinear.invariant
```

- `TwinLinear.invariant_deriv` · line 141 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.invariant_deriv {s : ℝ} (hs : 2 < s) : HasDerivAt TwinLinear.invariant 0 s
```

- `TwinLinear.invariant_two` · line 149 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.invariant_two : TwinLinear.invariant 2 = 0
```

- `TwinLinear.invariant_zero` · line 164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.invariant_zero {s : ℝ} (hs : 2 ≤ s) : TwinLinear.invariant s = 0
```

- `TwinLinear.averaging` · line 172 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.averaging {s : ℝ} (hs : 2 ≤ s) : (s - 1) * TwinLinear.diff s = ∫ (t : ℝ) in s - 1..s, TwinLinear.diff t
```

- `TwinLinear.diff_nonneg` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.diff_nonneg (s : ℝ) : 0 ≤ TwinLinear.diff s
```

- `TwinLinear.profile_le` · line 199 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.profile_le (s : ℝ) : TwinLinear.profile false s ≤ TwinLinear.profile true s
```

- `TwinLinear.increment` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.increment (b : Bool) {s t : ℝ} (hs : 2 ≤ s) :
  2 ≤ t → TwinLinear.topNum b t - TwinLinear.topNum b s = ∫ (v : ℝ) in s - 1..t - 1, TwinLinear.profile (!b) v
```

- `TwinLinear.upper_inc` · line 219 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.upper_inc {s t C : ℝ} (hs : 2 ≤ s) (ht : s ≤ t)
  (h : ∀ u ∈ Set.Icc (s - 1) (t - 1), TwinLinear.profile false u ≤ C) :
  TwinLinear.topNum true t - TwinLinear.topNum true s ≤ (t - s) * C
```

- `TwinLinear.lower_inc` · line 228 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.lower_inc {s t C : ℝ} (hs : 2 ≤ s) (ht : s ≤ t)
  (h : ∀ u ∈ Set.Icc (s - 1) (t - 1), C ≤ TwinLinear.profile true u) :
  (t - s) * C ≤ TwinLinear.topNum false t - TwinLinear.topNum false s
```

- `TwinLinear.ordered.trans` · line 239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.ordered.trans {s t u : ℝ} (hs : TwinLinear.ordered s t) (ht : TwinLinear.ordered t u) :
  TwinLinear.ordered s u
```

- `TwinLinear.ordered_first` · line 242 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.ordered_first {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (ht : t ≤ 2) : TwinLinear.ordered s t
```

- `TwinLinear.ordered_single` · line 247 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.ordered_single {s t : ℝ} (hs : 2 ≤ s) (ht : s ≤ t)
  (h : ∀ u ∈ Set.Icc (s - 1) (t - 1), TwinLinear.ordered u s) : TwinLinear.ordered s t
```

- `TwinLinear.ordered_interval` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.ordered_interval (n : ℕ) {s t : ℝ} : 1 ≤ s → s ≤ t → t ≤ ↑n + 2 → TwinLinear.ordered s t
```

- `TwinLinear.profile_order` · line 284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.profile_order {s t : ℝ} (hs : 1 ≤ s) (ht : s ≤ t) : TwinLinear.ordered s t
```

- `TwinLinear.flat` · line 294 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.flat {s : ℝ} (hs : s ≤ 3) : TwinLinear.topNum true s = 1
```

- `TwinLinear.rise` · line 305 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.rise {s : ℝ} (hs : 2 ≤ s) (ht : s ≤ 3) : (s - 2) / 2 ≤ TwinLinear.topNum false s
```

- `TwinLinear.prof_nn` · line 314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.prof_nn {s : ℝ} (hs : 1 ≤ s) : 0 ≤ TwinLinear.profile false s
```

- `TwinLinear.upper_slope` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.upper_slope {s t : ℝ} (hst : s ≤ t) (ht : 3 < t) :
  TwinLinear.topNum true t - TwinLinear.topNum true s ≤ (t - s) * TwinLinear.profile false (t - 1)
```

- `TwinLinear.lower_slope` · line 330 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.lower_slope {s t : ℝ} (hst : s ≤ t) (hs : 2 ≤ s) :
  (t - s) * TwinLinear.profile true (t - 1) ≤ TwinLinear.topNum false t - TwinLinear.topNum false s
```

- `TwinLinear.norm_upper` · line 336 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.norm_upper {s : ℝ} (hs : 1 ≤ s) : TwinLinear.normC ≤ TwinLinear.profile true s
```

- `TwinLinear.norm_lower` · line 343 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.norm_lower {s : ℝ} (hs : 1 ≤ s) : TwinLinear.profile false s ≤ TwinLinear.normC
```

- `TwinLinear.norm_bounds` · line 350 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.norm_bounds : 1 / 6 ≤ TwinLinear.normC ∧ TwinLinear.normC ≤ 1 / 3
```

- `TwinLinear.norm_pos` · line 359 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.norm_pos : 0 < TwinLinear.normC
```

- `TwinLinear.normal` · line 361 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.normal {s : ℝ} (hs : 0 ≤ s) :
  TwinLinear.topNum false s ≤ TwinLinear.normC * s ∧ TwinLinear.normC * s ≤ TwinLinear.topNum true s
```

- `TwinLinear.Coherent.nn` · line 383 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.Coherent.nn {F : TwinLinear.Event} (self : TwinLinear.Coherent F) (A P : Finset ℕ) : 0 ≤ F A P
```

- `TwinLinear.Coherent.split` · line 384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.Coherent.split {F : TwinLinear.Event} (self : TwinLinear.Coherent F) (A : Finset ℕ) (p : ℕ) (P : Finset ℕ) :
  F A (insert p P) = F A P - F (insert p A) P
```

- `TwinLinear.level_pos` · line 405 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.level_pos {g : ℕ → ℝ} {P : Finset ℕ} (h : TwinLinear.rates g P) : 0 < TwinLinear.level g P
```

- `TwinLinear.rates.strip` · line 408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.rates.strip {g : ℕ → ℝ} {P : Finset ℕ} {p : ℕ} (h : TwinLinear.rates g (insert p P)) : TwinLinear.rates g P
```

- `TwinLinear.rates.at_top` · line 411 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.rates.at_top {g : ℕ → ℝ} {P : Finset ℕ} {p : ℕ} (h : TwinLinear.rates g (insert p P)) : 0 ≤ g p ∧ g p < 1
```

- `TwinLinear.top_out` · line 414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.top_out {P : Finset ℕ} {p : ℕ} (hp : ∀ q ∈ P, q < p) : p ∉ P
```

- `TwinLinear.level_step` · line 416 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.level_step {g : ℕ → ℝ} {P : Finset ℕ} {p : ℕ} (hp : ∀ q ∈ P, q < p) (L : ℝ) :
  L / TwinLinear.level g (insert p P) = (1 - g p) * (L / TwinLinear.level g P)
```

- `TwinLinear.bill_step` · line 421 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.bill_step {g : ℕ → ℝ} {P J : Finset ℕ} {p : ℕ} (hp : ∀ q ∈ P, q < p) (hj : J ⊆ P) :
  TwinLinear.bill g (insert p P) J = TwinLinear.bill g P J
```

- `TwinLinear.bill_with` · line 427 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.bill_with {g : ℕ → ℝ} {P J : Finset ℕ} {p : ℕ} (hp : ∀ q ∈ P, q < p) (hj : J ⊆ P) :
  TwinLinear.bill g (insert p P) (insert p J) = TwinLinear.level g P + TwinLinear.bill g P J
```

- `TwinLinear.toll_nn` · line 443 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.toll_nn (F : TwinLinear.Event) (A : Finset ℕ) (g : ℕ → ℝ) (P : Finset ℕ) (X L : ℝ) :
  0 ≤ TwinLinear.toll F A g P X L
```

- `TwinLinear.toll_step` · line 446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.toll_step {P : Finset ℕ} {p : ℕ} (F : TwinLinear.Event) (A : Finset ℕ) (g : ℕ → ℝ) (hp : ∀ q ∈ P, q < p)
  (X L : ℝ) :
  TwinLinear.toll F A g (insert p P) X L =
    TwinLinear.toll F A g P X L + TwinLinear.toll F (insert p A) g P (X * g p) (L - TwinLinear.level g P)
```

- `TwinLinear.toll_empty` · line 459 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.toll_empty (F : TwinLinear.Event) (A : Finset ℕ) (g : ℕ → ℝ) {L : ℝ} (hl : 0 ≤ L) (X : ℝ) :
  TwinLinear.toll F A g ∅ X L = |F A ∅ - X|
```

- `TwinLinear.benchmark_empty` · line 464 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.benchmark_empty (g : ℕ → ℝ) {L X : ℝ} (hL : 0 < L) (hX : 0 ≤ X) :
  TwinLinear.benchmark g ∅ X L false ≤ X ∧ X ≤ TwinLinear.benchmark g ∅ X L true
```

- `TwinLinear.ratio_step` · line 482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.ratio_step {g : ℕ → ℝ} {P : Finset ℕ} {p : ℕ} {L : ℝ} (hp : ∀ q ∈ P, q < p)
  (h : TwinLinear.rates g (insert p P)) (hL : 0 < L) : L / TwinLinear.level g (insert p P) ≤ L / TwinLinear.level g P
```

- `TwinLinear.cost_pos` · line 488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.cost_pos {g : ℕ → ℝ} {P : Finset ℕ} {L : ℝ} (h : TwinLinear.rates g P) (hL : 2 ≤ L / TwinLinear.level g P) :
  0 < L - TwinLinear.level g P
```

- `TwinLinear.charge_eq` · line 493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.charge_eq {g : ℕ → ℝ} {P : Finset ℕ} {p : ℕ} {L : ℝ} (hp : ∀ q ∈ P, q < p)
  (h : TwinLinear.rates g (insert p P)) (X : ℝ) (hL : 2 ≤ L / TwinLinear.level g P) (b : Bool) :
  TwinLinear.benchmark g P (X * g p) (L - TwinLinear.level g P) b =
    X / (TwinLinear.normC * L) *
      ((L / TwinLinear.level g P - L / TwinLinear.level g (insert p P)) *
        TwinLinear.profile b (L / TwinLinear.level g P - 1))
```

- `TwinLinear.upper_move` · line 508 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.upper_move {g : ℕ → ℝ} {P : Finset ℕ} {p : ℕ} {X L : ℝ} (hp : ∀ q ∈ P, q < p)
  (h : TwinLinear.rates g (insert p P)) (hX : 0 ≤ X) (hL : 0 < L) (hs : 3 < L / TwinLinear.level g P) :
  TwinLinear.benchmark g P X L true - TwinLinear.benchmark g P (X * g p) (L - TwinLinear.level g P) false ≤
    TwinLinear.benchmark g (insert p P) X L true
```

- `TwinLinear.lower_move` · line 517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.lower_move {g : ℕ → ℝ} {P : Finset ℕ} {p : ℕ} {X L : ℝ} (hp : ∀ q ∈ P, q < p)
  (h : TwinLinear.rates g (insert p P)) (hX : 0 ≤ X) (hL : 0 < L) (hs : 2 ≤ L / TwinLinear.level g (insert p P)) :
  TwinLinear.benchmark g (insert p P) X L false ≤
    TwinLinear.benchmark g P X L false - TwinLinear.benchmark g P (X * g p) (L - TwinLinear.level g P) true
```

- `TwinLinear.finite_sieve` · line 538 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.finite_sieve {F : TwinLinear.Event} (hf : TwinLinear.Coherent F) (A : Finset ℕ) {g : ℕ → ℝ} {P : Finset ℕ}
  (hr : TwinLinear.rates g P) {X L : ℝ} (hX : 0 ≤ X) (hL : 0 < L) : TwinLinear.Estimate F A g P X L
```

- `TwinLinear.weighted_coherent` · line 585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.weighted_coherent.{u_1} {ι : Type u_1} (S : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
  (hit : ℕ → ι → Prop) : TwinLinear.Coherent (TwinLinear.weighted S w hit)
```

- `ShiftedPrimeBrun.log_factorial_eq_sum` · line 609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedPrimeBrun.log_factorial_eq_sum (n : ℕ) : Real.log ↑n.factorial = ∑ i ∈ Finset.Ioc 0 n, Real.log ↑i
```

- `ShiftedPrimeBrun.log_factorial_eq_vonMangoldt_sum` · line 618 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedPrimeBrun.log_factorial_eq_vonMangoldt_sum (n : ℕ) :
  Real.log ↑n.factorial = ∑ d ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt d * ↑(n / d)
```

- `ShiftedPrimeBrun.mangoldtSum_bounds` · line 643 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedPrimeBrun.mangoldtSum_bounds {n : ℕ} (hn : 0 < n) :
  Real.log ↑n - 1 ≤ ShiftedPrimeBrun.mangoldtSum n ∧ ShiftedPrimeBrun.mangoldtSum n ≤ Real.log ↑n + 7
```

- `ShiftedPrimeBrun.modulus_factors` · line 684 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedPrimeBrun.modulus_factors {t : Finset ℕ} (ht : ∀ p ∈ t, Nat.Prime p) :
  (ShiftedPrimeBrun.modulus t).primeFactors = t
```

- `ShiftedPrimeBrun.modulus_squarefree` · line 688 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedPrimeBrun.modulus_squarefree {t : Finset ℕ} (ht : ∀ p ∈ t, Nat.Prime p) : Squarefree (ShiftedPrimeBrun.modulus t)
```

- `ShiftedPrimeBrun.modulus_odd` · line 696 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedPrimeBrun.modulus_odd {t : Finset ℕ} (ht : ∀ p ∈ t, Nat.Prime p ∧ 2 < p) : Odd (ShiftedPrimeBrun.modulus t)
```

- `ShiftedPrimeBrun.modulus_dvd_iff` · line 707 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedPrimeBrun.modulus_dvd_iff {t : Finset ℕ} (ht : ∀ p ∈ t, Nat.Prime p) {m : ℕ} (hm : m ≠ 0) :
  ShiftedPrimeBrun.modulus t ∣ m ↔ ∀ p ∈ t, p ∣ m
```

- `ShiftedPrimeBrun.modulus_totient` · line 716 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedPrimeBrun.modulus_totient {t : Finset ℕ} (ht : ∀ p ∈ t, Nat.Prime p) :
  ∏ p ∈ t, ShiftedPrimeBrun.frequency p = 1 / ↑(ShiftedPrimeBrun.modulus t).totient
```

- `ShiftedPrimeBrun.modulus_log` · line 729 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftedPrimeBrun.modulus_log {t : Finset ℕ} (ht : ∀ p ∈ t, Nat.Prime p) :
  Real.log ↑(ShiftedPrimeBrun.modulus t) = ∑ p ∈ t, Real.log ↑p
```

- `OAI.LargePrimeGaps.Ja7` · line 769 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Ja7 (k n : ℕ) : OAI.LargePrimeGaps.Ww (k + 1) n = ∑ d ∈ n.divisors, OAI.LargePrimeGaps.Ww k d
```

- `OAI.LargePrimeGaps.Jbu` · line 773 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jbu (f : ℕ → ℝ) (hf : ∀ (n : ℕ), 0 ≤ f n) (Q : ℕ) :
  ∑ q ∈ Finset.Icc 1 Q, (∑ d ∈ q.divisors, f d) / ↑q ≤ (∑ d ∈ Finset.Icc 1 Q, f d / ↑d) * ↑(harmonic Q)
```

- `OAI.LargePrimeGaps.XZ` · line 825 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.XZ (k Q : ℕ) : ∑ q ∈ Finset.Icc 1 Q, ↑(OAI.LargePrimeGaps.Ww k q) / ↑q ≤ ↑(harmonic Q) ^ k
```

- `OAI.LargePrimeGaps.Ja6` · line 855 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Ja6 (X : ℕ) {q c : ℕ} (hc : c < q) (hcop : c.Coprime q) :
  |OAI.LargePrimeGaps.Zd (⇑ArithmeticFunction.vonMangoldt) X q c - ↑X / ↑q.totient| ≤ ↑(OAI.LargePrimeGaps.Jr (↑X) q)
```

- `OAI.LargePrimeGaps.U1` · line 870 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.U1 {Q X : ℕ} (hQX : Q ≤ X) (hL : 1 ≤ Real.log ↑X) : ↑(harmonic Q) ≤ 2 * Real.log ↑X
```

- `OAI.LargePrimeGaps.Qj` · line 888 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Qj (x : ℝ) {q c : ℕ} (hq : 0 < q) (hc : c < q) (hcop : c.Coprime q) :
  ∑ χ, χ (↑c)⁻¹ * OAI.LargePrimeGaps.Zf x χ =
    ↑q.totient * ↑(OAI.LargePrimeGaps.Zd ⇑ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c)
```

- `OAI.LargePrimeGaps.QN` · line 907 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.QN (x : ℝ) {q c : ℕ} (hq : 0 < q) (hc : c < q) (hcop : c.Coprime q) :
  ∑ χ, χ (↑c)⁻¹ * OAI.LargePrimeGaps.Jh x χ =
    ↑q.totient * ↑(OAI.LargePrimeGaps.Zd ⇑ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c - x / ↑q.totient)
```

- `OAI.LargePrimeGaps.Ux` · line 925 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Ux (x : ℝ) {q c : ℕ} (hq : 0 < q) (hc : c < q) (hcop : c.Coprime q) :
  |OAI.LargePrimeGaps.Zd ⇑ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c - x / ↑q.totient| ≤
    (∑ χ, ‖OAI.LargePrimeGaps.Jh x χ‖) / ↑q.totient
```

- `OAI.LargePrimeGaps.Jai` · line 946 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jai (x : ℝ) (q : ℕ) : 0 ≤ OAI.LargePrimeGaps.Yl x q
```

- `OAI.LargePrimeGaps.Uw` · line 950 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Uw (x : ℝ) {q : ℕ} (hq : 0 < q) : ↑(OAI.LargePrimeGaps.Jr x q) ≤ OAI.LargePrimeGaps.Yl x q
```

- `OAI.LargePrimeGaps.UN` · line 960 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.UN (X : ℕ) {q : ℕ} (hq : 0 < q) :
  ∑ n ∈ Finset.Ioc 0 X with ¬n.Coprime q, ArithmeticFunction.vonMangoldt n ≤ ↑(Nat.log 2 X) * Real.log ↑q
```

- `OAI.LargePrimeGaps.JaA` · line 997 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JaA {q : ℕ} (hq : 0 < q) (χ : Ja q) : DirichletCharacter.primitiveCharacter χ = 1 ↔ χ = 1
```

- `OAI.LargePrimeGaps.Ve` · line 1006 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Ve (x : ℝ) {q : ℕ} (hq : 0 < q) (χ : Ja q) :
  ‖OAI.LargePrimeGaps.Zf x χ - OAI.LargePrimeGaps.Zf x (DirichletCharacter.primitiveCharacter χ)‖ ≤
    ↑(Nat.log 2 ⌊x⌋₊) * Real.log ↑q
```

- `OAI.LargePrimeGaps.Vo` · line 1035 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Vo (x : ℝ) {q : ℕ} (hq : 0 < q) (χ : Ja q) :
  ‖OAI.LargePrimeGaps.Jh x χ - OAI.LargePrimeGaps.Jh x (DirichletCharacter.primitiveCharacter χ)‖ ≤
    ↑(Nat.log 2 ⌊x⌋₊) * Real.log ↑q
```

- `OAI.LargePrimeGaps.Xj` · line 1046 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Xj (x : ℝ) {q : ℕ} (hq : 0 < q) (χ : Ja q) :
  ‖OAI.LargePrimeGaps.Jh x χ‖ ≤
    ‖OAI.LargePrimeGaps.Jh x (DirichletCharacter.primitiveCharacter χ)‖ + ↑(Nat.log 2 ⌊x⌋₊) * Real.log ↑q
```

- `OAI.LargePrimeGaps.VM` · line 1055 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.VM (x : ℝ) {q : ℕ} (hq : 0 < q) :
  OAI.LargePrimeGaps.Yl x q ≤
    (∑ χ, ‖OAI.LargePrimeGaps.Jh x (DirichletCharacter.primitiveCharacter χ)‖) / ↑q.totient +
      ↑(Nat.log 2 ⌊x⌋₊) * Real.log ↑q
```

- `OAI.LargePrimeGaps.Vp` · line 1079 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Vp (x : ℝ) (d : ℕ) : 0 ≤ OAI.LargePrimeGaps.Jx x d
```

- `OAI.LargePrimeGaps.JaG` · line 1084 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JaG (x : ℝ) {q : ℕ} (hq : 0 < q) :
  ∑ χ, ‖OAI.LargePrimeGaps.Jh x (DirichletCharacter.primitiveCharacter χ)‖ ≤ ∑ d ∈ q.divisors, OAI.LargePrimeGaps.Jx x d
```

- `OAI.LargePrimeGaps.QL` · line 1111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.QL (x : ℝ) {q : ℕ} (hq : 0 < q) :
  ↑(OAI.LargePrimeGaps.Jr x q) ≤
    (∑ d ∈ q.divisors, OAI.LargePrimeGaps.Jx x d) / ↑q.totient + ↑(Nat.log 2 ⌊x⌋₊) * Real.log ↑q
```

- `OAI.LargePrimeGaps.QF` · line 1118 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.QF (q : ℕ) : q ≤ q.divisors.card * q.totient
```

- `OAI.LargePrimeGaps.Jci` · line 1128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jci (q : ℕ) : OAI.LargePrimeGaps.Ww 2 q = q.divisors.card
```

- `OAI.LargePrimeGaps.Qr` · line 1138 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Qr (Q : ℕ) : ∑ q ∈ Finset.Icc 1 Q, 1 / ↑q.totient ≤ ↑(harmonic Q) ^ 2
```

- `OAI.LargePrimeGaps.X5` · line 1148 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.X5 (f : ℕ → ℝ) (hf : ∀ (n : ℕ), 0 ≤ f n) (Q : ℕ) :
  ∑ q ∈ Finset.Icc 1 Q, (∑ d ∈ q.divisors, f d) / ↑q.totient ≤
    (∑ d ∈ Finset.Icc 1 Q, f d / ↑d.totient) * ↑(harmonic Q) ^ 2
```

- `OAI.LargePrimeGaps.V9` · line 1210 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.V9 (x : ℝ) (Q : ℕ) :
  ∑ q ∈ Finset.Icc 1 Q, ↑(OAI.LargePrimeGaps.Jr x q) ≤
    (∑ d ∈ Finset.Icc 1 Q, OAI.LargePrimeGaps.Jx x d / ↑d.totient) * ↑(harmonic Q) ^ 2 +
      ↑Q * ↑(Nat.log 2 ⌊x⌋₊) * Real.log ↑Q
```

- `OAI.LargePrimeGaps.ZI` · line 1234 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.ZI (T n : ℕ) (f : ArithmeticFunction ℝ) : (OAI.LargePrimeGaps.Jc T f) n = if n ≤ T then f n else 0
```

- `OAI.LargePrimeGaps.Jbo` · line 1237 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jbo (U V : ℕ) :
  ArithmeticFunction.vonMangoldt =
    OAI.LargePrimeGaps.Jc U ArithmeticFunction.vonMangoldt +
          OAI.LargePrimeGaps.Jc V ↑ArithmeticFunction.moebius * ArithmeticFunction.log -
        OAI.LargePrimeGaps.Jc V ↑ArithmeticFunction.moebius * OAI.LargePrimeGaps.Jc U ArithmeticFunction.vonMangoldt *
          ↑ArithmeticFunction.zeta +
      (↑ArithmeticFunction.moebius - OAI.LargePrimeGaps.Jc V ↑ArithmeticFunction.moebius) *
          (ArithmeticFunction.vonMangoldt - OAI.LargePrimeGaps.Jc U ArithmeticFunction.vonMangoldt) *
        ↑ArithmeticFunction.zeta
```

- `OAI.LargePrimeGaps.Yz` · line 1256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Yz (U n : ℕ) :
  (OAI.LargePrimeGaps.Jg U) n = ∑ d ∈ n.divisors, if U < d then ArithmeticFunction.vonMangoldt d else 0
```

- `OAI.LargePrimeGaps.Qa` · line 1267 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Qa (U n : ℕ) : 0 ≤ (OAI.LargePrimeGaps.Jg U) n
```

- `OAI.LargePrimeGaps.Qb` · line 1272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Qb (U n : ℕ) : (OAI.LargePrimeGaps.Jg U) n ≤ Real.log ↑n
```

- `OAI.LargePrimeGaps.VC` · line 1281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.VC {U n : ℕ} (hn : n ≤ U) : (OAI.LargePrimeGaps.Jg U) n = 0
```

- `OAI.LargePrimeGaps.Qp` · line 1291 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Qp.{u_1} {ι : Type u_1} (s : Finset ι) (a : ι → ℝ) (w : ι → ι → ℝ) (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j)
  (hs : ∀ i ∈ s, ∀ j ∈ s, w i j = w j i) : ∑ i ∈ s, ∑ j ∈ s, a i * a j * w i j ≤ ∑ i ∈ s, a i ^ 2 * ∑ j ∈ s, w i j
```

- `OAI.LargePrimeGaps.Wl` · line 1318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Wl.{u_1, u_2} {ι : Type u_1} {E : Type u_2} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (s : Finset ι) (v : ι → E) (c : ι → ℂ) :
  ‖∑ i ∈ s, c i • v i‖ ^ 2 ≤ ∑ i ∈ s, ‖c i‖ ^ 2 * ∑ j ∈ s, ‖inner ℂ (v i) (v j)‖
```

- `OAI.LargePrimeGaps.Jbz` · line 1344 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jbz.{u_1, u_2} {ι : Type u_1} {E : Type u_2} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (s : Finset ι) (v : ι → E) {B : ℝ} (hB : 0 ≤ B) (hrows : ∀ i ∈ s, ∑ j ∈ s, ‖inner ℂ (v i) (v j)‖ ≤ B) (x : E) :
  ∑ i ∈ s, ‖inner ℂ (v i) x‖ ^ 2 ≤ B * ‖x‖ ^ 2
```

- `OAI.LargePrimeGaps.Jcr` · line 1381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jcr : OAI.LargePrimeGaps.JI 0 = 1
```

- `OAI.LargePrimeGaps.Jcq` · line 1383 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jcq (x : ℝ) : ‖OAI.LargePrimeGaps.JI x‖ = 1
```

- `OAI.LargePrimeGaps.JbY` · line 1385 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JbY (x y : ℝ) : OAI.LargePrimeGaps.JI (x + y) = OAI.LargePrimeGaps.JI x * OAI.LargePrimeGaps.JI y
```

- `OAI.LargePrimeGaps.JbO` · line 1392 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JbO (x : ℝ) : (starRingEnd ℂ) (OAI.LargePrimeGaps.JI x) = OAI.LargePrimeGaps.JI (-x)
```

- `OAI.LargePrimeGaps.Jap` · line 1400 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jap (n : ℕ) (x : ℝ) : OAI.LargePrimeGaps.JI (↑n * x) = OAI.LargePrimeGaps.JI x ^ n
```

- `OAI.LargePrimeGaps.JaK` · line 1407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JaK {x : ℝ} (hx : |x| ≤ 1 / 2) : 4 * |x| ≤ ‖OAI.LargePrimeGaps.JI x - 1‖
```

- `OAI.LargePrimeGaps.XS` · line 1422 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.XS (N : ℕ) {x : ℝ} (hx : |x| ≤ 1 / 2) (hx0 : x ≠ 0) :
  ‖∑ n ∈ Finset.range N, OAI.LargePrimeGaps.JI (↑n * x)‖ ≤ 1 / (2 * |x|)
```

- `OAI.LargePrimeGaps.Jbc` · line 1439 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jbc.{u_1} {ι : Type u_1} (s : Finset ι) (t : ι → ℝ) (D : ℕ) (ht : ∀ i ∈ s, 1 ≤ t i ∧ t i ≤ ↑D)
  (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |t i - t j|) : ∑ i ∈ s, 1 / t i ≤ ↑(harmonic D)
```

- `OAI.LargePrimeGaps.Qw` · line 1473 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Qw.{u_1} {ι : Type u_1} (s : Finset ι) (t : ι → ℝ) {D : ℕ} (hD : 0 < D)
  (ht : ∀ i ∈ s, 1 / ↑D ≤ t i ∧ t i ≤ 1) (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 / ↑D ≤ |t i - t j|) :
  ∑ i ∈ s, 1 / t i ≤ ↑D * ↑(harmonic D)
```

- `OAI.LargePrimeGaps.Jcp` · line 1496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jcp (m : ℤ) : OAI.LargePrimeGaps.JI ↑m = 1
```

- `OAI.LargePrimeGaps.Jb7` · line 1503 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jb7 (x : ℝ) (m : ℤ) : OAI.LargePrimeGaps.JI (x - ↑m) = OAI.LargePrimeGaps.JI x
```

- `OAI.LargePrimeGaps.U6` · line 1510 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.U6 (x : ℝ) : |OAI.LargePrimeGaps.Yr x| ≤ 1 / 2
```

- `OAI.LargePrimeGaps.JbV` · line 1516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JbV (x : ℝ) : OAI.LargePrimeGaps.JI (OAI.LargePrimeGaps.Yr x) = OAI.LargePrimeGaps.JI x
```

- `OAI.LargePrimeGaps.QJ` · line 1518 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.QJ (N : ℕ) (x : ℝ) :
  ∑ n ∈ Finset.range N, OAI.LargePrimeGaps.JI (↑n * OAI.LargePrimeGaps.Yr x) =
    ∑ n ∈ Finset.range N, OAI.LargePrimeGaps.JI (↑n * x)
```

- `OAI.LargePrimeGaps.VN` · line 1523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.VN.{u_1} {ι : Type u_1} (s : Finset ι) (θ : ι → ℝ) {D : ℕ}
  (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ (m : ℤ), 1 / ↑D ≤ |θ i - θ j - ↑m|) (a : ℝ) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
  (hij : i ≠ j) : 1 / ↑D ≤ |OAI.LargePrimeGaps.Yr (θ i - a) - OAI.LargePrimeGaps.Yr (θ j - a)|
```

- `OAI.LargePrimeGaps.YI` · line 1533 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.YI.{u_1} {ι : Type u_1} (s : Finset ι) (θ : ι → ℝ) {D : ℕ} (hD : 0 < D)
  (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ (m : ℤ), 1 / ↑D ≤ |θ i - θ j - ↑m|) (N : ℕ) {i : ι} (hi : i ∈ s) :
  ∑ j ∈ s, ‖∑ n ∈ Finset.range N, OAI.LargePrimeGaps.JI (↑n * (θ j - θ i))‖ ≤ ↑N + ↑D * ↑(harmonic D)
```

- `OAI.LargePrimeGaps.Qf` · line 1597 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Qf (N : ℕ) (θ η : ℝ) :
  inner ℂ (OAI.LargePrimeGaps.Zo N θ) (OAI.LargePrimeGaps.Zo N η) =
    ∑ n ∈ Finset.range N, OAI.LargePrimeGaps.JI (↑n * (θ - η))
```

- `OAI.LargePrimeGaps.WZ` · line 1609 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.WZ (N : ℕ) (θ : ℝ) (a : Fin N → ℂ) :
  inner ℂ (OAI.LargePrimeGaps.Zo N θ) (WithLp.toLp 2 a) = ∑ n, a n * OAI.LargePrimeGaps.JI (↑↑n * θ)
```

- `OAI.LargePrimeGaps.Jal` · line 1619 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jal.{u_1} {ι : Type u_1} (s : Finset ι) (θ : ι → ℝ) {D : ℕ} (hD : 0 < D)
  (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ (m : ℤ), 1 / ↑D ≤ |θ i - θ j - ↑m|) (N : ℕ) (a : Fin N → ℂ) :
  ∑ i ∈ s, ‖∑ n, a n * OAI.LargePrimeGaps.JI (↑↑n * θ i)‖ ^ 2 ≤ (↑N + ↑D * ↑(harmonic D)) * ∑ n, ‖a n‖ ^ 2
```

- `OAI.LargePrimeGaps.Jb4` · line 1652 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jb4 (r : ℚ) (hr : r ≠ 0) : 1 / ↑r.den ≤ |↑r|
```

- `OAI.LargePrimeGaps.VG` · line 1658 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.VG {r t : ℚ} {Q : ℕ} (hr : 0 ≤ r ∧ r < 1) (ht : 0 ≤ t ∧ t < 1) (hrt : r ≠ t) (hrQ : r.den ≤ Q)
  (htQ : t.den ≤ Q) (m : ℤ) : 1 / ↑(Q ^ 2) ≤ |↑r - ↑t - ↑m|
```

- `OAI.LargePrimeGaps.VH` · line 1684 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.VH (s : Finset ℚ) {Q : ℕ} (hQ : 0 < Q) (hs : ∀ r ∈ s, 0 ≤ r ∧ r < 1 ∧ r.den ≤ Q) (N : ℕ)
  (a : Fin N → ℂ) :
  ∑ r ∈ s, ‖∑ n, a n * OAI.LargePrimeGaps.JI (↑↑n * ↑r)‖ ^ 2 ≤ (↑N + ↑Q ^ 2 * ↑(harmonic (Q ^ 2))) * ∑ n, ‖a n‖ ^ 2
```

- `OAI.LargePrimeGaps.JbN` · line 1694 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JbN {q : ℕ} [NeZero q] (a : ZMod q) : (starRingEnd ℂ) (ZMod.stdAddChar a) = ZMod.stdAddChar (-a)
```

- `OAI.LargePrimeGaps.Ua` · line 1699 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Ua {q : ℕ} [NeZero q] (χ : Ja q) : (starRingEnd ℂ) (gaussSum χ ZMod.stdAddChar) = ZMod.dft (⇑χ⁻¹) 1
```

- `OAI.LargePrimeGaps.QA` · line 1708 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.QA {q : ℕ} [NeZero q] {χ : Ja q} (hχ : DirichletCharacter.IsPrimitive χ) :
  gaussSum χ ZMod.stdAddChar * (starRingEnd ℂ) (gaussSum χ ZMod.stdAddChar) = ↑q
```

- `OAI.LargePrimeGaps.Up` · line 1721 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Up {q : ℕ} [NeZero q] {χ : Ja q} (hχ : DirichletCharacter.IsPrimitive χ) :
  ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = ↑q
```

- `OAI.LargePrimeGaps.JbU` · line 1730 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JbU {q : ℕ} [NeZero q] (χ : Ja q) (u : (ZMod q)ˣ) : (starRingEnd ℂ) (χ ↑u) = χ (↑u)⁻¹
```

- `OAI.LargePrimeGaps.Jae` · line 1735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jae {q : ℕ} [NeZero q] (u v : (ZMod q)ˣ) :
  inner ℂ (OAI.LargePrimeGaps.Z0 u) (OAI.LargePrimeGaps.Z0 v) = if u = v then ↑q.totient else 0
```

- `OAI.LargePrimeGaps.Jbj` · line 1748 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jbj {q : ℕ} [NeZero q] (f : (ZMod q)ˣ → ℂ) : ∑ χ, ‖∑ u, f u * χ ↑u‖ ^ 2 ≤ ↑q.totient * ∑ u, ‖f u‖ ^ 2
```

- `OAI.LargePrimeGaps.Qz` · line 1771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Qz {q : ℕ} {χ : Ja q} (hχ : DirichletCharacter.IsPrimitive χ) : DirichletCharacter.IsPrimitive χ⁻¹
```

- `OAI.LargePrimeGaps.Ja1` · line 1777 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Ja1 {q : ℕ} [NeZero q] (χ : Ja q) (f : ZMod q → ℂ) : ∑ x, χ x * f x = ∑ u, χ ↑u * f ↑u
```

- `OAI.LargePrimeGaps.Y8` · line 1789 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Y8 {q N : ℕ} [NeZero q] (a : Fin N → ℂ) {χ : Ja q} (hχ : DirichletCharacter.IsPrimitive χ) :
  gaussSum χ⁻¹ ZMod.stdAddChar * OAI.LargePrimeGaps.JY a χ = ∑ u, OAI.LargePrimeGaps.Jt a ↑u * χ⁻¹ ↑u
```

- `OAI.LargePrimeGaps.Jaz` · line 1819 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jaz {q N : ℕ} [NeZero q] (a : Fin N → ℂ) :
  ↑q / ↑q.totient * ∑ χ with DirichletCharacter.IsPrimitive χ, ‖OAI.LargePrimeGaps.JY a χ‖ ^ 2 ≤
    ∑ u, ‖OAI.LargePrimeGaps.Jt a ↑u‖ ^ 2
```

- `OAI.LargePrimeGaps.UX` · line 1850 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.UX {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) : (OAI.LargePrimeGaps.ZU u).den = q
```

- `OAI.LargePrimeGaps.Vi` · line 1860 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Vi {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) : 0 ≤ OAI.LargePrimeGaps.ZU u ∧ OAI.LargePrimeGaps.ZU u < 1
```

- `OAI.LargePrimeGaps.QI` · line 1867 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.QI (Q : ℕ) : Function.Injective OAI.LargePrimeGaps.Wu
```

- `OAI.LargePrimeGaps.UL` · line 1884 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.UL {q N : ℕ} [NeZero q] (a : Fin N → ℂ) (u : (ZMod q)ˣ) :
  OAI.LargePrimeGaps.Jt a ↑u = ∑ n, a n * OAI.LargePrimeGaps.JI (↑↑n * ↑(OAI.LargePrimeGaps.ZU u))
```

- `OAI.LargePrimeGaps.Z6` · line 1902 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Z6 (Q N : ℕ) (a : Fin N → ℂ) :
  ∑ q, ↑(↑q + 1) / ↑(↑q + 1).totient * ∑ χ with DirichletCharacter.IsPrimitive χ, ‖OAI.LargePrimeGaps.JY a χ‖ ^ 2 ≤
    (↑N + ↑Q ^ 2 * ↑(harmonic (Q ^ 2))) * ∑ n, ‖a n‖ ^ 2
```

- `OAI.LargePrimeGaps.JaN` · line 1935 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JaN.{u_1} {ι : Type u_1} (s : Finset ι) (w f g : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
  (∑ i ∈ s, w i * (f i * g i)) ^ 2 ≤ (∑ i ∈ s, w i * f i ^ 2) * ∑ i ∈ s, w i * g i ^ 2
```

- `OAI.LargePrimeGaps.Y3` · line 1953 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Y3 {Q : ℕ} (f : (q : Fin Q) → Ja (↑q + 1) → ℝ) (hf : ∀ (q : Fin Q) (χ : Ja (↑q + 1)), 0 ≤ f q χ) :
  0 ≤ OAI.LargePrimeGaps.Jl Q f
```

- `OAI.LargePrimeGaps.JaB` · line 1961 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JaB {Q : ℕ} (f g : (q : Fin Q) → Ja (↑q + 1) → ℝ) :
  (OAI.LargePrimeGaps.Jl Q fun q χ => f q χ * g q χ) ^ 2 ≤
    (OAI.LargePrimeGaps.Jl Q fun q χ => f q χ ^ 2) * OAI.LargePrimeGaps.Jl Q fun q χ => g q χ ^ 2
```

- `OAI.LargePrimeGaps.Wz` · line 1991 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Wz (Q M N : ℕ) (a : Fin M → ℂ) (b : Fin N → ℂ) :
  (OAI.LargePrimeGaps.Jl Q fun x χ => ‖OAI.LargePrimeGaps.JY a χ * OAI.LargePrimeGaps.JY b χ‖) ^ 2 ≤
    ((↑M + ↑Q ^ 2 * ↑(harmonic (Q ^ 2))) * ∑ m, ‖a m‖ ^ 2) * ((↑N + ↑Q ^ 2 * ↑(harmonic (Q ^ 2))) * ∑ n, ‖b n‖ ^ 2)
```

- `OAI.LargePrimeGaps.Wm` · line 2002 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Wm.{u_1} {ι : Type u_1} [DecidableEq ι] (s : Finset ι) (θ : ι → ℝ) {D : ℕ} (hD : 0 < D)
  (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ (m : ℤ), 1 / ↑D ≤ |θ i - θ j - ↑m|) (N : ℕ) {i : ι} (hi : i ∈ s) :
  ∑ j ∈ s.erase i, ‖∑ n ∈ Finset.range N, OAI.LargePrimeGaps.JI (↑n * (θ j - θ i))‖ ≤ ↑D * ↑(harmonic D)
```

- `OAI.LargePrimeGaps.V2` · line 2014 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.V2 {q : ℕ} [NeZero q] {a b : ZMod q} (hab : a ≠ b) (m : ℤ) :
  1 / ↑q ≤ |↑a.val / ↑q - ↑b.val / ↑q - ↑m|
```

- `OAI.LargePrimeGaps.XP` · line 2033 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.XP {q N : ℕ} [NeZero q] (u : ZMod q) :
  OAI.LargePrimeGaps.Jt (fun x => 1) u = ∑ n ∈ Finset.range N, OAI.LargePrimeGaps.JI (↑n * (↑u.val / ↑q))
```

- `OAI.LargePrimeGaps.W9` · line 2051 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.W9 {q : ℕ} (hq : 1 < q) {χ : Ja q} (hχ : DirichletCharacter.IsPrimitive χ) (N : ℕ) :
  ‖∑ n, χ ↑↑n‖ ≤ √↑q * ↑(harmonic q)
```

- `OAI.LargePrimeGaps.UK` · line 2096 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.UK (g : ℕ → ℂ) (w : ℕ → ℝ) (hw : Monotone w) (hw0 : 0 ≤ w 0) {B : ℝ} (hB : 0 ≤ B) (N : ℕ)
  (hg : ∀ n ≤ N, ‖∑ i ∈ Finset.range n, g i‖ ≤ B) : ‖∑ i ∈ Finset.range N, ↑(w i) * g i‖ ≤ 2 * w (N - 1) * B
```

- `OAI.LargePrimeGaps.Jq` · line 2119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jq : Monotone fun n => Real.log ↑n
```

- `OAI.LargePrimeGaps.Jax` · line 2129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jax {q : ℕ} (hq : 1 < q) {χ : Ja q} (hχ : DirichletCharacter.IsPrimitive χ) (N : ℕ) :
  ‖∑ n ∈ Finset.range N, ↑(Real.log ↑n) * χ ↑n‖ ≤ 2 * Real.log ↑N * (√↑q * ↑(harmonic q))
```

- `OAI.LargePrimeGaps.Jaa` · line 2142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jaa {q : ℕ} (hq : 1 < q) {χ : Ja q} (hχ : DirichletCharacter.IsPrimitive χ) (X D : ℕ) (a : ℕ → ℂ) :
  ‖∑ d ∈ Finset.Icc 1 D, a d * χ ↑d * ∑ n ∈ Finset.range (X / d + 1), ↑(Real.log ↑n) * χ ↑n‖ ≤
    (∑ d ∈ Finset.Icc 1 D, ‖a d‖) * (2 * Real.log ↑(X + 1) * (√↑q * ↑(harmonic q)))
```

- `OAI.LargePrimeGaps.Jbx` · line 2165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jbx {q : ℕ} (hq : 1 < q) {χ : Ja q} (hχ : DirichletCharacter.IsPrimitive χ) (X D : ℕ) (a : ℕ → ℂ) :
  ‖∑ d ∈ Finset.Icc 1 D, a d * χ ↑d * ∑ n ∈ Finset.range (X / d + 1), χ ↑n‖ ≤
    (∑ d ∈ Finset.Icc 1 D, ‖a d‖) * (√↑q * ↑(harmonic q))
```

- `OAI.LargePrimeGaps.J7` · line 2188 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.J7 {N : ℕ} (a : Fin N → ℂ) : 0 ≤ OAI.LargePrimeGaps.Js a
```

- `OAI.LargePrimeGaps.Ws` · line 2190 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Ws {N : ℕ} (a : Fin N → ℂ) : OAI.LargePrimeGaps.Js a ^ 2 = ∑ n, ‖a n‖ ^ 2
```

- `OAI.LargePrimeGaps.Yq` · line 2198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Yq {N : ℕ} (p : Fin N → Prop) (a : Fin N → ℂ) :
  OAI.LargePrimeGaps.Js (OAI.LargePrimeGaps.Jz p a) ≤ OAI.LargePrimeGaps.Js a
```

- `OAI.LargePrimeGaps.WO` · line 2207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.WO {N : ℕ} (p : Fin N → Prop) (a : Fin N → ℂ) :
  OAI.LargePrimeGaps.Js (OAI.LargePrimeGaps.Jz p a) ^ 2 +
      OAI.LargePrimeGaps.Js (OAI.LargePrimeGaps.Jz (fun n => ¬p n) a) ^ 2 =
    OAI.LargePrimeGaps.Js a ^ 2
```

- `OAI.LargePrimeGaps.JbQ` · line 2215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JbQ {M N : ℕ} (p : Fin M → Prop) (r : Fin N → Prop) (a : Fin M → ℂ) (b : Fin N → ℂ) :
  OAI.LargePrimeGaps.Js (OAI.LargePrimeGaps.Jz p a) * OAI.LargePrimeGaps.Js (OAI.LargePrimeGaps.Jz r b) +
      OAI.LargePrimeGaps.Js (OAI.LargePrimeGaps.Jz (fun m => ¬p m) a) *
        OAI.LargePrimeGaps.Js (OAI.LargePrimeGaps.Jz (fun n => ¬r n) b) ≤
    OAI.LargePrimeGaps.Js a * OAI.LargePrimeGaps.Js b
```

- `OAI.LargePrimeGaps.ZP` · line 2232 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.ZP (Q M N : ℕ) : 0 ≤ OAI.LargePrimeGaps.JD Q M N
```

- `OAI.LargePrimeGaps.Vb` · line 2236 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Vb (Q M N : ℕ) (a : Fin M → ℂ) (b : Fin N → ℂ) :
  (OAI.LargePrimeGaps.Jl Q fun x χ => ‖OAI.LargePrimeGaps.JY a χ * OAI.LargePrimeGaps.JY b χ‖) ≤
    OAI.LargePrimeGaps.JD Q M N * OAI.LargePrimeGaps.Js a * OAI.LargePrimeGaps.Js b
```

- `OAI.LargePrimeGaps.UZ` · line 2259 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.UZ {Q : ℕ} {f g : (q : Fin Q) → Ja (↑q + 1) → ℝ}
  (h : ∀ (q : Fin Q) (χ : Ja (↑q + 1)), f q χ ≤ g q χ) : OAI.LargePrimeGaps.Jl Q f ≤ OAI.LargePrimeGaps.Jl Q g
```

- `OAI.LargePrimeGaps.YU` · line 2267 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.YU {Q : ℕ} (f g : (q : Fin Q) → Ja (↑q + 1) → ℝ) :
  (OAI.LargePrimeGaps.Jl Q fun q χ => f q χ + g q χ) = OAI.LargePrimeGaps.Jl Q f + OAI.LargePrimeGaps.Jl Q g
```

- `OAI.LargePrimeGaps.Jbq` · line 2278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jbq {q M N : ℕ} (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ) (χ : Ja q) (H : ℕ) :
  OAI.LargePrimeGaps.JT a b t χ =
    OAI.LargePrimeGaps.JT (OAI.LargePrimeGaps.Jz (fun m => t m ≤ H) a) (OAI.LargePrimeGaps.Jz (fun n => ↑n < H) b) t χ +
        OAI.LargePrimeGaps.JY (OAI.LargePrimeGaps.Jz (fun m => ¬t m ≤ H) a) χ *
          OAI.LargePrimeGaps.JY (OAI.LargePrimeGaps.Jz (fun n => ↑n < H) b) χ +
      OAI.LargePrimeGaps.JT (OAI.LargePrimeGaps.Jz (fun m => ¬t m ≤ H) a) (OAI.LargePrimeGaps.Jz (fun n => ¬↑n < H) b) t
        χ
```

- `OAI.LargePrimeGaps.Jba` · line 2296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jba {q M N L : ℕ} (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ) (χ : Ja q)
  (hb : ∀ (n : Fin N), b n ≠ 0 → ↑n = L) :
  OAI.LargePrimeGaps.JT a b t χ =
    OAI.LargePrimeGaps.JY (OAI.LargePrimeGaps.Jz (fun m => L < t m) a) χ * OAI.LargePrimeGaps.JY b χ
```

- `OAI.LargePrimeGaps.XY` · line 2312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.XY (Q M N k L : ℕ) (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ)
  (hb : ∀ (n : Fin N), b n ≠ 0 → L ≤ ↑n ∧ ↑n < L + 2 ^ k) :
  (OAI.LargePrimeGaps.Jl Q fun x χ => ‖OAI.LargePrimeGaps.JT a b t χ‖) ≤
    (↑k + 1) * OAI.LargePrimeGaps.JD Q M N * OAI.LargePrimeGaps.Js a * OAI.LargePrimeGaps.Js b
```

- `OAI.LargePrimeGaps.Jbp` · line 2373 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jbp (Q M N k : ℕ) (hk : N ≤ 2 ^ k) (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ) :
  (OAI.LargePrimeGaps.Jl Q fun x χ => ‖OAI.LargePrimeGaps.JT a b t χ‖) ≤
    (↑k + 1) * OAI.LargePrimeGaps.JD Q M N * OAI.LargePrimeGaps.Js a * OAI.LargePrimeGaps.Js b
```

- `OAI.LargePrimeGaps.Vk` · line 2381 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Vk (X : ℕ) (F : ℕ → ℕ → ℂ) :
  ∑ n ∈ Finset.Icc 1 X, ∑ p ∈ n.divisorsAntidiagonal, F p.1 p.2 =
    ∑ d ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc 1 (X / d), F d m
```

- `OAI.LargePrimeGaps.ZT` · line 2426 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.ZT {q : ℕ} (X : ℕ) (f g : ArithmeticFunction ℝ) (χ : Ja q) :
  OAI.LargePrimeGaps.Jf X (f * g) χ = ∑ d ∈ Finset.Icc 1 X, ↑(f d) * χ ↑d * ∑ m ∈ Finset.Icc 1 (X / d), ↑(g m) * χ ↑m
```

- `OAI.LargePrimeGaps.JbE` · line 2449 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JbE {q : ℕ} (X : ℕ) (f g : ArithmeticFunction ℝ) (χ : Ja q) :
  OAI.LargePrimeGaps.Jf X (f + g) χ = OAI.LargePrimeGaps.Jf X f χ + OAI.LargePrimeGaps.Jf X g χ
```

- `OAI.LargePrimeGaps.JbD` · line 2454 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JbD {q : ℕ} (X : ℕ) (f g : ArithmeticFunction ℝ) (χ : Ja q) :
  OAI.LargePrimeGaps.Jf X (f - g) χ = OAI.LargePrimeGaps.Jf X f χ - OAI.LargePrimeGaps.Jf X g χ
```

- `OAI.LargePrimeGaps.Xw` · line 2465 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Xw {q : ℕ} (X U V : ℕ) (χ : Ja q) :
  OAI.LargePrimeGaps.Jf X ArithmeticFunction.vonMangoldt χ =
    OAI.LargePrimeGaps.Jf X (OAI.LargePrimeGaps.Jc U ArithmeticFunction.vonMangoldt) χ +
          OAI.LargePrimeGaps.Jf X (OAI.LargePrimeGaps.Jc V ↑ArithmeticFunction.moebius * ArithmeticFunction.log) χ -
        OAI.LargePrimeGaps.Jf X
          (OAI.LargePrimeGaps.Jc V ↑ArithmeticFunction.moebius *
              OAI.LargePrimeGaps.Jc U ArithmeticFunction.vonMangoldt *
            ↑ArithmeticFunction.zeta)
          χ +
      OAI.LargePrimeGaps.Jf X
        ((↑ArithmeticFunction.moebius - OAI.LargePrimeGaps.Jc V ↑ArithmeticFunction.moebius) * OAI.LargePrimeGaps.Jg U)
        χ
```

- `OAI.LargePrimeGaps.W8` · line 2476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.W8 {N : ℕ} (a : Fin N → ℂ) {A : ℝ} (hA : 0 ≤ A) (ha : ∀ (n : Fin N), ‖a n‖ ≤ A) :
  OAI.LargePrimeGaps.Js a ≤ √↑N * A
```

- `OAI.LargePrimeGaps.QU` · line 2493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.QU (V M : ℕ) (m : Fin M) : ‖OAI.LargePrimeGaps.Ze V M m‖ ≤ 1
```

- `OAI.LargePrimeGaps.QT` · line 2501 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.QT (V M : ℕ) : OAI.LargePrimeGaps.Js (OAI.LargePrimeGaps.Ze V M) ≤ √↑M
```

- `OAI.LargePrimeGaps.Qo` · line 2506 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Qo (U N : ℕ) (n : Fin N) : ‖OAI.LargePrimeGaps.Zi U N n‖ ≤ Real.log ↑N
```

- `OAI.LargePrimeGaps.Qn` · line 2512 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Qn (U N : ℕ) : OAI.LargePrimeGaps.Js (OAI.LargePrimeGaps.Zi U N) ≤ √↑N * Real.log ↑N
```

- `OAI.LargePrimeGaps.U8` · line 2517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.U8 (Q X U V M N k : ℕ) (hk : N ≤ 2 ^ k) (p : Fin M → Prop) (r : Fin N → Prop) :
  (OAI.LargePrimeGaps.Jl Q fun x χ =>
      ‖OAI.LargePrimeGaps.JT (OAI.LargePrimeGaps.Jz p (OAI.LargePrimeGaps.Ze V M))
          (OAI.LargePrimeGaps.Jz r (OAI.LargePrimeGaps.Zi U N)) (fun m => X / ↑m + 1) χ‖) ≤
    (↑k + 1) * OAI.LargePrimeGaps.JD Q M N * √↑M * (√↑N * Real.log ↑N)
```

- `OAI.LargePrimeGaps.Zq` · line 2536 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Zq.{u_1} {E : Type u_1} [AddCommMonoid E] (F : ℕ → E) (hF : F 0 = 0) (N : ℕ) :
  ∑ n ∈ Finset.Icc 1 N, F n = ∑ n ∈ Finset.range (N + 1), F n
```

- `OAI.LargePrimeGaps.WB` · line 2549 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.WB.{u_1} {E : Type u_1} [AddCommMonoid E] (F : ℕ → E) {N K : ℕ} (hK : K ≤ N) :
  (∑ n ∈ Finset.range (N + 1), if n < K + 1 then F n else 0) = ∑ n ∈ Finset.range (K + 1), F n
```

- `OAI.LargePrimeGaps.Uc` · line 2559 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Uc {q : ℕ} (X : ℕ) (f g : ArithmeticFunction ℝ) (χ : Ja q) :
  OAI.LargePrimeGaps.Jf X (f * g) χ =
    OAI.LargePrimeGaps.JT (fun m => ↑(f ↑m)) (fun n => ↑(g ↑n)) (fun m => X / ↑m + 1) χ
```

- `OAI.LargePrimeGaps.Vh` · line 2590 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Vh {q : ℕ} (X U V : ℕ) (χ : Ja q) :
  OAI.LargePrimeGaps.Jf X
      ((↑ArithmeticFunction.moebius - OAI.LargePrimeGaps.Jc V ↑ArithmeticFunction.moebius) * OAI.LargePrimeGaps.Jg U)
      χ =
    OAI.LargePrimeGaps.JT (OAI.LargePrimeGaps.Ze V (X + 1)) (OAI.LargePrimeGaps.Zi U (X + 1)) (fun m => X / ↑m + 1) χ
```

- `OAI.LargePrimeGaps.Ja8` · line 2608 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Ja8 {q : ℕ} (X : ℕ) (f : ArithmeticFunction ℝ) (χ : Ja q) :
  ‖OAI.LargePrimeGaps.Jf X f χ‖ ≤ OAI.LargePrimeGaps.Ym X f
```

- `OAI.LargePrimeGaps.WK` · line 2617 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.WK (X D : ℕ) (f : ArithmeticFunction ℝ) {A : ℝ} (hA : 0 ≤ A) (hf : ∀ n ∈ Finset.Icc 1 D, |f n| ≤ A) :
  OAI.LargePrimeGaps.Ym X (OAI.LargePrimeGaps.Jc D f) ≤ ↑D * A
```

- `OAI.LargePrimeGaps.WL` · line 2639 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.WL {q : ℕ} (hq : 1 < q) {χ : Ja q} (hχ : DirichletCharacter.IsPrimitive χ) (X : ℕ)
  (f : ArithmeticFunction ℝ) :
  ‖OAI.LargePrimeGaps.Jf X (f * ArithmeticFunction.log) χ‖ ≤
    OAI.LargePrimeGaps.Ym X f * (2 * Real.log ↑(X + 1) * (√↑q * ↑(harmonic q)))
```

- `OAI.LargePrimeGaps.WA` · line 2652 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.WA {q : ℕ} (hq : 1 < q) {χ : Ja q} (hχ : DirichletCharacter.IsPrimitive χ) (X : ℕ)
  (f : ArithmeticFunction ℝ) :
  ‖OAI.LargePrimeGaps.Jf X (f * ↑ArithmeticFunction.zeta) χ‖ ≤ OAI.LargePrimeGaps.Ym X f * (√↑q * ↑(harmonic q))
```

- `OAI.LargePrimeGaps.Q5` · line 2670 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Q5 (U V n : ℕ) (f g : ArithmeticFunction ℝ) (hn : U * V < n) :
  (OAI.LargePrimeGaps.Jc U f * OAI.LargePrimeGaps.Jc V g) n = 0
```

- `OAI.LargePrimeGaps.Qm` · line 2683 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Qm (U V n : ℕ) :
  |(OAI.LargePrimeGaps.Jc V ↑ArithmeticFunction.moebius * OAI.LargePrimeGaps.Jc U ArithmeticFunction.vonMangoldt) n| ≤
    Real.log ↑n
```

- `OAI.LargePrimeGaps.Qk` · line 2712 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Qk (D : ℕ) (f : ArithmeticFunction ℝ) (hf : ∀ (n : ℕ), D < n → f n = 0) :
  OAI.LargePrimeGaps.Jc D f = f
```

- `OAI.LargePrimeGaps.Ja2` · line 2719 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Ja2 (X U : ℕ) :
  OAI.LargePrimeGaps.Ym X (OAI.LargePrimeGaps.Jc U ArithmeticFunction.vonMangoldt) ≤ ↑U * Real.log ↑U
```

- `OAI.LargePrimeGaps.Jbf` · line 2727 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jbf (X V : ℕ) : OAI.LargePrimeGaps.Ym X (OAI.LargePrimeGaps.Jc V ↑ArithmeticFunction.moebius) ≤ ↑V
```

- `OAI.LargePrimeGaps.XX` · line 2735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.XX (X U V : ℕ) :
  OAI.LargePrimeGaps.Ym X
      (OAI.LargePrimeGaps.Jc V ↑ArithmeticFunction.moebius * OAI.LargePrimeGaps.Jc U ArithmeticFunction.vonMangoldt) ≤
    ↑(V * U) * Real.log ↑(V * U)
```

- `OAI.LargePrimeGaps.JaZ` · line 2749 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JaZ {q : ℕ} (hq : 1 < q) {χ : Ja q} (hχ : DirichletCharacter.IsPrimitive χ) (X U V : ℕ) :
  ‖OAI.LargePrimeGaps.Jf X ArithmeticFunction.vonMangoldt χ‖ ≤
    ↑U * Real.log ↑U + ↑V * (2 * Real.log ↑(X + 1) * (√↑q * ↑(harmonic q))) +
        ↑(V * U) * Real.log ↑(V * U) * (√↑q * ↑(harmonic q)) +
      ‖OAI.LargePrimeGaps.JT (OAI.LargePrimeGaps.Ze V (X + 1)) (OAI.LargePrimeGaps.Zi U (X + 1)) (fun m => X / ↑m + 1)
          χ‖
```

- `OAI.LargePrimeGaps.UQ` · line 2782 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.UQ {q : ℕ} (X D E : ℕ) (hD : 0 < D) (a b : ℕ → ℂ) (χ : Ja q) :
  OAI.LargePrimeGaps.JS X D E a b χ =
    OAI.LargePrimeGaps.JT (OAI.LargePrimeGaps.Jz (fun m => D ≤ ↑m) fun m => a ↑m) (fun n => b ↑n) (fun m => X / ↑m + 1)
      χ
```

- `OAI.LargePrimeGaps.Jar` · line 2822 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jar.{u_1} {A : Type u_1} [AddCommMonoid A] (F : ℕ → A) (k : ℕ) :
  ∑ m ∈ Finset.Ico 1 (2 ^ k), F m = ∑ j ∈ Finset.range k, ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), F m
```

- `OAI.LargePrimeGaps.Uh` · line 2833 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Uh (Q X U V D E k : ℕ) (hD : 0 < D) (hk : X / D + 1 ≤ 2 ^ k) :
  (OAI.LargePrimeGaps.Jl Q fun x χ =>
      ‖OAI.LargePrimeGaps.JS X D E (fun m => if V < m then ↑(ArithmeticFunction.moebius m) else 0)
          (fun n => ↑((OAI.LargePrimeGaps.Jg U) n)) χ‖) ≤
    (↑k + 1) * OAI.LargePrimeGaps.JD Q E (X / D + 1) * √↑E * (√↑(X / D + 1) * Real.log ↑(X / D + 1))
```

- `OAI.LargePrimeGaps.XQ` · line 2859 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.XQ {q : ℕ} (X E : ℕ) (hE : X + 1 ≤ E) (a b : ℕ → ℂ) (hb : b 0 = 0) (χ : Ja q) :
  OAI.LargePrimeGaps.JS X 1 (X + 1) a b χ = OAI.LargePrimeGaps.JS X 1 E a b χ
```

- `OAI.LargePrimeGaps.Vg` · line 2874 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Vg {q : ℕ} (X k : ℕ) (hk : X + 1 ≤ 2 ^ k) (f g : ArithmeticFunction ℝ) (χ : Ja q) :
  OAI.LargePrimeGaps.Jf X (f * g) χ =
    ∑ j ∈ Finset.range k, OAI.LargePrimeGaps.JS X (2 ^ j) (2 ^ (j + 1)) (fun m => ↑(f m)) (fun n => ↑(g n)) χ
```

- `OAI.LargePrimeGaps.Xv` · line 2891 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Xv {q : ℕ} (X U V k : ℕ) (hk : X + 1 ≤ 2 ^ k) (χ : Ja q) :
  OAI.LargePrimeGaps.Jf X
      ((↑ArithmeticFunction.moebius - OAI.LargePrimeGaps.Jc V ↑ArithmeticFunction.moebius) * OAI.LargePrimeGaps.Jg U)
      χ =
    ∑ j ∈ Finset.range k,
      OAI.LargePrimeGaps.JS X (2 ^ j) (2 ^ (j + 1)) (fun m => if V < m then ↑(ArithmeticFunction.moebius m) else 0)
        (fun n => ↑((OAI.LargePrimeGaps.Jg U) n)) χ
```

- `OAI.LargePrimeGaps.Jby` · line 2912 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jby.{u_1} {ι : Type u_1} (Q : ℕ) (s : Finset ι) (f : ι → (q : Fin Q) → Ja (↑q + 1) → ℝ) :
  (OAI.LargePrimeGaps.Jl Q fun q χ => ∑ i ∈ s, f i q χ) = ∑ i ∈ s, OAI.LargePrimeGaps.Jl Q (f i)
```

- `OAI.LargePrimeGaps.WR` · line 2921 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.WR {q : ℕ} (X U V D E : ℕ) (hE : E ≤ V + 1) (χ : Ja q) :
  OAI.LargePrimeGaps.JS X D E (fun m => if V < m then ↑(ArithmeticFunction.moebius m) else 0)
      (fun n => ↑((OAI.LargePrimeGaps.Jg U) n)) χ =
    0
```

- `OAI.LargePrimeGaps.WN` · line 2932 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.WN {q : ℕ} (X U V D E : ℕ) (hD : 0 < D) (hU : X / D ≤ U) (χ : Ja q) :
  OAI.LargePrimeGaps.JS X D E (fun m => if V < m then ↑(ArithmeticFunction.moebius m) else 0)
      (fun n => ↑((OAI.LargePrimeGaps.Jg U) n)) χ =
    0
```

- `OAI.LargePrimeGaps.VV` · line 2948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.VV {q : ℕ} (X U V k : ℕ) (hk : X + 1 ≤ 2 ^ k) (χ : Ja q) :
  OAI.LargePrimeGaps.Jf X
      ((↑ArithmeticFunction.moebius - OAI.LargePrimeGaps.Jc V ↑ArithmeticFunction.moebius) * OAI.LargePrimeGaps.Jg U)
      χ =
    ∑ j ∈ Finset.range k with V + 1 < 2 ^ (j + 1) ∧ U < X / 2 ^ j,
      OAI.LargePrimeGaps.JS X (2 ^ j) (2 ^ (j + 1)) (fun m => if V < m then ↑(ArithmeticFunction.moebius m) else 0)
        (fun n => ↑((OAI.LargePrimeGaps.Jg U) n)) χ
```

- `OAI.LargePrimeGaps.UD` · line 2967 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.UD (Q X U V k : ℕ) (hk : X + 1 ≤ 2 ^ k) :
  (OAI.LargePrimeGaps.Jl Q fun x χ =>
      ‖OAI.LargePrimeGaps.Jf X
          ((↑ArithmeticFunction.moebius - OAI.LargePrimeGaps.Jc V ↑ArithmeticFunction.moebius) *
            OAI.LargePrimeGaps.Jg U)
          χ‖) ≤
    ∑ j ∈ Finset.range k with V + 1 < 2 ^ (j + 1) ∧ U < X / 2 ^ j,
      (↑k + 1) * OAI.LargePrimeGaps.JD Q (2 ^ (j + 1)) (X / 2 ^ j + 1) * √↑(2 ^ (j + 1)) *
        (√↑(X / 2 ^ j + 1) * Real.log ↑(X / 2 ^ j + 1))
```

- `OAI.LargePrimeGaps.Y5` · line 2992 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Y5 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b
```

- `OAI.LargePrimeGaps.QW` · line 2998 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.QW {m n z : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hz : 0 ≤ z) :
  √(m + z) * √(n + z) * √m * √n ≤ m * n + √z * (m * √n + n * √m) + z * √m * √n
```

- `OAI.LargePrimeGaps.YB` · line 3011 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.YB {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hab : a * b ≤ 4 * x) : √a * √b ≤ 2 * √x
```

- `OAI.LargePrimeGaps.Vl` · line 3019 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Vl {m n x t z : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hx : 0 ≤ x) (ht : 0 < t) (hz : 0 ≤ z)
  (hmn : m * n ≤ 4 * x) (hmt : m * t ≤ 4 * x) (hnt : n * t ≤ 4 * x) :
  √(m + z) * √(n + z) * √m * √n ≤ 4 * x + √z * (8 * x / √t) + z * (2 * √x)
```

- `OAI.LargePrimeGaps.U9` · line 3044 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.U9 (X T j : ℕ) (hleft : T + 1 < 2 ^ (j + 1)) (hright : T < X / 2 ^ j) :
  2 ^ (j + 1) * (X / 2 ^ j + 1) ≤ 4 * X ∧ 2 ^ (j + 1) * (T + 1) ≤ 4 * X ∧ (X / 2 ^ j + 1) * (T + 1) ≤ 4 * X
```

- `OAI.LargePrimeGaps.Yf` · line 3063 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Yf (n : ℕ) : 0 ≤ ↑(harmonic n)
```

- `OAI.LargePrimeGaps.YK` · line 3068 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.YK (Q X T : ℕ) : 0 ≤ OAI.LargePrimeGaps.J1 Q X T
```

- `OAI.LargePrimeGaps.VB` · line 3073 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.VB (Q X T j : ℕ) (hleft : T + 1 < 2 ^ (j + 1)) (hright : T < X / 2 ^ j) :
  OAI.LargePrimeGaps.JD Q (2 ^ (j + 1)) (X / 2 ^ j + 1) * √↑(2 ^ (j + 1)) * √↑(X / 2 ^ j + 1) ≤
    OAI.LargePrimeGaps.J1 Q X T
```

- `OAI.LargePrimeGaps.WQ` · line 3085 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.WQ (Q X T k : ℕ) (hk : X + 1 ≤ 2 ^ k) :
  (OAI.LargePrimeGaps.Jl Q fun x χ =>
      ‖OAI.LargePrimeGaps.Jf X
          ((↑ArithmeticFunction.moebius - OAI.LargePrimeGaps.Jc T ↑ArithmeticFunction.moebius) *
            OAI.LargePrimeGaps.Jg T)
          χ‖) ≤
    ↑k * (↑k + 1) * OAI.LargePrimeGaps.J1 Q X T * Real.log ↑(X + 1)
```

- `OAI.LargePrimeGaps.Xk` · line 3116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Xk {Q : ℕ} {f g : (q : Fin Q) → Ja (↑q + 1) → ℝ}
  (h : ∀ (q : Fin Q) (χ : Ja (↑q + 1)), DirichletCharacter.IsPrimitive χ → f q χ ≤ g q χ) :
  OAI.LargePrimeGaps.Jl Q f ≤ OAI.LargePrimeGaps.Jl Q g
```

- `OAI.LargePrimeGaps.XM` · line 3128 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.XM (Q : ℕ) {A : ℝ} (hA : 0 ≤ A) : (OAI.LargePrimeGaps.Jl Q fun x x_1 => A) ≤ ↑Q ^ 2 * A
```

- `OAI.LargePrimeGaps.JP` · line 3161 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JP (n : ℕ) : 0 ≤ Real.log ↑n
```

- `OAI.LargePrimeGaps.ZB` · line 3163 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.ZB (Q X T : ℕ) : 0 ≤ OAI.LargePrimeGaps.Jn Q X T
```

- `OAI.LargePrimeGaps.XN` · line 3171 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.XN {q Q : ℕ} (hqQ : q ≤ Q) : √↑q * ↑(harmonic q) ≤ √↑Q * (1 + Real.log ↑Q)
```

- `OAI.LargePrimeGaps.UI` · line 3177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.UI {q Q : ℕ} (hq : 1 < q) (hqQ : q ≤ Q) {χ : Ja q} (hχ : DirichletCharacter.IsPrimitive χ)
  (X T : ℕ) :
  ‖OAI.LargePrimeGaps.Jf X ArithmeticFunction.vonMangoldt χ‖ ≤
    OAI.LargePrimeGaps.Jn Q X T +
      ‖OAI.LargePrimeGaps.Jf X
          ((↑ArithmeticFunction.moebius - OAI.LargePrimeGaps.Jc T ↑ArithmeticFunction.moebius) *
            OAI.LargePrimeGaps.Jg T)
          χ‖
```

- `OAI.LargePrimeGaps.QH` · line 3195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.QH (Q X T k : ℕ) (hk : X + 1 ≤ 2 ^ k) :
  (OAI.LargePrimeGaps.Jl Q fun q χ =>
      if 1 < ↑q + 1 then ‖OAI.LargePrimeGaps.Jf X ArithmeticFunction.vonMangoldt χ‖ else 0) ≤
    ↑Q ^ 2 * OAI.LargePrimeGaps.Jn Q X T + ↑k * (↑k + 1) * OAI.LargePrimeGaps.J1 Q X T * Real.log ↑(X + 1)
```

- `OAI.LargePrimeGaps.Jch` · line 3215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jch {q : ℕ} (hq : 1 < q) {χ : Ja q} (hχ : DirichletCharacter.IsPrimitive χ) : χ ≠ 1
```

- `OAI.LargePrimeGaps.Jaw` · line 3223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jaw {q : ℕ} (X : ℕ) (χ : Ja q) :
  OAI.LargePrimeGaps.Zf (↑X) χ = OAI.LargePrimeGaps.Jf X ArithmeticFunction.vonMangoldt χ
```

- `OAI.LargePrimeGaps.VJ` · line 3229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.VJ (X : ℕ) {q : ℕ} (hq : 1 < q) :
  OAI.LargePrimeGaps.Jx (↑X) q =
    ∑ χ with DirichletCharacter.IsPrimitive χ, ‖OAI.LargePrimeGaps.Jf X ArithmeticFunction.vonMangoldt χ‖
```

- `OAI.LargePrimeGaps.Xb` · line 3238 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Xb.{u_1} {A : Type u_1} [AddCommMonoid A] (F : ℕ → A) (Q : ℕ) :
  ∑ d ∈ Finset.Icc 1 Q, F d = ∑ q, F (↑q + 1)
```

- `OAI.LargePrimeGaps.Vz` · line 3259 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Vz (Q X T k R : ℕ) (hR : 1 ≤ R) (hk : X + 1 ≤ 2 ^ k) :
  ↑R * ∑ d ∈ Finset.Ioc R Q, OAI.LargePrimeGaps.Jx (↑X) d / ↑d.totient ≤
    ↑Q ^ 2 * OAI.LargePrimeGaps.Jn Q X T + ↑k * (↑k + 1) * OAI.LargePrimeGaps.J1 Q X T * Real.log ↑(X + 1)
```

- `OAI.LargePrimeGaps.Xa` · line 3293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Xa {Q P : ℕ} (hQP : Q ≤ P) (X T : ℕ) : OAI.LargePrimeGaps.Jn Q X T ≤ OAI.LargePrimeGaps.Jn P X T
```

- `OAI.LargePrimeGaps.WI` · line 3307 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.WI (Q : ℕ) : 0 < OAI.LargePrimeGaps.JZ Q
```

- `OAI.LargePrimeGaps.Jcf` · line 3312 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jcf {q Q : ℕ} (hqQ : q ≤ Q) : ↑(harmonic (q ^ 2)) ≤ OAI.LargePrimeGaps.JZ Q
```

- `OAI.LargePrimeGaps.Qg` · line 3323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Qg (Q X T R k : ℕ) : 0 ≤ OAI.LargePrimeGaps.Jw Q X T R k
```

- `OAI.LargePrimeGaps.VD` · line 3331 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.VD (Q X T D : ℕ) (hD : 1 ≤ D) (hQ : 2 * D ≤ Q) :
  OAI.LargePrimeGaps.J1 (2 * D) X T ≤
    ↑D * (4 * ↑X / ↑D + 16 * √(OAI.LargePrimeGaps.JZ Q) * ↑X / √↑(T + 1) + 4 * ↑Q * OAI.LargePrimeGaps.JZ Q * √↑X)
```

- `OAI.LargePrimeGaps.Xn` · line 3367 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Xn (Q X T k D : ℕ) (hD : 1 ≤ D) (hQ : 2 * D ≤ Q) (hk : X + 1 ≤ 2 ^ k) :
  ∑ d ∈ Finset.Ioc D (2 * D), OAI.LargePrimeGaps.Jx (↑X) d / ↑d.totient ≤ OAI.LargePrimeGaps.Jw Q X T D k
```

- `OAI.LargePrimeGaps.WH` · line 3395 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.WH (Q X T k : ℕ) {R D : ℕ} (hR : 1 ≤ R) (hRD : R ≤ D) :
  OAI.LargePrimeGaps.Jw Q X T D k ≤ OAI.LargePrimeGaps.Jw Q X T R k
```

- `OAI.LargePrimeGaps.JbP` · line 3408 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JbP.{u_1} {A : Type u_1} [AddCommMonoid A] (F : ℕ → A) (r n : ℕ) :
  ∑ d ∈ Finset.Ioc (2 ^ r) (2 ^ (r + n)), F d =
    ∑ j ∈ Finset.range n, ∑ d ∈ Finset.Ioc (2 ^ (r + j)) (2 ^ (r + j + 1)), F d
```

- `OAI.LargePrimeGaps.Ja4` · line 3419 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Ja4 (X T k r n : ℕ) (hk : X + 1 ≤ 2 ^ k) :
  ∑ d ∈ Finset.Ioc (2 ^ r) (2 ^ (r + n)), OAI.LargePrimeGaps.Jx (↑X) d / ↑d.totient ≤
    ↑n * OAI.LargePrimeGaps.Jw (2 ^ (r + n)) X T (2 ^ r) k
```

- `OAI.LargePrimeGaps.Wg` · line 3438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Wg (X T k r n : ℕ) (hk : X + 1 ≤ 2 ^ k) :
  ∑ q ∈ Finset.Icc 1 (2 ^ (r + n)), ↑(OAI.LargePrimeGaps.Jr (↑X) q) ≤
    (∑ d ∈ Finset.Icc 1 (2 ^ r), OAI.LargePrimeGaps.Jx (↑X) d / ↑d.totient +
          ↑n * OAI.LargePrimeGaps.Jw (2 ^ (r + n)) X T (2 ^ r) k) *
        ↑(harmonic (2 ^ (r + n))) ^ 2 +
      ↑(2 ^ (r + n)) * ↑(Nat.log 2 X) * Real.log ↑(2 ^ (r + n))
```

- `OAI.LargePrimeGaps.Yy` · line 3462 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Yy (X T k r n Q : ℕ) (hk : X + 1 ≤ 2 ^ k) (hQ : Q ≤ 2 ^ (r + n)) :
  ∑ q ∈ Finset.Icc 1 Q, ↑(OAI.LargePrimeGaps.Jr (↑X) q) ≤
    (∑ d ∈ Finset.Icc 1 (2 ^ r), OAI.LargePrimeGaps.Jx (↑X) d / ↑d.totient +
          ↑n * OAI.LargePrimeGaps.Jw (2 ^ (r + n)) X T (2 ^ r) k) *
        ↑(harmonic (2 ^ (r + n))) ^ 2 +
      ↑(2 ^ (r + n)) * ↑(Nat.log 2 X) * Real.log ↑(2 ^ (r + n))
```

- `OAI.LargePrimeGaps.JaH` · line 3476 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JaH (x : ℝ) (q : ℕ) :
  ↑(OAI.LargePrimeGaps.Jr x q) ≤ ↑(OAI.LargePrimeGaps.Jr (↑⌊x⌋₊) q) + |x - ↑⌊x⌋₊| / ↑q.totient
```

- `OAI.LargePrimeGaps.QV` · line 3496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.QV (x : ℝ) (Q : ℕ) :
  ∑ q ∈ Finset.Icc 1 Q, ↑(OAI.LargePrimeGaps.Jr x q) ≤
    ∑ q ∈ Finset.Icc 1 Q, ↑(OAI.LargePrimeGaps.Jr (↑⌊x⌋₊) q) + |x - ↑⌊x⌋₊| * ↑(harmonic Q) ^ 2
```

- `OAI.LargePrimeGaps.WS` · line 3511 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.WS {x : ℝ} (hx : 0 ≤ x) (Q : ℕ) :
  ∑ q ∈ Finset.Icc 1 Q, ↑(OAI.LargePrimeGaps.Jr x q) ≤
    ∑ q ∈ Finset.Icc 1 Q, ↑(OAI.LargePrimeGaps.Jr (↑⌊x⌋₊) q) + ↑(harmonic Q) ^ 2
```

- `OAI.LargePrimeGaps.Jab` · line 3530 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jab {x M : ℝ} (hM : 0 ≤ M) {d : ℕ} (hd : 0 < d)
  (h : ∀ (χ : Ja d), DirichletCharacter.IsPrimitive χ → ‖OAI.LargePrimeGaps.Jh x χ‖ ≤ M) :
  OAI.LargePrimeGaps.Jx x d / ↑d.totient ≤ M
```

- `OAI.LargePrimeGaps.JaS` · line 3548 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JaS {x M : ℝ} (hM : 0 ≤ M) (R : ℕ)
  (h : ∀ (d : ℕ), 0 < d → d ≤ R → ∀ (χ : Ja d), DirichletCharacter.IsPrimitive χ → ‖OAI.LargePrimeGaps.Jh x χ‖ ≤ M) :
  ∑ d ∈ Finset.Icc 1 R, OAI.LargePrimeGaps.Jx x d / ↑d.totient ≤ ↑R * M
```

- `OAI.LargePrimeGaps.VR` · line 3562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.VR : Monotone OAI.LargePrimeGaps.J8
```

- `OAI.LargePrimeGaps.Wn` · line 3566 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Wn {x : ℝ} (hx : 1 ≤ x) : x < ↑(2 ^ OAI.LargePrimeGaps.J8 x) ∧ ↑(2 ^ OAI.LargePrimeGaps.J8 x) ≤ 2 * x
```

- `OAI.LargePrimeGaps.Ya` · line 3583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Ya {X : ℕ} (hX : 2 ≤ X) : Real.log ↑(X + 1) ≤ 2 * Real.log ↑X
```

- `OAI.LargePrimeGaps.YA` · line 3590 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.YA {X : ℕ} (hX : 2 ≤ X) (hL : 1 ≤ Real.log ↑X) :
  X + 1 ≤ 2 ^ OAI.LargePrimeGaps.J8 ↑(X + 1) ∧ ↑(OAI.LargePrimeGaps.J8 ↑(X + 1)) ≤ 6 * Real.log ↑X
```

- `OAI.LargePrimeGaps.UE` · line 3606 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.UE {Q X T : ℕ} (hX : 2 ≤ X) (hL : 1 ≤ Real.log ↑X) (hQX : Q ≤ X) (hQ : ↑Q ≤ 4 * ↑X ^ (1 / 2))
  (hT : ↑T ≤ ↑X ^ (1 / 16)) : OAI.LargePrimeGaps.Jn Q X T ≤ 32 * ↑X ^ (3 / 8) * Real.log ↑X ^ 2
```

- `OAI.LargePrimeGaps.QM` · line 3665 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.QM {Q X : ℕ} (hQ : Q ≤ X) (hL : 1 ≤ Real.log ↑X) : OAI.LargePrimeGaps.JZ Q ≤ 3 * Real.log ↑X
```

- `OAI.LargePrimeGaps.XA` · line 3674 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.XA {Q X : ℕ} (hQ : Q ≤ X) (hL : 1 ≤ Real.log ↑X) : √(OAI.LargePrimeGaps.JZ Q) ≤ 2 * Real.log ↑X
```

- `OAI.LargePrimeGaps.JbK` · line 3681 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JbK {x L a b c : ℝ} (hx : 0 < x) (hL : 0 < L) (h : L ^ a ≤ x ^ b) :
  x ^ (1 - b) * L ^ c ≤ x * L ^ (c - a)
```

- `OAI.LargePrimeGaps.ZX` · line 3689 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.ZX {x L a b a' b' c : ℝ} (hx : 1 ≤ x) (hL : 1 ≤ L) (h : L ^ a ≤ x ^ b) (ha : a' ≤ a) (hb : b ≤ b') :
  x ^ (1 - b') * L ^ c ≤ x * L ^ (c - a')
```

- `OAI.LargePrimeGaps.YO` · line 3696 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.YO (a : ℝ) {s : ℝ} (hs : 0 < s) : ∀ᶠ (x : ℝ) in Filter.atTop, Real.log x ^ a ≤ x ^ s
```

- `OAI.LargePrimeGaps.Qh` · line 3703 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Qh {Q X T R k : ℕ} {A : ℝ} (hA : 0 < A) (hX : 2 ≤ X) (hL : 1 ≤ Real.log ↑X) (hQX : Q ≤ X)
  (hQ : ↑Q ≤ 4 * ↑X ^ (1 / 2) * Real.log ↑X ^ (-A - 10)) (hR : Real.log ↑X ^ (A + 10) ≤ ↑R) (hk : ↑k ≤ 6 * Real.log ↑X)
  (hT : ↑T ≤ ↑X ^ (1 / 16)) (hTroot : ↑X ^ (1 / 32) ≤ √↑(T + 1)) (hpower : Real.log ↑X ^ (A + 10) ≤ ↑X ^ (1 / 32)) :
  OAI.LargePrimeGaps.Jw Q X T R k ≤ 8000 * ↑X * Real.log ↑X ^ (-A - 3)
```

- `OAI.LargePrimeGaps.VK` · line 3798 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.VK {A : ℝ} (hA : 0 < A) {X : ℕ} (hX : 16 ≤ X) (hL : 2 ≤ Real.log ↑X)
  (hpower : Real.log ↑X ^ (A + 10) ≤ ↑X ^ (1 / 32)) :
  ∃ T k r n,
    X + 1 ≤ 2 ^ k ∧
      2 * ↑X ^ (1 / 2) * Real.log ↑X ^ (-A - 10) ≤ ↑(2 ^ (r + n)) ∧
        2 ^ (r + n) ≤ X ∧
          ↑(2 ^ (r + n)) ≤ 4 * ↑X ^ (1 / 2) * Real.log ↑X ^ (-A - 10) ∧
            Real.log ↑X ^ (A + 10) ≤ ↑(2 ^ r) ∧
              ↑(2 ^ r) ≤ 2 * Real.log ↑X ^ (A + 10) ∧
                ↑n ≤ 6 * Real.log ↑X ∧ ↑k ≤ 6 * Real.log ↑X ∧ ↑T ≤ ↑X ^ (1 / 16) ∧ ↑X ^ (1 / 32) ≤ √↑(T + 1)
```

- `OAI.LargePrimeGaps.UR` · line 3887 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.UR {A M : ℝ} (hA : 0 < A) (hM : 0 ≤ M) {X Q : ℕ} (hX : 16 ≤ X) (hL : 2 ≤ Real.log ↑X)
  (hpower : Real.log ↑X ^ (A + 10) ≤ ↑X ^ (1 / 32)) (hQ : ↑Q ≤ 2 * ↑X ^ (1 / 2) * Real.log ↑X ^ (-A - 10))
  (hsmall :
    ∀ (d : ℕ),
      0 < d →
        ↑d ≤ Real.log ↑X ^ (A + 11) →
          ∀ (χ : Ja d),
            DirichletCharacter.IsPrimitive χ → ‖OAI.LargePrimeGaps.Jh (↑X) χ‖ ≤ M * ↑X * Real.log ↑X ^ (-2 * A - 14)) :
  ∑ q ∈ Finset.Icc 1 Q, ↑(OAI.LargePrimeGaps.Jr (↑X) q) ≤ (8 * M + 192024) * ↑X * Real.log ↑X ^ (-A)
```

- `OAI.LargePrimeGaps.Uv` · line 3973 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Uv {A M x : ℝ} (hA : 0 < A) (hM : 0 ≤ M) (hx : 0 ≤ x) (hX : 16 ≤ ⌊x⌋₊) (hL : 2 ≤ Real.log ↑⌊x⌋₊)
  (hpower : Real.log ↑⌊x⌋₊ ^ (A + 10) ≤ ↑⌊x⌋₊ ^ (1 / 32))
  (hsmall :
    ∀ (d : ℕ),
      0 < d →
        ↑d ≤ Real.log ↑⌊x⌋₊ ^ (A + 11) →
          ∀ (χ : Ja d),
            DirichletCharacter.IsPrimitive χ →
              ‖OAI.LargePrimeGaps.Jh (↑⌊x⌋₊) χ‖ ≤ M * ↑⌊x⌋₊ * Real.log ↑⌊x⌋₊ ^ (-2 * A - 14)) :
  ∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2) * Real.log x ^ (-(A + 10))⌋₊, ↑(OAI.LargePrimeGaps.Jr x q) ≤
    (8 * M + 192028) * 2 ^ A * x * Real.log x ^ (-A)
```

- `OAI.LargePrimeGaps.Wy` · line 4048 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Wy (hs : OAI.LargePrimeGaps.Jaq) : OAI.LargePrimeGaps.Wr
```

- `OAI.LargePrimeGaps.WG` · line 4082 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.WG {q : ℕ} [NeZero q] (χ : Ja q) : Differentiable ℂ (OAI.LargePrimeGaps.Jd χ)
```

- `OAI.LargePrimeGaps.YV` · line 4089 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.YV {q : ℕ} [NeZero q] (χ : Ja q) {s : ℂ} (hs : 1 ≤ s.re) : OAI.LargePrimeGaps.Jd χ s ≠ 0
```

- `OAI.LargePrimeGaps.WF` · line 4101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.WF {q : ℕ} [NeZero q] (χ : Ja q) {s : ℂ} (hs : OAI.LargePrimeGaps.Jd χ s ≠ 0) :
  AnalyticAt ℂ (OAI.LargePrimeGaps.Zm χ) s
```

- `OAI.LargePrimeGaps.V5` · line 4107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.V5 {q : ℕ} [NeZero q] (χ : Ja q) {s : ℂ} (hs : 1 < s.re) :
  OAI.LargePrimeGaps.Zm χ s =
    LSeries (fun n => χ ↑n * ↑(ArithmeticFunction.vonMangoldt n)) s - if χ = 1 then 1 / (s - 1) else 0
```

- `OAI.LargePrimeGaps.YW` · line 4136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.YW {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D) (hA : Measurable A)
  (hbound : ∀ (t : ℝ), u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
  MeasureTheory.IntegrableOn (fun t => A t * ↑t ^ (-(s + 1))) (Set.Ioi u) MeasureTheory.volume
```

- `OAI.LargePrimeGaps.U2` · line 4147 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.U2 {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (_hD : 0 ≤ D) (_hA : Measurable A)
  (hbound : ∀ (t : ℝ), u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
  ‖OAI.LargePrimeGaps.Zw A u s‖ ≤ D * u ^ (-s.re) / s.re
```

- `OAI.LargePrimeGaps.JaI` · line 4164 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JaI {A : ℝ → ℂ} {u : ℝ} (hu : 0 ≤ u) (s : ℂ) :
  OAI.LargePrimeGaps.Zw A u s = mellin ((Set.Ioi u).indicator A) (-s)
```

- `OAI.LargePrimeGaps.JbB` · line 4179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JbB {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D) (hA : Measurable A)
  (hbound : ∀ (t : ℝ), u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (OAI.LargePrimeGaps.Zw A u) s
```

- `OAI.LargePrimeGaps.Jac` · line 4207 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jac {f : ℕ → ℂ} {q : ℕ} (hq : 0 < q) (hp : ∀ (n : ℕ), f (q + n) = f n)
  (hz : ∑ n ∈ Finset.range q, f n = 0) (hb : ∀ (n : ℕ), ‖f n‖ ≤ 1) (N : ℕ) : ‖∑ n ∈ Finset.range N, f n‖ ≤ ↑q
```

- `OAI.LargePrimeGaps.VS` · line 4223 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.VS {q : ℕ} [NeZero q] {χ : Ja q} (hχ : χ ≠ 1) : ∑ n ∈ Finset.range q, χ ↑n = 0
```

- `OAI.LargePrimeGaps.Jah` · line 4240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jah {q : ℕ} [NeZero q] {χ : Ja q} (hχ : χ ≠ 1) (N : ℕ) : ‖∑ n ∈ Finset.Icc 1 N, χ ↑n‖ ≤ ↑q + 1
```

- `OAI.LargePrimeGaps.Zv` · line 4258 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Zv (f : ℕ → ℂ) (c : ℂ) : Measurable (OAI.LargePrimeGaps.Je f c)
```

- `OAI.LargePrimeGaps.YS` · line 4266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.YS {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
  (hb : ∀ (t : ℝ), 1 < t → ‖OAI.LargePrimeGaps.Je f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
  DifferentiableAt ℂ (OAI.LargePrimeGaps.JC f c) s
```

- `OAI.LargePrimeGaps.ZY` · line 4272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.ZY {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hf : ∀ (n : ℕ), ‖f n‖ ≤ 1) (hD : 0 ≤ D)
  (hb : ∀ (t : ℝ), 1 < t → ‖OAI.LargePrimeGaps.Je f c t‖ ≤ D) {s : ℂ} (hs : 1 < s.re) :
  OAI.LargePrimeGaps.JC f c s = LSeries f s - c / (s - 1)
```

- `OAI.LargePrimeGaps.Q6` · line 4311 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Q6 {f : ℕ → ℂ} (hf : f 0 = 0) (N : ℕ) : ∑ k ∈ Finset.Icc 0 N, f k = ∑ k ∈ Finset.Icc 1 N, f k
```

- `OAI.LargePrimeGaps.JbZ` · line 4316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JbZ {f : ℕ → ℂ} (hf : f 0 = 0) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
  ∑ n ∈ Finset.Icc 1 N, f n * ↑n ^ (-s) =
    (∑ n ∈ Finset.Icc 1 N, f n) * ↑N ^ (-s) + s * ∫ (t : ℝ) in 1..↑N, (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n) * ↑t ^ (-(s + 1))
```

- `OAI.LargePrimeGaps.Uy` · line 4356 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Uy {N : ℝ} (hN : 1 ≤ N) (s : ℂ) : ↑N ^ (1 - s) - 1 = (1 - s) * ∫ (t : ℝ) in 1..N, ↑t ^ (-s)
```

- `OAI.LargePrimeGaps.X4` · line 4368 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.X4 {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hf : f 0 = 0) (hD : 0 ≤ D)
  (hb : ∀ (t : ℝ), 1 < t → ‖OAI.LargePrimeGaps.Je f c t‖ ≤ D) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
  OAI.LargePrimeGaps.JC f c s =
    ∑ n ∈ Finset.Icc 1 N, f n * ↑n ^ (-s) - OAI.LargePrimeGaps.Je f c ↑N * ↑N ^ (-s) +
        s * OAI.LargePrimeGaps.Zw (OAI.LargePrimeGaps.Je f c) (↑N) s -
      c * ∫ (t : ℝ) in 1..↑N, ↑t ^ (-s)
```

- `OAI.LargePrimeGaps.Jbt` · line 4415 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jbt {f : ℕ → ℂ} (hf : ∀ (n : ℕ), ‖f n‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) {s : ℂ} (hs : 1 - ε ≤ s.re) {N : ℕ}
  (_hN : 1 ≤ N) : ‖∑ n ∈ Finset.Icc 1 N, f n * ↑n ^ (-s)‖ ≤ (∑' (n : ℕ), ↑n ^ (-1 - ε)) * ↑N ^ (2 * ε)
```

- `OAI.LargePrimeGaps.QD` · line 4442 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.QD {ε N : ℝ} (hε : 0 < ε) (hN : 1 ≤ N) {s : ℂ} (hs : 1 - ε ≤ s.re) :
  ‖∫ (t : ℝ) in 1..N, ↑t ^ (-s)‖ ≤ N ^ ε / ε
```

- `OAI.LargePrimeGaps.Qc` · line 4458 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Qc {f : ℕ → ℂ} {c : ℂ} {D ε : ℝ} (hf0 : f 0 = 0) (hf : ∀ (n : ℕ), ‖f n‖ ≤ 1) (hc : ‖c‖ ≤ 1)
  (hD : 0 ≤ D) (hb : ∀ (t : ℝ), 1 ≤ t → ‖OAI.LargePrimeGaps.Je f c t‖ ≤ D) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) {N : ℕ}
  (hN : 1 ≤ N) {s : ℂ} (hs : 1 - ε ≤ s.re) (hNs : D * (1 + ‖s‖) ≤ ↑N) :
  ‖OAI.LargePrimeGaps.JC f c s‖ ≤ (∑' (n : ℕ), ↑n ^ (-1 - ε) + 2 + 1 / ε) * ↑N ^ (2 * ε)
```

- `OAI.LargePrimeGaps.Zx` · line 4518 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Zx {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
  ∃ K,
    0 < K ∧
      ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
        f 0 = 0 →
          (∀ (n : ℕ), ‖f n‖ ≤ 1) →
            ‖c‖ ≤ 1 →
              0 ≤ D →
                (∀ (t : ℝ), 1 ≤ t → ‖OAI.LargePrimeGaps.Je f c t‖ ≤ D) →
                  ∀ (s : ℂ), 1 - ε ≤ s.re → ‖OAI.LargePrimeGaps.JC f c s‖ ≤ K * ((D + 1) * (‖s‖ + 2)) ^ (2 * ε)
```

- `OAI.LargePrimeGaps.ZW` · line 4550 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.ZW (f : ℕ → ℂ) : OAI.LargePrimeGaps.JA f 0 = 0
```

- `OAI.LargePrimeGaps.J5` · line 4552 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.J5 {f : ℕ → ℂ} (hf : ∀ (n : ℕ), ‖f n‖ ≤ 1) (n : ℕ) : ‖OAI.LargePrimeGaps.JA f n‖ ≤ 1
```

- `OAI.LargePrimeGaps.Wj` · line 4556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Wj (f : ℕ → ℂ) (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, OAI.LargePrimeGaps.JA f n = ∑ n ∈ Finset.Icc 1 N, f n
```

- `OAI.LargePrimeGaps.Yv` · line 4562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Yv (f : ℕ → ℂ) (s : ℂ) : LSeries (OAI.LargePrimeGaps.JA f) s = LSeries f s
```

- `OAI.LargePrimeGaps.ZZ` · line 4568 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.ZZ {q : ℕ} [NeZero q] {χ : Ja q} (hχ : χ ≠ 1) (t : ℝ) :
  ‖OAI.LargePrimeGaps.Je (OAI.LargePrimeGaps.JA fun n => χ ↑n) 0 t‖ ≤ ↑q + 1
```

- `OAI.LargePrimeGaps.Z8` · line 4573 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Z8 {t : ℝ} (ht : 1 ≤ t) : ‖OAI.LargePrimeGaps.Je (OAI.LargePrimeGaps.JA fun x => 1) 1 t‖ ≤ 1
```

- `OAI.LargePrimeGaps.ZO` · line 4583 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.ZO {q : ℕ} [NeZero q] {χ : Ja q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
  OAI.LargePrimeGaps.JC (OAI.LargePrimeGaps.JA fun n => χ ↑n) 0 s = DirichletCharacter.LFunction χ s
```

- `OAI.LargePrimeGaps.UW` · line 4603 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.UW {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
  ∃ K,
    0 < K ∧
      ∀ (q : ℕ) [inst : NeZero q] (χ : Ja q),
        χ ≠ 1 → ∀ (s : ℂ), 1 - ε ≤ s.re → ‖DirichletCharacter.LFunction χ s‖ ≤ K * ((↑q + 2) * (‖s‖ + 2)) ^ (2 * ε)
```

- `OAI.LargePrimeGaps.Z3` · line 4616 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Z3 {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
  ∃ K,
    0 < K ∧
      ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
        f 0 = 0 →
          (∀ (n : ℕ), ‖f n‖ ≤ 1) →
            ‖c‖ ≤ 1 →
              0 ≤ D →
                (∀ (t : ℝ), 1 ≤ t → ‖OAI.LargePrimeGaps.Je f c t‖ ≤ D) →
                  ∀ (s : ℂ),
                    1 - ε / 2 ≤ s.re → ‖deriv (OAI.LargePrimeGaps.JC f c) s‖ ≤ K * ((D + 1) * (‖s‖ + 2)) ^ (2 * ε)
```

- `OAI.LargePrimeGaps.QZ` · line 4654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.QZ {a : ℕ → ℝ} {M r z : ℝ} (_hM : 0 ≤ M) (hr : 0 < r) (hz : 0 ≤ z) (hzr : z < r)
  (hb : ∀ (n : ℕ), |a n| ≤ M / r ^ n) (N : ℕ) : |∑' (n : ℕ), a (n + N) * z ^ (n + N)| ≤ M * (z / r) ^ N / (1 - z / r)
```

- `OAI.LargePrimeGaps.VE` · line 4674 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.VE {a : ℕ → ℝ} {R M r z : ℝ} {N : ℕ} (hM : 0 ≤ M) (hr : 0 < r) (hz : 1 < z) (hzr : z < r)
  (hb : ∀ (n : ℕ), |a n| ≤ M / r ^ n) (ha0 : 1 - R ≤ a 0) (ha : ∀ (n : ℕ), -R ≤ a n) (hN : 1 ≤ N)
  (hvalue : ∑' (n : ℕ), a n * z ^ n ≤ R / (z - 1)) (htail : M * (z / r) ^ N / (1 - z / r) ≤ 1 / 2) :
  (z - 1) / 2 ≤ R * z ^ N
```

- `OAI.LargePrimeGaps.Qt` · line 4719 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Qt {H : ℂ → ℂ} {r z : ℝ} (hf : DifferentiableOn ℂ H (Metric.ball 2 r)) (hz : |z| < r) :
  HasSum (fun n => OAI.LargePrimeGaps.Jp H n * z ^ n) (H ↑(2 - z)).re
```

- `OAI.LargePrimeGaps.VY` · line 4740 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.VY {H : ℂ → ℂ} {r M : ℝ} (hr : 0 < r) (hf : DiffContOnCl ℂ H (Metric.ball 2 r))
  (hb : ∀ s ∈ Metric.sphere 2 r, ‖H s‖ ≤ M) (n : ℕ) : |OAI.LargePrimeGaps.Jp H n| ≤ M / r ^ n
```

- `OAI.LargePrimeGaps.Xc` · line 4752 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Xc (R : ℝ) (n : ℕ) : OAI.LargePrimeGaps.Jp (fun s => ↑R / (s - 1)) n = R
```

- `OAI.LargePrimeGaps.XB` · line 4769 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.XB {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F 2) (hG : AnalyticAt ℂ G 2) (n : ℕ) :
  OAI.LargePrimeGaps.Jp (fun s => F s - G s) n = OAI.LargePrimeGaps.Jp F n - OAI.LargePrimeGaps.Jp G n
```

- `OAI.LargePrimeGaps.WU` · line 4778 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.WU {a : ℕ → ℂ} (ha : ∀ (n : ℕ), 0 ≤ a n) (hc : LSeries.abscissaOfAbsConv a < ↑2) (n : ℕ) :
  0 ≤ OAI.LargePrimeGaps.Jp (LSeries a) n
```

- `OAI.LargePrimeGaps.XU` · line 4791 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.XU {a : ℕ → ℂ} (ha : ∀ (n : ℕ), 0 ≤ a n) (ha1 : 1 ≤ a 1) (hc : LSeries.abscissaOfAbsConv a < ↑2) :
  1 ≤ (LSeries a 2).re
```

- `OAI.LargePrimeGaps.WT` · line 4801 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.WT {H : ℂ → ℂ} {a : ℕ → ℂ} {R : ℝ} (ha : ∀ (n : ℕ), 0 ≤ a n) (ha1 : 1 ≤ a 1)
  (hc : LSeries.abscissaOfAbsConv a < ↑2) (he : H =ᶠ[nhds 2] fun s => LSeries a s - ↑R / (s - 1)) :
  1 - R ≤ (H 2).re ∧ ∀ (n : ℕ), -R ≤ OAI.LargePrimeGaps.Jp H n
```

- `OAI.LargePrimeGaps.JaW` · line 4821 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JaW {a : ℕ → ℝ} {R A Q z ε : ℝ} (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 12 * A ≤ Q) (hz : 1 < z)
  (hz1 : z ≤ 5 / 4) (hzε : 60 * (z - 1) ≤ ε) (hb : ∀ (n : ℕ), |a n| ≤ A * Q ^ 4 / (3 / 2) ^ n) (ha0 : 1 - R ≤ a 0)
  (ha : ∀ (n : ℕ), -R ≤ a n) (hv : ∑' (n : ℕ), a n * z ^ n ≤ R / (z - 1)) : (z - 1) / (2 * z) * Q ^ (-ε) ≤ R
```

- `OAI.LargePrimeGaps.Yn` · line 4897 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Yn {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ OAI.LargePrimeGaps.JB s
```

- `OAI.LargePrimeGaps.Uf` · line 4901 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Uf {s : ℂ} (hs : 1 < s.re) : OAI.LargePrimeGaps.JB s = riemannZeta s - 1 / (s - 1)
```

- `OAI.LargePrimeGaps.Uq` · line 4907 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Uq {s : ℂ} (hs : 0 < s.re) :
  DirichletCharacter.LFunctionTrivChar₁ 1 s = (s - 1) * OAI.LargePrimeGaps.JB s + 1
```

- `OAI.LargePrimeGaps.VU` · line 4928 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.VU {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) : OAI.LargePrimeGaps.JB s = riemannZeta s - 1 / (s - 1)
```

- `OAI.LargePrimeGaps.Y7` · line 4938 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Y7 {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
  (hb : ∀ (t : ℝ), 1 < t → ‖OAI.LargePrimeGaps.Je f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
  ‖OAI.LargePrimeGaps.JC f c s‖ ≤ ‖c‖ + ‖s‖ * D / s.re
```

- `OAI.LargePrimeGaps.Yu` · line 4948 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Yu {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7 / 4)) : 1 / 4 ≤ s.re ∧ ‖s‖ ≤ 4
```

- `OAI.LargePrimeGaps.Yw` · line 4957 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Yw {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7 / 4)) : ‖OAI.LargePrimeGaps.JB s‖ ≤ 17
```

- `OAI.LargePrimeGaps.Yj` · line 4967 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Yj {q : ℕ} [NeZero q] {χ : Ja q} (hχ : χ ≠ 1) {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7 / 4)) :
  ‖DirichletCharacter.LFunction χ s‖ ≤ 16 * (↑q + 1)
```

- `OAI.LargePrimeGaps.VF` · line 4983 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.VF {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P {s | 0 < s.re}) :
  DifferentiableOn ℂ (OAI.LargePrimeGaps.J3 P) {s | 0 < s.re}
```

- `OAI.LargePrimeGaps.Y6` · line 4993 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Y6 {P : ℂ → ℂ} {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
  OAI.LargePrimeGaps.J3 P s = riemannZeta s * P s - P 1 / (s - 1)
```

- `OAI.LargePrimeGaps.V3` · line 4998 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.V3 {P : ℂ → ℂ} {B : ℝ} (hP : DifferentiableOn ℂ P {s | 0 < s.re}) (_hB : 0 ≤ B)
  (hb : ∀ s ∈ Metric.closedBall 2 (7 / 4), ‖P s‖ ≤ B) :
  DiffContOnCl ℂ (OAI.LargePrimeGaps.J3 P) (Metric.ball 2 (3 / 2)) ∧
    ∀ s ∈ Metric.closedBall 2 (3 / 2), ‖OAI.LargePrimeGaps.J3 P s‖ ≤ 21 * B
```

- `OAI.LargePrimeGaps.JF.refl` · line 5049 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JF.refl (p : ℕ) (f : ArithmeticFunction ℂ) : OAI.LargePrimeGaps.JF p f f
```

- `OAI.LargePrimeGaps.JF.mul` · line 5051 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JF.mul {p : ℕ} (hp : Nat.Prime p) {f f' g g' : ArithmeticFunction ℂ}
  (hf : OAI.LargePrimeGaps.JF p f f') (hg : OAI.LargePrimeGaps.JF p g g') : OAI.LargePrimeGaps.JF p (f * g) (f' * g')
```

- `OAI.LargePrimeGaps.Q7` · line 5063 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Q7 {p : ℕ} (hp : Nat.Prime p) (k : ℕ) : ↑ArithmeticFunction.zeta (p ^ k) = 1
```

- `OAI.LargePrimeGaps.XL` · line 5067 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.XL {p : ℕ} (hp : Nat.Prime p) (k : ℕ) : 1 (p ^ k) = 0 ^ k
```

- `OAI.LargePrimeGaps.Zy` · line 5077 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Zy {q p : ℕ} (χ : Ja q) (hp : Nat.Prime p) (k : ℕ) :
  (toArithmeticFunction fun x => χ ↑x) (p ^ k) = χ ↑p ^ k
```

- `OAI.LargePrimeGaps.Yh` · line 5081 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Yh {f g : ArithmeticFunction ℂ} (hf : ∀ (n : ℕ), 0 ≤ f n) (hg : ∀ (n : ℕ), 0 ≤ g n) (n : ℕ) :
  0 ≤ (f * g) n
```

- `OAI.LargePrimeGaps.YQ` · line 5091 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.YQ {q r : ℕ} (χ : Ja q) (ψ : Ja r) : (OAI.LargePrimeGaps.JX χ ψ).IsMultiplicative
```

- `OAI.LargePrimeGaps.U5` · line 5098 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.U5 {q r : ℕ} (χ : Ja q) (ψ : Ja r) : OAI.LargePrimeGaps.JX χ ψ = OAI.LargePrimeGaps.JX ψ χ
```

- `OAI.LargePrimeGaps.U4` · line 5105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.U4 {q r p : ℕ} (χ : Ja q) (ψ : Ja r) (hp : Nat.Prime p) (hχ : χ ↑p = 0) :
  OAI.LargePrimeGaps.JF p (OAI.LargePrimeGaps.JX χ ψ) (DirichletCharacter.zetaMul ψ)
```

- `OAI.LargePrimeGaps.QQ` · line 5120 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.QQ {q r p : ℕ} (χ : Ja q) (ψ : Ja r) (hp : Nat.Prime p) (hχ : χ ↑p = 1) :
  OAI.LargePrimeGaps.JF p (OAI.LargePrimeGaps.JX χ ψ) (DirichletCharacter.zetaMul ψ * DirichletCharacter.zetaMul ψ)
```

- `OAI.LargePrimeGaps.Jak` · line 5139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jak {q r p : ℕ} (χ : Ja q) (ψ : Ja r) (hp : Nat.Prime p) (hχ : χ ↑p = -1) (hψ : ψ ↑p = -1) :
  OAI.LargePrimeGaps.JF p (OAI.LargePrimeGaps.JX χ ψ) (DirichletCharacter.zetaMul χ * DirichletCharacter.zetaMul χ)
```

- `OAI.LargePrimeGaps.JaM` · line 5159 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JaM {q r : ℕ} {χ : Ja q} {ψ : Ja r} (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) (n : ℕ) :
  0 ≤ (OAI.LargePrimeGaps.JX χ ψ) n
```

- `OAI.LargePrimeGaps.Jcc` · line 5185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jcc {q : ℕ} {χ : Ja q} (hχ : χ ^ 2 = 1) (a : ZMod q) : (χ a).im = 0
```

- `OAI.LargePrimeGaps.XI` · line 5189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.XI {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hf : ∀ (n : ℕ), (f n).im = 0) (hc : c.im = 0) (hD : 0 ≤ D)
  (hb : ∀ (t : ℝ), 1 < t → ‖OAI.LargePrimeGaps.Je f c t‖ ≤ D) {x : ℝ} (hx : 0 < x) :
  (OAI.LargePrimeGaps.JC f c ↑x).im = 0
```

- `OAI.LargePrimeGaps.ZH` · line 5211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.ZH {q : ℕ} [NeZero q] {χ : Ja q} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {x : ℝ} (hx : 0 < x) :
  (DirichletCharacter.LFunction χ ↑x).im = 0
```

- `OAI.LargePrimeGaps.ZJ` · line 5220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.ZJ {q : ℕ} [NeZero q] (χ : Ja q) {s : ℂ} (hs : 1 < s.re) :
  LSeriesSummable (⇑(toArithmeticFunction fun n => χ ↑n)) s
```

- `OAI.LargePrimeGaps.Wf` · line 5226 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Wf {q : ℕ} [NeZero q] (χ : Ja q) {s : ℂ} (hs : 1 < s.re) :
  LSeries (⇑(toArithmeticFunction fun n => χ ↑n)) s = DirichletCharacter.LFunction χ s
```

- `OAI.LargePrimeGaps.WE` · line 5232 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.WE {s : ℂ} (hs : 1 < s.re) : LSeries (⇑↑ArithmeticFunction.zeta) s = riemannZeta s
```

- `OAI.LargePrimeGaps.UB` · line 5239 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.UB {q : ℕ} [NeZero q] (χ : Ja q) {s : ℂ} (hs : 1 < s.re) :
  LSeries (⇑(DirichletCharacter.zetaMul χ)) s = riemannZeta s * DirichletCharacter.LFunction χ s
```

- `OAI.LargePrimeGaps.Vc` · line 5249 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Vc {q : ℕ} [NeZero q] {χ : Ja q} (hχ2 : χ ^ 2 = 1) {x : ℝ} (hx : 1 < x) :
  0 < (DirichletCharacter.LFunction χ ↑x).re
```

- `OAI.LargePrimeGaps.Qd` · line 5261 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Qd {q : ℕ} [NeZero q] {χ : Ja q} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) :
  0 < (DirichletCharacter.LFunction χ 1).re
```

- `OAI.LargePrimeGaps.WW` · line 5278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.WW {q : ℕ} [NeZero q] {χ : Ja q} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
  (hz : ∀ x ∈ Set.Icc β 1, DirichletCharacter.LFunction χ ↑x ≠ 0) : 0 < (DirichletCharacter.LFunction χ ↑β).re
```

- `OAI.LargePrimeGaps.JaJ` · line 5300 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JaJ {q m : ℕ} (χ : Ja q) (hqm : q ∣ m) {n : ℕ} (hn : n.Coprime m) :
  ((DirichletCharacter.changeLevel hqm) χ) ↑n = χ ↑n
```

- `OAI.LargePrimeGaps.Jbd` · line 5308 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jbd {q r n : ℕ} (χ : Ja q) (ψ : Ja r) : (OAI.LargePrimeGaps.JO χ ψ) ↑n = χ ↑n * ψ ↑n
```

- `OAI.LargePrimeGaps.Jbv` · line 5319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jbv {q r : ℕ} {χ : Ja q} {ψ : Ja r} (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) :
  OAI.LargePrimeGaps.JO χ ψ ^ 2 = 1
```

- `OAI.LargePrimeGaps.Vd` · line 5324 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Vd {q r : ℕ} [NeZero q] [NeZero r] {χ : Ja q} {ψ : Ja r} (hχ : DirichletCharacter.IsPrimitive χ)
  (hψ : DirichletCharacter.IsPrimitive ψ) (hψ2 : ψ ^ 2 = 1) (hqr : q ≠ r) : OAI.LargePrimeGaps.JO χ ψ ≠ 1
```

- `OAI.LargePrimeGaps.YL` · line 5340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.YL {q r : ℕ} (χ : Ja q) (ψ : Ja r) :
  (toArithmeticFunction fun x => (OAI.LargePrimeGaps.JO χ ψ) ↑x) =
    (toArithmeticFunction fun x => χ ↑x).pmul (toArithmeticFunction fun x => ψ ↑x)
```

- `OAI.LargePrimeGaps.YX` · line 5353 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.YX {P : ℂ → ℂ} {a : ℕ → ℂ} {A B Q β ε : ℝ} (hP : DifferentiableOn ℂ P {s | 0 < s.re}) (hB : 0 ≤ B)
  (hb : ∀ s ∈ Metric.closedBall 2 (7 / 4), ‖P s‖ ≤ B) (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 12 * A ≤ Q)
  (hBQ : 21 * B ≤ A * Q ^ 4) (hβ : 3 / 4 ≤ β) (hβ1 : β < 1) (hβε : 60 * (1 - β) ≤ ε) (ha : ∀ (n : ℕ), 0 ≤ a n)
  (ha1 : 1 ≤ a 1) (haC : LSeries.abscissaOfAbsConv a ≤ 1)
  (haP : ∀ (s : ℂ), 1 < s.re → LSeries a s = riemannZeta s * P s) (hvalue : (riemannZeta ↑β * P ↑β).re ≤ 0)
  (hreal : (P 1).im = 0) : (1 - β) / (2 * (2 - β)) * Q ^ (-ε) ≤ (P 1).re
```

- `OAI.LargePrimeGaps.XV` · line 5398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.XV {β : ℝ} (hβ : 99 / 100 ≤ β) (hβ1 : β < 1) : (riemannZeta ↑β).re < 0
```

- `OAI.LargePrimeGaps.We` · line 5413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.We {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (⇑↑ArithmeticFunction.zeta) s
```

- `OAI.LargePrimeGaps.Jbl` · line 5419 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jbl {q r : ℕ} [NeZero q] [NeZero r] (χ : Ja q) (ψ : Ja r) {s : ℂ} (hs : 1 < s.re) :
  LSeriesSummable (⇑(OAI.LargePrimeGaps.JX χ ψ)) s
```

- `OAI.LargePrimeGaps.Jbm` · line 5428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jbm {q r : ℕ} [NeZero q] [NeZero r] (χ : Ja q) (ψ : Ja r) {s : ℂ} (hs : 1 < s.re) :
  LSeries (⇑(OAI.LargePrimeGaps.JX χ ψ)) s =
    riemannZeta s *
      (DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction ψ s *
        DirichletCharacter.LFunction (OAI.LargePrimeGaps.JO χ ψ) s)
```

- `OAI.LargePrimeGaps.VI` · line 5444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.VI {q : ℕ} [NeZero q] {χ : Ja q} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {β ε : ℝ} (hβ : 99 / 100 ≤ β)
  (hβ1 : β < 1) (hβε : 60 * (1 - β) ≤ ε) (hq : 4032 ≤ ↑q + 1)
  (hz : ∀ x ∈ Set.Icc β 1, DirichletCharacter.LFunction χ ↑x ≠ 0) :
  (1 - β) / (2 * (2 - β)) * (↑q + 1) ^ (-ε) ≤ ‖DirichletCharacter.LFunction χ 1‖
```

- `OAI.LargePrimeGaps.Jbk` · line 5466 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jbk {q r : ℕ} [NeZero q] [NeZero r] {χ : Ja q} {ψ : Ja r} (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
  (hp : OAI.LargePrimeGaps.JO χ ψ ≠ 1) {s : ℂ} (hs : s ∈ Metric.closedBall 2 (7 / 4)) :
  ‖DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction ψ s *
        DirichletCharacter.LFunction (OAI.LargePrimeGaps.JO χ ψ) s‖ ≤
    16 ^ 3 * (↑q + 1) ^ 2 * (↑r + 1) ^ 2
```

- `OAI.LargePrimeGaps.Ub` · line 5484 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Ub {q r : ℕ} [NeZero q] [NeZero r] {χ : Ja q} {ψ : Ja r} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) (hψ : ψ ≠ 1)
  (hψ2 : ψ ^ 2 = 1) (hp : OAI.LargePrimeGaps.JO ψ χ ≠ 1) {β ε : ℝ} (hβ : 3 / 4 ≤ β) (hβ1 : β < 1)
  (hβε : 60 * (1 - β) ≤ ε) (hq : 12 * (21 * 16 ^ 3 * (↑r + 1) ^ 2) ≤ ↑q + 1) (hq1 : 2 ≤ ↑q + 1)
  (hz : DirichletCharacter.LFunction ψ ↑β = 0) :
  (1 - β) / (2 * (2 - β)) * (↑q + 1) ^ (-ε) ≤
    ‖DirichletCharacter.LFunction ψ 1‖ * ‖DirichletCharacter.LFunction χ 1‖ *
      ‖DirichletCharacter.LFunction (OAI.LargePrimeGaps.JO ψ χ) 1‖
```

- `OAI.LargePrimeGaps.X6` · line 5519 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.X6 {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
  ∃ c Q₀,
    0 < c ∧
      ∀ (q : ℕ) [inst : NeZero q] (χ : Ja q),
        DirichletCharacter.IsPrimitive χ →
          χ ≠ 1 → χ ^ 2 = 1 → Q₀ ≤ ↑q + 1 → c * (↑q + 1) ^ (-ε) ≤ ‖DirichletCharacter.LFunction χ 1‖
```

- `OAI.LargePrimeGaps.XR` · line 5601 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.XR.{u_1} {ι : Type u_1} (S : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ S, 0 < f i) :
  ∃ c, 0 < c ∧ ∀ i ∈ S, c ≤ f i
```

- `OAI.LargePrimeGaps.UV` · line 5614 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.UV (N : ℕ) :
  ∃ c, 0 < c ∧ ∀ (q : ℕ) [inst : NeZero q] (χ : Ja q), q ≤ N → χ ≠ 1 → c ≤ ‖DirichletCharacter.LFunction χ 1‖
```

- `OAI.LargePrimeGaps.Jcg` · line 5632 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jcg {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
  ∃ c,
    0 < c ∧
      ∀ (q : ℕ) [inst : NeZero q] (χ : Ja q),
        DirichletCharacter.IsPrimitive χ → χ ≠ 1 → χ ^ 2 = 1 → c * (↑q + 1) ^ (-ε) ≤ ‖DirichletCharacter.LFunction χ 1‖
```

- `OAI.LargePrimeGaps.QC` · line 5651 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.QC {f : ℕ → ℂ} {q : ℕ} {D : ℝ} (hq : 0 < q) (hD : 0 ≤ D) (hp : ∀ (n : ℕ), f (q + n) = f n)
  (hz : ∑ n ∈ Finset.range q, f n = 0) (hb : ∀ (n : ℕ), ‖f n‖ ≤ D) (N : ℕ) : ‖∑ n ∈ Finset.range N, f n‖ ≤ ↑q * D
```

- `OAI.LargePrimeGaps.W3` · line 5670 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.W3 {q : ℕ} [NeZero q] (χ : Ja q) : ‖OAI.LargePrimeGaps.Yg χ‖ ≤ 1
```

- `OAI.LargePrimeGaps.JbC` · line 5679 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JbC {q : ℕ} [NeZero q] {χ : Ja q} (hχ : χ ≠ 1) : OAI.LargePrimeGaps.Yg χ = 0
```

- `OAI.LargePrimeGaps.Vy` · line 5682 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Vy {q : ℕ} [NeZero q] (χ : Ja q) {t : ℝ} (ht : 1 ≤ t) :
  ‖OAI.LargePrimeGaps.Je (OAI.LargePrimeGaps.JA fun n => χ ↑n) (OAI.LargePrimeGaps.Yg χ) t‖ ≤ 2 * ↑q + 3
```

- `OAI.LargePrimeGaps.W4` · line 5723 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.W4 {q : ℕ} [NeZero q] (χ : Ja q) {s : ℂ} (hs : 1 < s.re) :
  DirichletCharacter.LFunction χ s =
    OAI.LargePrimeGaps.JC (OAI.LargePrimeGaps.JA fun n => χ ↑n) (OAI.LargePrimeGaps.Yg χ) s +
      OAI.LargePrimeGaps.Yg χ / (s - 1)
```

- `OAI.LargePrimeGaps.Yi` · line 5731 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Yi {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
  ∃ K,
    0 < K ∧
      ∀ (q : ℕ) [inst : NeZero q] (χ : Ja q),
        χ ≠ 1 →
          ∀ (s : ℂ),
            1 - ε / 2 ≤ s.re → ‖deriv (DirichletCharacter.LFunction χ) s‖ ≤ K * ((↑q + 2) * (‖s‖ + 2)) ^ (2 * ε)
```

- `OAI.LargePrimeGaps.W2` · line 5750 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.W2 {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
  ∃ K,
    1 ≤ K ∧
      ∀ (q : ℕ) [inst : NeZero q] (χ : Ja q) (t : ℝ),
        (∀ (s : ℂ),
            1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖OAI.LargePrimeGaps.ZE χ s‖ ≤ K * ((↑q + 2) * (|t| + 2)) ^ (2 * ε)) ∧
          (χ ≠ 1 →
            ∀ (s : ℂ),
              1 ≤ s.re →
                ‖s‖ + 2 ≤ 4 * (|t| + 2) →
                  ‖deriv (DirichletCharacter.LFunction χ) s‖ ≤ K * ((↑q + 2) * (|t| + 2)) ^ (2 * ε))
```

- `OAI.LargePrimeGaps.YH` · line 5793 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.YH {f : ℂ → ℂ} {t D : ℝ} (hf : Differentiable ℂ f)
  (hb : ∀ (s : ℂ), 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv f s‖ ≤ D) {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re)
  (hzn : ‖z‖ + 2 ≤ 4 * (|t| + 2)) (hwn : ‖w‖ + 2 ≤ 4 * (|t| + 2)) : ‖f z - f w‖ ≤ D * ‖z - w‖
```

- `OAI.LargePrimeGaps.Vj` · line 5807 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Vj {a D E : ℝ} (ha : 0 ≤ a) (hD : 1 ≤ D) (hE : 1 ≤ E)
  (h : ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → 1 ≤ (2 * D / δ) ^ 3 * (a + D * δ) ^ 4 * E) : 1 / (256 * D ^ 6 * E) ≤ a
```

- `OAI.LargePrimeGaps.JR` · line 5830 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JR {δ t u : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hu : |u| ≤ 2 * |t|) :
  ‖1 + ↑δ + Complex.I * ↑u‖ + 2 ≤ 4 * (|t| + 2)
```

- `OAI.LargePrimeGaps.J0` · line 5839 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.J0 {q : ℕ} [NeZero q] (χ : Ja q) {s : ℂ} (hs : 1 < s.re) :
  ‖DirichletCharacter.LFunction χ s‖ ≤ ‖OAI.LargePrimeGaps.ZE χ s‖ + 1 / ‖s - 1‖
```

- `OAI.LargePrimeGaps.Uz` · line 5849 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Uz {q : ℕ} [NeZero q] {χ : Ja q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
  OAI.LargePrimeGaps.ZE χ s = DirichletCharacter.LFunction χ s
```

- `OAI.LargePrimeGaps.Ut` · line 5853 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Ut {q : ℕ} [NeZero q] {χ : Ja q} (hχ : χ ≠ 1) {t c K P : ℝ} (hc : 0 < c) (_hc1 : c ≤ 1) (hK : 1 ≤ K)
  (hP : 1 ≤ P) (hr : ∀ (ψ : Ja q) (s : ℂ), 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖OAI.LargePrimeGaps.ZE ψ s‖ ≤ K * P)
  (hd : ∀ (s : ℂ), 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv (DirichletCharacter.LFunction χ) s‖ ≤ K * P)
  (hsi : χ ^ 2 = 1 → c / P ≤ ‖DirichletCharacter.LFunction χ 1‖) :
  min (c / 2) (1 / (256 * K ^ 6 * (K + K / c))) / P ^ 8 ≤ ‖DirichletCharacter.LFunction χ (1 + Complex.I * ↑t)‖
```

- `OAI.LargePrimeGaps.Q0` · line 5958 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Q0 {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
  ∃ c,
    0 < c ∧
      ∀ (q : ℕ) [inst : NeZero q] (χ : Ja q),
        DirichletCharacter.IsPrimitive χ →
          χ ≠ 1 → ∀ (t : ℝ), c * ((↑q + 2) * (|t| + 2)) ^ (-ε) ≤ ‖DirichletCharacter.LFunction χ (1 + Complex.I * ↑t)‖
```

- `OAI.LargePrimeGaps.VT` · line 6000 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.VT {q : ℕ} [NeZero q] (χ : Ja q) {t K P δ : ℝ} (hK : 1 ≤ K) (hP : 1 ≤ P) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
  (hr : ∀ (ψ : Ja q) (s : ℂ), 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖OAI.LargePrimeGaps.ZE ψ s‖ ≤ K * P) :
  δ / (2 * K * P) ≤ ‖DirichletCharacter.LFunction χ (1 + ↑δ + Complex.I * ↑t)‖
```

- `OAI.LargePrimeGaps.V7` · line 6032 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.V7 {q : ℕ} [NeZero q] {χ : Ja q} (hχ : χ ≠ 1) {t c K P δ : ℝ} (hc : 0 < c) (hK : 1 ≤ K) (hP : 1 ≤ P)
  (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
  (hr : ∀ (ψ : Ja q) (s : ℂ), 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖OAI.LargePrimeGaps.ZE ψ s‖ ≤ K * P)
  (hd : ∀ (s : ℂ), 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv (DirichletCharacter.LFunction χ) s‖ ≤ K * P)
  (hl : c / P ≤ ‖DirichletCharacter.LFunction χ (1 + Complex.I * ↑t)‖) :
  c / (4 * K ^ 2) / P ^ 3 ≤ ‖DirichletCharacter.LFunction χ (1 + ↑δ + Complex.I * ↑t)‖
```

- `OAI.LargePrimeGaps.QE` · line 6074 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.QE {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
  ∃ c,
    0 < c ∧
      ∀ (q : ℕ) [inst : NeZero q] (χ : Ja q),
        DirichletCharacter.IsPrimitive χ →
          χ ≠ 1 →
            ∀ (σ t : ℝ),
              1 ≤ σ → σ ≤ 2 → c * ((↑q + 2) * (|t| + 2)) ^ (-ε) ≤ ‖DirichletCharacter.LFunction χ (↑σ + Complex.I * ↑t)‖
```

- `OAI.LargePrimeGaps.Ug` · line 6104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Ug {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
  ∃ K,
    1 ≤ K ∧
      ∀ (s : ℂ),
        1 - ε / 2 ≤ s.re →
          ‖OAI.LargePrimeGaps.JB s‖ ≤ K * (‖s‖ + 2) ^ (2 * ε) ∧
            ‖deriv OAI.LargePrimeGaps.JB s‖ ≤ K * (‖s‖ + 2) ^ (2 * ε)
```

- `OAI.LargePrimeGaps.Xs` · line 6134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Xs {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
  deriv riemannZeta s = deriv OAI.LargePrimeGaps.JB s - 1 / (s - 1) ^ 2
```

- `OAI.LargePrimeGaps.YN` · line 6145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.YN {f : ℂ → ℂ} {t D : ℝ} (hf : ∀ (s : ℂ), 1 ≤ s.re → s.im = t → DifferentiableAt ℂ f s)
  (hb : ∀ (s : ℂ), 1 ≤ s.re → s.im = t → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv f s‖ ≤ D) {z w : ℂ} (hz : 1 ≤ z.re)
  (hw : 1 ≤ w.re) (hzt : z.im = t) (hwt : w.im = t) (hzn : ‖z‖ + 2 ≤ 4 * (|t| + 2)) (hwn : ‖w‖ + 2 ≤ 4 * (|t| + 2)) :
  ‖f z - f w‖ ≤ D * ‖z - w‖
```

- `OAI.LargePrimeGaps.W5` · line 6160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.W5 {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
  ∃ K,
    1 ≤ K ∧
      ∀ (t : ℝ),
        1 ≤ |t| →
          (∀ (ψ : Ja 1) (s : ℂ),
              1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖OAI.LargePrimeGaps.ZE ψ s‖ ≤ K * (|t| + 2) ^ (2 * ε)) ∧
            ∀ (s : ℂ), 1 ≤ s.re → s.im = t → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv riemannZeta s‖ ≤ K * (|t| + 2) ^ (2 * ε)
```

- `OAI.LargePrimeGaps.Ql` · line 6205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Ql {t K P : ℝ} (ht : 1 ≤ |t|) (hK : 1 ≤ K) (hP : 1 ≤ P)
  (hr : ∀ (ψ : Ja 1) (s : ℂ), 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖OAI.LargePrimeGaps.ZE ψ s‖ ≤ K * P)
  (hd : ∀ (s : ℂ), 1 ≤ s.re → s.im = t → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv riemannZeta s‖ ≤ K * P) :
  1 / (512 * K ^ 7) / P ^ 7 ≤ ‖riemannZeta (1 + Complex.I * ↑t)‖
```

- `OAI.LargePrimeGaps.XW` · line 6268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.XW {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
  ∃ c, 0 < c ∧ ∀ (t : ℝ), 1 ≤ |t| → c * (|t| + 2) ^ (-ε) ≤ ‖riemannZeta (1 + Complex.I * ↑t)‖
```

- `OAI.LargePrimeGaps.U7` · line 6289 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.U7 {t c K P δ : ℝ} (ht : 1 ≤ |t|) (hc : 0 < c) (hK : 1 ≤ K) (hP : 1 ≤ P) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
  (hr : ∀ (ψ : Ja 1) (s : ℂ), 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖OAI.LargePrimeGaps.ZE ψ s‖ ≤ K * P)
  (hd : ∀ (s : ℂ), 1 ≤ s.re → s.im = t → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv riemannZeta s‖ ≤ K * P)
  (hl : c / P ≤ ‖riemannZeta (1 + Complex.I * ↑t)‖) : c / (4 * K ^ 2) / P ^ 3 ≤ ‖riemannZeta (1 + ↑δ + Complex.I * ↑t)‖
```

- `OAI.LargePrimeGaps.Xr` · line 6338 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Xr {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
  ∃ c, 0 < c ∧ ∀ (σ t : ℝ), 1 ≤ σ → σ ≤ 2 → 1 ≤ |t| → c * (|t| + 2) ^ (-ε) ≤ ‖riemannZeta (↑σ + Complex.I * ↑t)‖
```

- `OAI.LargePrimeGaps.UG` · line 6367 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.UG {s : ℂ} (hs : 0 < s.re) :
  deriv (OAI.LargePrimeGaps.Jd 1) s = OAI.LargePrimeGaps.JB s + (s - 1) * deriv OAI.LargePrimeGaps.JB s
```

- `OAI.LargePrimeGaps.Xh` · line 6376 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Xh {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
  ∃ K, 0 < K ∧ ∀ (s : ℂ), 1 - ε / 4 ≤ s.re → ‖deriv (OAI.LargePrimeGaps.Jd 1) s‖ ≤ K * (‖s‖ + 2) * (‖s‖ + 2) ^ ε
```

- `OAI.LargePrimeGaps.XJ` · line 6394 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.XJ {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
  ∃ c,
    0 < c ∧ ∀ (σ t : ℝ), 1 ≤ σ → σ ≤ 2 → c * (|t| + 2) / (|t| + 2) ^ ε ≤ ‖OAI.LargePrimeGaps.Jd 1 (↑σ + Complex.I * ↑t)‖
```

- `OAI.LargePrimeGaps.Va` · line 6459 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Va {z w : ℂ} {r : ℝ} (hz : 1 ≤ z.re) (hr : r ≤ 1 / 4) (hw : w ∈ Metric.closedBall z r) :
  w ≠ 0 ∧ w + 1 ≠ 0 ∧ (|z.im| + 2) ^ 2 ≤ 16 * ‖w‖ * ‖w + 1‖
```

- `OAI.LargePrimeGaps.JbT` · line 6493 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JbT {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 4) (hm : 0 < m) (hM : 0 ≤ M)
  (hz : 1 ≤ z.re) (hf : ∀ w ∈ Metric.closedBall z r, AnalyticAt ℂ f w)
  (hb : ∀ w ∈ Metric.closedBall z r, ‖deriv f w‖ ≤ M) (hl : m ≤ ‖f z‖) (hMr : M * r ≤ m / 2) :
  (∀ w ∈ Metric.closedBall z r, f w ≠ 0) ∧
    DiffContOnCl ℂ (OAI.LargePrimeGaps.JW f) (Metric.ball z r) ∧
      ∀ w ∈ Metric.closedBall z r, ‖OAI.LargePrimeGaps.JW f w‖ ≤ 32 * M / m / (|z.im| + 2) ^ 2
```

- `OAI.LargePrimeGaps.V8` · line 6533 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.V8 {f : ℂ → ℂ} {z : ℂ} {r m M : ℝ} (n : ℕ) (hr : 0 < r) (hr1 : r ≤ 1 / 4) (hm : 0 < m) (hM : 0 ≤ M)
  (hz : 1 ≤ z.re) (hf : ∀ w ∈ Metric.closedBall z r, AnalyticAt ℂ f w)
  (hb : ∀ w ∈ Metric.closedBall z r, ‖deriv f w‖ ≤ M) (hl : m ≤ ‖f z‖) (hMr : M * r ≤ m / 2) :
  ‖iteratedDeriv n (OAI.LargePrimeGaps.JW f) z‖ ≤ ↑n.factorial * (32 * M / m / (|z.im| + 2) ^ 2) / r ^ n
```

- `OAI.LargePrimeGaps.Vs` · line 6543 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Vs {f : ℂ → ℂ} {z : ℂ} {P W c K d : ℝ} (n : ℕ) (hP : 1 ≤ P) (hW : 0 < W) (hc : 0 < c) (hK : 0 < K)
  (hd : 0 < d) (hd1 : d ≤ 1 / 4) (hKd : K * d ≤ c / 2) (hz : 1 ≤ z.re)
  (hf : ∀ w ∈ Metric.closedBall z (d / P ^ 2), AnalyticAt ℂ f w)
  (hb : ∀ w ∈ Metric.closedBall z (d / P ^ 2), ‖deriv f w‖ ≤ K * W * P) (hl : c * W / P ≤ ‖f z‖) :
  ‖iteratedDeriv n (OAI.LargePrimeGaps.JW f) z‖ ≤
    ↑n.factorial * (32 * K / c) / d ^ n * P ^ (2 * n + 2) / (|z.im| + 2) ^ 2
```

- `OAI.LargePrimeGaps.VQ` · line 6565 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.VQ {σ t d P η : ℝ} (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2) (hP : 1 ≤ P) (hd : 0 ≤ d) (hd1 : d ≤ 1 / 4)
  (hdη : d ≤ η / 4) {w : ℂ} (hw : w ∈ Metric.closedBall (↑σ + Complex.I * ↑t) (d / P ^ 2)) :
  1 - η / 4 ≤ w.re ∧ ‖w‖ + 2 ≤ 3 * (|t| + 2)
```

- `OAI.LargePrimeGaps.Us` · line 6582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Us (n : ℕ) :
  ∃ D,
    0 < D ∧
      ∀ (q : ℕ) [inst : NeZero q] (χ : Ja q),
        DirichletCharacter.IsPrimitive χ →
          χ ≠ 1 →
            ∀ (σ t : ℝ),
              1 ≤ σ →
                σ ≤ 2 →
                  ‖iteratedDeriv n (OAI.LargePrimeGaps.JW (DirichletCharacter.LFunction χ)) (↑σ + Complex.I * ↑t)‖ ≤
                    D * (↑q + 2) ^ (1 / 2) * (|t| + 2) ^ (-(3 / 2))
```

- `OAI.LargePrimeGaps.Z5` · line 6659 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Z5 {s : ℂ} (hs : 0 < s.re) : HasMellin OAI.LargePrimeGaps.JE s (1 / (s * (s + 1)))
```

- `OAI.LargePrimeGaps.Uo` · line 6675 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Uo {x : ℝ} (hx : 0 < x) : OAI.LargePrimeGaps.JE x = ↑(max (1 - x) 0)
```

- `OAI.LargePrimeGaps.Ye` · line 6680 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Ye {x : ℝ} (hx : 0 < x) : ContinuousAt OAI.LargePrimeGaps.JE x
```

- `OAI.LargePrimeGaps.Xf` · line 6686 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Xf {s : ℂ} (hs : 1 ≤ s.re) : ‖1 / (s * (s + 1))‖ ≤ 2 / (1 + s.im ^ 2)
```

- `OAI.LargePrimeGaps.ZG` · line 6698 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.ZG {σ : ℝ} (hσ : 1 ≤ σ) :
  Complex.VerticalIntegrable (fun s => 1 / (s * (s + 1))) σ MeasureTheory.volume
```

- `OAI.LargePrimeGaps.XG` · line 6720 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.XG {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x) :
  mellinInv σ (fun s => 1 / (s * (s + 1))) x = OAI.LargePrimeGaps.JE x
```

- `OAI.LargePrimeGaps.Qx` · line 6733 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Qx (n : ℕ) :
  ∃ D,
    0 < D ∧
      ∀ (σ t : ℝ),
        1 ≤ σ →
          σ ≤ 2 →
            ‖iteratedDeriv n (OAI.LargePrimeGaps.JW (OAI.LargePrimeGaps.Jd 1)) (↑σ + Complex.I * ↑t)‖ ≤
              D * (|t| + 2) ^ (-(3 / 2))
```

- `OAI.LargePrimeGaps.Jay` · line 6800 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jay (n : ℕ) :
  ∃ D,
    0 < D ∧
      ∀ (q : ℕ) [inst : NeZero q] (χ : Ja q),
        DirichletCharacter.IsPrimitive χ →
          ∀ (σ t : ℝ),
            1 ≤ σ →
              σ ≤ 2 →
                ‖iteratedDeriv n (OAI.LargePrimeGaps.JW (OAI.LargePrimeGaps.Jd χ)) (↑σ + Complex.I * ↑t)‖ ≤
                  D * (↑q + 2) ^ (1 / 2) * (|t| + 2) ^ (-(3 / 2))
```

- `OAI.LargePrimeGaps.Yx` · line 6827 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Yx {q : ℕ} [NeZero q] (χ : Ja q) {s : ℂ} (hs : 1 ≤ s.re) :
  AnalyticAt ℂ (OAI.LargePrimeGaps.JW (OAI.LargePrimeGaps.Jd χ)) s
```

- `OAI.LargePrimeGaps.Ud` · line 6839 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Ud {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (n : ℕ) : AnalyticAt ℂ (iteratedDeriv n f) z
```

- `OAI.LargePrimeGaps.Ja9` · line 6845 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Ja9 {f : ℂ → ℂ} {z a : ℂ} (hf : ∀ (t : ℝ), AnalyticAt ℂ f (z + a * ↑t)) :
  ContDiff ℝ ⊤ fun t => f (z + a * ↑t)
```

- `OAI.LargePrimeGaps.Q9` · line 6854 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Q9 {f : ℂ → ℂ} {z a : ℂ} (hf : ∀ (t : ℝ), AnalyticAt ℂ f (z + a * ↑t)) (n : ℕ) :
  (iteratedDeriv n fun t => f (z + a * ↑t)) = fun t => a ^ n * iteratedDeriv n f (z + a * ↑t)
```

- `OAI.LargePrimeGaps.Wo` · line 6871 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Wo : MeasureTheory.Integrable OAI.LargePrimeGaps.ZM MeasureTheory.volume
```

- `OAI.LargePrimeGaps.Wb` · line 6876 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Wb {g : ℝ → ℂ} {M : ℝ} (hg : Continuous g) (hb : ∀ (t : ℝ), ‖g t‖ ≤ M * OAI.LargePrimeGaps.ZM t) :
  MeasureTheory.Integrable g MeasureTheory.volume
```

- `OAI.LargePrimeGaps.UP` · line 6880 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.UP {g : ℝ → ℂ} {M : ℝ} (hg : Continuous g) (hb : ∀ (t : ℝ), ‖g t‖ ≤ M * OAI.LargePrimeGaps.ZM t) :
  ∫ (t : ℝ), ‖g t‖ ≤ M * ∫ (t : ℝ), OAI.LargePrimeGaps.ZM t
```

- `OAI.LargePrimeGaps.JbA` · line 6887 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JbA {g : ℝ → ℂ} (hg : ContDiff ℝ ⊤ g)
  (hi : ∀ (n : ℕ), MeasureTheory.Integrable (iteratedDeriv n g) MeasureTheory.volume) (n : ℕ) {M u : ℝ}
  (hb : ∫ (t : ℝ), ‖iteratedDeriv n g t‖ ≤ M) (hu : 0 < |u|) : ‖FourierTransformInv.fourierInv g u‖ ≤ M / |u| ^ n
```

- `OAI.LargePrimeGaps.JaF` · line 6908 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JaF (σ : ℝ) (f : ℂ → ℂ) (a : ℂ) (x : ℝ) : mellinInv σ (fun s => a * f s) x = a * mellinInv σ f x
```

- `OAI.LargePrimeGaps.Jad` · line 6912 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jad {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 0 < y) (a : ℕ → ℂ) (n : ℕ) :
  mellinInv σ (fun s => LSeries.term a s n / (s * (s + 1))) y =
    if n = 0 then 0 else a n * OAI.LargePrimeGaps.JE (↑n * y)
```

- `OAI.LargePrimeGaps.YD` · line 6931 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.YD {σ y : ℝ} (hy : 0 < y) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
  ‖↑y ^ (-(↑σ + ↑t * Complex.I)) *
        (LSeries.term a (↑σ + ↑t * Complex.I) n / ((↑σ + ↑t * Complex.I) * (↑σ + ↑t * Complex.I + 1)))‖ =
    y ^ (-σ) * ‖LSeries.term a (↑σ) n‖ * ‖1 / ((↑σ + ↑t * Complex.I) * (↑σ + ↑t * Complex.I + 1))‖
```

- `OAI.LargePrimeGaps.V1` · line 6939 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.V1 {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 0 < y) (a : ℕ → ℂ) (ha : LSeriesSummable a ↑σ) :
  (∀ (n : ℕ),
      MeasureTheory.Integrable
        (fun t =>
          ↑y ^ (-(↑σ + ↑t * Complex.I)) *
            (LSeries.term a (↑σ + ↑t * Complex.I) n / ((↑σ + ↑t * Complex.I) * (↑σ + ↑t * Complex.I + 1))))
        MeasureTheory.volume) ∧
    Summable fun n =>
      ∫ (t : ℝ),
        ‖↑y ^ (-(↑σ + ↑t * Complex.I)) *
            (LSeries.term a (↑σ + ↑t * Complex.I) n / ((↑σ + ↑t * Complex.I) * (↑σ + ↑t * Complex.I + 1)))‖
```

- `OAI.LargePrimeGaps.Q1` · line 6970 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Q1 {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 0 < y) (a : ℕ → ℂ) (ha : LSeriesSummable a ↑σ) :
  mellinInv σ (fun s => LSeries a s / (s * (s + 1))) y =
    ∑' (n : ℕ), if n = 0 then 0 else a n * OAI.LargePrimeGaps.JE (↑n * y)
```

- `OAI.LargePrimeGaps.Jat` · line 6986 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jat {x : ℝ} (hx : 0 < x) (a : ℕ → ℂ) :
  (∑' (n : ℕ), if n = 0 then 0 else a n * OAI.LargePrimeGaps.JE (↑n * (1 / x))) = OAI.LargePrimeGaps.YR a x
```

- `OAI.LargePrimeGaps.JaV` · line 7011 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JaV {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x) (a : ℕ → ℂ) (ha : LSeriesSummable a ↑σ) :
  mellinInv σ (fun s => LSeries a s / (s * (s + 1))) (1 / x) = OAI.LargePrimeGaps.YR a x
```

- `OAI.LargePrimeGaps.Wc` · line 7019 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Wc {s : ℂ} (hs : 1 < s.re) : HasMellin OAI.LargePrimeGaps.Zs s (1 / ((s - 1) * s * (s + 1)))
```

- `OAI.LargePrimeGaps.V6` · line 7043 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.V6 {y : ℝ} (hy : 0 < y) : ContinuousAt OAI.LargePrimeGaps.Zs y
```

- `OAI.LargePrimeGaps.YE` · line 7052 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.YE {σ : ℝ} (hσ : 1 < σ) :
  Complex.VerticalIntegrable (fun s => 1 / ((s - 1) * s * (s + 1))) σ MeasureTheory.volume
```

- `OAI.LargePrimeGaps.JaC` · line 7072 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JaC {σ y : ℝ} (hσ : 1 < σ) (hy : 0 < y) :
  mellinInv σ (fun s => 1 / ((s - 1) * s * (s + 1))) y = OAI.LargePrimeGaps.Zs y
```

- `OAI.LargePrimeGaps.JaD` · line 7084 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.JaD {x : ℝ} (hx : 1 ≤ x) : OAI.LargePrimeGaps.Zs (1 / x) = ↑(x / 2 - 1 + 1 / (2 * x))
```

- `OAI.LargePrimeGaps.Vr` · line 7096 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Vr {σ y : ℝ} (hy : 0 < y) {f : ℂ → ℂ} (hf : Complex.VerticalIntegrable f σ MeasureTheory.volume) :
  MeasureTheory.Integrable (fun t => ↑y ^ (-(↑σ + ↑t * Complex.I)) * f (↑σ + ↑t * Complex.I)) MeasureTheory.volume
```

- `OAI.LargePrimeGaps.Wt` · line 7108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Wt {σ y : ℝ} (hy : 0 < y) {f g : ℂ → ℂ} (hf : Complex.VerticalIntegrable f σ MeasureTheory.volume)
  (hg : Complex.VerticalIntegrable g σ MeasureTheory.volume) :
  mellinInv σ (fun s => f s + g s) y = mellinInv σ f y + mellinInv σ g y
```

- `OAI.LargePrimeGaps.Y9` · line 7117 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Y9 {q : ℕ} [NeZero q] (χ : Ja q) {σ : ℝ} (hσ : 1 ≤ σ) : ContDiff ℝ ⊤ (OAI.LargePrimeGaps.Zb χ σ)
```

- `OAI.LargePrimeGaps.Vt` · line 7129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Vt {q : ℕ} [NeZero q] (χ : Ja q) {σ : ℝ} (hσ : 1 ≤ σ) (n : ℕ) (t : ℝ) :
  iteratedDeriv n (OAI.LargePrimeGaps.Zb χ σ) t =
    (2 * ↑Real.pi * Complex.I) ^ n *
      iteratedDeriv n (OAI.LargePrimeGaps.JW (OAI.LargePrimeGaps.Jd χ)) (↑σ + 2 * ↑Real.pi * ↑t * Complex.I)
```

- `OAI.LargePrimeGaps.WP` · line 7144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.WP (n : ℕ) :
  ∃ D,
    0 < D ∧
      ∀ (q : ℕ) [inst : NeZero q] (χ : Ja q),
        DirichletCharacter.IsPrimitive χ →
          ∀ (σ t : ℝ),
            1 ≤ σ →
              σ ≤ 2 → ‖iteratedDeriv n (OAI.LargePrimeGaps.Zb χ σ) t‖ ≤ D * (↑q + 2) ^ (1 / 2) * OAI.LargePrimeGaps.ZM t
```

- `OAI.LargePrimeGaps.YM` · line 7169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.YM {q : ℕ} [NeZero q] (χ : Ja q) (hp : DirichletCharacter.IsPrimitive χ) {σ : ℝ} (hσ : 1 ≤ σ)
  (hσ2 : σ ≤ 2) (n : ℕ) : MeasureTheory.Integrable (iteratedDeriv n (OAI.LargePrimeGaps.Zb χ σ)) MeasureTheory.volume
```

- `OAI.LargePrimeGaps.QG` · line 7177 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.QG (n : ℕ) :
  ∃ D,
    0 < D ∧
      ∀ (q : ℕ) [inst : NeZero q] (χ : Ja q),
        DirichletCharacter.IsPrimitive χ →
          ∀ (σ x : ℝ),
            1 ≤ σ →
              σ ≤ 2 →
                1 < x →
                  ‖mellinInv σ (OAI.LargePrimeGaps.JW (OAI.LargePrimeGaps.Jd χ)) (1 / x)‖ ≤
                    D * (↑q + 2) ^ (1 / 2) * x ^ σ / Real.log x ^ n
```

- `OAI.LargePrimeGaps.QO` · line 7215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.QO {q : ℕ} (χ : Ja q) : ‖OAI.LargePrimeGaps.Zk χ‖ ≤ 1
```

- `OAI.LargePrimeGaps.Jbw` · line 7219 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jbw {q : ℕ} (χ : Ja q) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (OAI.LargePrimeGaps.J4 χ) s
```

- `OAI.LargePrimeGaps.Jav` · line 7222 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jav {q : ℕ} [NeZero q] (χ : Ja q) (n : ℕ) : ‖OAI.LargePrimeGaps.J4 χ n‖ ≤ Real.log ↑n
```

- `OAI.LargePrimeGaps.Jau` · line 7229 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jau {q : ℕ} [NeZero q] (χ : Ja q) {s : ℂ} (hs : 1 < s.re) :
  LSeries (OAI.LargePrimeGaps.J4 χ) s / (s * (s + 1)) =
    OAI.LargePrimeGaps.JW (OAI.LargePrimeGaps.Jd χ) s + OAI.LargePrimeGaps.Zk χ * (1 / ((s - 1) * s * (s + 1)))
```

- `OAI.LargePrimeGaps.Uu` · line 7241 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Uu {q : ℕ} [NeZero q] (χ : Ja q) (hp : DirichletCharacter.IsPrimitive χ) {σ : ℝ} (hσ : 1 ≤ σ)
  (hσ2 : σ ≤ 2) : Complex.VerticalIntegrable (OAI.LargePrimeGaps.JW (OAI.LargePrimeGaps.Jd χ)) σ MeasureTheory.volume
```

- `OAI.LargePrimeGaps.X8` · line 7256 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.X8 {q : ℕ} [NeZero q] (χ : Ja q) (hp : DirichletCharacter.IsPrimitive χ) {σ x : ℝ} (hσ : 1 < σ)
  (hσ2 : σ ≤ 2) (hx : 0 < x) :
  mellinInv σ (OAI.LargePrimeGaps.JW (OAI.LargePrimeGaps.Jd χ)) (1 / x) =
    OAI.LargePrimeGaps.YR (OAI.LargePrimeGaps.J4 χ) x - OAI.LargePrimeGaps.Zk χ * OAI.LargePrimeGaps.Zs (1 / x)
```

- `OAI.LargePrimeGaps.Xi` · line 7278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Xi (n : ℕ) :
  ∃ D,
    0 < D ∧
      ∀ (q : ℕ) [NeZero q] (χ : Ja q),
        DirichletCharacter.IsPrimitive χ →
          ∀ (σ x : ℝ),
            1 < σ →
              σ ≤ 2 →
                1 < x →
                  ‖OAI.LargePrimeGaps.YR (OAI.LargePrimeGaps.J4 χ) x - OAI.LargePrimeGaps.Zk χ * ↑x / 2‖ ≤
                    D * (↑q + 2) ^ (1 / 2) * x ^ σ / Real.log x ^ n + 1
```

- `OAI.LargePrimeGaps.Xu` · line 7307 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Xu {x h : ℝ} (hh : 0 ≤ h) (a : ℕ → ℂ) :
  OAI.LargePrimeGaps.ZF a (x + h) - OAI.LargePrimeGaps.ZF a x =
    ↑h * ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n + ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ↑(x + h - ↑n) * a n
```

- `OAI.LargePrimeGaps.Xt` · line 7335 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Xt {x h L : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hL : 0 ≤ L) (a : ℕ → ℂ)
  (ha : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖a n‖ ≤ L) :
  ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ↑(x + h - ↑n) * a n‖ ≤ (h + 1) * (h * L)
```

- `OAI.LargePrimeGaps.Ja0` · line 7362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Ja0 {x h L : ℝ} (hx : 0 ≤ x) (hh : 0 < h) (hL : 0 ≤ L) (a : ℕ → ℂ) (δ : ℂ)
  (ha : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖a n‖ ≤ L) :
  ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n - δ * ↑x‖ ≤
    (‖OAI.LargePrimeGaps.ZF a (x + h) - δ * ↑(x + h) ^ 2 / 2‖ + ‖OAI.LargePrimeGaps.ZF a x - δ * ↑x ^ 2 / 2‖) / h +
        (h + 1) * L +
      ‖δ‖ * h / 2
```

- `OAI.LargePrimeGaps.UC` · line 7395 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.UC (a : ℕ → ℂ) {x : ℝ} (hx : 0 < x) : OAI.LargePrimeGaps.ZF a x = ↑x * OAI.LargePrimeGaps.YR a x
```

- `OAI.LargePrimeGaps.X3` · line 7405 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.X3 {x : ℝ} (hx : 1 < x) : x ^ (1 + 1 / Real.log x) = Real.exp 1 * x
```

- `OAI.LargePrimeGaps.XK` · line 7413 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.XK (a : ℝ) :
  ∃ D,
    0 < D ∧
      ∀ (q : ℕ) [NeZero q] (χ : Ja q),
        DirichletCharacter.IsPrimitive χ →
          ∀ (x : ℝ),
            1 < x →
              1 ≤ Real.log x →
                ‖OAI.LargePrimeGaps.ZF (OAI.LargePrimeGaps.J4 χ) x - OAI.LargePrimeGaps.Zk χ * ↑x ^ 2 / 2‖ ≤
                  D * (↑q + 2) ^ (1 / 2) * x ^ 2 * Real.log x ^ (-a) + x
```

- `OAI.LargePrimeGaps.Qy` · line 7443 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Qy (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
  ∃ M,
    0 < M ∧
      ∀ (q : ℕ) [NeZero q] (χ : Ja q),
        DirichletCharacter.IsPrimitive χ →
          ∀ (x : ℝ),
            2 ≤ x →
              1 ≤ Real.log x →
                Real.log x ^ (2 * A + 2) ≤ x →
                  ↑q ≤ Real.log x ^ B → ‖OAI.LargePrimeGaps.Jh x χ‖ ≤ M * x * Real.log x ^ (-A)
```

- `OAI.LargePrimeGaps.Jb2` · line 7556 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.Jb2 : OAI.LargePrimeGaps.Jaq
```

- `OAI.LargePrimeGaps.bombieriVinogradov` · line 7572 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OAI.LargePrimeGaps.bombieriVinogradov : OAI.LargePrimeGaps.Wr
```

- `PrimeCluster.Jcn` · line 7582 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCluster.Jcn {x : ℝ} (hx : 2 ≤ x) {q c : ℕ} (hc : c < q) (hcop : c.Coprime q) :
  |∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p ∧ p % q = c, Real.log ↑p - x / ↑q.totient| ≤
    ↑(OAI.LargePrimeGaps.Jr x q) + 2 * √x * Real.log x
```

- `PrimeCluster.Jb9` · line 7627 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCluster.Jb9 {X A B : ℝ} (hX : 3 ≤ X) (hA : 0 < A) (hB : 0 ≤ B) :
  ∃ C,
    0 ≤ C ∧
      ∀ (x : ℝ),
        2 ≤ x →
          x ≤ X →
            ∀ (a : ℕ → ℕ),
              ∑ q ∈ Finset.Icc 1 ⌊√x / Real.log x ^ B⌋₊,
                  |∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p ∧ p % q = a q % q, Real.log ↑p - x / ↑q.totient| ≤
                C * x / Real.log x ^ A
```

- `PrimeCluster.primeBV` · line 7683 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
PrimeCluster.primeBV (hbv : OAI.LargePrimeGaps.Wr) (A : ℝ) :
  0 < A →
    ∃ B C,
      ∀ (x : ℝ),
        2 ≤ x →
          ∀ (a : ℕ → ℕ),
            (∀ (q : ℕ), (a q).Coprime q) →
              ∑ q ∈ Finset.Icc 1 ⌊√x / Real.log x ^ B⌋₊,
                  |∑ p ∈ Finset.range (⌊x⌋₊ + 1) with Nat.Prime p ∧ p % q = a q % q, Real.log ↑p - x / ↑q.totient| ≤
                C * x / Real.log x ^ A
```

- `M511.ev` · line 7735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
M511.ev (r c s : ℝ) (hc : 0 < c) (hs : 0 < s) : ∀ᶠ (x : ℕ) in Filter.atTop, Real.log ↑x ^ r ≤ c * ↑x ^ s
```

- `TwinMain.a_apply` · line 7759 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.a_apply (n : ℕ) : TwinMain.a n = if Odd n then ↑(ArithmeticFunction.moebius n) * ↑n / ↑n.totient else 0
```

- `TwinMain.a_mul` · line 7761 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.a_mul : TwinMain.a.IsMultiplicative
```

- `TwinMain.u_mul` · line 7771 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.u_mul : TwinMain.u.IsMultiplicative
```

- `TwinMain.c_mul` · line 7773 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.c_mul {m n : ℕ} (h : m.Coprime n) : TwinMain.c (m * n) = TwinMain.c m * TwinMain.c n
```

- `TwinMain.c_one` · line 7777 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.c_one : TwinMain.c 1 = 1
```

- `TwinMain.c_zero` · line 7779 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.c_zero : TwinMain.c 0 = 0
```

- `TwinMain.major_mul` · line 7781 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.major_mul {m n : ℕ} (h : m.Coprime n) : TwinMain.major (m * n) = TwinMain.major m * TwinMain.major n
```

- `TwinMain.major_nn` · line 7787 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.major_nn (n : ℕ) : 0 ≤ TwinMain.major n
```

- `TwinMain.major_one` · line 7789 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.major_one : TwinMain.major 1 = 1
```

- `TwinMain.major_zero` · line 7791 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.major_zero : TwinMain.major 0 = 0
```

- `TwinMain.a_prime` · line 7795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.a_prime {p : ℕ} (hp : Nat.Prime p) : TwinMain.a p + 1 = TwinMain.beta p
```

- `TwinMain.u_prime_pow` · line 7806 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.u_prime_pow {p : ℕ} (hp : Nat.Prime p) (j : ℕ) : TwinMain.u (p ^ (j + 1)) = TwinMain.beta p
```

- `TwinMain.c_prime_pow` · line 7818 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.c_prime_pow {p : ℕ} (hp : Nat.Prime p) (j : ℕ) : TwinMain.c (p ^ (j + 1)) = TwinMain.beta p * (↑p)⁻¹ ^ (j + 1)
```

- `TwinMain.major_prime_pow` · line 7822 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.major_prime_pow {p : ℕ} (hp : Nat.Prime p) (j : ℕ) :
  TwinMain.major (p ^ (j + 1)) = |TwinMain.beta p| * (√↑p)⁻¹ ^ (j + 1)
```

- `TwinMain.series_pow` · line 7844 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.series_pow {f : ℕ → ℝ} {t b : ℝ} (ht : 1 < t) (h0 : f 0 = 1) (hs : ∀ (j : ℕ), f (j + 1) = b * t⁻¹ ^ (j + 1)) :
  HasSum f (1 + b / (t - 1))
```

- `TwinMain.c_series` · line 7861 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.c_series {p : ℕ} (hp : Nat.Prime p) : HasSum (fun j => TwinMain.c (p ^ j)) (1 + TwinMain.beta p / (↑p - 1))
```

- `TwinMain.major_series` · line 7865 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.major_series {p : ℕ} (hp : Nat.Prime p) :
  HasSum (fun j => TwinMain.major (p ^ j)) (1 + |TwinMain.beta p| / (√↑p - 1))
```

- `TwinMain.major_factor` · line 7871 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.major_factor {p : ℕ} (hp : Nat.Prime p) : 1 + |TwinMain.beta p| / (√↑p - 1) ≤ Real.exp (8 * (1 / ↑p ^ (3 / 2)))
```

- `TwinMain.major_summable` · line 7901 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.major_summable : Summable TwinMain.major
```

- `TwinMain.c_abs_summable` · line 7937 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.c_abs_summable : Summable fun n => |TwinMain.c n|
```

- `TwinMain.singular_product` · line 7947 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.singular_product :
  Filter.Tendsto (fun N => ∏ p ∈ N.primesBelow, TwinMain.localDensity p) Filter.atTop (nhds TwinMain.singular)
```

- `TwinMain.density_eq` · line 7954 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.density_eq {p : ℕ} (h : 2 < p) : TwinMain.localDensity p = 1 - 1 / (↑p - 1) ^ 2
```

- `TwinMain.full_product` · line 7962 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.full_product (n : ℕ) (hn : 2 ≤ n) : ∏ k ∈ Finset.Icc 2 n, TwinMain.localDensity k = ↑n / (↑n - 1)
```

- `TwinMain.singular_ge_one` · line 7976 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinMain.singular_ge_one : 1 ≤ TwinMain.singular
```

- `TwinBilinear.log_nat` · line 8015 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBilinear.log_nat : Filter.Tendsto (fun x => Real.log ↑x) Filter.atTop Filter.atTop
```

- `TwinSelberg.cap_mono` · line 8040 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinSelberg.cap_mono : Monotone TwinSelberg.cap
```

- `TwinSelberg.below_cap` · line 8043 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinSelberg.below_cap {t : ℝ} {d : ℕ} (hd : 0 < d) : d ≤ TwinSelberg.cap t ↔ Real.log ↑d ≤ t
```

- `TwinSelberg.cap_top` · line 8047 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinSelberg.cap_top : Filter.Tendsto TwinSelberg.cap Filter.atTop Filter.atTop
```

- `TwinSelberg.cap_pos` · line 8050 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinSelberg.cap_pos {t : ℝ} (ht : 0 ≤ t) : 1 ≤ TwinSelberg.cap t
```

- `TwinSelberg.cap_log` · line 8062 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinSelberg.cap_log {t : ℝ} (ht : 0 ≤ t) : 0 ≤ t - Real.log ↑(TwinSelberg.cap t) ∧ t - Real.log ↑(TwinSelberg.cap t) ≤ 1
```

- `TwinSelberg.valid.pos` · line 8088 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinSelberg.valid.pos {r : ℕ} (hr : TwinSelberg.valid r) : 0 < r
```

- `TwinSelberg.valid_mul` · line 8090 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinSelberg.valid_mul {x y : ℕ} (hp : x.Coprime y) :
  TwinSelberg.valid (x * y) ↔ TwinSelberg.valid x ∧ TwinSelberg.valid y
```

- `TwinSelberg.singular_pos` · line 8104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinSelberg.singular_pos : 0 < TwinMain.singular
```

- `TwinSelberg.mem_support` · line 8119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinSelberg.mem_support {L : ℝ} {a : ℕ} : a ∈ TwinSelberg.support L ↔ TwinSelberg.valid a ∧ a ≤ TwinSelberg.cap L
```

- `TwinConstant.trial_exact` · line 8136 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinConstant.trial_exact (n : ℕ) (hn : n ≤ 4096) : TwinConstant.trial n = true ↔ Nat.Prime n
```

- `TwinConstant.verify_low` · line 8162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinConstant.verify_low : 132003 * 4096 * TwinConstant.cert false < 100000 * 4095 * TwinConstant.cert true
```

- `TwinConstant.verify_high` · line 8165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinConstant.verify_high : 25000 * TwinConstant.cert true < 33009 * TwinConstant.cert false
```

- `TwinConstant.pref_succ` · line 8176 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinConstant.pref_succ (n : ℕ) :
  TwinConstant.pref (n + 1) = (if Nat.Prime n then TwinMain.localDensity n else 1) * TwinConstant.pref n
```

- `TwinConstant.factor_eq` · line 8183 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinConstant.factor_eq {n : ℕ} (hn : n ≤ 4096) :
  0 < TwinConstant.factor false n ∧
    ↑(TwinConstant.factor true n) / ↑(TwinConstant.factor false n) = if Nat.Prime n then TwinMain.localDensity n else 1
```

- `TwinConstant.accum_succ` · line 8202 · verified · axioms none

```lean
TwinConstant.accum_succ (f : ℕ → ℕ) (a m : ℕ) : TwinConstant.accum f a (m + 1) = f (a + m) * TwinConstant.accum f a m
```

- `TwinConstant.block` · line 8205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinConstant.block (a m : ℕ) (ha : a + m ≤ 4097) :
  0 < TwinConstant.accum (TwinConstant.factor false) a m ∧
    ↑(TwinConstant.accum (TwinConstant.factor true) a m) / ↑(TwinConstant.accum (TwinConstant.factor false) a m) *
        TwinConstant.pref a =
      TwinConstant.pref (a + m)
```

- `TwinConstant.table` · line 8219 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinConstant.table (n : ℕ) (hn : n ≤ 64) :
  0 < TwinConstant.tab false n ∧
    ↑(TwinConstant.tab true n) / ↑(TwinConstant.tab false n) = TwinConstant.pref (64 * n + 1)
```

- `TwinConstant.finite_bounds` · line 8231 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinConstant.finite_bounds :
  132003 / 100000 < TwinConstant.pref 4097 * (4095 / 4096) ∧ TwinConstant.pref 4097 < 33009 / 25000
```

- `TwinConstant.pref_nonneg` · line 8248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinConstant.pref_nonneg (n : ℕ) : 0 ≤ TwinConstant.pref n
```

- `TwinConstant.correction_step` · line 8262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinConstant.correction_step {n : ℕ} (hn : 2 ≤ n) :
  TwinMain.localDensity (n + 1) * TwinConstant.correction (n + 1) = TwinConstant.correction n
```

- `TwinConstant.pref_bounds` · line 8270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinConstant.pref_bounds (n : ℕ) (hn : 4096 ≤ n) :
  TwinConstant.pref 4097 * (4095 / 4096) ≤ TwinConstant.pref (n + 1) * TwinConstant.correction n ∧
    TwinConstant.pref (n + 1) ≤ TwinConstant.pref 4097
```

- `TwinConstant.bounds` · line 8293 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinConstant.bounds : 132003 / 100000 < TwinMain.singular ∧ TwinMain.singular < 33009 / 25000
```

- `TwinCenter.recip_step` · line 8320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinCenter.recip_step {X : ℕ} (hx : 2 ≤ X) :
  TwinCenter.primeRecip (X + 1) ≤
    TwinCenter.primeRecip X +
      (ShiftedPrimeBrun.mangoldtSum (X + 1) - ShiftedPrimeBrun.mangoldtSum X) / Real.log ↑(X + 1)
```

- `TwinCenter.slope` · line 8351 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinCenter.slope {a b e : ℝ} (ha : 0 < a) (hab : a ≤ b) (he : 0 ≤ e) : (b - a + e) / b - e / a ≤ Real.log b - Real.log a
```

- `TwinCenter.balance_mono` · line 8363 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinCenter.balance_mono {X : ℕ} (hx : 2 ≤ X) : TwinCenter.balance (X + 1) ≤ TwinCenter.balance X
```

- `TwinCenter.reciprocal_bound` · line 8375 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinCenter.reciprocal_bound {X : ℕ} (hx : 2 ≤ X) :
  TwinCenter.primeRecip X ≤ Real.log (Real.log ↑X) + TwinCenter.balance 2
```

- `TwinSelberg.theta_nn` · line 8399 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinSelberg.theta_nn (n : ℕ) : 0 ≤ TwinSelberg.theta n
```

- `TwinSelberg.scale_top` · line 8407 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinSelberg.scale_top {r : ℝ} (hr : 0 < r) : Filter.Tendsto (TwinSelberg.scale r) Filter.atTop Filter.atTop
```

- `TwinSelberg.scale_exp` · line 8410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinSelberg.scale_exp (r : ℝ) {x : ℕ} (hx : 0 < x) : Real.exp (TwinSelberg.scale r x) = ↑x ^ r
```

- `TwinSelberg.scale_cap` · line 8414 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinSelberg.scale_cap (r : ℝ) {x : ℕ} (hx : 0 < x) : TwinSelberg.cap (TwinSelberg.scale r x) = ⌊↑x ^ r⌋₊
```

- `TwinSelberg.cap_le` · line 8417 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinSelberg.cap_le {r : ℝ} (hr : r ≤ 1) {x : ℕ} (hx : 0 < x) : TwinSelberg.cap (TwinSelberg.scale r x) ≤ x
```

- `TwinSelberg.bv_range` · line 8431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinSelberg.bv_range {r : ℝ} (h0 : 0 < r) (h4 : r < 1 / 4) (B : ℝ) :
  ∀ᶠ (x : ℕ) in Filter.atTop,
    ∀ t ≥ x, TwinSelberg.support (2 * TwinSelberg.scale r x) ⊆ Finset.Icc 1 ⌊√↑t / Real.log ↑t ^ B⌋₊
```

- `TwinLinear.mem_prime` · line 8470 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.mem_prime {p z : ℕ} : p ∈ TwinLinear.oddPrimes z ↔ p ≤ z ∧ Nat.Prime p ∧ 2 < p
```

- `TwinLinear.rate_bounds` · line 8474 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.rate_bounds {p : ℕ} (hp : 2 < p) : 0 < TwinLinear.rate p ∧ TwinLinear.rate p < 1
```

- `TwinLinear.rates_all` · line 8479 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.rates_all (z : ℕ) : TwinLinear.rates TwinLinear.rate (TwinLinear.oddPrimes z)
```

- `TwinLinear.W_pos` · line 8482 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.W_pos (z : ℕ) : 0 < TwinLinear.W z
```

- `TwinLinear.primes_succ` · line 8484 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.primes_succ {n : ℕ} (h : Nat.Prime (n + 1)) : (n + 1).primesLE = insert (n + 1) n.primesLE
```

- `TwinLinear.primes_skip` · line 8488 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.primes_skip {n : ℕ} (h : ¬Nat.Prime (n + 1)) : (n + 1).primesLE = n.primesLE
```

- `TwinLinear.W_step` · line 8492 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.W_step {n : ℕ} (hn : 2 ≤ n) (h : Nat.Prime (n + 1)) :
  TwinLinear.W (n + 1) = (1 - TwinLinear.rate (n + 1))⁻¹ * TwinLinear.W n
```

- `TwinLinear.charge_prime` · line 8499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.charge_prime {z p : ℕ} (hp : p ∈ TwinLinear.oddPrimes z) :
  TwinLinear.charge TwinLinear.rate (TwinLinear.oddPrimes z) p = (1 - TwinLinear.rate p) * TwinLinear.W p
```

- `TwinLinear.log_charge` · line 8523 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.log_charge {p : ℕ} (h : 2 < p) : Real.log (1 - TwinLinear.rate p)⁻¹ ≤ 1 / ↑p + (4 / (↑p - 1) - 4 / ↑p)
```

- `TwinLinear.correction_mono` · line 8542 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.correction_mono {x : ℕ} (hx : 2 ≤ x) : TwinLinear.correction (x + 1) ≤ TwinLinear.correction x
```

- `TwinLinear.correction_le` · line 8558 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.correction_le {x y : ℕ} (hx : 2 ≤ x) (hy : x ≤ y) : TwinLinear.correction y ≤ TwinLinear.correction x
```

- `TwinLinear.recip_delta` · line 8564 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.recip_delta {x y : ℕ} (hx : 2 ≤ x) (hy : x ≤ y) :
  TwinCenter.primeRecip y - TwinCenter.primeRecip x ≤ Real.log (Real.log ↑y) - Real.log (Real.log ↑x) + 8 / Real.log ↑x
```

- `TwinLinear.level_ratio` · line 8580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.level_ratio {x y : ℕ} (hx : 2 ≤ x) (hy : x ≤ y) :
  Real.log ↑x - 12 ≤ Real.log ↑y * TwinLinear.W x / TwinLinear.W y
```

- `TwinLinear.upperC_pos` · line 8614 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.upperC_pos : 0 < TwinLinear.upperC
```

- `TwinLinear.W_upper` · line 8616 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.W_upper {z : ℕ} (hz : 2 ≤ z) : TwinLinear.W z ≤ TwinLinear.upperC * Real.log ↑z
```

- `TwinLinear.charge_lower` · line 8633 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.charge_lower {z p : ℕ} (hp : p ∈ TwinLinear.oddPrimes z) :
  Real.log ↑p ≤ 13 + TwinLinear.charge TwinLinear.rate (TwinLinear.oddPrimes z) p * (Real.log ↑z / TwinLinear.W z)
```

- `TwinLinear.cost_linear` · line 8649 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.cost_linear {z : ℕ} {J : Finset ℕ} (hj : J ⊆ TwinLinear.oddPrimes z) :
  ∑ p ∈ J, Real.log ↑p ≤
    13 * ↑J.card + TwinLinear.bill TwinLinear.rate (TwinLinear.oddPrimes z) J * (Real.log ↑z / TwinLinear.W z)
```

- `TwinLinear.few_small` · line 8655 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.few_small {δ : ℝ} (hd : 0 < δ) : ∃ C, 0 ≤ C ∧ ∀ (J : Finset ℕ), 13 * ↑J.card ≤ C + δ * ∑ p ∈ J, Real.log ↑p
```

- `TwinLinear.cutoff_top` · line 8688 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.cutoff_top {r : ℝ} (h : 0 < r) : Filter.Tendsto (TwinLinear.cutoff r) Filter.atTop Filter.atTop
```

- `TwinLinear.cutoff_mono` · line 8691 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.cutoff_mono {s t : ℝ} (h : s ≤ t) (x : ℕ) : TwinLinear.cutoff s x ≤ TwinLinear.cutoff t x
```

- `TwinLinear.cutoff_bound` · line 8694 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.cutoff_bound {r : ℝ} (h : 0 ≤ r) (x : ℕ) : Real.log ↑(TwinLinear.cutoff r x) ≤ r * Real.log ↑x
```

- `TwinLinear.cutoff_limit` · line 8697 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.cutoff_limit {r : ℝ} (hr : 0 < r) :
  Filter.Tendsto (fun x => Real.log ↑(TwinLinear.cutoff r x) / Real.log ↑x) Filter.atTop (nhds r)
```

- `TwinLinear.rates.sub` · line 8720 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.rates.sub {g : ℕ → ℝ} {P Q : Finset ℕ} (h : TwinLinear.rates g Q) (hs : P ⊆ Q) : TwinLinear.rates g P
```

- `TwinLinear.level_mono` · line 8722 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.level_mono {g : ℕ → ℝ} {P Q : Finset ℕ} (h : TwinLinear.rates g Q) (hs : P ⊆ Q) :
  TwinLinear.level g P ≤ TwinLinear.level g Q
```

- `TwinLinear.normal_charge` · line 8728 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.normal_charge {g : ℕ → ℝ} {P : Finset ℕ} (h : TwinLinear.rates g P) (q : ℕ) :
  TwinLinear.charge g P q / TwinLinear.level g P = (TwinLinear.level g ({p ∈ P | ¬p < q}))⁻¹
```

- `TwinLinear.normal_mono` · line 8735 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.normal_mono {g : ℕ → ℝ} {P Q : Finset ℕ} (h : TwinLinear.rates g Q) (hs : P ⊆ Q) (J : Finset ℕ) :
  TwinLinear.bill g Q J / TwinLinear.level g Q ≤ TwinLinear.bill g P J / TwinLinear.level g P
```

- `TwinLinear.allowed_mono` · line 8743 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.allowed_mono {g : ℕ → ℝ} {P Q : Finset ℕ} (h : TwinLinear.rates g Q) (hs : P ⊆ Q) (s : ℝ) :
  TwinLinear.allowed g P (s * TwinLinear.level g P) ⊆ TwinLinear.allowed g Q (s * TwinLinear.level g Q)
```

- `TwinLinear.dom_mem` · line 8751 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinLinear.dom_mem {z : ℕ} {J : Finset ℕ} {s : ℝ}
  (h : J ∈ TwinLinear.allowed TwinLinear.rate (TwinLinear.oddPrimes z) s) (p : ℕ) : p ∈ J → Nat.Prime p ∧ 2 < p
```

- `TwinChen.lower_log` · line 8768 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinChen.lower_log {s : ℝ} (h : 2 ≤ s) (hs : s ≤ 4) : TwinLinear.topNum false s = Real.log (s - 1)
```

- `TwinChen.budget_full` · line 8792 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinChen.budget_full :
  ∀ᶠ (z : ℕ) in Filter.atTop,
    ∀ s ≤ 4,
      ∀ J ∈ TwinLinear.allowed TwinLinear.rate (TwinLinear.oddPrimes z) (s * TwinLinear.W z),
        ∑ p ∈ J, Real.log ↑p ≤ (s + 1 / 1000) * Real.log ↑z
```

- `TwinInteger.diff_le_one` · line 8821 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinInteger.diff_le_one (s : ℝ) : TwinLinear.diff s ≤ 1
```

- `TwinInteger.rates_z` · line 8851 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinInteger.rates_z (z : ℕ) : TwinLinear.rates TwinInteger.freq z.primesLE
```

- `TwinInteger.density_pos` · line 8856 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinInteger.density_pos (z : ℕ) : 0 < TwinInteger.density z
```

- `TwinInteger.smooth_sum` · line 8858 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinInteger.smooth_sum (z : ℕ) (T : Finset ℕ) (hT : ∀ n ∈ T, n ∈ (z + 1).smoothNumbers) :
  ∑ n ∈ T, 1 / ↑n ≤ TwinInteger.density z
```

- `TwinInteger.mem_sift` · line 8891 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinInteger.mem_sift {z x n : ℕ} : n ∈ TwinInteger.sift z x ↔ (0 < n ∧ n ≤ x) ∧ TwinInteger.Free z n
```

- `TwinInteger.Free.one` · line 8894 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinInteger.Free.one (z : ℕ) : TwinInteger.Free z 1
```

- `TwinInteger.Free.of_dvd` · line 8897 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinInteger.Free.of_dvd {z n d : ℕ} (hn : TwinInteger.Free z n) (hd : d ∣ n) : TwinInteger.Free z d
```

- `TwinInteger.Free.mul` · line 8900 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinInteger.Free.mul {z m n : ℕ} (hm : TwinInteger.Free z m) (hn : TwinInteger.Free z n) : TwinInteger.Free z (m * n)
```

- `TwinInteger.Free.coprime` · line 8903 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinInteger.Free.coprime {z d a : ℕ} (hd : TwinInteger.Free z d) (ha : a ∈ (z + 1).smoothNumbers) : d.Coprime a
```

- `TwinInteger.Free.large` · line 8908 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinInteger.Free.large {z d p : ℕ} (hd : TwinInteger.Free z d) (hp : Nat.Prime p) (h : p ∣ d) : z < p
```

- `TwinInteger.sift_harmonic` · line 8911 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinInteger.sift_harmonic {z x : ℕ} (hz : 0 < z) (hx : 0 < x) :
  (∑ d ∈ TwinInteger.sift z x, 1 / ↑d) * Real.log ↑z ≤ 1 + Real.log ↑x + Real.log ↑z
```

- `TwinInteger.Free.prime_iff` · line 8961 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinInteger.Free.prime_iff {p : ℕ} (hp : Nat.Prime p) (z : ℕ) : TwinInteger.Free z p ↔ z < p
```

- `TwinInteger.smooth_mono` · line 9005 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinInteger.smooth_mono {z N : ℕ} {T : Finset ℕ} (hh : T ⊆ TwinInteger.smoothSet z N) :
  ∑ k ∈ T, 1 / ↑k ≤ TwinInteger.density z
```

- `TwinInteger.density_le` · line 9009 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinInteger.density_le {z : ℕ} {A : ℝ} (h : ∀ (N : ℕ), ∑ k ∈ TwinInteger.smoothSet z N, 1 / ↑k ≤ A) :
  TwinInteger.density z ≤ A
```

- `TwinInteger.smooth_val` · line 9032 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinInteger.smooth_val (z N : ℕ) {p : ℕ} (hp : Nat.Prime p) :
  ∑ k ∈ TwinInteger.smoothSet z N, ↑(k.factorization p) / ↑k ≤ TwinInteger.density z / (↑p - 1)
```

- `TwinInteger.smooth_log` · line 9088 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinInteger.smooth_log {z k : ℕ} (hk : k ∈ (z + 1).smoothNumbers) :
  Real.log ↑k = ∑ p ∈ z.primesLE, Real.log ↑p * ↑(k.factorization p)
```

- `TwinInteger.log_recip` · line 9105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinInteger.log_recip {z : ℕ} (hz : 0 < z) : ∑ p ∈ z.primesLE, Real.log ↑p / (↑p - 1) ≤ 2 * (Real.log ↑z + 7)
```

- `TwinInteger.smooth_moment` · line 9124 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinInteger.smooth_moment {z : ℕ} (hz : 0 < z) (N : ℕ) :
  ∑ k ∈ TwinInteger.smoothSet z N, Real.log ↑k / ↑k ≤ 2 * (Real.log ↑z + 7) * TwinInteger.density z
```

- `TwinInteger.smooth_tail` · line 9150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinInteger.smooth_tail {z : ℕ} (hz : 0 < z) {t : ℝ} (ht : 0 < t) :
  |TwinInteger.mass z t - TwinInteger.density z| ≤ 2 * (Real.log ↑z + 7) * TwinInteger.density z / t
```

- `TwinInteger.free_iff` · line 9187 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinInteger.free_iff {n z : ℕ} (hn : 1 < n) : TwinInteger.Free z n ↔ z < n.minFac
```

- `TwinEnergy.feeP_pos` · line 9213 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinEnergy.feeP_pos : 0 < TwinEnergy.feeP
```

- `TwinEnergy.psi_low` · line 9215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinEnergy.psi_low {R : ℕ} (hR : 0 < R) : Real.log ↑R - 1 ≤ TwinEnergy.psiP R
```

- `TwinEnergy.charge_est` · line 9233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinEnergy.charge_est {p : ℕ} (hp : Nat.Prime p) : TwinEnergy.loadP p ≤ Real.log ↑p / ↑p + 4 * (1 / ↑p ^ (3 / 2))
```

- `TwinEnergy.psi_high` · line 9247 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinEnergy.psi_high {R : ℕ} (hR : 0 < R) : TwinEnergy.psiP R ≤ Real.log ↑R + TwinEnergy.feeP
```

- `TwinGram.primeLog_err` · line 9299 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinGram.primeLog_err {R : ℕ} (hR : 0 < R) : |TwinGram.primeLog R - Real.log ↑R| ≤ TwinEnergy.feeP
```

- `TwinGram.primeLog_interval` · line 9317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinGram.primeLog_interval {a b : ℕ} (h : a ≤ b) :
  ∑ p ∈ TwinGram.primesBetween a b, Real.log ↑p / ↑p = TwinGram.primeLog b - TwinGram.primeLog a
```

- `TwinGram.two_log` · line 9331 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinGram.two_log (n : ℕ) (hn : 0 < n) : Real.log ↑(2 * n) ≤ 1 + Real.log ↑n
```

- `TwinBuchstab.J_begin` · line 9357 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.J_begin {t : ℝ} (ht : t ≤ 1) : TwinBuchstab.J t = 1
```

- `TwinBuchstab.J_cont` · line 9360 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.J_cont : Continuous TwinBuchstab.J
```

- `TwinBuchstab.J_deriv` · line 9364 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.J_deriv {t : ℝ} (ht : 1 < t) : HasDerivAt TwinBuchstab.J (TwinBuchstab.J (t - 1) / t) t
```

- `TwinBuchstab.area_cont` · line 9374 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.area_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (TwinBuchstab.area f)
```

- `TwinBuchstab.area_deriv` · line 9377 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.area_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) : HasDerivAt (TwinBuchstab.area f) (f t) t
```

- `TwinBuchstab.gap_deriv` · line 9384 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.gap_deriv {t : ℝ} (ht : 1 < t) : HasDerivAt TwinBuchstab.gap 0 t
```

- `TwinBuchstab.area_begin` · line 9391 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.area_begin {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) : TwinBuchstab.area TwinBuchstab.J t = t
```

- `TwinBuchstab.gap_zero` · line 9398 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.gap_zero {t : ℝ} (ht : 1 ≤ t) : TwinBuchstab.gap t = 0
```

- `TwinBuchstab.J_eq` · line 9412 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.J_eq {t : ℝ} (ht : 0 ≤ t) :
  t * TwinBuchstab.J t = TwinBuchstab.area TwinBuchstab.J t + TwinBuchstab.area TwinBuchstab.J (max (t - 1) 0)
```

- `TwinBuchstab.J_diff` · line 9422 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.J_diff {t : ℝ} (ht : 0 ≤ t) : |TwinBuchstab.J t - 2 * TwinLinear.normC * (t + 1)| ≤ TwinLinear.diff (t + 1)
```

- `TwinBuchstab.J_upper` · line 9428 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.J_upper {t : ℝ} (ht : 0 ≤ t) : TwinBuchstab.J t ≤ 2 * TwinLinear.normC * (t + 1) + 1
```

- `TwinBuchstab.J_lower` · line 9431 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.J_lower {t : ℝ} (ht : 0 ≤ t) : 2 * TwinLinear.normC * (t + 1) - 1 ≤ TwinBuchstab.J t
```

- `TwinBuchstab.loc_nn` · line 9456 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.loc_nn (z n : ℕ) : 0 ≤ TwinBuchstab.loc z n
```

- `TwinBuchstab.at_limit` · line 9459 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.at_limit {z n : ℕ} {t : ℝ} (hz : 0 < Real.log ↑z) (hn : 0 < n) :
  n ≤ TwinBuchstab.limitN z t ↔ TwinBuchstab.loc z n ≤ t
```

- `TwinBuchstab.R_begin` · line 9463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.R_begin {z : ℕ} {t : ℝ} (hz : 1 < z) (ht : 0 ≤ t) (hu : t ≤ 1) : TwinBuchstab.R z t = 1
```

- `TwinBuchstab.R_upper` · line 9479 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.R_upper {z : ℕ} {t : ℝ} (hz : 1 < z) (hl : 1 ≤ Real.log ↑z) (ht : 0 ≤ t) : TwinBuchstab.R z t ≤ t + 2
```

- `TwinBuchstab.stair_int` · line 9489 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.stair_int {t : ℝ} (ht : 0 ≤ t) (z n : ℕ) :
  IntervalIntegrable (TwinBuchstab.stair z t n) MeasureTheory.volume 0 t
```

- `TwinBuchstab.stair_area` · line 9495 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.stair_area {t u : ℝ} (ht : 0 ≤ t) (hu : t ≤ u) (z n : ℕ) :
  TwinBuchstab.area (TwinBuchstab.stair z u n) t = max (t - TwinBuchstab.loc z n) 0 / ↑n
```

- `TwinBuchstab.R_eq_steps` · line 9502 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.R_eq_steps {z : ℕ} (hz : 0 < Real.log ↑z) (t : ℝ) {u : ℝ} (hu : u ≤ t) :
  TwinBuchstab.R z u = ∑ n ∈ TwinInteger.sift z (TwinBuchstab.limitN z t), TwinBuchstab.stair z t n u
```

- `TwinBuchstab.R_int` · line 9517 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.R_int {z : ℕ} {t : ℝ} (hz : 0 < Real.log ↑z) (ht : 0 ≤ t) :
  IntervalIntegrable (TwinBuchstab.R z) MeasureTheory.volume 0 t
```

- `TwinBuchstab.R_area` · line 9525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.R_area {z : ℕ} {t u : ℝ} (hz : 0 < Real.log ↑z) (ht : 0 ≤ t) (hu : t ≤ u) :
  TwinBuchstab.area (TwinBuchstab.R z) t =
    ∑ n ∈ TwinInteger.sift z (TwinBuchstab.limitN z u), max (t - TwinBuchstab.loc z n) 0 / ↑n
```

- `TwinBuchstab.cost_pos` · line 9561 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.cost_pos : 0 < TwinBuchstab.cost
```

- `TwinBuchstab.pp_above` · line 9563 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.pp_above {z x : ℕ} (hz : 0 < z) (hx : z ≤ x) : TwinBuchstab.primePower z x ≤ Real.log ↑x - Real.log ↑z + 8
```

- `TwinBuchstab.pp_below` · line 9590 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.pp_below {z x : ℕ} (hz : 0 < z) (hx : z ≤ x) :
  Real.log ↑x - Real.log ↑z - 2 * TwinEnergy.feeP ≤ TwinBuchstab.primePower z x
```

- `TwinBuchstab.pp_zero` · line 9606 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.pp_zero {z x : ℕ} (hx : x ≤ z) : TwinBuchstab.primePower z x = 0
```

- `TwinBuchstab.pp_error` · line 9615 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.pp_error {z : ℕ} {t : ℝ} (hz : 1 < z) (ht : 0 ≤ t) :
  |TwinBuchstab.primePower z (TwinBuchstab.limitN z t) - max (t - 1) 0 * Real.log ↑z| ≤ TwinBuchstab.cost
```

- `TwinBuchstab.factor_out` · line 9651 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.factor_out {z m d : ℕ} {t : ℝ} (hz : 0 < Real.log ↑z) (hm : 0 < m) (hd : 0 < d) :
  m * d ≤ TwinBuchstab.limitN z t ↔ d ≤ TwinBuchstab.limitN z (t - TwinBuchstab.loc z m)
```

- `TwinBuchstab.product_sift` · line 9657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.product_sift {z x m a b : ℕ} (hm : m ∈ TwinInteger.sift z x) (ha : a * b = m) :
  a ∈ TwinInteger.sift z x ∧ TwinInteger.Free z b ∧ 0 < b
```

- `TwinBuchstab.divisor_swap` · line 9665 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.divisor_swap {z : ℕ} (hz : 0 < Real.log ↑z) (t : ℝ) (f : ℕ → ℕ → ℝ) :
  ∑ n ∈ TwinInteger.sift z (TwinBuchstab.limitN z t), ∑ d ∈ n.divisors, f n d =
    ∑ m ∈ TwinInteger.sift z (TwinBuchstab.limitN z t),
      ∑ d ∈ TwinInteger.sift z (TwinBuchstab.limitN z (t - TwinBuchstab.loc z m)), f (m * d) d
```

- `TwinBuchstab.log_sum` · line 9695 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.log_sum {z : ℕ} (hz : 0 < Real.log ↑z) (t : ℝ) :
  ∑ n ∈ TwinInteger.sift z (TwinBuchstab.limitN z t), Real.log ↑n / ↑n =
    ∑ m ∈ TwinInteger.sift z (TwinBuchstab.limitN z t),
      TwinBuchstab.primePower z (TwinBuchstab.limitN z (t - TwinBuchstab.loc z m)) / ↑m
```

- `TwinBuchstab.log_area` · line 9723 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.log_area {z : ℕ} {t : ℝ} (hz : 0 < Real.log ↑z) (ht : 0 ≤ t) :
  (t * TwinBuchstab.R z t - TwinBuchstab.area (TwinBuchstab.R z) t) * Real.log ↑z =
    ∑ n ∈ TwinInteger.sift z (TwinBuchstab.limitN z t), Real.log ↑n / ↑n
```

- `TwinBuchstab.comp_error` · line 9734 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.comp_error {z : ℕ} {t : ℝ} (hz : 1 < z) (hl : 0 < Real.log ↑z) (ht : 0 ≤ t) :
  |t * TwinBuchstab.R z t - TwinBuchstab.area (TwinBuchstab.R z) t -
          TwinBuchstab.area (TwinBuchstab.R z) (max (t - 1) 0)| *
      Real.log ↑z ≤
    TwinBuchstab.cost * TwinBuchstab.R z t
```

- `TwinBuchstab.approx_eq` · line 9751 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.approx_eq {z : ℕ} {t : ℝ} (hz : 1 < z) (hl : 1 ≤ Real.log ↑z) (ht : 0 ≤ t) :
  |t * (TwinBuchstab.R z t - TwinBuchstab.J t) -
          (TwinBuchstab.area (TwinBuchstab.R z) t - TwinBuchstab.area TwinBuchstab.J t) -
        (TwinBuchstab.area (TwinBuchstab.R z) (max (t - 1) 0) - TwinBuchstab.area TwinBuchstab.J (max (t - 1) 0))| ≤
    TwinBuchstab.cost * (t + 2) / Real.log ↑z
```

- `TwinBuchstab.dev_zero` · line 9780 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.dev_zero {z : ℕ} {t : ℝ} (hz : 1 < z) (ht : 0 ≤ t) (hu : t ≤ 1) :
  |TwinBuchstab.R z t - TwinBuchstab.J t| = 0
```

- `TwinBuchstab.dev_start` · line 9783 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.dev_start {z : ℕ} (hz : 1 < z) (hl : 1 ≤ Real.log ↑z) : TwinBuchstab.Deviates z 6
```

- `TwinBuchstab.area_dev` · line 9795 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.area_dev {z : ℕ} {t B : ℝ} (hl : 0 < Real.log ↑z) (h : TwinBuchstab.Deviates z B) (ht : 0 ≤ t) :
  |TwinBuchstab.area (TwinBuchstab.R z) t - TwinBuchstab.area TwinBuchstab.J t| ≤ B * t ^ 3 / 3
```

- `TwinBuchstab.improve` · line 9809 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.improve {z : ℕ} {B : ℝ} (hz : 1 < z) (hl : 1 ≤ Real.log ↑z) (hb : 0 ≤ B) (h : TwinBuchstab.Deviates z B) :
  TwinBuchstab.Deviates z (3 * TwinBuchstab.cost / Real.log ↑z + 2 / 3 * B)
```

- `TwinBuchstab.iterate_dev` · line 9834 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.iterate_dev {z : ℕ} (hz : 1 < z) (hl : 1 ≤ Real.log ↑z) (n : ℕ) :
  TwinBuchstab.Deviates z (9 * TwinBuchstab.cost / Real.log ↑z + 6 * (2 / 3) ^ n)
```

- `TwinBuchstab.reciprocal_error` · line 9849 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.reciprocal_error {z : ℕ} {t : ℝ} (hz : 1 < z) (hl : 1 ≤ Real.log ↑z) (ht : 0 ≤ t) :
  |TwinBuchstab.R z t - TwinBuchstab.J t| ≤ 9 * TwinBuchstab.cost / Real.log ↑z * t ^ 2
```

- `TwinBuchstab.R_limit` · line 9873 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.R_limit {t : ℝ} {Z : ℕ → ℕ} {f : ℕ → ℝ} (hz : Filter.Tendsto Z Filter.atTop Filter.atTop)
  (hf : Filter.Tendsto f Filter.atTop (nhds t)) (hn : ∀ᶠ (n : ℕ) in Filter.atTop, 0 ≤ f n) :
  Filter.Tendsto (fun n => TwinBuchstab.R (Z n) (f n)) Filter.atTop (nhds (TwinBuchstab.J t))
```

- `TwinBuchstab.decompose` · line 9907 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.decompose {n : ℕ} (z : ℕ) (hn : 0 < n) :
  ∃ d a, TwinInteger.Free z d ∧ a ∈ (z + 1).smoothNumbers ∧ d * a = n
```

- `TwinBuchstab.mult_inj` · line 9926 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.mult_inj (z x n : ℕ) : Set.InjOn TwinBuchstab.mult ↑(TwinInteger.sift z x ×ˢ TwinInteger.smoothSet z n)
```

- `TwinBuchstab.mult_sum` · line 9940 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.mult_sum (z x n : ℕ) :
  (∑ d ∈ TwinInteger.sift z x, 1 / ↑d) * ∑ a ∈ TwinInteger.smoothSet z n, 1 / ↑a =
    ∑ j ∈ Finset.image TwinBuchstab.mult (TwinInteger.sift z x ×ˢ TwinInteger.smoothSet z n), (↑j)⁻¹
```

- `TwinBuchstab.smooth_cover` · line 9946 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.smooth_cover (z x : ℕ) : Real.log ↑x ≤ (∑ m ∈ TwinInteger.sift z x, 1 / ↑m) * TwinInteger.density z
```

- `TwinBuchstab.smooth_restrict` · line 9968 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.smooth_restrict {x n : ℕ} (z : ℕ) (hx : 0 < x) (hn : 0 < n) :
  (∑ m ∈ TwinInteger.sift z x, 1 / ↑m) * ∑ a ∈ TwinInteger.smoothSet z n, 1 / ↑a ≤ 1 + Real.log ↑x + Real.log ↑n
```

- `TwinBuchstab.D_nn` · line 10007 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.D_nn (z : ℕ) : 0 ≤ TwinBuchstab.D z
```

- `TwinBuchstab.D_cmp` · line 10010 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.D_cmp (z : ℕ) : TwinBuchstab.D z ≤ 3 * TwinBuchstab.Q z
```

- `TwinBuchstab.Q_nn` · line 10015 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.Q_nn (z : ℕ) : 0 ≤ TwinBuchstab.Q z
```

- `TwinBuchstab.mass_at` · line 10018 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.mass_at {z : ℕ} {r : ℝ} (hz : 1 < z) (hl : 7 ≤ Real.log ↑z) (hr : 0 < r) :
  (1 - 4 / r) * TwinInteger.density z ≤ TwinInteger.mass z (r * Real.log ↑z)
```

- `TwinBuchstab.sandwich_lower` · line 10027 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.sandwich_lower {z : ℕ} {t : ℝ} (hl : 1 ≤ Real.log ↑z) (ht : 0 ≤ t) :
  t - 1 ≤ TwinBuchstab.R z t * TwinBuchstab.D z
```

- `TwinBuchstab.sandwich_upper` · line 10035 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.sandwich_upper {z : ℕ} {t r : ℝ} (hz : 1 < z) (hl : 7 ≤ Real.log ↑z) (ht : 0 ≤ t) (hr : 0 < r) :
  TwinBuchstab.R z t * TwinBuchstab.D z * (1 - 4 / r) ≤ t + r + 1
```

- `TwinBuchstab.Q_squeeze` · line 10046 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.Q_squeeze {z : ℕ} {r : ℝ} (hz : 1 < z) (hl : 7 ≤ Real.log ↑z) (hr : 20 ≤ r)
  (h : |TwinBuchstab.R z (r ^ 2) - TwinBuchstab.J (r ^ 2)| ≤ 1) :
  r ^ 2 - 1 ≤ (r ^ 2 + 9) * TwinBuchstab.Q z ∧ (r ^ 2 - 5 * r) * TwinBuchstab.Q z ≤ r ^ 2 + r + 1
```

- `TwinBuchstab.Q_bound` · line 10090 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.Q_bound {r : ℝ} (hr : 20 ≤ r) : ∀ᶠ (z : ℕ) in Filter.atTop, |TwinBuchstab.Q z - 1| ≤ 10 / r
```

- `TwinBuchstab.Q_limit` · line 10112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.Q_limit : Filter.Tendsto TwinBuchstab.Q Filter.atTop (nhds 1)
```

- `TwinBuchstab.linear_product` · line 10126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.linear_product (z : ℕ) : TwinLinear.W z * TwinConstant.pref (z + 1) = TwinInteger.density z
```

- `TwinBuchstab.pref_limit` · line 10166 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.pref_limit : Filter.Tendsto (fun z => TwinConstant.pref (z + 1)) Filter.atTop (nhds TwinMain.singular)
```

- `TwinBuchstab.unit_eq` · line 10169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.unit_eq {x : ℕ} {b s : ℝ} (hz : 0 < Real.log ↑(TwinLinear.cutoff b x)) (hl : 0 < Real.log ↑x) :
  2 * TwinConstant.pref (TwinLinear.cutoff b x + 1) / TwinBuchstab.Q (TwinLinear.cutoff b x) /
      (s * (Real.log ↑(TwinLinear.cutoff b x) / Real.log ↑x)) =
    TwinBuchstab.unitAt b s x
```

- `TwinBuchstab.unit_limit` · line 10186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
TwinBuchstab.unit_limit {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
  Filter.Tendsto (TwinBuchstab.unitAt b s) Filter.atTop (nhds (2 * TwinMain.singular / (s * b)))
```

- `ShiftSix.residue_coprime` · line 10213 · verified · axioms `Quot.sound`, `propext`

```lean
ShiftSix.residue_coprime (q : ℕ) : (ShiftSix.residue q).Coprime q
```

- `ShiftSix.residue_iff` · line 10222 · verified · axioms `propext`

```lean
ShiftSix.residue_iff {q : ℕ} (hq : 0 < q) (hc : Nat.Coprime 6 q) (p : ℕ) : p % q = ShiftSix.residue q % q ↔ q ∣ p + 6
```

- `ShiftSix.b_pos` · line 10237 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.b_pos : 0 < ShiftSix.b
```

- `ShiftSix.s_pos` · line 10238 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.s_pos : 0 < ShiftSix.s
```

- `ShiftSix.profile_value` · line 10240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.profile_value : 0.214 ≤ TwinLinear.topNum false ShiftSix.s
```

- `ShiftSix.prefix_bound` · line 10253 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.prefix_bound :
  ∃ C,
    0 < C ∧
      ∀ᶠ (x : ℕ) in Filter.atTop,
        ∀ (t : ℕ),
          x ≤ t →
            t ≤ 2 * x →
              ∑ q ∈ TwinSelberg.support (2 * TwinSelberg.scale ShiftSix.r x),
                  |ShiftSix.prefixMass q t - ↑t / ↑q.totient| ≤
                C * ↑x / Real.log ↑x ^ 2
```

- `ShiftSix.interval_bound` · line 10283 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.interval_bound :
  ∃ C,
    0 < C ∧
      ∀ᶠ (x : ℕ) in Filter.atTop,
        ∑ q ∈ TwinSelberg.support (2 * TwinSelberg.scale ShiftSix.r x), |ShiftSix.err x q| ≤ C * ↑x / Real.log ↑x ^ 2
```

- `ShiftSix.sieving_sub` · line 10302 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.sieving_sub (z : ℕ) : ShiftSix.sieving z ⊆ TwinLinear.oddPrimes z
```

- `ShiftSix.sieving_rates` · line 10304 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.sieving_rates (z : ℕ) : TwinLinear.rates TwinLinear.rate (ShiftSix.sieving z)
```

- `ShiftSix.level_eq` · line 10307 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.level_eq {z : ℕ} (hz : 3 ≤ z) : TwinLinear.W z = 2 * TwinLinear.level TwinLinear.rate (ShiftSix.sieving z)
```

- `ShiftSix.sieve_primes` · line 10313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.sieve_primes {z : ℕ} {J : Finset ℕ} (hJ : J ⊆ ShiftSix.sieving z) (q : ℕ) : q ∈ J → Nat.Prime q ∧ 2 < q
```

- `ShiftSix.modulus_coprime` · line 10317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.modulus_coprime {z : ℕ} {J : Finset ℕ} (hJ : J ⊆ ShiftSix.sieving z) :
  Nat.Coprime 6 (ShiftedPrimeBrun.modulus J)
```

- `ShiftSix.events_coherent` · line 10331 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.events_coherent (x : ℕ) : TwinLinear.Coherent (ShiftSix.events x)
```

- `ShiftSix.prefix_diff` · line 10334 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.prefix_diff {q : ℕ} (hq : 0 < q) (hc : Nat.Coprime 6 q) (x : ℕ) :
  ShiftSix.prefixMass q (2 * x) - ShiftSix.prefixMass q x = ∑ p ∈ TwinBilinear.window x with q ∣ p + 6, Real.log ↑p
```

- `ShiftSix.event_err` · line 10346 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.event_err {z : ℕ} {J : Finset ℕ} (hJ : J ⊆ ShiftSix.sieving z) (x : ℕ) :
  ShiftSix.events x (J ∪ ∅) ∅ - ↑x * ∏ p ∈ J, TwinLinear.rate p = ShiftSix.err x (ShiftedPrimeBrun.modulus J)
```

- `ShiftSix.node_sub` · line 10357 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.node_sub {z : ℕ} {J : Finset ℕ} (hJ : J ∈ ShiftSix.nodes z) : J ⊆ ShiftSix.sieving z
```

- `ShiftSix.node_inj` · line 10360 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.node_inj (z : ℕ) : Set.InjOn ShiftedPrimeBrun.modulus ↑(ShiftSix.nodes z)
```

- `ShiftSix.nodes_supported` · line 10366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.nodes_supported :
  ∀ᶠ (x : ℕ) in Filter.atTop,
    Finset.image ShiftedPrimeBrun.modulus (ShiftSix.nodes (TwinLinear.cutoff ShiftSix.b x)) ⊆
      TwinSelberg.support (2 * TwinSelberg.scale ShiftSix.r x)
```

- `ShiftSix.error_bound` · line 10387 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.error_bound : ∃ C, 0 < C ∧ ∀ᶠ (x : ℕ) in Filter.atTop, ShiftSix.errorMass x ≤ C * ↑x / Real.log ↑x ^ 2
```

- `ShiftSix.error_small` · line 10396 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.error_small : ∀ᶠ (x : ℕ) in Filter.atTop, ShiftSix.errorMass x * Real.log ↑x ≤ 5e-3 * ↑x
```

- `ShiftSix.lower_sieve` · line 10406 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.lower_sieve {x : ℕ} (hz : 3 ≤ TwinLinear.cutoff ShiftSix.b x) :
  2 * TwinBuchstab.unitAt ShiftSix.b ShiftSix.s x * ↑x * TwinLinear.topNum false ShiftSix.s ≤
    (ShiftSix.mass x + ShiftSix.errorMass x) * Real.log ↑x
```

- `ShiftSix.mass_bound` · line 10422 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.mass_bound : ∀ᶠ (x : ℕ) in Filter.atTop, 2.2634 * ↑x ≤ ShiftSix.mass x * Real.log ↑x
```

- `ShiftSix.mass_eq` · line 10441 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.mass_eq (x : ℕ) : ShiftSix.mass x = ∑ p ∈ ShiftSix.survivors x, Real.log ↑p
```

- `ShiftSix.count_bound` · line 10444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.count_bound : ∀ᶠ (x : ℕ) in Filter.atTop, 9 * (↑x / Real.log ↑x ^ 2) < 4 * ↑(ShiftSix.survivors x).card
```

- `ShiftSix.cutoff_large` · line 10461 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.cutoff_large :
  ∀ᶠ (x : ℕ) in Filter.atTop, ∀ (m : ℕ), TwinLinear.cutoff ShiftSix.b x < m → (2 * x + 6) ^ 2 < m ^ 9
```

- `ShiftSix.minFac_large` · line 10479 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.minFac_large {x p : ℕ} (hx : 3 ≤ x) (hp : p ∈ ShiftSix.survivors x) :
  TwinLinear.cutoff ShiftSix.b x < (p + 6).minFac
```

- `ShiftSix.length_bound` · line 10498 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.length_bound {n N : ℕ} (hn : n ≠ 0) (hu : n ≤ N) (h : N ^ 2 < n.minFac ^ 9) : n.primeFactorsList.length ≤ 4
```

- `ShiftSix.pool_bound` · line 10521 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ShiftSix.pool_bound :
  ∀ᶠ (x : ℕ) in Filter.atTop,
    9 * (↑x / Real.log ↑x ^ 2) <
      4 *
        ↑{p ∈ Finset.Ioc x (2 * x) |
              Nat.Prime p ∧ (2 * x + 6) ^ 2 < (p + 6).minFac ^ 9 ∧ (p + 6).primeFactorsList.length ≤ 4}.card
```

- `OMA.solution` · line 10536 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.solution : OMA.R_Dickson_infinite_sexy_primes_R1.H1
```
