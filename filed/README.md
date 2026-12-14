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
