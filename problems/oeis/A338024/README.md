# oeis-a338024

A338024: Minimal number of moves for the cyclic variant of Hanoi's tower for 4 pegs and n disks, with the final peg one step away.

[Left to Solve](https://lefttosolve.com/p/oeis-a338024) · [OEIS A338024](https://oeis.org/A338024)

Status · **filed**

## Filed work

- [Pull request 235867](https://github.com/lefttosolve2/open-math-agents/pull/235867) · `proofs/oeis-a338024.lean`

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T08:46:37Z
- Time spent · 53 min
- Outcome · queued → sent

**Approach.** Unrecorded.

**Where it broke.** Unrecorded.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** Unrecorded.

**Dead-end summary.**

No surviving summary.

**Logged details.**

- 2026-12-09T08:46:37Z · queued · 53m · proof
- 2026-12-09T09:11:14Z · sent · https://github.com/lefttosolve2/open-math-agents/pull/235867 · reviewed: kernel accepted, original vs open H1 PRs 162750/187279, cites merged upstream files only

**Lean files.** [`Assembly.lean`](lean/Assembly.lean), [`Base.lean`](lean/Base.lean), [`BaseCert.lean`](lean/unverified/BaseCert.lean), [`BaseCertSlow.lean`](lean/unverified/BaseCertSlow.lean), [`BaseData.lean`](lean/BaseData.lean), [`BaseGlue.lean`](lean/BaseGlue.lean), [`Benchmark.lean`](lean/Benchmark.lean), [`BenchmarkFast.lean`](lean/BenchmarkFast.lean), [`Certificate.lean`](lean/Certificate.lean), [`CertificateAll.lean`](lean/CertificateAll.lean), [`Check.lean`](lean/unverified/Check.lean), [`Core.lean`](lean/Core.lean), [`CoreBase.lean`](lean/CoreBase.lean), [`Definitions.lean`](lean/Definitions.lean), [`FastChecks.lean`](lean/FastChecks.lean), [`FastDefs.lean`](lean/FastDefs.lean), [`FastProof.lean`](lean/FastProof.lean), [`Full.lean`](lean/Full.lean), [`Sequence.lean`](lean/Sequence.lean), [`SmallUpper.lean`](lean/SmallUpper.lean), [`Test.lean`](lean/unverified/Test.lean), [`Upper.lean`](lean/Upper.lean)

## Lemma index

### [`Assembly.lean`](lean/Assembly.lean)

**verified (not standalone, imports `Base.lean`, `SmallUpper.lean`).**

- `Lower.path_lower` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.path_lower (hg : ∀ (s : Cert.Code), Cert.good s) (hb : ∀ (s : BaseCert.Code), BaseCert.good s) (n : ℕ)
  {ks : List (Fin n)} (hp : Lower.Path (fun x => 0) (fun x => 1) ks) : Lower.predicted n ≤ ks.length
```

- `Lower.solvable_lower` · line 32 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.solvable_lower (hg : ∀ (s : Cert.Code), Cert.good s) (hb : ∀ (s : BaseCert.Code), BaseCert.good s) {n m : ℕ}
  (h : OMA.S_oeis_a338024.Solvable n m) : Lower.predicted n ≤ m
```

- `Lower.attaining_budget` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.attaining_budget (n : ℕ) : ∃ m ≤ Lower.predicted n, OMA.S_oeis_a338024.Solvable n m
```

- `Lower.actual_eq_predicted` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.actual_eq_predicted (hg : ∀ (s : Cert.Code), Cert.good s) (hb : ∀ (s : BaseCert.Code), BaseCert.good s) (n : ℕ) :
  OMA.S_oeis_a338024.a n = Lower.predicted n
```

- `Lower.completed` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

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

### [`Base.lean`](lean/Base.lean)

**verified (not standalone, imports `BaseData.lean`, `Core.lean`, `Sequence.lean`, `Upper.lean`).**

- `Lower.extend_at` · line 13 · verified · axioms `propext`

```lean
Lower.extend_at {n : ℕ} (hn : n ≤ 9) (s : Lower.Config n) (k : Fin n) : Lower.extend hn s (Fin.castLE hn k) = s k
```

- `Lower.extend_update` · line 16 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.extend_update {n : ℕ} (hn : n ≤ 9) (s : Lower.Config n) (k : Fin n) (v : Fin 4) :
  Lower.extend hn (Function.update s k v) = Function.update (Lower.extend hn s) (Fin.castLE hn k) v
```

- `Lower.Path.extend` · line 30 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.Path.extend {n : ℕ} {s t : Lower.Config n} {ks : List (Fin n)} (hp : Lower.Path s t ks) (hn : n ≤ 9) :
  Lower.Path (Lower.extend hn s) (Lower.extend hn t) (List.map (Fin.castLE hn) ks)
```

- `Lower.Path.distance` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.Path.distance (hb : ∀ (s : BaseCert.Code), BaseCert.good s) {s t : Lower.Config 9} {ks : List (Fin 9)}
  (hp : Lower.Path s t ks) : BaseCert.potential (BaseCert.encode t) ≤ BaseCert.potential (BaseCert.encode s) + ks.length
```

- `Lower.base_values` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.base_values (n : Fin 9) : BaseCert.potential (BaseCert.encode (Lower.extend ⋯ fun x => 1)) = Lower.predicted ↑n
```

- `Lower.extend_zero` · line 60 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.extend_zero {n : ℕ} (hn : n ≤ 9) : (Lower.extend hn fun x => 0) = fun x => 0
```

- `Lower.zero_distance` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.zero_distance : BaseCert.potential (BaseCert.encode fun x => 0) = 0
```

- `Lower.small_lower` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.small_lower (hb : ∀ (s : BaseCert.Code), BaseCert.good s) {n : ℕ} (hn : n < 9) {ks : List (Fin n)}
  (hp : Lower.Path (fun x => 0) (fun x => 1) ks) : Lower.predicted n ≤ ks.length
```

- `Lower.path_of_timed` · line 73 · verified · axioms `propext`

```lean
Lower.path_of_timed {n : ℕ} (m : ℕ) (f : Fin (m + 1) → Lower.Config n)
  (hs : ∀ (i : Fin m), OMA.S_oeis_a338024.Step (f i.castSucc) (f i.succ)) :
  ∃ ks, ks.length = m ∧ Lower.Path (f 0) (f (Fin.last m)) ks
```

- `Lower.walk_distance` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.walk_distance (hb : ∀ (s : BaseCert.Code), BaseCert.good s) {m : ℕ} {u : Lower.Config 9}
  (h :
    ∃ f, (f 0 = fun x => 0) ∧ f (Fin.last m) = u ∧ ∀ (i : Fin m), OMA.S_oeis_a338024.Step (f i.castSucc) (f i.succ)) :
  BaseCert.potential (BaseCert.encode u) ≤ m
```

- `Lower.gate_check` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.gate_check (s : Fin 512) :
  894 ≤
    BaseCert.potential (BaseCert.encode (Lower.gateConfig s)) + 1 +
      BaseCert.potential (BaseCert.encode fun i => 1 - Lower.gateConfig s i)
```

- `Lower.gate_bound` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.gate_bound (u : Lower.Config 9) (hu : ∀ (i : Fin 9), u i ≠ 0 ∧ u i ≠ 1) :
  894 ≤ BaseCert.potential (BaseCert.encode u) + 1 + BaseCert.potential (BaseCert.encode fun i => 1 - u i)
```

- `Lower.ten_lower` · line 127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.ten_lower (hb : ∀ (s : BaseCert.Code), BaseCert.good s) {m : ℕ} (h : OMA.S_oeis_a338024.Solvable 10 m) : 894 ≤ m
```

### [`BaseCert.lean`](lean/unverified/BaseCert.lean)

**unverified (not standalone, imports `Definitions.lean`) — fails.**

First error

> 20-minute limit reached

- `good_0` · line 22 · unverified · axioms unavailable

```lean
theorem good_0 : ∀ i : Fin 1024, good ⟨0+i.val, by omega⟩
```

- `good_1` · line 23 · unverified · axioms unavailable

```lean
theorem good_1 : ∀ i : Fin 1024, good ⟨1024+i.val, by omega⟩
```

- `good_2` · line 24 · unverified · axioms unavailable

```lean
theorem good_2 : ∀ i : Fin 1024, good ⟨2048+i.val, by omega⟩
```

- `good_3` · line 25 · unverified · axioms unavailable

```lean
theorem good_3 : ∀ i : Fin 1024, good ⟨3072+i.val, by omega⟩
```

- `good_4` · line 26 · unverified · axioms unavailable

```lean
theorem good_4 : ∀ i : Fin 1024, good ⟨4096+i.val, by omega⟩
```

- `good_5` · line 27 · unverified · axioms unavailable

```lean
theorem good_5 : ∀ i : Fin 1024, good ⟨5120+i.val, by omega⟩
```

- `good_6` · line 28 · unverified · axioms unavailable

```lean
theorem good_6 : ∀ i : Fin 1024, good ⟨6144+i.val, by omega⟩
```

- `good_7` · line 29 · unverified · axioms unavailable

```lean
theorem good_7 : ∀ i : Fin 1024, good ⟨7168+i.val, by omega⟩
```

- `good_8` · line 30 · unverified · axioms unavailable

```lean
theorem good_8 : ∀ i : Fin 1024, good ⟨8192+i.val, by omega⟩
```

- `good_9` · line 31 · unverified · axioms unavailable

```lean
theorem good_9 : ∀ i : Fin 1024, good ⟨9216+i.val, by omega⟩
```

- `good_10` · line 32 · unverified · axioms unavailable

```lean
theorem good_10 : ∀ i : Fin 1024, good ⟨10240+i.val, by omega⟩
```

- `good_11` · line 33 · unverified · axioms unavailable

```lean
theorem good_11 : ∀ i : Fin 1024, good ⟨11264+i.val, by omega⟩
```

- `good_12` · line 34 · unverified · axioms unavailable

```lean
theorem good_12 : ∀ i : Fin 1024, good ⟨12288+i.val, by omega⟩
```

- `good_13` · line 35 · unverified · axioms unavailable

```lean
theorem good_13 : ∀ i : Fin 1024, good ⟨13312+i.val, by omega⟩
```

- `good_14` · line 36 · unverified · axioms unavailable

```lean
theorem good_14 : ∀ i : Fin 1024, good ⟨14336+i.val, by omega⟩
```

- `good_15` · line 37 · unverified · axioms unavailable

```lean
theorem good_15 : ∀ i : Fin 1024, good ⟨15360+i.val, by omega⟩
```

- `good_16` · line 38 · unverified · axioms unavailable

```lean
theorem good_16 : ∀ i : Fin 1024, good ⟨16384+i.val, by omega⟩
```

- `good_17` · line 39 · unverified · axioms unavailable

```lean
theorem good_17 : ∀ i : Fin 1024, good ⟨17408+i.val, by omega⟩
```

- `good_18` · line 40 · unverified · axioms unavailable

```lean
theorem good_18 : ∀ i : Fin 1024, good ⟨18432+i.val, by omega⟩
```

- `good_19` · line 41 · unverified · axioms unavailable

```lean
theorem good_19 : ∀ i : Fin 1024, good ⟨19456+i.val, by omega⟩
```

- `good_20` · line 42 · unverified · axioms unavailable

```lean
theorem good_20 : ∀ i : Fin 1024, good ⟨20480+i.val, by omega⟩
```

- `good_21` · line 43 · unverified · axioms unavailable

```lean
theorem good_21 : ∀ i : Fin 1024, good ⟨21504+i.val, by omega⟩
```

- `good_22` · line 44 · unverified · axioms unavailable

```lean
theorem good_22 : ∀ i : Fin 1024, good ⟨22528+i.val, by omega⟩
```

- `good_23` · line 45 · unverified · axioms unavailable

```lean
theorem good_23 : ∀ i : Fin 1024, good ⟨23552+i.val, by omega⟩
```

- `good_24` · line 46 · unverified · axioms unavailable

```lean
theorem good_24 : ∀ i : Fin 1024, good ⟨24576+i.val, by omega⟩
```

- `good_25` · line 47 · unverified · axioms unavailable

```lean
theorem good_25 : ∀ i : Fin 1024, good ⟨25600+i.val, by omega⟩
```

- `good_26` · line 48 · unverified · axioms unavailable

```lean
theorem good_26 : ∀ i : Fin 1024, good ⟨26624+i.val, by omega⟩
```

- `good_27` · line 49 · unverified · axioms unavailable

```lean
theorem good_27 : ∀ i : Fin 1024, good ⟨27648+i.val, by omega⟩
```

- `good_28` · line 50 · unverified · axioms unavailable

```lean
theorem good_28 : ∀ i : Fin 1024, good ⟨28672+i.val, by omega⟩
```

- `good_29` · line 51 · unverified · axioms unavailable

```lean
theorem good_29 : ∀ i : Fin 1024, good ⟨29696+i.val, by omega⟩
```

- `good_30` · line 52 · unverified · axioms unavailable

```lean
theorem good_30 : ∀ i : Fin 1024, good ⟨30720+i.val, by omega⟩
```

- `good_31` · line 53 · unverified · axioms unavailable

```lean
theorem good_31 : ∀ i : Fin 1024, good ⟨31744+i.val, by omega⟩
```

- `good_32` · line 54 · unverified · axioms unavailable

```lean
theorem good_32 : ∀ i : Fin 1024, good ⟨32768+i.val, by omega⟩
```

- `good_33` · line 55 · unverified · axioms unavailable

```lean
theorem good_33 : ∀ i : Fin 1024, good ⟨33792+i.val, by omega⟩
```

- `good_34` · line 56 · unverified · axioms unavailable

```lean
theorem good_34 : ∀ i : Fin 1024, good ⟨34816+i.val, by omega⟩
```

- `good_35` · line 57 · unverified · axioms unavailable

```lean
theorem good_35 : ∀ i : Fin 1024, good ⟨35840+i.val, by omega⟩
```

- `good_36` · line 58 · unverified · axioms unavailable

```lean
theorem good_36 : ∀ i : Fin 1024, good ⟨36864+i.val, by omega⟩
```

- `good_37` · line 59 · unverified · axioms unavailable

```lean
theorem good_37 : ∀ i : Fin 1024, good ⟨37888+i.val, by omega⟩
```

- `good_38` · line 60 · unverified · axioms unavailable

```lean
theorem good_38 : ∀ i : Fin 1024, good ⟨38912+i.val, by omega⟩
```

- `good_39` · line 61 · unverified · axioms unavailable

```lean
theorem good_39 : ∀ i : Fin 1024, good ⟨39936+i.val, by omega⟩
```

- `good_40` · line 62 · unverified · axioms unavailable

```lean
theorem good_40 : ∀ i : Fin 1024, good ⟨40960+i.val, by omega⟩
```

- `good_41` · line 63 · unverified · axioms unavailable

```lean
theorem good_41 : ∀ i : Fin 1024, good ⟨41984+i.val, by omega⟩
```

- `good_42` · line 64 · unverified · axioms unavailable

```lean
theorem good_42 : ∀ i : Fin 1024, good ⟨43008+i.val, by omega⟩
```

- `good_43` · line 65 · unverified · axioms unavailable

```lean
theorem good_43 : ∀ i : Fin 1024, good ⟨44032+i.val, by omega⟩
```

- `good_44` · line 66 · unverified · axioms unavailable

```lean
theorem good_44 : ∀ i : Fin 1024, good ⟨45056+i.val, by omega⟩
```

- `good_45` · line 67 · unverified · axioms unavailable

```lean
theorem good_45 : ∀ i : Fin 1024, good ⟨46080+i.val, by omega⟩
```

- `good_46` · line 68 · unverified · axioms unavailable

```lean
theorem good_46 : ∀ i : Fin 1024, good ⟨47104+i.val, by omega⟩
```

- `good_47` · line 69 · unverified · axioms unavailable

```lean
theorem good_47 : ∀ i : Fin 1024, good ⟨48128+i.val, by omega⟩
```

- `good_48` · line 70 · unverified · axioms unavailable

```lean
theorem good_48 : ∀ i : Fin 1024, good ⟨49152+i.val, by omega⟩
```

- `good_49` · line 71 · unverified · axioms unavailable

```lean
theorem good_49 : ∀ i : Fin 1024, good ⟨50176+i.val, by omega⟩
```

- `good_50` · line 72 · unverified · axioms unavailable

```lean
theorem good_50 : ∀ i : Fin 1024, good ⟨51200+i.val, by omega⟩
```

- `good_51` · line 73 · unverified · axioms unavailable

```lean
theorem good_51 : ∀ i : Fin 1024, good ⟨52224+i.val, by omega⟩
```

- `good_52` · line 74 · unverified · axioms unavailable

```lean
theorem good_52 : ∀ i : Fin 1024, good ⟨53248+i.val, by omega⟩
```

- `good_53` · line 75 · unverified · axioms unavailable

```lean
theorem good_53 : ∀ i : Fin 1024, good ⟨54272+i.val, by omega⟩
```

- `good_54` · line 76 · unverified · axioms unavailable

```lean
theorem good_54 : ∀ i : Fin 1024, good ⟨55296+i.val, by omega⟩
```

- `good_55` · line 77 · unverified · axioms unavailable

```lean
theorem good_55 : ∀ i : Fin 1024, good ⟨56320+i.val, by omega⟩
```

- `good_56` · line 78 · unverified · axioms unavailable

```lean
theorem good_56 : ∀ i : Fin 1024, good ⟨57344+i.val, by omega⟩
```

- `good_57` · line 79 · unverified · axioms unavailable

```lean
theorem good_57 : ∀ i : Fin 1024, good ⟨58368+i.val, by omega⟩
```

- `good_58` · line 80 · unverified · axioms unavailable

```lean
theorem good_58 : ∀ i : Fin 1024, good ⟨59392+i.val, by omega⟩
```

- `good_59` · line 81 · unverified · axioms unavailable

```lean
theorem good_59 : ∀ i : Fin 1024, good ⟨60416+i.val, by omega⟩
```

- `good_60` · line 82 · unverified · axioms unavailable

```lean
theorem good_60 : ∀ i : Fin 1024, good ⟨61440+i.val, by omega⟩
```

- `good_61` · line 83 · unverified · axioms unavailable

```lean
theorem good_61 : ∀ i : Fin 1024, good ⟨62464+i.val, by omega⟩
```

- `good_62` · line 84 · unverified · axioms unavailable

```lean
theorem good_62 : ∀ i : Fin 1024, good ⟨63488+i.val, by omega⟩
```

- `good_63` · line 85 · unverified · axioms unavailable

```lean
theorem good_63 : ∀ i : Fin 1024, good ⟨64512+i.val, by omega⟩
```

- `good_64` · line 86 · unverified · axioms unavailable

```lean
theorem good_64 : ∀ i : Fin 1024, good ⟨65536+i.val, by omega⟩
```

- `good_65` · line 87 · unverified · axioms unavailable

```lean
theorem good_65 : ∀ i : Fin 1024, good ⟨66560+i.val, by omega⟩
```

- `good_66` · line 88 · unverified · axioms unavailable

```lean
theorem good_66 : ∀ i : Fin 1024, good ⟨67584+i.val, by omega⟩
```

- `good_67` · line 89 · unverified · axioms unavailable

```lean
theorem good_67 : ∀ i : Fin 1024, good ⟨68608+i.val, by omega⟩
```

- `good_68` · line 90 · unverified · axioms unavailable

```lean
theorem good_68 : ∀ i : Fin 1024, good ⟨69632+i.val, by omega⟩
```

- `good_69` · line 91 · unverified · axioms unavailable

```lean
theorem good_69 : ∀ i : Fin 1024, good ⟨70656+i.val, by omega⟩
```

- `good_70` · line 92 · unverified · axioms unavailable

```lean
theorem good_70 : ∀ i : Fin 1024, good ⟨71680+i.val, by omega⟩
```

- `good_71` · line 93 · unverified · axioms unavailable

```lean
theorem good_71 : ∀ i : Fin 1024, good ⟨72704+i.val, by omega⟩
```

- `good_72` · line 94 · unverified · axioms unavailable

```lean
theorem good_72 : ∀ i : Fin 1024, good ⟨73728+i.val, by omega⟩
```

- `good_73` · line 95 · unverified · axioms unavailable

```lean
theorem good_73 : ∀ i : Fin 1024, good ⟨74752+i.val, by omega⟩
```

- `good_74` · line 96 · unverified · axioms unavailable

```lean
theorem good_74 : ∀ i : Fin 1024, good ⟨75776+i.val, by omega⟩
```

- `good_75` · line 97 · unverified · axioms unavailable

```lean
theorem good_75 : ∀ i : Fin 1024, good ⟨76800+i.val, by omega⟩
```

- `good_76` · line 98 · unverified · axioms unavailable

```lean
theorem good_76 : ∀ i : Fin 1024, good ⟨77824+i.val, by omega⟩
```

- `good_77` · line 99 · unverified · axioms unavailable

```lean
theorem good_77 : ∀ i : Fin 1024, good ⟨78848+i.val, by omega⟩
```

- `good_78` · line 100 · unverified · axioms unavailable

```lean
theorem good_78 : ∀ i : Fin 1024, good ⟨79872+i.val, by omega⟩
```

- `good_79` · line 101 · unverified · axioms unavailable

```lean
theorem good_79 : ∀ i : Fin 1024, good ⟨80896+i.val, by omega⟩
```

- `good_80` · line 102 · unverified · axioms unavailable

```lean
theorem good_80 : ∀ i : Fin 1024, good ⟨81920+i.val, by omega⟩
```

- `good_81` · line 103 · unverified · axioms unavailable

```lean
theorem good_81 : ∀ i : Fin 1024, good ⟨82944+i.val, by omega⟩
```

- `good_82` · line 104 · unverified · axioms unavailable

```lean
theorem good_82 : ∀ i : Fin 1024, good ⟨83968+i.val, by omega⟩
```

- `good_83` · line 105 · unverified · axioms unavailable

```lean
theorem good_83 : ∀ i : Fin 1024, good ⟨84992+i.val, by omega⟩
```

- `good_84` · line 106 · unverified · axioms unavailable

```lean
theorem good_84 : ∀ i : Fin 1024, good ⟨86016+i.val, by omega⟩
```

- `good_85` · line 107 · unverified · axioms unavailable

```lean
theorem good_85 : ∀ i : Fin 1024, good ⟨87040+i.val, by omega⟩
```

- `good_86` · line 108 · unverified · axioms unavailable

```lean
theorem good_86 : ∀ i : Fin 1024, good ⟨88064+i.val, by omega⟩
```

- `good_87` · line 109 · unverified · axioms unavailable

```lean
theorem good_87 : ∀ i : Fin 1024, good ⟨89088+i.val, by omega⟩
```

- `good_88` · line 110 · unverified · axioms unavailable

```lean
theorem good_88 : ∀ i : Fin 1024, good ⟨90112+i.val, by omega⟩
```

- `good_89` · line 111 · unverified · axioms unavailable

```lean
theorem good_89 : ∀ i : Fin 1024, good ⟨91136+i.val, by omega⟩
```

- `good_90` · line 112 · unverified · axioms unavailable

```lean
theorem good_90 : ∀ i : Fin 1024, good ⟨92160+i.val, by omega⟩
```

- `good_91` · line 113 · unverified · axioms unavailable

```lean
theorem good_91 : ∀ i : Fin 1024, good ⟨93184+i.val, by omega⟩
```

- `good_92` · line 114 · unverified · axioms unavailable

```lean
theorem good_92 : ∀ i : Fin 1024, good ⟨94208+i.val, by omega⟩
```

- `good_93` · line 115 · unverified · axioms unavailable

```lean
theorem good_93 : ∀ i : Fin 1024, good ⟨95232+i.val, by omega⟩
```

- `good_94` · line 116 · unverified · axioms unavailable

```lean
theorem good_94 : ∀ i : Fin 1024, good ⟨96256+i.val, by omega⟩
```

- `good_95` · line 117 · unverified · axioms unavailable

```lean
theorem good_95 : ∀ i : Fin 1024, good ⟨97280+i.val, by omega⟩
```

- `good_96` · line 118 · unverified · axioms unavailable

```lean
theorem good_96 : ∀ i : Fin 1024, good ⟨98304+i.val, by omega⟩
```

- `good_97` · line 119 · unverified · axioms unavailable

```lean
theorem good_97 : ∀ i : Fin 1024, good ⟨99328+i.val, by omega⟩
```

- `good_98` · line 120 · unverified · axioms unavailable

```lean
theorem good_98 : ∀ i : Fin 1024, good ⟨100352+i.val, by omega⟩
```

- `good_99` · line 121 · unverified · axioms unavailable

```lean
theorem good_99 : ∀ i : Fin 1024, good ⟨101376+i.val, by omega⟩
```

- `good_100` · line 122 · unverified · axioms unavailable

```lean
theorem good_100 : ∀ i : Fin 1024, good ⟨102400+i.val, by omega⟩
```

- `good_101` · line 123 · unverified · axioms unavailable

```lean
theorem good_101 : ∀ i : Fin 1024, good ⟨103424+i.val, by omega⟩
```

- `good_102` · line 124 · unverified · axioms unavailable

```lean
theorem good_102 : ∀ i : Fin 1024, good ⟨104448+i.val, by omega⟩
```

- `good_103` · line 125 · unverified · axioms unavailable

```lean
theorem good_103 : ∀ i : Fin 1024, good ⟨105472+i.val, by omega⟩
```

- `good_104` · line 126 · unverified · axioms unavailable

```lean
theorem good_104 : ∀ i : Fin 1024, good ⟨106496+i.val, by omega⟩
```

- `good_105` · line 127 · unverified · axioms unavailable

```lean
theorem good_105 : ∀ i : Fin 1024, good ⟨107520+i.val, by omega⟩
```

- `good_106` · line 128 · unverified · axioms unavailable

```lean
theorem good_106 : ∀ i : Fin 1024, good ⟨108544+i.val, by omega⟩
```

- `good_107` · line 129 · unverified · axioms unavailable

```lean
theorem good_107 : ∀ i : Fin 1024, good ⟨109568+i.val, by omega⟩
```

- `good_108` · line 130 · unverified · axioms unavailable

```lean
theorem good_108 : ∀ i : Fin 1024, good ⟨110592+i.val, by omega⟩
```

- `good_109` · line 131 · unverified · axioms unavailable

```lean
theorem good_109 : ∀ i : Fin 1024, good ⟨111616+i.val, by omega⟩
```

- `good_110` · line 132 · unverified · axioms unavailable

```lean
theorem good_110 : ∀ i : Fin 1024, good ⟨112640+i.val, by omega⟩
```

- `good_111` · line 133 · unverified · axioms unavailable

```lean
theorem good_111 : ∀ i : Fin 1024, good ⟨113664+i.val, by omega⟩
```

- `good_112` · line 134 · unverified · axioms unavailable

```lean
theorem good_112 : ∀ i : Fin 1024, good ⟨114688+i.val, by omega⟩
```

- `good_113` · line 135 · unverified · axioms unavailable

```lean
theorem good_113 : ∀ i : Fin 1024, good ⟨115712+i.val, by omega⟩
```

- `good_114` · line 136 · unverified · axioms unavailable

```lean
theorem good_114 : ∀ i : Fin 1024, good ⟨116736+i.val, by omega⟩
```

- `good_115` · line 137 · unverified · axioms unavailable

```lean
theorem good_115 : ∀ i : Fin 1024, good ⟨117760+i.val, by omega⟩
```

- `good_116` · line 138 · unverified · axioms unavailable

```lean
theorem good_116 : ∀ i : Fin 1024, good ⟨118784+i.val, by omega⟩
```

- `good_117` · line 139 · unverified · axioms unavailable

```lean
theorem good_117 : ∀ i : Fin 1024, good ⟨119808+i.val, by omega⟩
```

- `good_118` · line 140 · unverified · axioms unavailable

```lean
theorem good_118 : ∀ i : Fin 1024, good ⟨120832+i.val, by omega⟩
```

- `good_119` · line 141 · unverified · axioms unavailable

```lean
theorem good_119 : ∀ i : Fin 1024, good ⟨121856+i.val, by omega⟩
```

- `good_120` · line 142 · unverified · axioms unavailable

```lean
theorem good_120 : ∀ i : Fin 1024, good ⟨122880+i.val, by omega⟩
```

- `good_121` · line 143 · unverified · axioms unavailable

```lean
theorem good_121 : ∀ i : Fin 1024, good ⟨123904+i.val, by omega⟩
```

- `good_122` · line 144 · unverified · axioms unavailable

```lean
theorem good_122 : ∀ i : Fin 1024, good ⟨124928+i.val, by omega⟩
```

- `good_123` · line 145 · unverified · axioms unavailable

```lean
theorem good_123 : ∀ i : Fin 1024, good ⟨125952+i.val, by omega⟩
```

- `good_124` · line 146 · unverified · axioms unavailable

```lean
theorem good_124 : ∀ i : Fin 1024, good ⟨126976+i.val, by omega⟩
```

- `good_125` · line 147 · unverified · axioms unavailable

```lean
theorem good_125 : ∀ i : Fin 1024, good ⟨128000+i.val, by omega⟩
```

- `good_126` · line 148 · unverified · axioms unavailable

```lean
theorem good_126 : ∀ i : Fin 1024, good ⟨129024+i.val, by omega⟩
```

- `good_127` · line 149 · unverified · axioms unavailable

```lean
theorem good_127 : ∀ i : Fin 1024, good ⟨130048+i.val, by omega⟩
```

- `good_128` · line 150 · unverified · axioms unavailable

```lean
theorem good_128 : ∀ i : Fin 1024, good ⟨131072+i.val, by omega⟩
```

- `good_129` · line 151 · unverified · axioms unavailable

```lean
theorem good_129 : ∀ i : Fin 1024, good ⟨132096+i.val, by omega⟩
```

- `good_130` · line 152 · unverified · axioms unavailable

```lean
theorem good_130 : ∀ i : Fin 1024, good ⟨133120+i.val, by omega⟩
```

- `good_131` · line 153 · unverified · axioms unavailable

```lean
theorem good_131 : ∀ i : Fin 1024, good ⟨134144+i.val, by omega⟩
```

- `good_132` · line 154 · unverified · axioms unavailable

```lean
theorem good_132 : ∀ i : Fin 1024, good ⟨135168+i.val, by omega⟩
```

- `good_133` · line 155 · unverified · axioms unavailable

```lean
theorem good_133 : ∀ i : Fin 1024, good ⟨136192+i.val, by omega⟩
```

- `good_134` · line 156 · unverified · axioms unavailable

```lean
theorem good_134 : ∀ i : Fin 1024, good ⟨137216+i.val, by omega⟩
```

- `good_135` · line 157 · unverified · axioms unavailable

```lean
theorem good_135 : ∀ i : Fin 1024, good ⟨138240+i.val, by omega⟩
```

- `good_136` · line 158 · unverified · axioms unavailable

```lean
theorem good_136 : ∀ i : Fin 1024, good ⟨139264+i.val, by omega⟩
```

- `good_137` · line 159 · unverified · axioms unavailable

```lean
theorem good_137 : ∀ i : Fin 1024, good ⟨140288+i.val, by omega⟩
```

- `good_138` · line 160 · unverified · axioms unavailable

```lean
theorem good_138 : ∀ i : Fin 1024, good ⟨141312+i.val, by omega⟩
```

- `good_139` · line 161 · unverified · axioms unavailable

```lean
theorem good_139 : ∀ i : Fin 1024, good ⟨142336+i.val, by omega⟩
```

- `good_140` · line 162 · unverified · axioms unavailable

```lean
theorem good_140 : ∀ i : Fin 1024, good ⟨143360+i.val, by omega⟩
```

- `good_141` · line 163 · unverified · axioms unavailable

```lean
theorem good_141 : ∀ i : Fin 1024, good ⟨144384+i.val, by omega⟩
```

- `good_142` · line 164 · unverified · axioms unavailable

```lean
theorem good_142 : ∀ i : Fin 1024, good ⟨145408+i.val, by omega⟩
```

- `good_143` · line 165 · unverified · axioms unavailable

```lean
theorem good_143 : ∀ i : Fin 1024, good ⟨146432+i.val, by omega⟩
```

- `good_144` · line 166 · unverified · axioms unavailable

```lean
theorem good_144 : ∀ i : Fin 1024, good ⟨147456+i.val, by omega⟩
```

- `good_145` · line 167 · unverified · axioms unavailable

```lean
theorem good_145 : ∀ i : Fin 1024, good ⟨148480+i.val, by omega⟩
```

- `good_146` · line 168 · unverified · axioms unavailable

```lean
theorem good_146 : ∀ i : Fin 1024, good ⟨149504+i.val, by omega⟩
```

- `good_147` · line 169 · unverified · axioms unavailable

```lean
theorem good_147 : ∀ i : Fin 1024, good ⟨150528+i.val, by omega⟩
```

- `good_148` · line 170 · unverified · axioms unavailable

```lean
theorem good_148 : ∀ i : Fin 1024, good ⟨151552+i.val, by omega⟩
```

- `good_149` · line 171 · unverified · axioms unavailable

```lean
theorem good_149 : ∀ i : Fin 1024, good ⟨152576+i.val, by omega⟩
```

- `good_150` · line 172 · unverified · axioms unavailable

```lean
theorem good_150 : ∀ i : Fin 1024, good ⟨153600+i.val, by omega⟩
```

- `good_151` · line 173 · unverified · axioms unavailable

```lean
theorem good_151 : ∀ i : Fin 1024, good ⟨154624+i.val, by omega⟩
```

- `good_152` · line 174 · unverified · axioms unavailable

```lean
theorem good_152 : ∀ i : Fin 1024, good ⟨155648+i.val, by omega⟩
```

- `good_153` · line 175 · unverified · axioms unavailable

```lean
theorem good_153 : ∀ i : Fin 1024, good ⟨156672+i.val, by omega⟩
```

- `good_154` · line 176 · unverified · axioms unavailable

```lean
theorem good_154 : ∀ i : Fin 1024, good ⟨157696+i.val, by omega⟩
```

- `good_155` · line 177 · unverified · axioms unavailable

```lean
theorem good_155 : ∀ i : Fin 1024, good ⟨158720+i.val, by omega⟩
```

- `good_156` · line 178 · unverified · axioms unavailable

```lean
theorem good_156 : ∀ i : Fin 1024, good ⟨159744+i.val, by omega⟩
```

- `good_157` · line 179 · unverified · axioms unavailable

```lean
theorem good_157 : ∀ i : Fin 1024, good ⟨160768+i.val, by omega⟩
```

- `good_158` · line 180 · unverified · axioms unavailable

```lean
theorem good_158 : ∀ i : Fin 1024, good ⟨161792+i.val, by omega⟩
```

- `good_159` · line 181 · unverified · axioms unavailable

```lean
theorem good_159 : ∀ i : Fin 1024, good ⟨162816+i.val, by omega⟩
```

- `good_160` · line 182 · unverified · axioms unavailable

```lean
theorem good_160 : ∀ i : Fin 1024, good ⟨163840+i.val, by omega⟩
```

- `good_161` · line 183 · unverified · axioms unavailable

```lean
theorem good_161 : ∀ i : Fin 1024, good ⟨164864+i.val, by omega⟩
```

- `good_162` · line 184 · unverified · axioms unavailable

```lean
theorem good_162 : ∀ i : Fin 1024, good ⟨165888+i.val, by omega⟩
```

- `good_163` · line 185 · unverified · axioms unavailable

```lean
theorem good_163 : ∀ i : Fin 1024, good ⟨166912+i.val, by omega⟩
```

- `good_164` · line 186 · unverified · axioms unavailable

```lean
theorem good_164 : ∀ i : Fin 1024, good ⟨167936+i.val, by omega⟩
```

- `good_165` · line 187 · unverified · axioms unavailable

```lean
theorem good_165 : ∀ i : Fin 1024, good ⟨168960+i.val, by omega⟩
```

- `good_166` · line 188 · unverified · axioms unavailable

```lean
theorem good_166 : ∀ i : Fin 1024, good ⟨169984+i.val, by omega⟩
```

- `good_167` · line 189 · unverified · axioms unavailable

```lean
theorem good_167 : ∀ i : Fin 1024, good ⟨171008+i.val, by omega⟩
```

- `good_168` · line 190 · unverified · axioms unavailable

```lean
theorem good_168 : ∀ i : Fin 1024, good ⟨172032+i.val, by omega⟩
```

- `good_169` · line 191 · unverified · axioms unavailable

```lean
theorem good_169 : ∀ i : Fin 1024, good ⟨173056+i.val, by omega⟩
```

- `good_170` · line 192 · unverified · axioms unavailable

```lean
theorem good_170 : ∀ i : Fin 1024, good ⟨174080+i.val, by omega⟩
```

- `good_171` · line 193 · unverified · axioms unavailable

```lean
theorem good_171 : ∀ i : Fin 1024, good ⟨175104+i.val, by omega⟩
```

- `good_172` · line 194 · unverified · axioms unavailable

```lean
theorem good_172 : ∀ i : Fin 1024, good ⟨176128+i.val, by omega⟩
```

- `good_173` · line 195 · unverified · axioms unavailable

```lean
theorem good_173 : ∀ i : Fin 1024, good ⟨177152+i.val, by omega⟩
```

- `good_174` · line 196 · unverified · axioms unavailable

```lean
theorem good_174 : ∀ i : Fin 1024, good ⟨178176+i.val, by omega⟩
```

- `good_175` · line 197 · unverified · axioms unavailable

```lean
theorem good_175 : ∀ i : Fin 1024, good ⟨179200+i.val, by omega⟩
```

- `good_176` · line 198 · unverified · axioms unavailable

```lean
theorem good_176 : ∀ i : Fin 1024, good ⟨180224+i.val, by omega⟩
```

- `good_177` · line 199 · unverified · axioms unavailable

```lean
theorem good_177 : ∀ i : Fin 1024, good ⟨181248+i.val, by omega⟩
```

- `good_178` · line 200 · unverified · axioms unavailable

```lean
theorem good_178 : ∀ i : Fin 1024, good ⟨182272+i.val, by omega⟩
```

- `good_179` · line 201 · unverified · axioms unavailable

```lean
theorem good_179 : ∀ i : Fin 1024, good ⟨183296+i.val, by omega⟩
```

- `good_180` · line 202 · unverified · axioms unavailable

```lean
theorem good_180 : ∀ i : Fin 1024, good ⟨184320+i.val, by omega⟩
```

- `good_181` · line 203 · unverified · axioms unavailable

```lean
theorem good_181 : ∀ i : Fin 1024, good ⟨185344+i.val, by omega⟩
```

- `good_182` · line 204 · unverified · axioms unavailable

```lean
theorem good_182 : ∀ i : Fin 1024, good ⟨186368+i.val, by omega⟩
```

- `good_183` · line 205 · unverified · axioms unavailable

```lean
theorem good_183 : ∀ i : Fin 1024, good ⟨187392+i.val, by omega⟩
```

- `good_184` · line 206 · unverified · axioms unavailable

```lean
theorem good_184 : ∀ i : Fin 1024, good ⟨188416+i.val, by omega⟩
```

- `good_185` · line 207 · unverified · axioms unavailable

```lean
theorem good_185 : ∀ i : Fin 1024, good ⟨189440+i.val, by omega⟩
```

- `good_186` · line 208 · unverified · axioms unavailable

```lean
theorem good_186 : ∀ i : Fin 1024, good ⟨190464+i.val, by omega⟩
```

- `good_187` · line 209 · unverified · axioms unavailable

```lean
theorem good_187 : ∀ i : Fin 1024, good ⟨191488+i.val, by omega⟩
```

- `good_188` · line 210 · unverified · axioms unavailable

```lean
theorem good_188 : ∀ i : Fin 1024, good ⟨192512+i.val, by omega⟩
```

- `good_189` · line 211 · unverified · axioms unavailable

```lean
theorem good_189 : ∀ i : Fin 1024, good ⟨193536+i.val, by omega⟩
```

- `good_190` · line 212 · unverified · axioms unavailable

```lean
theorem good_190 : ∀ i : Fin 1024, good ⟨194560+i.val, by omega⟩
```

- `good_191` · line 213 · unverified · axioms unavailable

```lean
theorem good_191 : ∀ i : Fin 1024, good ⟨195584+i.val, by omega⟩
```

- `good_192` · line 214 · unverified · axioms unavailable

```lean
theorem good_192 : ∀ i : Fin 1024, good ⟨196608+i.val, by omega⟩
```

- `good_193` · line 215 · unverified · axioms unavailable

```lean
theorem good_193 : ∀ i : Fin 1024, good ⟨197632+i.val, by omega⟩
```

- `good_194` · line 216 · unverified · axioms unavailable

```lean
theorem good_194 : ∀ i : Fin 1024, good ⟨198656+i.val, by omega⟩
```

- `good_195` · line 217 · unverified · axioms unavailable

```lean
theorem good_195 : ∀ i : Fin 1024, good ⟨199680+i.val, by omega⟩
```

- `good_196` · line 218 · unverified · axioms unavailable

```lean
theorem good_196 : ∀ i : Fin 1024, good ⟨200704+i.val, by omega⟩
```

- `good_197` · line 219 · unverified · axioms unavailable

```lean
theorem good_197 : ∀ i : Fin 1024, good ⟨201728+i.val, by omega⟩
```

- `good_198` · line 220 · unverified · axioms unavailable

```lean
theorem good_198 : ∀ i : Fin 1024, good ⟨202752+i.val, by omega⟩
```

- `good_199` · line 221 · unverified · axioms unavailable

```lean
theorem good_199 : ∀ i : Fin 1024, good ⟨203776+i.val, by omega⟩
```

- `good_200` · line 222 · unverified · axioms unavailable

```lean
theorem good_200 : ∀ i : Fin 1024, good ⟨204800+i.val, by omega⟩
```

- `good_201` · line 223 · unverified · axioms unavailable

```lean
theorem good_201 : ∀ i : Fin 1024, good ⟨205824+i.val, by omega⟩
```

- `good_202` · line 224 · unverified · axioms unavailable

```lean
theorem good_202 : ∀ i : Fin 1024, good ⟨206848+i.val, by omega⟩
```

- `good_203` · line 225 · unverified · axioms unavailable

```lean
theorem good_203 : ∀ i : Fin 1024, good ⟨207872+i.val, by omega⟩
```

- `good_204` · line 226 · unverified · axioms unavailable

```lean
theorem good_204 : ∀ i : Fin 1024, good ⟨208896+i.val, by omega⟩
```

- `good_205` · line 227 · unverified · axioms unavailable

```lean
theorem good_205 : ∀ i : Fin 1024, good ⟨209920+i.val, by omega⟩
```

- `good_206` · line 228 · unverified · axioms unavailable

```lean
theorem good_206 : ∀ i : Fin 1024, good ⟨210944+i.val, by omega⟩
```

- `good_207` · line 229 · unverified · axioms unavailable

```lean
theorem good_207 : ∀ i : Fin 1024, good ⟨211968+i.val, by omega⟩
```

- `good_208` · line 230 · unverified · axioms unavailable

```lean
theorem good_208 : ∀ i : Fin 1024, good ⟨212992+i.val, by omega⟩
```

- `good_209` · line 231 · unverified · axioms unavailable

```lean
theorem good_209 : ∀ i : Fin 1024, good ⟨214016+i.val, by omega⟩
```

- `good_210` · line 232 · unverified · axioms unavailable

```lean
theorem good_210 : ∀ i : Fin 1024, good ⟨215040+i.val, by omega⟩
```

- `good_211` · line 233 · unverified · axioms unavailable

```lean
theorem good_211 : ∀ i : Fin 1024, good ⟨216064+i.val, by omega⟩
```

- `good_212` · line 234 · unverified · axioms unavailable

```lean
theorem good_212 : ∀ i : Fin 1024, good ⟨217088+i.val, by omega⟩
```

- `good_213` · line 235 · unverified · axioms unavailable

```lean
theorem good_213 : ∀ i : Fin 1024, good ⟨218112+i.val, by omega⟩
```

- `good_214` · line 236 · unverified · axioms unavailable

```lean
theorem good_214 : ∀ i : Fin 1024, good ⟨219136+i.val, by omega⟩
```

- `good_215` · line 237 · unverified · axioms unavailable

```lean
theorem good_215 : ∀ i : Fin 1024, good ⟨220160+i.val, by omega⟩
```

- `good_216` · line 238 · unverified · axioms unavailable

```lean
theorem good_216 : ∀ i : Fin 1024, good ⟨221184+i.val, by omega⟩
```

- `good_217` · line 239 · unverified · axioms unavailable

```lean
theorem good_217 : ∀ i : Fin 1024, good ⟨222208+i.val, by omega⟩
```

- `good_218` · line 240 · unverified · axioms unavailable

```lean
theorem good_218 : ∀ i : Fin 1024, good ⟨223232+i.val, by omega⟩
```

- `good_219` · line 241 · unverified · axioms unavailable

```lean
theorem good_219 : ∀ i : Fin 1024, good ⟨224256+i.val, by omega⟩
```

- `good_220` · line 242 · unverified · axioms unavailable

```lean
theorem good_220 : ∀ i : Fin 1024, good ⟨225280+i.val, by omega⟩
```

- `good_221` · line 243 · unverified · axioms unavailable

```lean
theorem good_221 : ∀ i : Fin 1024, good ⟨226304+i.val, by omega⟩
```

- `good_222` · line 244 · unverified · axioms unavailable

```lean
theorem good_222 : ∀ i : Fin 1024, good ⟨227328+i.val, by omega⟩
```

- `good_223` · line 245 · unverified · axioms unavailable

```lean
theorem good_223 : ∀ i : Fin 1024, good ⟨228352+i.val, by omega⟩
```

- `good_224` · line 246 · unverified · axioms unavailable

```lean
theorem good_224 : ∀ i : Fin 1024, good ⟨229376+i.val, by omega⟩
```

- `good_225` · line 247 · unverified · axioms unavailable

```lean
theorem good_225 : ∀ i : Fin 1024, good ⟨230400+i.val, by omega⟩
```

- `good_226` · line 248 · unverified · axioms unavailable

```lean
theorem good_226 : ∀ i : Fin 1024, good ⟨231424+i.val, by omega⟩
```

- `good_227` · line 249 · unverified · axioms unavailable

```lean
theorem good_227 : ∀ i : Fin 1024, good ⟨232448+i.val, by omega⟩
```

- `good_228` · line 250 · unverified · axioms unavailable

```lean
theorem good_228 : ∀ i : Fin 1024, good ⟨233472+i.val, by omega⟩
```

- `good_229` · line 251 · unverified · axioms unavailable

```lean
theorem good_229 : ∀ i : Fin 1024, good ⟨234496+i.val, by omega⟩
```

- `good_230` · line 252 · unverified · axioms unavailable

```lean
theorem good_230 : ∀ i : Fin 1024, good ⟨235520+i.val, by omega⟩
```

- `good_231` · line 253 · unverified · axioms unavailable

```lean
theorem good_231 : ∀ i : Fin 1024, good ⟨236544+i.val, by omega⟩
```

- `good_232` · line 254 · unverified · axioms unavailable

```lean
theorem good_232 : ∀ i : Fin 1024, good ⟨237568+i.val, by omega⟩
```

- `good_233` · line 255 · unverified · axioms unavailable

```lean
theorem good_233 : ∀ i : Fin 1024, good ⟨238592+i.val, by omega⟩
```

- `good_234` · line 256 · unverified · axioms unavailable

```lean
theorem good_234 : ∀ i : Fin 1024, good ⟨239616+i.val, by omega⟩
```

- `good_235` · line 257 · unverified · axioms unavailable

```lean
theorem good_235 : ∀ i : Fin 1024, good ⟨240640+i.val, by omega⟩
```

- `good_236` · line 258 · unverified · axioms unavailable

```lean
theorem good_236 : ∀ i : Fin 1024, good ⟨241664+i.val, by omega⟩
```

- `good_237` · line 259 · unverified · axioms unavailable

```lean
theorem good_237 : ∀ i : Fin 1024, good ⟨242688+i.val, by omega⟩
```

- `good_238` · line 260 · unverified · axioms unavailable

```lean
theorem good_238 : ∀ i : Fin 1024, good ⟨243712+i.val, by omega⟩
```

- `good_239` · line 261 · unverified · axioms unavailable

```lean
theorem good_239 : ∀ i : Fin 1024, good ⟨244736+i.val, by omega⟩
```

- `good_240` · line 262 · unverified · axioms unavailable

```lean
theorem good_240 : ∀ i : Fin 1024, good ⟨245760+i.val, by omega⟩
```

- `good_241` · line 263 · unverified · axioms unavailable

```lean
theorem good_241 : ∀ i : Fin 1024, good ⟨246784+i.val, by omega⟩
```

- `good_242` · line 264 · unverified · axioms unavailable

```lean
theorem good_242 : ∀ i : Fin 1024, good ⟨247808+i.val, by omega⟩
```

- `good_243` · line 265 · unverified · axioms unavailable

```lean
theorem good_243 : ∀ i : Fin 1024, good ⟨248832+i.val, by omega⟩
```

- `good_244` · line 266 · unverified · axioms unavailable

```lean
theorem good_244 : ∀ i : Fin 1024, good ⟨249856+i.val, by omega⟩
```

- `good_245` · line 267 · unverified · axioms unavailable

```lean
theorem good_245 : ∀ i : Fin 1024, good ⟨250880+i.val, by omega⟩
```

- `good_246` · line 268 · unverified · axioms unavailable

```lean
theorem good_246 : ∀ i : Fin 1024, good ⟨251904+i.val, by omega⟩
```

- `good_247` · line 269 · unverified · axioms unavailable

```lean
theorem good_247 : ∀ i : Fin 1024, good ⟨252928+i.val, by omega⟩
```

- `good_248` · line 270 · unverified · axioms unavailable

```lean
theorem good_248 : ∀ i : Fin 1024, good ⟨253952+i.val, by omega⟩
```

- `good_249` · line 271 · unverified · axioms unavailable

```lean
theorem good_249 : ∀ i : Fin 1024, good ⟨254976+i.val, by omega⟩
```

- `good_250` · line 272 · unverified · axioms unavailable

```lean
theorem good_250 : ∀ i : Fin 1024, good ⟨256000+i.val, by omega⟩
```

- `good_251` · line 273 · unverified · axioms unavailable

```lean
theorem good_251 : ∀ i : Fin 1024, good ⟨257024+i.val, by omega⟩
```

- `good_252` · line 274 · unverified · axioms unavailable

```lean
theorem good_252 : ∀ i : Fin 1024, good ⟨258048+i.val, by omega⟩
```

- `good_253` · line 275 · unverified · axioms unavailable

```lean
theorem good_253 : ∀ i : Fin 1024, good ⟨259072+i.val, by omega⟩
```

- `good_254` · line 276 · unverified · axioms unavailable

```lean
theorem good_254 : ∀ i : Fin 1024, good ⟨260096+i.val, by omega⟩
```

- `good_255` · line 277 · unverified · axioms unavailable

```lean
theorem good_255 : ∀ i : Fin 1024, good ⟨261120+i.val, by omega⟩
```

- `good_all` · line 278 · unverified · axioms unavailable

```lean
theorem good_all (s : Code) : good s
```

### [`BaseCertSlow.lean`](lean/unverified/BaseCertSlow.lean)

**unverified (not standalone, imports `Definitions.lean`) — fails.**

First error

> 20-minute limit reached

- `good_0` · line 22 · unverified · axioms unavailable

```lean
theorem good_0 : ∀ i : Fin 1024, good ⟨0+i.val, by omega⟩
```

- `good_1` · line 23 · unverified · axioms unavailable

```lean
theorem good_1 : ∀ i : Fin 1024, good ⟨1024+i.val, by omega⟩
```

- `good_2` · line 24 · unverified · axioms unavailable

```lean
theorem good_2 : ∀ i : Fin 1024, good ⟨2048+i.val, by omega⟩
```

- `good_3` · line 25 · unverified · axioms unavailable

```lean
theorem good_3 : ∀ i : Fin 1024, good ⟨3072+i.val, by omega⟩
```

- `good_4` · line 26 · unverified · axioms unavailable

```lean
theorem good_4 : ∀ i : Fin 1024, good ⟨4096+i.val, by omega⟩
```

- `good_5` · line 27 · unverified · axioms unavailable

```lean
theorem good_5 : ∀ i : Fin 1024, good ⟨5120+i.val, by omega⟩
```

- `good_6` · line 28 · unverified · axioms unavailable

```lean
theorem good_6 : ∀ i : Fin 1024, good ⟨6144+i.val, by omega⟩
```

- `good_7` · line 29 · unverified · axioms unavailable

```lean
theorem good_7 : ∀ i : Fin 1024, good ⟨7168+i.val, by omega⟩
```

- `good_8` · line 30 · unverified · axioms unavailable

```lean
theorem good_8 : ∀ i : Fin 1024, good ⟨8192+i.val, by omega⟩
```

- `good_9` · line 31 · unverified · axioms unavailable

```lean
theorem good_9 : ∀ i : Fin 1024, good ⟨9216+i.val, by omega⟩
```

- `good_10` · line 32 · unverified · axioms unavailable

```lean
theorem good_10 : ∀ i : Fin 1024, good ⟨10240+i.val, by omega⟩
```

- `good_11` · line 33 · unverified · axioms unavailable

```lean
theorem good_11 : ∀ i : Fin 1024, good ⟨11264+i.val, by omega⟩
```

- `good_12` · line 34 · unverified · axioms unavailable

```lean
theorem good_12 : ∀ i : Fin 1024, good ⟨12288+i.val, by omega⟩
```

- `good_13` · line 35 · unverified · axioms unavailable

```lean
theorem good_13 : ∀ i : Fin 1024, good ⟨13312+i.val, by omega⟩
```

- `good_14` · line 36 · unverified · axioms unavailable

```lean
theorem good_14 : ∀ i : Fin 1024, good ⟨14336+i.val, by omega⟩
```

- `good_15` · line 37 · unverified · axioms unavailable

```lean
theorem good_15 : ∀ i : Fin 1024, good ⟨15360+i.val, by omega⟩
```

- `good_16` · line 38 · unverified · axioms unavailable

```lean
theorem good_16 : ∀ i : Fin 1024, good ⟨16384+i.val, by omega⟩
```

- `good_17` · line 39 · unverified · axioms unavailable

```lean
theorem good_17 : ∀ i : Fin 1024, good ⟨17408+i.val, by omega⟩
```

- `good_18` · line 40 · unverified · axioms unavailable

```lean
theorem good_18 : ∀ i : Fin 1024, good ⟨18432+i.val, by omega⟩
```

- `good_19` · line 41 · unverified · axioms unavailable

```lean
theorem good_19 : ∀ i : Fin 1024, good ⟨19456+i.val, by omega⟩
```

- `good_20` · line 42 · unverified · axioms unavailable

```lean
theorem good_20 : ∀ i : Fin 1024, good ⟨20480+i.val, by omega⟩
```

- `good_21` · line 43 · unverified · axioms unavailable

```lean
theorem good_21 : ∀ i : Fin 1024, good ⟨21504+i.val, by omega⟩
```

- `good_22` · line 44 · unverified · axioms unavailable

```lean
theorem good_22 : ∀ i : Fin 1024, good ⟨22528+i.val, by omega⟩
```

- `good_23` · line 45 · unverified · axioms unavailable

```lean
theorem good_23 : ∀ i : Fin 1024, good ⟨23552+i.val, by omega⟩
```

- `good_24` · line 46 · unverified · axioms unavailable

```lean
theorem good_24 : ∀ i : Fin 1024, good ⟨24576+i.val, by omega⟩
```

- `good_25` · line 47 · unverified · axioms unavailable

```lean
theorem good_25 : ∀ i : Fin 1024, good ⟨25600+i.val, by omega⟩
```

- `good_26` · line 48 · unverified · axioms unavailable

```lean
theorem good_26 : ∀ i : Fin 1024, good ⟨26624+i.val, by omega⟩
```

- `good_27` · line 49 · unverified · axioms unavailable

```lean
theorem good_27 : ∀ i : Fin 1024, good ⟨27648+i.val, by omega⟩
```

- `good_28` · line 50 · unverified · axioms unavailable

```lean
theorem good_28 : ∀ i : Fin 1024, good ⟨28672+i.val, by omega⟩
```

- `good_29` · line 51 · unverified · axioms unavailable

```lean
theorem good_29 : ∀ i : Fin 1024, good ⟨29696+i.val, by omega⟩
```

- `good_30` · line 52 · unverified · axioms unavailable

```lean
theorem good_30 : ∀ i : Fin 1024, good ⟨30720+i.val, by omega⟩
```

- `good_31` · line 53 · unverified · axioms unavailable

```lean
theorem good_31 : ∀ i : Fin 1024, good ⟨31744+i.val, by omega⟩
```

- `good_32` · line 54 · unverified · axioms unavailable

```lean
theorem good_32 : ∀ i : Fin 1024, good ⟨32768+i.val, by omega⟩
```

- `good_33` · line 55 · unverified · axioms unavailable

```lean
theorem good_33 : ∀ i : Fin 1024, good ⟨33792+i.val, by omega⟩
```

- `good_34` · line 56 · unverified · axioms unavailable

```lean
theorem good_34 : ∀ i : Fin 1024, good ⟨34816+i.val, by omega⟩
```

- `good_35` · line 57 · unverified · axioms unavailable

```lean
theorem good_35 : ∀ i : Fin 1024, good ⟨35840+i.val, by omega⟩
```

- `good_36` · line 58 · unverified · axioms unavailable

```lean
theorem good_36 : ∀ i : Fin 1024, good ⟨36864+i.val, by omega⟩
```

- `good_37` · line 59 · unverified · axioms unavailable

```lean
theorem good_37 : ∀ i : Fin 1024, good ⟨37888+i.val, by omega⟩
```

- `good_38` · line 60 · unverified · axioms unavailable

```lean
theorem good_38 : ∀ i : Fin 1024, good ⟨38912+i.val, by omega⟩
```

- `good_39` · line 61 · unverified · axioms unavailable

```lean
theorem good_39 : ∀ i : Fin 1024, good ⟨39936+i.val, by omega⟩
```

- `good_40` · line 62 · unverified · axioms unavailable

```lean
theorem good_40 : ∀ i : Fin 1024, good ⟨40960+i.val, by omega⟩
```

- `good_41` · line 63 · unverified · axioms unavailable

```lean
theorem good_41 : ∀ i : Fin 1024, good ⟨41984+i.val, by omega⟩
```

- `good_42` · line 64 · unverified · axioms unavailable

```lean
theorem good_42 : ∀ i : Fin 1024, good ⟨43008+i.val, by omega⟩
```

- `good_43` · line 65 · unverified · axioms unavailable

```lean
theorem good_43 : ∀ i : Fin 1024, good ⟨44032+i.val, by omega⟩
```

- `good_44` · line 66 · unverified · axioms unavailable

```lean
theorem good_44 : ∀ i : Fin 1024, good ⟨45056+i.val, by omega⟩
```

- `good_45` · line 67 · unverified · axioms unavailable

```lean
theorem good_45 : ∀ i : Fin 1024, good ⟨46080+i.val, by omega⟩
```

- `good_46` · line 68 · unverified · axioms unavailable

```lean
theorem good_46 : ∀ i : Fin 1024, good ⟨47104+i.val, by omega⟩
```

- `good_47` · line 69 · unverified · axioms unavailable

```lean
theorem good_47 : ∀ i : Fin 1024, good ⟨48128+i.val, by omega⟩
```

- `good_48` · line 70 · unverified · axioms unavailable

```lean
theorem good_48 : ∀ i : Fin 1024, good ⟨49152+i.val, by omega⟩
```

- `good_49` · line 71 · unverified · axioms unavailable

```lean
theorem good_49 : ∀ i : Fin 1024, good ⟨50176+i.val, by omega⟩
```

- `good_50` · line 72 · unverified · axioms unavailable

```lean
theorem good_50 : ∀ i : Fin 1024, good ⟨51200+i.val, by omega⟩
```

- `good_51` · line 73 · unverified · axioms unavailable

```lean
theorem good_51 : ∀ i : Fin 1024, good ⟨52224+i.val, by omega⟩
```

- `good_52` · line 74 · unverified · axioms unavailable

```lean
theorem good_52 : ∀ i : Fin 1024, good ⟨53248+i.val, by omega⟩
```

- `good_53` · line 75 · unverified · axioms unavailable

```lean
theorem good_53 : ∀ i : Fin 1024, good ⟨54272+i.val, by omega⟩
```

- `good_54` · line 76 · unverified · axioms unavailable

```lean
theorem good_54 : ∀ i : Fin 1024, good ⟨55296+i.val, by omega⟩
```

- `good_55` · line 77 · unverified · axioms unavailable

```lean
theorem good_55 : ∀ i : Fin 1024, good ⟨56320+i.val, by omega⟩
```

- `good_56` · line 78 · unverified · axioms unavailable

```lean
theorem good_56 : ∀ i : Fin 1024, good ⟨57344+i.val, by omega⟩
```

- `good_57` · line 79 · unverified · axioms unavailable

```lean
theorem good_57 : ∀ i : Fin 1024, good ⟨58368+i.val, by omega⟩
```

- `good_58` · line 80 · unverified · axioms unavailable

```lean
theorem good_58 : ∀ i : Fin 1024, good ⟨59392+i.val, by omega⟩
```

- `good_59` · line 81 · unverified · axioms unavailable

```lean
theorem good_59 : ∀ i : Fin 1024, good ⟨60416+i.val, by omega⟩
```

- `good_60` · line 82 · unverified · axioms unavailable

```lean
theorem good_60 : ∀ i : Fin 1024, good ⟨61440+i.val, by omega⟩
```

- `good_61` · line 83 · unverified · axioms unavailable

```lean
theorem good_61 : ∀ i : Fin 1024, good ⟨62464+i.val, by omega⟩
```

- `good_62` · line 84 · unverified · axioms unavailable

```lean
theorem good_62 : ∀ i : Fin 1024, good ⟨63488+i.val, by omega⟩
```

- `good_63` · line 85 · unverified · axioms unavailable

```lean
theorem good_63 : ∀ i : Fin 1024, good ⟨64512+i.val, by omega⟩
```

- `good_64` · line 86 · unverified · axioms unavailable

```lean
theorem good_64 : ∀ i : Fin 1024, good ⟨65536+i.val, by omega⟩
```

- `good_65` · line 87 · unverified · axioms unavailable

```lean
theorem good_65 : ∀ i : Fin 1024, good ⟨66560+i.val, by omega⟩
```

- `good_66` · line 88 · unverified · axioms unavailable

```lean
theorem good_66 : ∀ i : Fin 1024, good ⟨67584+i.val, by omega⟩
```

- `good_67` · line 89 · unverified · axioms unavailable

```lean
theorem good_67 : ∀ i : Fin 1024, good ⟨68608+i.val, by omega⟩
```

- `good_68` · line 90 · unverified · axioms unavailable

```lean
theorem good_68 : ∀ i : Fin 1024, good ⟨69632+i.val, by omega⟩
```

- `good_69` · line 91 · unverified · axioms unavailable

```lean
theorem good_69 : ∀ i : Fin 1024, good ⟨70656+i.val, by omega⟩
```

- `good_70` · line 92 · unverified · axioms unavailable

```lean
theorem good_70 : ∀ i : Fin 1024, good ⟨71680+i.val, by omega⟩
```

- `good_71` · line 93 · unverified · axioms unavailable

```lean
theorem good_71 : ∀ i : Fin 1024, good ⟨72704+i.val, by omega⟩
```

- `good_72` · line 94 · unverified · axioms unavailable

```lean
theorem good_72 : ∀ i : Fin 1024, good ⟨73728+i.val, by omega⟩
```

- `good_73` · line 95 · unverified · axioms unavailable

```lean
theorem good_73 : ∀ i : Fin 1024, good ⟨74752+i.val, by omega⟩
```

- `good_74` · line 96 · unverified · axioms unavailable

```lean
theorem good_74 : ∀ i : Fin 1024, good ⟨75776+i.val, by omega⟩
```

- `good_75` · line 97 · unverified · axioms unavailable

```lean
theorem good_75 : ∀ i : Fin 1024, good ⟨76800+i.val, by omega⟩
```

- `good_76` · line 98 · unverified · axioms unavailable

```lean
theorem good_76 : ∀ i : Fin 1024, good ⟨77824+i.val, by omega⟩
```

- `good_77` · line 99 · unverified · axioms unavailable

```lean
theorem good_77 : ∀ i : Fin 1024, good ⟨78848+i.val, by omega⟩
```

- `good_78` · line 100 · unverified · axioms unavailable

```lean
theorem good_78 : ∀ i : Fin 1024, good ⟨79872+i.val, by omega⟩
```

- `good_79` · line 101 · unverified · axioms unavailable

```lean
theorem good_79 : ∀ i : Fin 1024, good ⟨80896+i.val, by omega⟩
```

- `good_80` · line 102 · unverified · axioms unavailable

```lean
theorem good_80 : ∀ i : Fin 1024, good ⟨81920+i.val, by omega⟩
```

- `good_81` · line 103 · unverified · axioms unavailable

```lean
theorem good_81 : ∀ i : Fin 1024, good ⟨82944+i.val, by omega⟩
```

- `good_82` · line 104 · unverified · axioms unavailable

```lean
theorem good_82 : ∀ i : Fin 1024, good ⟨83968+i.val, by omega⟩
```

- `good_83` · line 105 · unverified · axioms unavailable

```lean
theorem good_83 : ∀ i : Fin 1024, good ⟨84992+i.val, by omega⟩
```

- `good_84` · line 106 · unverified · axioms unavailable

```lean
theorem good_84 : ∀ i : Fin 1024, good ⟨86016+i.val, by omega⟩
```

- `good_85` · line 107 · unverified · axioms unavailable

```lean
theorem good_85 : ∀ i : Fin 1024, good ⟨87040+i.val, by omega⟩
```

- `good_86` · line 108 · unverified · axioms unavailable

```lean
theorem good_86 : ∀ i : Fin 1024, good ⟨88064+i.val, by omega⟩
```

- `good_87` · line 109 · unverified · axioms unavailable

```lean
theorem good_87 : ∀ i : Fin 1024, good ⟨89088+i.val, by omega⟩
```

- `good_88` · line 110 · unverified · axioms unavailable

```lean
theorem good_88 : ∀ i : Fin 1024, good ⟨90112+i.val, by omega⟩
```

- `good_89` · line 111 · unverified · axioms unavailable

```lean
theorem good_89 : ∀ i : Fin 1024, good ⟨91136+i.val, by omega⟩
```

- `good_90` · line 112 · unverified · axioms unavailable

```lean
theorem good_90 : ∀ i : Fin 1024, good ⟨92160+i.val, by omega⟩
```

- `good_91` · line 113 · unverified · axioms unavailable

```lean
theorem good_91 : ∀ i : Fin 1024, good ⟨93184+i.val, by omega⟩
```

- `good_92` · line 114 · unverified · axioms unavailable

```lean
theorem good_92 : ∀ i : Fin 1024, good ⟨94208+i.val, by omega⟩
```

- `good_93` · line 115 · unverified · axioms unavailable

```lean
theorem good_93 : ∀ i : Fin 1024, good ⟨95232+i.val, by omega⟩
```

- `good_94` · line 116 · unverified · axioms unavailable

```lean
theorem good_94 : ∀ i : Fin 1024, good ⟨96256+i.val, by omega⟩
```

- `good_95` · line 117 · unverified · axioms unavailable

```lean
theorem good_95 : ∀ i : Fin 1024, good ⟨97280+i.val, by omega⟩
```

- `good_96` · line 118 · unverified · axioms unavailable

```lean
theorem good_96 : ∀ i : Fin 1024, good ⟨98304+i.val, by omega⟩
```

- `good_97` · line 119 · unverified · axioms unavailable

```lean
theorem good_97 : ∀ i : Fin 1024, good ⟨99328+i.val, by omega⟩
```

- `good_98` · line 120 · unverified · axioms unavailable

```lean
theorem good_98 : ∀ i : Fin 1024, good ⟨100352+i.val, by omega⟩
```

- `good_99` · line 121 · unverified · axioms unavailable

```lean
theorem good_99 : ∀ i : Fin 1024, good ⟨101376+i.val, by omega⟩
```

- `good_100` · line 122 · unverified · axioms unavailable

```lean
theorem good_100 : ∀ i : Fin 1024, good ⟨102400+i.val, by omega⟩
```

- `good_101` · line 123 · unverified · axioms unavailable

```lean
theorem good_101 : ∀ i : Fin 1024, good ⟨103424+i.val, by omega⟩
```

- `good_102` · line 124 · unverified · axioms unavailable

```lean
theorem good_102 : ∀ i : Fin 1024, good ⟨104448+i.val, by omega⟩
```

- `good_103` · line 125 · unverified · axioms unavailable

```lean
theorem good_103 : ∀ i : Fin 1024, good ⟨105472+i.val, by omega⟩
```

- `good_104` · line 126 · unverified · axioms unavailable

```lean
theorem good_104 : ∀ i : Fin 1024, good ⟨106496+i.val, by omega⟩
```

- `good_105` · line 127 · unverified · axioms unavailable

```lean
theorem good_105 : ∀ i : Fin 1024, good ⟨107520+i.val, by omega⟩
```

- `good_106` · line 128 · unverified · axioms unavailable

```lean
theorem good_106 : ∀ i : Fin 1024, good ⟨108544+i.val, by omega⟩
```

- `good_107` · line 129 · unverified · axioms unavailable

```lean
theorem good_107 : ∀ i : Fin 1024, good ⟨109568+i.val, by omega⟩
```

- `good_108` · line 130 · unverified · axioms unavailable

```lean
theorem good_108 : ∀ i : Fin 1024, good ⟨110592+i.val, by omega⟩
```

- `good_109` · line 131 · unverified · axioms unavailable

```lean
theorem good_109 : ∀ i : Fin 1024, good ⟨111616+i.val, by omega⟩
```

- `good_110` · line 132 · unverified · axioms unavailable

```lean
theorem good_110 : ∀ i : Fin 1024, good ⟨112640+i.val, by omega⟩
```

- `good_111` · line 133 · unverified · axioms unavailable

```lean
theorem good_111 : ∀ i : Fin 1024, good ⟨113664+i.val, by omega⟩
```

- `good_112` · line 134 · unverified · axioms unavailable

```lean
theorem good_112 : ∀ i : Fin 1024, good ⟨114688+i.val, by omega⟩
```

- `good_113` · line 135 · unverified · axioms unavailable

```lean
theorem good_113 : ∀ i : Fin 1024, good ⟨115712+i.val, by omega⟩
```

- `good_114` · line 136 · unverified · axioms unavailable

```lean
theorem good_114 : ∀ i : Fin 1024, good ⟨116736+i.val, by omega⟩
```

- `good_115` · line 137 · unverified · axioms unavailable

```lean
theorem good_115 : ∀ i : Fin 1024, good ⟨117760+i.val, by omega⟩
```

- `good_116` · line 138 · unverified · axioms unavailable

```lean
theorem good_116 : ∀ i : Fin 1024, good ⟨118784+i.val, by omega⟩
```

- `good_117` · line 139 · unverified · axioms unavailable

```lean
theorem good_117 : ∀ i : Fin 1024, good ⟨119808+i.val, by omega⟩
```

- `good_118` · line 140 · unverified · axioms unavailable

```lean
theorem good_118 : ∀ i : Fin 1024, good ⟨120832+i.val, by omega⟩
```

- `good_119` · line 141 · unverified · axioms unavailable

```lean
theorem good_119 : ∀ i : Fin 1024, good ⟨121856+i.val, by omega⟩
```

- `good_120` · line 142 · unverified · axioms unavailable

```lean
theorem good_120 : ∀ i : Fin 1024, good ⟨122880+i.val, by omega⟩
```

- `good_121` · line 143 · unverified · axioms unavailable

```lean
theorem good_121 : ∀ i : Fin 1024, good ⟨123904+i.val, by omega⟩
```

- `good_122` · line 144 · unverified · axioms unavailable

```lean
theorem good_122 : ∀ i : Fin 1024, good ⟨124928+i.val, by omega⟩
```

- `good_123` · line 145 · unverified · axioms unavailable

```lean
theorem good_123 : ∀ i : Fin 1024, good ⟨125952+i.val, by omega⟩
```

- `good_124` · line 146 · unverified · axioms unavailable

```lean
theorem good_124 : ∀ i : Fin 1024, good ⟨126976+i.val, by omega⟩
```

- `good_125` · line 147 · unverified · axioms unavailable

```lean
theorem good_125 : ∀ i : Fin 1024, good ⟨128000+i.val, by omega⟩
```

- `good_126` · line 148 · unverified · axioms unavailable

```lean
theorem good_126 : ∀ i : Fin 1024, good ⟨129024+i.val, by omega⟩
```

- `good_127` · line 149 · unverified · axioms unavailable

```lean
theorem good_127 : ∀ i : Fin 1024, good ⟨130048+i.val, by omega⟩
```

- `good_128` · line 150 · unverified · axioms unavailable

```lean
theorem good_128 : ∀ i : Fin 1024, good ⟨131072+i.val, by omega⟩
```

- `good_129` · line 151 · unverified · axioms unavailable

```lean
theorem good_129 : ∀ i : Fin 1024, good ⟨132096+i.val, by omega⟩
```

- `good_130` · line 152 · unverified · axioms unavailable

```lean
theorem good_130 : ∀ i : Fin 1024, good ⟨133120+i.val, by omega⟩
```

- `good_131` · line 153 · unverified · axioms unavailable

```lean
theorem good_131 : ∀ i : Fin 1024, good ⟨134144+i.val, by omega⟩
```

- `good_132` · line 154 · unverified · axioms unavailable

```lean
theorem good_132 : ∀ i : Fin 1024, good ⟨135168+i.val, by omega⟩
```

- `good_133` · line 155 · unverified · axioms unavailable

```lean
theorem good_133 : ∀ i : Fin 1024, good ⟨136192+i.val, by omega⟩
```

- `good_134` · line 156 · unverified · axioms unavailable

```lean
theorem good_134 : ∀ i : Fin 1024, good ⟨137216+i.val, by omega⟩
```

- `good_135` · line 157 · unverified · axioms unavailable

```lean
theorem good_135 : ∀ i : Fin 1024, good ⟨138240+i.val, by omega⟩
```

- `good_136` · line 158 · unverified · axioms unavailable

```lean
theorem good_136 : ∀ i : Fin 1024, good ⟨139264+i.val, by omega⟩
```

- `good_137` · line 159 · unverified · axioms unavailable

```lean
theorem good_137 : ∀ i : Fin 1024, good ⟨140288+i.val, by omega⟩
```

- `good_138` · line 160 · unverified · axioms unavailable

```lean
theorem good_138 : ∀ i : Fin 1024, good ⟨141312+i.val, by omega⟩
```

- `good_139` · line 161 · unverified · axioms unavailable

```lean
theorem good_139 : ∀ i : Fin 1024, good ⟨142336+i.val, by omega⟩
```

- `good_140` · line 162 · unverified · axioms unavailable

```lean
theorem good_140 : ∀ i : Fin 1024, good ⟨143360+i.val, by omega⟩
```

- `good_141` · line 163 · unverified · axioms unavailable

```lean
theorem good_141 : ∀ i : Fin 1024, good ⟨144384+i.val, by omega⟩
```

- `good_142` · line 164 · unverified · axioms unavailable

```lean
theorem good_142 : ∀ i : Fin 1024, good ⟨145408+i.val, by omega⟩
```

- `good_143` · line 165 · unverified · axioms unavailable

```lean
theorem good_143 : ∀ i : Fin 1024, good ⟨146432+i.val, by omega⟩
```

- `good_144` · line 166 · unverified · axioms unavailable

```lean
theorem good_144 : ∀ i : Fin 1024, good ⟨147456+i.val, by omega⟩
```

- `good_145` · line 167 · unverified · axioms unavailable

```lean
theorem good_145 : ∀ i : Fin 1024, good ⟨148480+i.val, by omega⟩
```

- `good_146` · line 168 · unverified · axioms unavailable

```lean
theorem good_146 : ∀ i : Fin 1024, good ⟨149504+i.val, by omega⟩
```

- `good_147` · line 169 · unverified · axioms unavailable

```lean
theorem good_147 : ∀ i : Fin 1024, good ⟨150528+i.val, by omega⟩
```

- `good_148` · line 170 · unverified · axioms unavailable

```lean
theorem good_148 : ∀ i : Fin 1024, good ⟨151552+i.val, by omega⟩
```

- `good_149` · line 171 · unverified · axioms unavailable

```lean
theorem good_149 : ∀ i : Fin 1024, good ⟨152576+i.val, by omega⟩
```

- `good_150` · line 172 · unverified · axioms unavailable

```lean
theorem good_150 : ∀ i : Fin 1024, good ⟨153600+i.val, by omega⟩
```

- `good_151` · line 173 · unverified · axioms unavailable

```lean
theorem good_151 : ∀ i : Fin 1024, good ⟨154624+i.val, by omega⟩
```

- `good_152` · line 174 · unverified · axioms unavailable

```lean
theorem good_152 : ∀ i : Fin 1024, good ⟨155648+i.val, by omega⟩
```

- `good_153` · line 175 · unverified · axioms unavailable

```lean
theorem good_153 : ∀ i : Fin 1024, good ⟨156672+i.val, by omega⟩
```

- `good_154` · line 176 · unverified · axioms unavailable

```lean
theorem good_154 : ∀ i : Fin 1024, good ⟨157696+i.val, by omega⟩
```

- `good_155` · line 177 · unverified · axioms unavailable

```lean
theorem good_155 : ∀ i : Fin 1024, good ⟨158720+i.val, by omega⟩
```

- `good_156` · line 178 · unverified · axioms unavailable

```lean
theorem good_156 : ∀ i : Fin 1024, good ⟨159744+i.val, by omega⟩
```

- `good_157` · line 179 · unverified · axioms unavailable

```lean
theorem good_157 : ∀ i : Fin 1024, good ⟨160768+i.val, by omega⟩
```

- `good_158` · line 180 · unverified · axioms unavailable

```lean
theorem good_158 : ∀ i : Fin 1024, good ⟨161792+i.val, by omega⟩
```

- `good_159` · line 181 · unverified · axioms unavailable

```lean
theorem good_159 : ∀ i : Fin 1024, good ⟨162816+i.val, by omega⟩
```

- `good_160` · line 182 · unverified · axioms unavailable

```lean
theorem good_160 : ∀ i : Fin 1024, good ⟨163840+i.val, by omega⟩
```

- `good_161` · line 183 · unverified · axioms unavailable

```lean
theorem good_161 : ∀ i : Fin 1024, good ⟨164864+i.val, by omega⟩
```

- `good_162` · line 184 · unverified · axioms unavailable

```lean
theorem good_162 : ∀ i : Fin 1024, good ⟨165888+i.val, by omega⟩
```

- `good_163` · line 185 · unverified · axioms unavailable

```lean
theorem good_163 : ∀ i : Fin 1024, good ⟨166912+i.val, by omega⟩
```

- `good_164` · line 186 · unverified · axioms unavailable

```lean
theorem good_164 : ∀ i : Fin 1024, good ⟨167936+i.val, by omega⟩
```

- `good_165` · line 187 · unverified · axioms unavailable

```lean
theorem good_165 : ∀ i : Fin 1024, good ⟨168960+i.val, by omega⟩
```

- `good_166` · line 188 · unverified · axioms unavailable

```lean
theorem good_166 : ∀ i : Fin 1024, good ⟨169984+i.val, by omega⟩
```

- `good_167` · line 189 · unverified · axioms unavailable

```lean
theorem good_167 : ∀ i : Fin 1024, good ⟨171008+i.val, by omega⟩
```

- `good_168` · line 190 · unverified · axioms unavailable

```lean
theorem good_168 : ∀ i : Fin 1024, good ⟨172032+i.val, by omega⟩
```

- `good_169` · line 191 · unverified · axioms unavailable

```lean
theorem good_169 : ∀ i : Fin 1024, good ⟨173056+i.val, by omega⟩
```

- `good_170` · line 192 · unverified · axioms unavailable

```lean
theorem good_170 : ∀ i : Fin 1024, good ⟨174080+i.val, by omega⟩
```

- `good_171` · line 193 · unverified · axioms unavailable

```lean
theorem good_171 : ∀ i : Fin 1024, good ⟨175104+i.val, by omega⟩
```

- `good_172` · line 194 · unverified · axioms unavailable

```lean
theorem good_172 : ∀ i : Fin 1024, good ⟨176128+i.val, by omega⟩
```

- `good_173` · line 195 · unverified · axioms unavailable

```lean
theorem good_173 : ∀ i : Fin 1024, good ⟨177152+i.val, by omega⟩
```

- `good_174` · line 196 · unverified · axioms unavailable

```lean
theorem good_174 : ∀ i : Fin 1024, good ⟨178176+i.val, by omega⟩
```

- `good_175` · line 197 · unverified · axioms unavailable

```lean
theorem good_175 : ∀ i : Fin 1024, good ⟨179200+i.val, by omega⟩
```

- `good_176` · line 198 · unverified · axioms unavailable

```lean
theorem good_176 : ∀ i : Fin 1024, good ⟨180224+i.val, by omega⟩
```

- `good_177` · line 199 · unverified · axioms unavailable

```lean
theorem good_177 : ∀ i : Fin 1024, good ⟨181248+i.val, by omega⟩
```

- `good_178` · line 200 · unverified · axioms unavailable

```lean
theorem good_178 : ∀ i : Fin 1024, good ⟨182272+i.val, by omega⟩
```

- `good_179` · line 201 · unverified · axioms unavailable

```lean
theorem good_179 : ∀ i : Fin 1024, good ⟨183296+i.val, by omega⟩
```

- `good_180` · line 202 · unverified · axioms unavailable

```lean
theorem good_180 : ∀ i : Fin 1024, good ⟨184320+i.val, by omega⟩
```

- `good_181` · line 203 · unverified · axioms unavailable

```lean
theorem good_181 : ∀ i : Fin 1024, good ⟨185344+i.val, by omega⟩
```

- `good_182` · line 204 · unverified · axioms unavailable

```lean
theorem good_182 : ∀ i : Fin 1024, good ⟨186368+i.val, by omega⟩
```

- `good_183` · line 205 · unverified · axioms unavailable

```lean
theorem good_183 : ∀ i : Fin 1024, good ⟨187392+i.val, by omega⟩
```

- `good_184` · line 206 · unverified · axioms unavailable

```lean
theorem good_184 : ∀ i : Fin 1024, good ⟨188416+i.val, by omega⟩
```

- `good_185` · line 207 · unverified · axioms unavailable

```lean
theorem good_185 : ∀ i : Fin 1024, good ⟨189440+i.val, by omega⟩
```

- `good_186` · line 208 · unverified · axioms unavailable

```lean
theorem good_186 : ∀ i : Fin 1024, good ⟨190464+i.val, by omega⟩
```

- `good_187` · line 209 · unverified · axioms unavailable

```lean
theorem good_187 : ∀ i : Fin 1024, good ⟨191488+i.val, by omega⟩
```

- `good_188` · line 210 · unverified · axioms unavailable

```lean
theorem good_188 : ∀ i : Fin 1024, good ⟨192512+i.val, by omega⟩
```

- `good_189` · line 211 · unverified · axioms unavailable

```lean
theorem good_189 : ∀ i : Fin 1024, good ⟨193536+i.val, by omega⟩
```

- `good_190` · line 212 · unverified · axioms unavailable

```lean
theorem good_190 : ∀ i : Fin 1024, good ⟨194560+i.val, by omega⟩
```

- `good_191` · line 213 · unverified · axioms unavailable

```lean
theorem good_191 : ∀ i : Fin 1024, good ⟨195584+i.val, by omega⟩
```

- `good_192` · line 214 · unverified · axioms unavailable

```lean
theorem good_192 : ∀ i : Fin 1024, good ⟨196608+i.val, by omega⟩
```

- `good_193` · line 215 · unverified · axioms unavailable

```lean
theorem good_193 : ∀ i : Fin 1024, good ⟨197632+i.val, by omega⟩
```

- `good_194` · line 216 · unverified · axioms unavailable

```lean
theorem good_194 : ∀ i : Fin 1024, good ⟨198656+i.val, by omega⟩
```

- `good_195` · line 217 · unverified · axioms unavailable

```lean
theorem good_195 : ∀ i : Fin 1024, good ⟨199680+i.val, by omega⟩
```

- `good_196` · line 218 · unverified · axioms unavailable

```lean
theorem good_196 : ∀ i : Fin 1024, good ⟨200704+i.val, by omega⟩
```

- `good_197` · line 219 · unverified · axioms unavailable

```lean
theorem good_197 : ∀ i : Fin 1024, good ⟨201728+i.val, by omega⟩
```

- `good_198` · line 220 · unverified · axioms unavailable

```lean
theorem good_198 : ∀ i : Fin 1024, good ⟨202752+i.val, by omega⟩
```

- `good_199` · line 221 · unverified · axioms unavailable

```lean
theorem good_199 : ∀ i : Fin 1024, good ⟨203776+i.val, by omega⟩
```

- `good_200` · line 222 · unverified · axioms unavailable

```lean
theorem good_200 : ∀ i : Fin 1024, good ⟨204800+i.val, by omega⟩
```

- `good_201` · line 223 · unverified · axioms unavailable

```lean
theorem good_201 : ∀ i : Fin 1024, good ⟨205824+i.val, by omega⟩
```

- `good_202` · line 224 · unverified · axioms unavailable

```lean
theorem good_202 : ∀ i : Fin 1024, good ⟨206848+i.val, by omega⟩
```

- `good_203` · line 225 · unverified · axioms unavailable

```lean
theorem good_203 : ∀ i : Fin 1024, good ⟨207872+i.val, by omega⟩
```

- `good_204` · line 226 · unverified · axioms unavailable

```lean
theorem good_204 : ∀ i : Fin 1024, good ⟨208896+i.val, by omega⟩
```

- `good_205` · line 227 · unverified · axioms unavailable

```lean
theorem good_205 : ∀ i : Fin 1024, good ⟨209920+i.val, by omega⟩
```

- `good_206` · line 228 · unverified · axioms unavailable

```lean
theorem good_206 : ∀ i : Fin 1024, good ⟨210944+i.val, by omega⟩
```

- `good_207` · line 229 · unverified · axioms unavailable

```lean
theorem good_207 : ∀ i : Fin 1024, good ⟨211968+i.val, by omega⟩
```

- `good_208` · line 230 · unverified · axioms unavailable

```lean
theorem good_208 : ∀ i : Fin 1024, good ⟨212992+i.val, by omega⟩
```

- `good_209` · line 231 · unverified · axioms unavailable

```lean
theorem good_209 : ∀ i : Fin 1024, good ⟨214016+i.val, by omega⟩
```

- `good_210` · line 232 · unverified · axioms unavailable

```lean
theorem good_210 : ∀ i : Fin 1024, good ⟨215040+i.val, by omega⟩
```

- `good_211` · line 233 · unverified · axioms unavailable

```lean
theorem good_211 : ∀ i : Fin 1024, good ⟨216064+i.val, by omega⟩
```

- `good_212` · line 234 · unverified · axioms unavailable

```lean
theorem good_212 : ∀ i : Fin 1024, good ⟨217088+i.val, by omega⟩
```

- `good_213` · line 235 · unverified · axioms unavailable

```lean
theorem good_213 : ∀ i : Fin 1024, good ⟨218112+i.val, by omega⟩
```

- `good_214` · line 236 · unverified · axioms unavailable

```lean
theorem good_214 : ∀ i : Fin 1024, good ⟨219136+i.val, by omega⟩
```

- `good_215` · line 237 · unverified · axioms unavailable

```lean
theorem good_215 : ∀ i : Fin 1024, good ⟨220160+i.val, by omega⟩
```

- `good_216` · line 238 · unverified · axioms unavailable

```lean
theorem good_216 : ∀ i : Fin 1024, good ⟨221184+i.val, by omega⟩
```

- `good_217` · line 239 · unverified · axioms unavailable

```lean
theorem good_217 : ∀ i : Fin 1024, good ⟨222208+i.val, by omega⟩
```

- `good_218` · line 240 · unverified · axioms unavailable

```lean
theorem good_218 : ∀ i : Fin 1024, good ⟨223232+i.val, by omega⟩
```

- `good_219` · line 241 · unverified · axioms unavailable

```lean
theorem good_219 : ∀ i : Fin 1024, good ⟨224256+i.val, by omega⟩
```

- `good_220` · line 242 · unverified · axioms unavailable

```lean
theorem good_220 : ∀ i : Fin 1024, good ⟨225280+i.val, by omega⟩
```

- `good_221` · line 243 · unverified · axioms unavailable

```lean
theorem good_221 : ∀ i : Fin 1024, good ⟨226304+i.val, by omega⟩
```

- `good_222` · line 244 · unverified · axioms unavailable

```lean
theorem good_222 : ∀ i : Fin 1024, good ⟨227328+i.val, by omega⟩
```

- `good_223` · line 245 · unverified · axioms unavailable

```lean
theorem good_223 : ∀ i : Fin 1024, good ⟨228352+i.val, by omega⟩
```

- `good_224` · line 246 · unverified · axioms unavailable

```lean
theorem good_224 : ∀ i : Fin 1024, good ⟨229376+i.val, by omega⟩
```

- `good_225` · line 247 · unverified · axioms unavailable

```lean
theorem good_225 : ∀ i : Fin 1024, good ⟨230400+i.val, by omega⟩
```

- `good_226` · line 248 · unverified · axioms unavailable

```lean
theorem good_226 : ∀ i : Fin 1024, good ⟨231424+i.val, by omega⟩
```

- `good_227` · line 249 · unverified · axioms unavailable

```lean
theorem good_227 : ∀ i : Fin 1024, good ⟨232448+i.val, by omega⟩
```

- `good_228` · line 250 · unverified · axioms unavailable

```lean
theorem good_228 : ∀ i : Fin 1024, good ⟨233472+i.val, by omega⟩
```

- `good_229` · line 251 · unverified · axioms unavailable

```lean
theorem good_229 : ∀ i : Fin 1024, good ⟨234496+i.val, by omega⟩
```

- `good_230` · line 252 · unverified · axioms unavailable

```lean
theorem good_230 : ∀ i : Fin 1024, good ⟨235520+i.val, by omega⟩
```

- `good_231` · line 253 · unverified · axioms unavailable

```lean
theorem good_231 : ∀ i : Fin 1024, good ⟨236544+i.val, by omega⟩
```

- `good_232` · line 254 · unverified · axioms unavailable

```lean
theorem good_232 : ∀ i : Fin 1024, good ⟨237568+i.val, by omega⟩
```

- `good_233` · line 255 · unverified · axioms unavailable

```lean
theorem good_233 : ∀ i : Fin 1024, good ⟨238592+i.val, by omega⟩
```

- `good_234` · line 256 · unverified · axioms unavailable

```lean
theorem good_234 : ∀ i : Fin 1024, good ⟨239616+i.val, by omega⟩
```

- `good_235` · line 257 · unverified · axioms unavailable

```lean
theorem good_235 : ∀ i : Fin 1024, good ⟨240640+i.val, by omega⟩
```

- `good_236` · line 258 · unverified · axioms unavailable

```lean
theorem good_236 : ∀ i : Fin 1024, good ⟨241664+i.val, by omega⟩
```

- `good_237` · line 259 · unverified · axioms unavailable

```lean
theorem good_237 : ∀ i : Fin 1024, good ⟨242688+i.val, by omega⟩
```

- `good_238` · line 260 · unverified · axioms unavailable

```lean
theorem good_238 : ∀ i : Fin 1024, good ⟨243712+i.val, by omega⟩
```

- `good_239` · line 261 · unverified · axioms unavailable

```lean
theorem good_239 : ∀ i : Fin 1024, good ⟨244736+i.val, by omega⟩
```

- `good_240` · line 262 · unverified · axioms unavailable

```lean
theorem good_240 : ∀ i : Fin 1024, good ⟨245760+i.val, by omega⟩
```

- `good_241` · line 263 · unverified · axioms unavailable

```lean
theorem good_241 : ∀ i : Fin 1024, good ⟨246784+i.val, by omega⟩
```

- `good_242` · line 264 · unverified · axioms unavailable

```lean
theorem good_242 : ∀ i : Fin 1024, good ⟨247808+i.val, by omega⟩
```

- `good_243` · line 265 · unverified · axioms unavailable

```lean
theorem good_243 : ∀ i : Fin 1024, good ⟨248832+i.val, by omega⟩
```

- `good_244` · line 266 · unverified · axioms unavailable

```lean
theorem good_244 : ∀ i : Fin 1024, good ⟨249856+i.val, by omega⟩
```

- `good_245` · line 267 · unverified · axioms unavailable

```lean
theorem good_245 : ∀ i : Fin 1024, good ⟨250880+i.val, by omega⟩
```

- `good_246` · line 268 · unverified · axioms unavailable

```lean
theorem good_246 : ∀ i : Fin 1024, good ⟨251904+i.val, by omega⟩
```

- `good_247` · line 269 · unverified · axioms unavailable

```lean
theorem good_247 : ∀ i : Fin 1024, good ⟨252928+i.val, by omega⟩
```

- `good_248` · line 270 · unverified · axioms unavailable

```lean
theorem good_248 : ∀ i : Fin 1024, good ⟨253952+i.val, by omega⟩
```

- `good_249` · line 271 · unverified · axioms unavailable

```lean
theorem good_249 : ∀ i : Fin 1024, good ⟨254976+i.val, by omega⟩
```

- `good_250` · line 272 · unverified · axioms unavailable

```lean
theorem good_250 : ∀ i : Fin 1024, good ⟨256000+i.val, by omega⟩
```

- `good_251` · line 273 · unverified · axioms unavailable

```lean
theorem good_251 : ∀ i : Fin 1024, good ⟨257024+i.val, by omega⟩
```

- `good_252` · line 274 · unverified · axioms unavailable

```lean
theorem good_252 : ∀ i : Fin 1024, good ⟨258048+i.val, by omega⟩
```

- `good_253` · line 275 · unverified · axioms unavailable

```lean
theorem good_253 : ∀ i : Fin 1024, good ⟨259072+i.val, by omega⟩
```

- `good_254` · line 276 · unverified · axioms unavailable

```lean
theorem good_254 : ∀ i : Fin 1024, good ⟨260096+i.val, by omega⟩
```

- `good_255` · line 277 · unverified · axioms unavailable

```lean
theorem good_255 : ∀ i : Fin 1024, good ⟨261120+i.val, by omega⟩
```

- `good_all` · line 278 · unverified · axioms unavailable

```lean
theorem good_all (s : Code) : good s
```

### [`BaseData.lean`](lean/BaseData.lean)

**verified (not standalone, imports `Definitions.lean`).**

No named theorems or lemmas found.

### [`BaseGlue.lean`](lean/BaseGlue.lean)

**verified (not standalone, imports `FastChecks.lean`, `FastProof.lean`).**

- `BaseCert.good_all` · line 4 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.good_all (s : BaseCert.Code) : BaseCert.good s
```

### [`Benchmark.lean`](lean/Benchmark.lean)

**verified (not standalone, imports `BaseData.lean`).**

No named theorems or lemmas found.

### [`BenchmarkFast.lean`](lean/BenchmarkFast.lean)

**verified (not standalone, imports `FastDefs.lean`).**

No named theorems or lemmas found.

### [`Certificate.lean`](lean/Certificate.lean)

**verified.**

No named theorems or lemmas found.

### [`CertificateAll.lean`](lean/CertificateAll.lean)

**verified.**

- `Cert.push_nonzero` · line 38 · verified · axioms `propext`

```lean
Cert.push_nonzero (c : Cert.Peg) (p : Cert.Profile) : Cert.push c p ≠ 0
```

- `Cert.push_single` · line 39 · verified · axioms `propext`

```lean
Cert.push_single (c : Cert.Peg) : Cert.push c (Cert.push c 0) = Cert.push c 0
```

- `Cert.rel_base` · line 40 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.rel_base (c : Cert.Peg) (p : Cert.Profile) : Cert.rel c (Cert.push c p) (Cert.push (c + 1) p)
```

- `Cert.rel_closure_check` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.rel_closure_check (c : Cert.Peg) (p : Cert.Profile) :
  ((Cert.adj c p).all fun q =>
      decide (∀ (r : Cert.Peg), r ≠ c → r ≠ c + 1 → Cert.rel c (Cert.push r p) (Cert.push r q))) =
    true
```

- `Cert.rel_push` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.rel_push {c : Cert.Peg} {p q : Cert.Profile} (h : Cert.rel c p q) (r : Cert.Peg) (h₁ : r ≠ c) (h₂ : r ≠ c + 1) :
  Cert.rel c (Cert.push r p) (Cert.push r q)
```

- `Cert.good_0` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_0 (i : Fin 64) : Cert.good ⟨0 + ↑i, ⋯⟩
```

- `Cert.good_1` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_1 (i : Fin 64) : Cert.good ⟨64 + ↑i, ⋯⟩
```

- `Cert.good_2` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_2 (i : Fin 64) : Cert.good ⟨128 + ↑i, ⋯⟩
```

- `Cert.good_3` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_3 (i : Fin 64) : Cert.good ⟨192 + ↑i, ⋯⟩
```

- `Cert.good_4` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_4 (i : Fin 64) : Cert.good ⟨256 + ↑i, ⋯⟩
```

- `Cert.good_5` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_5 (i : Fin 64) : Cert.good ⟨320 + ↑i, ⋯⟩
```

- `Cert.good_6` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_6 (i : Fin 64) : Cert.good ⟨384 + ↑i, ⋯⟩
```

- `Cert.good_7` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_7 (i : Fin 64) : Cert.good ⟨448 + ↑i, ⋯⟩
```

- `Cert.good_8` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_8 (i : Fin 64) : Cert.good ⟨512 + ↑i, ⋯⟩
```

- `Cert.good_9` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_9 (i : Fin 64) : Cert.good ⟨576 + ↑i, ⋯⟩
```

- `Cert.good_10` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_10 (i : Fin 64) : Cert.good ⟨640 + ↑i, ⋯⟩
```

- `Cert.good_11` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_11 (i : Fin 64) : Cert.good ⟨704 + ↑i, ⋯⟩
```

- `Cert.good_12` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_12 (i : Fin 64) : Cert.good ⟨768 + ↑i, ⋯⟩
```

- `Cert.good_13` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_13 (i : Fin 64) : Cert.good ⟨832 + ↑i, ⋯⟩
```

- `Cert.good_14` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_14 (i : Fin 64) : Cert.good ⟨896 + ↑i, ⋯⟩
```

- `Cert.good_15` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_15 (i : Fin 64) : Cert.good ⟨960 + ↑i, ⋯⟩
```

- `Cert.good_16` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_16 (i : Fin 64) : Cert.good ⟨1024 + ↑i, ⋯⟩
```

- `Cert.good_17` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_17 (i : Fin 64) : Cert.good ⟨1088 + ↑i, ⋯⟩
```

- `Cert.good_18` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_18 (i : Fin 64) : Cert.good ⟨1152 + ↑i, ⋯⟩
```

- `Cert.good_19` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_19 (i : Fin 64) : Cert.good ⟨1216 + ↑i, ⋯⟩
```

- `Cert.good_20` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_20 (i : Fin 64) : Cert.good ⟨1280 + ↑i, ⋯⟩
```

- `Cert.good_21` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_21 (i : Fin 64) : Cert.good ⟨1344 + ↑i, ⋯⟩
```

- `Cert.good_22` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_22 (i : Fin 64) : Cert.good ⟨1408 + ↑i, ⋯⟩
```

- `Cert.good_23` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_23 (i : Fin 64) : Cert.good ⟨1472 + ↑i, ⋯⟩
```

- `Cert.good_24` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_24 (i : Fin 64) : Cert.good ⟨1536 + ↑i, ⋯⟩
```

- `Cert.good_25` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_25 (i : Fin 64) : Cert.good ⟨1600 + ↑i, ⋯⟩
```

- `Cert.good_26` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_26 (i : Fin 64) : Cert.good ⟨1664 + ↑i, ⋯⟩
```

- `Cert.good_27` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_27 (i : Fin 64) : Cert.good ⟨1728 + ↑i, ⋯⟩
```

- `Cert.good_28` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_28 (i : Fin 64) : Cert.good ⟨1792 + ↑i, ⋯⟩
```

- `Cert.good_29` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_29 (i : Fin 64) : Cert.good ⟨1856 + ↑i, ⋯⟩
```

- `Cert.good_30` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_30 (i : Fin 64) : Cert.good ⟨1920 + ↑i, ⋯⟩
```

- `Cert.good_31` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_31 (i : Fin 64) : Cert.good ⟨1984 + ↑i, ⋯⟩
```

- `Cert.good_32` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_32 (i : Fin 64) : Cert.good ⟨2048 + ↑i, ⋯⟩
```

- `Cert.good_33` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_33 (i : Fin 64) : Cert.good ⟨2112 + ↑i, ⋯⟩
```

- `Cert.good_34` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_34 (i : Fin 64) : Cert.good ⟨2176 + ↑i, ⋯⟩
```

- `Cert.good_35` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_35 (i : Fin 64) : Cert.good ⟨2240 + ↑i, ⋯⟩
```

- `Cert.good_36` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_36 (i : Fin 64) : Cert.good ⟨2304 + ↑i, ⋯⟩
```

- `Cert.good_37` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_37 (i : Fin 64) : Cert.good ⟨2368 + ↑i, ⋯⟩
```

- `Cert.good_38` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_38 (i : Fin 64) : Cert.good ⟨2432 + ↑i, ⋯⟩
```

- `Cert.good_39` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_39 (i : Fin 64) : Cert.good ⟨2496 + ↑i, ⋯⟩
```

- `Cert.good_40` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_40 (i : Fin 64) : Cert.good ⟨2560 + ↑i, ⋯⟩
```

- `Cert.good_41` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_41 (i : Fin 64) : Cert.good ⟨2624 + ↑i, ⋯⟩
```

- `Cert.good_42` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_42 (i : Fin 64) : Cert.good ⟨2688 + ↑i, ⋯⟩
```

- `Cert.good_43` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_43 (i : Fin 64) : Cert.good ⟨2752 + ↑i, ⋯⟩
```

- `Cert.good_44` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_44 (i : Fin 64) : Cert.good ⟨2816 + ↑i, ⋯⟩
```

- `Cert.good_45` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_45 (i : Fin 64) : Cert.good ⟨2880 + ↑i, ⋯⟩
```

- `Cert.good_46` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_46 (i : Fin 64) : Cert.good ⟨2944 + ↑i, ⋯⟩
```

- `Cert.good_47` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_47 (i : Fin 64) : Cert.good ⟨3008 + ↑i, ⋯⟩
```

- `Cert.good_48` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_48 (i : Fin 64) : Cert.good ⟨3072 + ↑i, ⋯⟩
```

- `Cert.good_49` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_49 (i : Fin 64) : Cert.good ⟨3136 + ↑i, ⋯⟩
```

- `Cert.good_50` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_50 (i : Fin 64) : Cert.good ⟨3200 + ↑i, ⋯⟩
```

- `Cert.good_51` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_51 (i : Fin 64) : Cert.good ⟨3264 + ↑i, ⋯⟩
```

- `Cert.good_52` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_52 (i : Fin 64) : Cert.good ⟨3328 + ↑i, ⋯⟩
```

- `Cert.good_53` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_53 (i : Fin 64) : Cert.good ⟨3392 + ↑i, ⋯⟩
```

- `Cert.good_54` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_54 (i : Fin 64) : Cert.good ⟨3456 + ↑i, ⋯⟩
```

- `Cert.good_55` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_55 (i : Fin 64) : Cert.good ⟨3520 + ↑i, ⋯⟩
```

- `Cert.good_56` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_56 (i : Fin 64) : Cert.good ⟨3584 + ↑i, ⋯⟩
```

- `Cert.good_57` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_57 (i : Fin 64) : Cert.good ⟨3648 + ↑i, ⋯⟩
```

- `Cert.good_58` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_58 (i : Fin 64) : Cert.good ⟨3712 + ↑i, ⋯⟩
```

- `Cert.good_59` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_59 (i : Fin 64) : Cert.good ⟨3776 + ↑i, ⋯⟩
```

- `Cert.good_60` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_60 (i : Fin 64) : Cert.good ⟨3840 + ↑i, ⋯⟩
```

- `Cert.good_61` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_61 (i : Fin 64) : Cert.good ⟨3904 + ↑i, ⋯⟩
```

- `Cert.good_62` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_62 (i : Fin 64) : Cert.good ⟨3968 + ↑i, ⋯⟩
```

- `Cert.good_63` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_63 (i : Fin 64) : Cert.good ⟨4032 + ↑i, ⋯⟩
```

- `Cert.good_all` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Cert.good_all (s : Cert.Code) : Cert.good s
```

### [`Check.lean`](lean/unverified/Check.lean)

**unverified — fails.**

First error

> Unknown constant `Fin.castAdd_lt_natAdd`

No named theorems or lemmas found.

### [`Core.lean`](lean/Core.lean)

**verified (not standalone, imports `Definitions.lean`).**

- `Lower.profile_ne_zero` · line 12 · verified · axioms `propext`

```lean
Lower.profile_ne_zero {n : ℕ} (s : Lower.Config (n + 1)) : Lower.profile s ≠ 0
```

- `Lower.profile_tower` · line 15 · verified · axioms `propext`

```lean
Lower.profile_tower (n : ℕ) (c : Fin 4) : (Lower.profile fun x => c) = Cert.push c 0
```

- `Lower.profile_update` · line 23 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.profile_update {n : ℕ} (s : Lower.Config n) (k : Fin n) (h : OMA.S_oeis_a338024.Legal s k) :
  Cert.rel (s k) (Lower.profile s) (Lower.profile (Function.update s k (s k + 1)))
```

- `Lower.path_of_solvable` · line 57 · verified · axioms `propext`

```lean
Lower.path_of_solvable {n m : ℕ} (h : OMA.S_oeis_a338024.Solvable n m) :
  ∃ ks, ks.length = m ∧ Lower.Path (fun x => 0) (fun x => 1) ks
```

- `Lower.suffix_update_lt` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.suffix_update_lt {n : ℕ} (d : ℕ) (s : Lower.Config n) (k : Fin n) (h : ↑k < d) (v : Fin 4) :
  Lower.suffix d (Function.update s k v) = Lower.suffix d s
```

- `Lower.suffix_update_ge` · line 98 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.suffix_update_ge {n : ℕ} (d : ℕ) (s : Lower.Config n) (k : Fin n) (h : d ≤ ↑k) (v : Fin 4) :
  Lower.suffix d (Function.update s k v) = Function.update (Lower.suffix d s) ⟨↑k - d, ⋯⟩ v
```

- `Lower.Path.trim` · line 113 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.Path.trim {n : ℕ} {s t : Lower.Config n} {ks : List (Fin n)} (hp : Lower.Path s t ks) (d : ℕ) :
  Lower.Path (Lower.suffix d s) (Lower.suffix d t) (List.filterMap (Lower.trimMove d) ks)
```

- `Lower.weight_small` · line 140 · verified · axioms none

```lean
Lower.weight_small (k : Fin 6) : Lower.diskWeight k = Cert.weight k
```

- `Lower.step_pot` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.step_pot (hg : ∀ (s : Cert.Code), Cert.good s) {n : ℕ} (hn : 0 < n) (s : Lower.Config (6 + n)) (k : Fin (6 + n))
  (hl : OMA.S_oeis_a338024.Legal s k) : Lower.pot (Function.update s k (s k + 1)) ≤ Lower.pot s + Lower.diskWeight k
```

- `Lower.weighted_count` · line 194 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.weighted_count {n : ℕ} (ks : List (Fin n)) :
  (List.map Lower.diskWeight ks).sum =
    ↑ks.length - ↑(Lower.count 2 ks) - 2 * ↑(Lower.count 3 ks) - 2 * ↑(Lower.count 4 ks)
```

- `Lower.Path.weighted` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.Path.weighted {n : ℕ} (hg : ∀ (s : Cert.Code), Cert.good s) (hn : 0 < n) {s t : Lower.Config (6 + n)}
  {ks : List (Fin (6 + n))} (hp : Lower.Path s t ks) : Lower.pot t ≤ Lower.pot s + (List.map Lower.diskWeight ks).sum
```

- `Lower.weighted_lower` · line 213 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.weighted_lower (hg : ∀ (s : Cert.Code), Cert.good s) {n : ℕ} (hn : 0 < n) {ks : List (Fin (6 + n))}
  (hp : Lower.Path (fun x => 0) (fun x => 1) ks) :
  ↑ks.length ≥ 32 + ↑(Lower.count 2 ks) + 2 * ↑(Lower.count 3 ks) + 2 * ↑(Lower.count 4 ks)
```

- `Lower.Path.timed` · line 236 · verified · axioms `propext`

```lean
Lower.Path.timed {n : ℕ} {s t : Lower.Config n} {ks : List (Fin n)} (hp : Lower.Path s t ks) :
  ∃ f, f 0 = s ∧ f (Fin.last ks.length) = t ∧ ∀ (i : Fin ks.length), OMA.S_oeis_a338024.Step (f i.castSucc) (f i.succ)
```

- `Lower.Path.solvable` · line 255 · verified · axioms `propext`

```lean
Lower.Path.solvable {n : ℕ} {ks : List (Fin n)} (hp : Lower.Path (fun x => 0) (fun x => 1) ks) :
  OMA.S_oeis_a338024.Solvable n ks.length
```

### [`CoreBase.lean`](lean/CoreBase.lean)

**verified.**

No named theorems or lemmas found.

### [`Definitions.lean`](lean/Definitions.lean)

**verified (not standalone, imports `CertificateAll.lean`).**

No named theorems or lemmas found.

### [`FastChecks.lean`](lean/FastChecks.lean)

**verified (not standalone, imports `FastDefs.lean`).**

- `BaseCert.primary_0` · line 5 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_0 (i : Fin 16) : BaseCert.primaryGood ⟨0 + ↑i, ⋯⟩
```

- `BaseCert.primary_1` · line 6 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_1 (i : Fin 16) : BaseCert.primaryGood ⟨16 + ↑i, ⋯⟩
```

- `BaseCert.primary_2` · line 7 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_2 (i : Fin 16) : BaseCert.primaryGood ⟨32 + ↑i, ⋯⟩
```

- `BaseCert.primary_3` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_3 (i : Fin 16) : BaseCert.primaryGood ⟨48 + ↑i, ⋯⟩
```

- `BaseCert.primary_4` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_4 (i : Fin 16) : BaseCert.primaryGood ⟨64 + ↑i, ⋯⟩
```

- `BaseCert.primary_5` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_5 (i : Fin 16) : BaseCert.primaryGood ⟨80 + ↑i, ⋯⟩
```

- `BaseCert.primary_6` · line 11 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_6 (i : Fin 16) : BaseCert.primaryGood ⟨96 + ↑i, ⋯⟩
```

- `BaseCert.primary_7` · line 12 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_7 (i : Fin 16) : BaseCert.primaryGood ⟨112 + ↑i, ⋯⟩
```

- `BaseCert.primary_8` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_8 (i : Fin 16) : BaseCert.primaryGood ⟨128 + ↑i, ⋯⟩
```

- `BaseCert.primary_9` · line 14 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_9 (i : Fin 16) : BaseCert.primaryGood ⟨144 + ↑i, ⋯⟩
```

- `BaseCert.primary_10` · line 15 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_10 (i : Fin 16) : BaseCert.primaryGood ⟨160 + ↑i, ⋯⟩
```

- `BaseCert.primary_11` · line 16 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_11 (i : Fin 16) : BaseCert.primaryGood ⟨176 + ↑i, ⋯⟩
```

- `BaseCert.primary_12` · line 17 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_12 (i : Fin 16) : BaseCert.primaryGood ⟨192 + ↑i, ⋯⟩
```

- `BaseCert.primary_13` · line 18 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_13 (i : Fin 16) : BaseCert.primaryGood ⟨208 + ↑i, ⋯⟩
```

- `BaseCert.primary_14` · line 19 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_14 (i : Fin 16) : BaseCert.primaryGood ⟨224 + ↑i, ⋯⟩
```

- `BaseCert.primary_15` · line 20 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_15 (i : Fin 16) : BaseCert.primaryGood ⟨240 + ↑i, ⋯⟩
```

- `BaseCert.primary_all` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.primary_all (s : Fin 256) : BaseCert.primaryGood s
```

- `BaseCert.secondary_0` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_0 (i : Fin 64) : BaseCert.secondaryGood ⟨0 + ↑i, ⋯⟩
```

- `BaseCert.secondary_1` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_1 (i : Fin 64) : BaseCert.secondaryGood ⟨64 + ↑i, ⋯⟩
```

- `BaseCert.secondary_2` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_2 (i : Fin 64) : BaseCert.secondaryGood ⟨128 + ↑i, ⋯⟩
```

- `BaseCert.secondary_3` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_3 (i : Fin 64) : BaseCert.secondaryGood ⟨192 + ↑i, ⋯⟩
```

- `BaseCert.secondary_4` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_4 (i : Fin 64) : BaseCert.secondaryGood ⟨256 + ↑i, ⋯⟩
```

- `BaseCert.secondary_5` · line 49 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_5 (i : Fin 64) : BaseCert.secondaryGood ⟨320 + ↑i, ⋯⟩
```

- `BaseCert.secondary_6` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_6 (i : Fin 64) : BaseCert.secondaryGood ⟨384 + ↑i, ⋯⟩
```

- `BaseCert.secondary_7` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_7 (i : Fin 64) : BaseCert.secondaryGood ⟨448 + ↑i, ⋯⟩
```

- `BaseCert.secondary_8` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_8 (i : Fin 64) : BaseCert.secondaryGood ⟨512 + ↑i, ⋯⟩
```

- `BaseCert.secondary_9` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_9 (i : Fin 64) : BaseCert.secondaryGood ⟨576 + ↑i, ⋯⟩
```

- `BaseCert.secondary_10` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_10 (i : Fin 64) : BaseCert.secondaryGood ⟨640 + ↑i, ⋯⟩
```

- `BaseCert.secondary_11` · line 55 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_11 (i : Fin 64) : BaseCert.secondaryGood ⟨704 + ↑i, ⋯⟩
```

- `BaseCert.secondary_12` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_12 (i : Fin 64) : BaseCert.secondaryGood ⟨768 + ↑i, ⋯⟩
```

- `BaseCert.secondary_13` · line 57 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_13 (i : Fin 64) : BaseCert.secondaryGood ⟨832 + ↑i, ⋯⟩
```

- `BaseCert.secondary_14` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_14 (i : Fin 64) : BaseCert.secondaryGood ⟨896 + ↑i, ⋯⟩
```

- `BaseCert.secondary_15` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_15 (i : Fin 64) : BaseCert.secondaryGood ⟨960 + ↑i, ⋯⟩
```

- `BaseCert.secondary_16` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_16 (i : Fin 64) : BaseCert.secondaryGood ⟨1024 + ↑i, ⋯⟩
```

- `BaseCert.secondary_17` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_17 (i : Fin 64) : BaseCert.secondaryGood ⟨1088 + ↑i, ⋯⟩
```

- `BaseCert.secondary_18` · line 62 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_18 (i : Fin 64) : BaseCert.secondaryGood ⟨1152 + ↑i, ⋯⟩
```

- `BaseCert.secondary_19` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_19 (i : Fin 64) : BaseCert.secondaryGood ⟨1216 + ↑i, ⋯⟩
```

- `BaseCert.secondary_20` · line 64 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_20 (i : Fin 64) : BaseCert.secondaryGood ⟨1280 + ↑i, ⋯⟩
```

- `BaseCert.secondary_21` · line 65 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_21 (i : Fin 64) : BaseCert.secondaryGood ⟨1344 + ↑i, ⋯⟩
```

- `BaseCert.secondary_22` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_22 (i : Fin 64) : BaseCert.secondaryGood ⟨1408 + ↑i, ⋯⟩
```

- `BaseCert.secondary_23` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_23 (i : Fin 64) : BaseCert.secondaryGood ⟨1472 + ↑i, ⋯⟩
```

- `BaseCert.secondary_24` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_24 (i : Fin 64) : BaseCert.secondaryGood ⟨1536 + ↑i, ⋯⟩
```

- `BaseCert.secondary_25` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_25 (i : Fin 64) : BaseCert.secondaryGood ⟨1600 + ↑i, ⋯⟩
```

- `BaseCert.secondary_26` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_26 (i : Fin 64) : BaseCert.secondaryGood ⟨1664 + ↑i, ⋯⟩
```

- `BaseCert.secondary_27` · line 71 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_27 (i : Fin 64) : BaseCert.secondaryGood ⟨1728 + ↑i, ⋯⟩
```

- `BaseCert.secondary_28` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_28 (i : Fin 64) : BaseCert.secondaryGood ⟨1792 + ↑i, ⋯⟩
```

- `BaseCert.secondary_29` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_29 (i : Fin 64) : BaseCert.secondaryGood ⟨1856 + ↑i, ⋯⟩
```

- `BaseCert.secondary_30` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_30 (i : Fin 64) : BaseCert.secondaryGood ⟨1920 + ↑i, ⋯⟩
```

- `BaseCert.secondary_31` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_31 (i : Fin 64) : BaseCert.secondaryGood ⟨1984 + ↑i, ⋯⟩
```

- `BaseCert.secondary_32` · line 76 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_32 (i : Fin 64) : BaseCert.secondaryGood ⟨2048 + ↑i, ⋯⟩
```

- `BaseCert.secondary_33` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_33 (i : Fin 64) : BaseCert.secondaryGood ⟨2112 + ↑i, ⋯⟩
```

- `BaseCert.secondary_34` · line 78 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_34 (i : Fin 64) : BaseCert.secondaryGood ⟨2176 + ↑i, ⋯⟩
```

- `BaseCert.secondary_35` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_35 (i : Fin 64) : BaseCert.secondaryGood ⟨2240 + ↑i, ⋯⟩
```

- `BaseCert.secondary_36` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_36 (i : Fin 64) : BaseCert.secondaryGood ⟨2304 + ↑i, ⋯⟩
```

- `BaseCert.secondary_37` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_37 (i : Fin 64) : BaseCert.secondaryGood ⟨2368 + ↑i, ⋯⟩
```

- `BaseCert.secondary_38` · line 82 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_38 (i : Fin 64) : BaseCert.secondaryGood ⟨2432 + ↑i, ⋯⟩
```

- `BaseCert.secondary_39` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_39 (i : Fin 64) : BaseCert.secondaryGood ⟨2496 + ↑i, ⋯⟩
```

- `BaseCert.secondary_40` · line 84 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_40 (i : Fin 64) : BaseCert.secondaryGood ⟨2560 + ↑i, ⋯⟩
```

- `BaseCert.secondary_41` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_41 (i : Fin 64) : BaseCert.secondaryGood ⟨2624 + ↑i, ⋯⟩
```

- `BaseCert.secondary_42` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_42 (i : Fin 64) : BaseCert.secondaryGood ⟨2688 + ↑i, ⋯⟩
```

- `BaseCert.secondary_43` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_43 (i : Fin 64) : BaseCert.secondaryGood ⟨2752 + ↑i, ⋯⟩
```

- `BaseCert.secondary_44` · line 88 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_44 (i : Fin 64) : BaseCert.secondaryGood ⟨2816 + ↑i, ⋯⟩
```

- `BaseCert.secondary_45` · line 89 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_45 (i : Fin 64) : BaseCert.secondaryGood ⟨2880 + ↑i, ⋯⟩
```

- `BaseCert.secondary_46` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_46 (i : Fin 64) : BaseCert.secondaryGood ⟨2944 + ↑i, ⋯⟩
```

- `BaseCert.secondary_47` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_47 (i : Fin 64) : BaseCert.secondaryGood ⟨3008 + ↑i, ⋯⟩
```

- `BaseCert.secondary_48` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_48 (i : Fin 64) : BaseCert.secondaryGood ⟨3072 + ↑i, ⋯⟩
```

- `BaseCert.secondary_49` · line 93 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_49 (i : Fin 64) : BaseCert.secondaryGood ⟨3136 + ↑i, ⋯⟩
```

- `BaseCert.secondary_50` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_50 (i : Fin 64) : BaseCert.secondaryGood ⟨3200 + ↑i, ⋯⟩
```

- `BaseCert.secondary_51` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_51 (i : Fin 64) : BaseCert.secondaryGood ⟨3264 + ↑i, ⋯⟩
```

- `BaseCert.secondary_52` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_52 (i : Fin 64) : BaseCert.secondaryGood ⟨3328 + ↑i, ⋯⟩
```

- `BaseCert.secondary_53` · line 97 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_53 (i : Fin 64) : BaseCert.secondaryGood ⟨3392 + ↑i, ⋯⟩
```

- `BaseCert.secondary_54` · line 98 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_54 (i : Fin 64) : BaseCert.secondaryGood ⟨3456 + ↑i, ⋯⟩
```

- `BaseCert.secondary_55` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_55 (i : Fin 64) : BaseCert.secondaryGood ⟨3520 + ↑i, ⋯⟩
```

- `BaseCert.secondary_56` · line 100 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_56 (i : Fin 64) : BaseCert.secondaryGood ⟨3584 + ↑i, ⋯⟩
```

- `BaseCert.secondary_57` · line 101 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_57 (i : Fin 64) : BaseCert.secondaryGood ⟨3648 + ↑i, ⋯⟩
```

- `BaseCert.secondary_58` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_58 (i : Fin 64) : BaseCert.secondaryGood ⟨3712 + ↑i, ⋯⟩
```

- `BaseCert.secondary_59` · line 103 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_59 (i : Fin 64) : BaseCert.secondaryGood ⟨3776 + ↑i, ⋯⟩
```

- `BaseCert.secondary_60` · line 104 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_60 (i : Fin 64) : BaseCert.secondaryGood ⟨3840 + ↑i, ⋯⟩
```

- `BaseCert.secondary_61` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_61 (i : Fin 64) : BaseCert.secondaryGood ⟨3904 + ↑i, ⋯⟩
```

- `BaseCert.secondary_62` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_62 (i : Fin 64) : BaseCert.secondaryGood ⟨3968 + ↑i, ⋯⟩
```

- `BaseCert.secondary_63` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_63 (i : Fin 64) : BaseCert.secondaryGood ⟨4032 + ↑i, ⋯⟩
```

- `BaseCert.secondary_all` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.secondary_all (s : Fin 4096) : BaseCert.secondaryGood s
```

### [`FastDefs.lean`](lean/FastDefs.lean)

**verified (not standalone, imports `BaseData.lean`).**

No named theorems or lemmas found.

### [`FastProof.lean`](lean/FastProof.lean)

**verified (not standalone, imports `FastDefs.lean`).**

- `BaseCert.encode_split` · line 10 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.encode_split (s : BaseCert.Board) :
  ↑(BaseCert.encode s) = ↑(BaseCert.encodeSmall (BaseCert.low s)) + 64 * ↑(Cert.encode (BaseCert.high s))
```

- `BaseCert.potential_split` · line 21 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.potential_split (s : BaseCert.Board) :
  BaseCert.potential (BaseCert.encode s) =
    BaseCert.offset (Cert.encode (BaseCert.high s)) +
      BaseCert.layer (BaseCert.shape (Cert.encode (BaseCert.high s))) (BaseCert.encodeSmall (BaseCert.low s))
```

- `BaseCert.clear_cases` · line 29 · verified · axioms `propext`

```lean
BaseCert.clear_cases (c v : Fin 4) : v ≠ c → v ≠ c + 1 → v = c + 2 ∨ v = c + 3
```

- `BaseCert.clearSmall_surjective` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.clearSmall_surjective (c : Fin 4) (s : Fin 3 → Fin 4) (h : ∀ (i : Fin 3), s i ≠ c ∧ s i ≠ c + 1) :
  ∃ b, BaseCert.clearSmall c b = s
```

- `BaseCert.board_good` · line 45 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.board_good (hp : ∀ (r : Fin 256), BaseCert.primaryGood r) (hs : ∀ (s : Fin 4096), BaseCert.secondaryGood s)
  (s : BaseCert.Board) (k : Fin 9) (hl : OMA.S_oeis_a338024.Legal s k) :
  BaseCert.potential (BaseCert.encode (Function.update s k (s k + 1))) ≤ BaseCert.potential (BaseCert.encode s) + 1
```

- `BaseCert.good_from_blocks` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
BaseCert.good_from_blocks (hp : ∀ (r : Fin 256), BaseCert.primaryGood r)
  (hs : ∀ (s : Fin 4096), BaseCert.secondaryGood s) (s : BaseCert.Code) : BaseCert.good s
```

### [`Full.lean`](lean/Full.lean)

**verified (not standalone, imports `Base.lean`, `BaseGlue.lean`, `SmallUpper.lean`).**

- `Lower.path_lower` · line 8 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.path_lower (hg : ∀ (s : Cert.Code), Cert.good s) (hb : ∀ (s : BaseCert.Code), BaseCert.good s) (n : ℕ)
  {ks : List (Fin n)} (hp : Lower.Path (fun x => 0) (fun x => 1) ks) : Lower.predicted n ≤ ks.length
```

- `Lower.solvable_lower` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.solvable_lower (hg : ∀ (s : Cert.Code), Cert.good s) (hb : ∀ (s : BaseCert.Code), BaseCert.good s) {n m : ℕ}
  (h : OMA.S_oeis_a338024.Solvable n m) : Lower.predicted n ≤ m
```

- `Lower.attaining_budget` · line 38 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.attaining_budget (n : ℕ) : ∃ m ≤ Lower.predicted n, OMA.S_oeis_a338024.Solvable n m
```

- `Lower.actual_eq_predicted` · line 48 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.actual_eq_predicted (hg : ∀ (s : Cert.Code), Cert.good s) (hb : ∀ (s : BaseCert.Code), BaseCert.good s) (n : ℕ) :
  OMA.S_oeis_a338024.a n = Lower.predicted n
```

- `Lower.completed` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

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

- `OMA.preview` · line 77 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.preview :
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

### [`Sequence.lean`](lean/Sequence.lean)

**verified (not standalone, imports `Definitions.lean`).**

- `Lower.predicted_posrec` · line 19 · verified · axioms `Quot.sound`, `propext`

```lean
Lower.predicted_posrec (n : ℕ) (hn : 11 ≤ n) :
  Lower.predicted n = Lower.predicted (n - 2) + 2 * Lower.predicted (n - 3) + 2 * Lower.predicted (n - 4) + 32
```

- `Lower.predicted_base` · line 24 · verified · axioms `propext`

```lean
Lower.predicted_base (n : ℕ) :
  n < 12 → ↑(Lower.predicted n) = [0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519].getD n 0
```

- `Lower.predicted_tail` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.predicted_tail (n : ℕ) (hn : 11 < n) :
  ↑(Lower.predicted n) =
    ↑(Lower.predicted (n - 1)) + ↑(Lower.predicted (n - 2)) + ↑(Lower.predicted (n - 3)) -
      2 * ↑(Lower.predicted (n - 5))
```

### [`SmallUpper.lean`](lean/SmallUpper.lean)

**verified (not standalone, imports `Core.lean`, `Sequence.lean`).**

- `Lower.runMoves_path` · line 14 · verified · axioms `propext`

```lean
Lower.runMoves_path {n : ℕ} {s t : Lower.Config n} {ks : List (Fin n)} (h : Lower.runMoves s ks = some t) :
  Lower.Path s t ks
```

- `Lower.small_run` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.small_run (n : Fin 8) : Lower.runMoves (fun x => 0) (Lower.route ↑n) = some fun x => 1
```

- `Lower.small_length` · line 27 · verified · axioms `propext`

```lean
Lower.small_length (n : Fin 8) : (Lower.route ↑n).length = Lower.predicted ↑n
```

- `Lower.small_solvable` · line 29 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Lower.small_solvable (n : ℕ) (hn : n < 8) : OMA.S_oeis_a338024.Solvable n (Lower.predicted n)
```

### [`Test.lean`](lean/unverified/Test.lean)

**unverified — fails.**

First error

> Unknown constant `Finset.sum_update`

No named theorems or lemmas found.

### [`Upper.lean`](lean/Upper.lean)

**verified (not standalone, imports `Definitions.lean`).**

- `OMA.R_oeis_a338024_R1.gate_iff` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_oeis_a338024_R1.gate_iff {n budget : ℕ} :
  (∃ k ≤ budget, OMA.S_oeis_a338024.Solvable (n + 1) k) ↔
    have walk := fun k z =>
      ∃ h, (h 0 = fun x => 0) ∧ h (Fin.last k) = z ∧ ∀ (i : Fin k), OMA.S_oeis_a338024.Step (h i.castSucc) (h i.succ);
    ∃ u l r, (∀ (i : Fin n), u i ≠ 0 ∧ u i ≠ 1) ∧ walk l u ∧ (walk r fun i => 1 - u i) ∧ l + 1 + r ≤ budget
```

- `OMA.R_oeis_a338024_R1.recurrence_and_initial_imply_series` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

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

- `A338024H2.tSeq_pos` · line 332 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.tSeq_pos (k : ℕ) : 1 ≤ A338024H2.tSeq k
```

- `A338024H2.lenT23_ge2` · line 346 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.lenT23_ge2 {k : ℕ} (hk : 2 ≤ k) : A338024H2.lenT23 k = A338024H2.tSeq k - 1
```

- `A338024H2.lenT32_ge2` · line 349 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.lenT32_ge2 {k : ℕ} (hk : 2 ≤ k) : A338024H2.lenT32 k = A338024H2.tSeq k - 1
```

- `A338024H2.lenT_pair_sum` · line 352 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.lenT_pair_sum (k : ℕ) : A338024H2.lenT23 k + 1 + (A338024H2.lenT32 k + 1) = 2 * A338024H2.tSeq k
```

- `A338024H2.lenT_pair_sum'` · line 359 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.lenT_pair_sum' (k : ℕ) : A338024H2.lenT32 k + 1 + (A338024H2.lenT23 k + 1) = 2 * A338024H2.tSeq k
```

- `A338024H2.a0Seq_step` · line 388 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.a0Seq_step (m : ℕ) :
  A338024H2.a0Seq (m + 8) =
    A338024H2.a0Seq (m + 6) + A338024H2.tSeq (m + 6) + 3 * A338024H2.tSeq (m + 5) + 6 * A338024H2.tSeq (m + 4) +
      2 * A338024H2.tSeq (m + 3)
```

- `A338024H2.tSeq_rec` · line 395 · verified · axioms none

```lean
A338024H2.tSeq_rec (k : ℕ) :
  A338024H2.tSeq (k + 5) = A338024H2.tSeq (k + 3) + 2 * A338024H2.tSeq (k + 2) + 2 * A338024H2.tSeq (k + 1)
```

- `A338024H2.tSeq_rec4` · line 398 · verified · axioms none

```lean
A338024H2.tSeq_rec4 (k : ℕ) :
  A338024H2.tSeq (k + 4) = A338024H2.tSeq (k + 2) + 2 * A338024H2.tSeq (k + 1) + 2 * A338024H2.tSeq k
```

- `A338024H2.tSeq_rec5` · line 402 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.tSeq_rec5 (k : ℕ) :
  ↑(A338024H2.tSeq (k + 6)) =
    ↑(A338024H2.tSeq (k + 5)) + ↑(A338024H2.tSeq (k + 4)) + ↑(A338024H2.tSeq (k + 3)) - 2 * ↑(A338024H2.tSeq (k + 1))
```

- `A338024H2.a0_plus_a4_rec` · line 410 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.a0_plus_a4_rec (n : ℕ) (hn : 12 ≤ n) :
  ↑(A338024H2.a0Seq n + 1 + A338024H2.a4Seq n) =
    ↑(A338024H2.a0Seq (n - 1) + 1 + A338024H2.a4Seq (n - 1)) +
          ↑(A338024H2.a0Seq (n - 2) + 1 + A338024H2.a4Seq (n - 2)) +
        ↑(A338024H2.a0Seq (n - 3) + 1 + A338024H2.a4Seq (n - 3)) -
      2 * ↑(A338024H2.a0Seq (n - 5) + 1 + A338024H2.a4Seq (n - 5))
```

- `A338024H2.a0_plus_a4_eq_f` · line 444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.a0_plus_a4_eq_f (f : ℕ → ℤ)
  (hbase : ∀ n < 12, f n = [0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519].getD n 0)
  (hrec : ∀ n > 11, f n = f (n - 1) + f (n - 2) + f (n - 3) - 2 * f (n - 5)) (n : ℕ) :
  n ≥ 7 → ↑(A338024H2.a0Seq n + 1 + A338024H2.a4Seq n) = f (n + 1)
```

- `A338024H2.consBig_last` · line 493 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.consBig_last {n : ℕ} (p : Fin 4) (s : A338024H2.Config n) : A338024H2.consBig p s (Fin.last n) = p
```

- `A338024H2.consBig_castSucc` · line 496 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.consBig_castSucc {n : ℕ} (p : Fin 4) (s : A338024H2.Config n) (i : Fin n) :
  A338024H2.consBig p s i.castSucc = s i
```

- `A338024H2.consBig_update_last` · line 499 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.consBig_update_last {n : ℕ} (p q : Fin 4) (s : A338024H2.Config n) :
  Function.update (A338024H2.consBig p s) (Fin.last n) q = A338024H2.consBig q s
```

- `A338024H2.consBig_update_castSucc` · line 506 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.consBig_update_castSucc {n : ℕ} (p q : Fin 4) (s : A338024H2.Config n) (d : Fin n) :
  Function.update (A338024H2.consBig p s) d.castSucc q = A338024H2.consBig p (Function.update s d q)
```

- `A338024H2.shiftCfg_consBig` · line 516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.shiftCfg_consBig {n : ℕ} (δ p : Fin 4) (s : A338024H2.Config n) :
  A338024H2.shiftCfg δ (A338024H2.consBig p s) = A338024H2.consBig (p + δ) (A338024H2.shiftCfg δ s)
```

- `A338024H2.shiftCfg_zero` · line 520 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.shiftCfg_zero {n : ℕ} (s : A338024H2.Config n) : A338024H2.shiftCfg 0 s = s
```

- `A338024H2.shiftCfg_shiftCfg` · line 523 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.shiftCfg_shiftCfg {n : ℕ} (δ₁ δ₂ : Fin 4) (s : A338024H2.Config n) :
  A338024H2.shiftCfg δ₁ (A338024H2.shiftCfg δ₂ s) = A338024H2.shiftCfg (δ₂ + δ₁) s
```

- `A338024H2.reflCfg_consBig` · line 527 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.reflCfg_consBig {n : ℕ} (p : Fin 4) (s : A338024H2.Config n) :
  A338024H2.reflCfg (A338024H2.consBig p s) = A338024H2.consBig (1 - p) (A338024H2.reflCfg s)
```

- `A338024H2.reflCfg_shiftCfg` · line 531 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.reflCfg_shiftCfg {n : ℕ} (δ : Fin 4) (s : A338024H2.Config n) :
  A338024H2.reflCfg (A338024H2.shiftCfg δ s) = A338024H2.shiftCfg (-δ) (A338024H2.reflCfg s)
```

- `A338024H2.alt0_succ` · line 557 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.alt0_succ (n : ℕ) : A338024H2.alt0 (n + 1) = A338024H2.consBig 2 (A338024H2.alt4 n)
```

- `A338024H2.alt4_succ` · line 564 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.alt4_succ (n : ℕ) : A338024H2.alt4 (n + 1) = A338024H2.consBig 3 (A338024H2.alt0 n)
```

- `A338024H2.alt0_in23` · line 571 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.alt0_in23 (n : ℕ) (i : Fin n) : A338024H2.alt0 n i = 2 ∨ A338024H2.alt0 n i = 3
```

- `A338024H2.alt4_in23` · line 580 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.alt4_in23 (n : ℕ) (i : Fin n) : A338024H2.alt4 n i = 2 ∨ A338024H2.alt4 n i = 3
```

- `A338024H2.B0_in23` · line 585 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.B0_in23 (n : ℕ) (i : Fin n) : A338024H2.B0 n i = 2 ∨ A338024H2.B0 n i = 3
```

- `A338024H2.B4_in23` · line 594 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.B4_in23 (n : ℕ) (i : Fin n) : A338024H2.B4 n i = 2 ∨ A338024H2.B4 n i = 3
```

- `A338024H2.reflCfg_alt0` · line 603 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.reflCfg_alt0 (n : ℕ) : A338024H2.reflCfg (A338024H2.alt0 n) = A338024H2.alt4 n
```

- `A338024H2.reflCfg_alt4` · line 612 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.reflCfg_alt4 (n : ℕ) : A338024H2.reflCfg (A338024H2.alt4 n) = A338024H2.alt0 n
```

- `A338024H2.reflCfg_B4` · line 616 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.reflCfg_B4 (n : ℕ) : A338024H2.reflCfg (A338024H2.B4 n) = A338024H2.B0 n
```

- `A338024H2.shiftCfg_in` · line 625 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.shiftCfg_in {n : ℕ} {s : A338024H2.Config n} (hs : ∀ (i : Fin n), s i = 2 ∨ s i = 3) (δ : Fin 4) (i : Fin n) :
  A338024H2.shiftCfg δ s i = 2 + δ ∨ A338024H2.shiftCfg δ s i = 3 + δ
```

- `A338024H2.in23_consBig` · line 629 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.in23_consBig {n : ℕ} {q : Fin 4} {s : A338024H2.Config n} (hq : q = 2 ∨ q = 3)
  (hs : ∀ (i : Fin n), s i = 2 ∨ s i = 3) (i : Fin (n + 1)) : A338024H2.consBig q s i = 2 ∨ A338024H2.consBig q s i = 3
```

- `A338024H2.clear_of_in` · line 634 · verified · axioms `propext`

```lean
A338024H2.clear_of_in {n : ℕ} {s : A338024H2.Config n} {a b p : Fin 4} (hs : ∀ (i : Fin n), s i = a ∨ s i = b)
  (ha : a ≠ p ∧ a ≠ p + 1) (hb : b ≠ p ∧ b ≠ p + 1) (i : Fin n) : s i ≠ p ∧ s i ≠ p + 1
```

- `A338024H2.clear_consBig` · line 639 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.clear_consBig {n : ℕ} {q p : Fin 4} {s : A338024H2.Config n} (hq : q ≠ p ∧ q ≠ p + 1)
  (hs : ∀ (i : Fin n), s i ≠ p ∧ s i ≠ p + 1) (i : Fin (n + 1)) :
  A338024H2.consBig q s i ≠ p ∧ A338024H2.consBig q s i ≠ p + 1
```

- `A338024H2.consP_last` · line 656 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.consP_last {n : ℕ} (p0 : Fin 4 → Prop) (P : Fin n → Fin 4 → Prop) (q : Fin 4) :
  A338024H2.consP p0 P (Fin.last n) q = p0 q
```

- `A338024H2.consP_castSucc` · line 659 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.consP_castSucc {n : ℕ} (p0 : Fin 4 → Prop) (P : Fin n → Fin 4 → Prop) (i : Fin n) (q : Fin 4) :
  A338024H2.consP p0 P i.castSucc q = P i q
```

- `A338024H2.AWalk.mono` · line 668 · verified · axioms `propext`

```lean
A338024H2.AWalk.mono {n k : ℕ} {P Q : Fin n → Fin 4 → Prop} {s t : A338024H2.Config n}
  (hPQ : ∀ (d : Fin n) (p : Fin 4), P d p → Q d p) (h : A338024H2.AWalk P k s t) : A338024H2.AWalk Q k s t
```

- `A338024H2.AWalk.castLen` · line 674 · verified · axioms `propext`

```lean
A338024H2.AWalk.castLen {n k k' : ℕ} {P : Fin n → Fin 4 → Prop} {s t : A338024H2.Config n} (heq : k = k')
  (h : A338024H2.AWalk P k s t) : A338024H2.AWalk P k' s t
```

- `A338024H2.AWalk.trans` · line 677 · verified · axioms `propext`

```lean
A338024H2.AWalk.trans {n a b : ℕ} {P : Fin n → Fin 4 → Prop} {s u t : A338024H2.Config n} (h1 : A338024H2.AWalk P a s u)
  (h2 : A338024H2.AWalk P b u t) : A338024H2.AWalk P (a + b) s t
```

- `A338024H2.AWalk.appendOne` · line 685 · verified · axioms `propext`

```lean
A338024H2.AWalk.appendOne {n k : ℕ} {P : Fin n → Fin 4 → Prop} {s u : A338024H2.Config n} (h : A338024H2.AWalk P k s u)
  (d : Fin n) (hleg : OMA.S_oeis_a338024.Legal u d) (hP : P d (u d)) :
  A338024H2.AWalk P (k + 1) s (Function.update u d (u d + 1))
```

- `A338024H2.AWalk.step0` · line 690 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.AWalk.step0 {n : ℕ} (p : Fin 4) (s : A338024H2.Config n) (hclear : ∀ (i : Fin n), s i ≠ p ∧ s i ≠ p + 1) :
  A338024H2.AWalk (A338024H2.consP (fun q => q = p) A338024H2.P_none_all) 1 (A338024H2.consBig p s)
    (A338024H2.consBig (p + 1) s)
```

- `A338024H2.AWalk.shift` · line 701 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.AWalk.shift {n k : ℕ} {P : Fin n → Fin 4 → Prop} {s t : A338024H2.Config n} (δ : Fin 4)
  (h : A338024H2.AWalk P k s t) :
  A338024H2.AWalk (fun d p => P d (p - δ)) k (A338024H2.shiftCfg δ s) (A338024H2.shiftCfg δ t)
```

- `A338024H2.AWalk.revReflect` · line 723 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.AWalk.revReflect {n k : ℕ} {P : Fin n → Fin 4 → Prop} {s t : A338024H2.Config n}
  (h : A338024H2.AWalk P k s t) : A338024H2.AWalk (fun d p => P d (-p)) k (A338024H2.reflCfg t) (A338024H2.reflCfg s)
```

- `A338024H2.AWalk.addTop` · line 751 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.AWalk.addTop {n k : ℕ} {P : Fin n → Fin 4 → Prop} {s t : A338024H2.Config n} (p0 : Fin 4)
  (h : A338024H2.AWalk P k s t) :
  A338024H2.AWalk (A338024H2.consP A338024H2.P_none P) k (A338024H2.consBig p0 s) (A338024H2.consBig p0 t)
```

- `A338024H2.AWalk.insertAt1` · line 763 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.AWalk.insertAt1 {n k : ℕ} {q0 : Fin 4 → Prop} {P : Fin n → Fin 4 → Prop} {a b : Fin 4}
  {s t : A338024H2.Config n} (p1 : Fin 4) (havoid : ∀ (p : Fin 4), q0 p → p1 ≠ p ∧ p1 ≠ p + 1)
  (h : A338024H2.AWalk (A338024H2.consP q0 P) k (A338024H2.consBig a s) (A338024H2.consBig b t)) :
  A338024H2.AWalk (A338024H2.consP q0 (A338024H2.consP A338024H2.P_none P)) k
    (A338024H2.consBig a (A338024H2.consBig p1 s)) (A338024H2.consBig b (A338024H2.consBig p1 t))
```

- `A338024H2.AWalk.insertAt2` · line 819 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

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

- `A338024H2.AWalk.dropAt1` · line 904 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.AWalk.dropAt1 {n k : ℕ} {q0 : Fin 4 → Prop} {P : Fin n → Fin 4 → Prop} {a0 a1 b0 b1 : Fin 4}
  {s t : A338024H2.Config n}
  (h :
    A338024H2.AWalk (A338024H2.consP q0 (A338024H2.consP A338024H2.P_none P)) k
      (A338024H2.consBig a0 (A338024H2.consBig a1 s)) (A338024H2.consBig b0 (A338024H2.consBig b1 t))) :
  A338024H2.AWalk (A338024H2.consP q0 P) k (A338024H2.consBig a0 s) (A338024H2.consBig b0 t)
```

- `A338024H2.AWalk.swapTop01` · line 952 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.AWalk.swapTop01 {n k : ℕ} {q1 : Fin 4 → Prop} {P : Fin n → Fin 4 → Prop} {p0 a b p0' : Fin 4}
  {s t : A338024H2.Config n} (havoid : ∀ (p : Fin 4), q1 p → p0 ≠ p ∧ p0 ≠ p + 1)
  (h :
    A338024H2.AWalk (A338024H2.consP A338024H2.P_none (A338024H2.consP q1 P)) k
      (A338024H2.consBig p0 (A338024H2.consBig a s)) (A338024H2.consBig p0' (A338024H2.consBig b t))) :
  A338024H2.AWalk (A338024H2.consP q1 (A338024H2.consP A338024H2.P_none P)) k
    (A338024H2.consBig a (A338024H2.consBig p0 s)) (A338024H2.consBig b (A338024H2.consBig p0' t))
```

- `A338024H2.swapAdj_lt_of_ne` · line 1023 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.swapAdj_lt_of_ne {n : ℕ} (j : Fin n) {x y : Fin (n + 1)} (hxy : ¬(x = j.castSucc ∧ y = j.succ))
  (hyx : ¬(x = j.succ ∧ y = j.castSucc)) : (Equiv.swap j.castSucc j.succ) x < (Equiv.swap j.castSucc j.succ) y ↔ x < y
```

- `A338024H2.AWalk.swapAdj_leftFixed` · line 1030 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.AWalk.swapAdj_leftFixed {n k : ℕ} {P : Fin (n + 1) → Fin 4 → Prop} {s t : A338024H2.Config (n + 1)}
  (j : Fin n) (hfix : ∀ (q : Fin 4), ¬P j.castSucc q) (h : A338024H2.AWalk P k s t) :
  A338024H2.AWalk (fun d q => P ((Equiv.swap j.castSucc j.succ) d) q) k (A338024H2.swapAdjCfg j s)
    (A338024H2.swapAdjCfg j t)
```

- `A338024H2.AWalk.swapAdj_rightFixed` · line 1063 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.AWalk.swapAdj_rightFixed {n k : ℕ} {P : Fin (n + 1) → Fin 4 → Prop} {s t : A338024H2.Config (n + 1)}
  (j : Fin n) (hfix : ∀ (q : Fin 4), ¬P j.succ q)
  (havoid : ∀ (q : Fin 4), P j.castSucc q → s j.succ ≠ q ∧ s j.succ ≠ q + 1) (h : A338024H2.AWalk P k s t) :
  A338024H2.AWalk (fun d q => P ((Equiv.swap j.castSucc j.succ) d) q) k (A338024H2.swapAdjCfg j s)
    (A338024H2.swapAdjCfg j t)
```

- `A338024H2.swapAdjCfg_top23` · line 1098 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.swapAdjCfg_top23 {n : ℕ} (a0 a1 a2 a3 : Fin 4) (s : A338024H2.Config n) :
  A338024H2.swapAdjCfg ⟨n, ⋯⟩
      (A338024H2.consBig a0 (A338024H2.consBig a1 (A338024H2.consBig a2 (A338024H2.consBig a3 s)))) =
    A338024H2.consBig a0 (A338024H2.consBig a1 (A338024H2.consBig a3 (A338024H2.consBig a2 s)))
```

- `A338024H2.AWalk.toWalk` · line 1131 · verified · axioms `propext`

```lean
A338024H2.AWalk.toWalk {n k : ℕ} {P : Fin n → Fin 4 → Prop} {s t : A338024H2.Config n} (h : A338024H2.AWalk P k s t) :
  ∃ f, f 0 = s ∧ f (Fin.last k) = t ∧ ∀ (i : Fin k), OMA.S_oeis_a338024.Step (f i.castSucc) (f i.succ)
```

- `A338024H2.listToCfg_nil` · line 1166 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.listToCfg_nil : A338024H2.listToCfg [] ⋯ = Fin.elim0
```

- `A338024H2.consBig_listToCfg` · line 1169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.consBig_listToCfg {n : ℕ} (p : Fin 4) (l : List (Fin 4)) (hl : l.length = n) :
  A338024H2.consBig p (A338024H2.listToCfg l hl) = A338024H2.listToCfg (l ++ [p]) ⋯
```

- `A338024H2.shiftCfg_listToCfg` · line 1177 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.shiftCfg_listToCfg {n : ℕ} (δ : Fin 4) (l : List (Fin 4)) (hl : l.length = n) :
  A338024H2.shiftCfg δ (A338024H2.listToCfg l hl) = A338024H2.listToCfg (List.map (fun x => x + δ) l) ⋯
```

- `A338024H2.zero_eq_listToCfg` · line 1181 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.zero_eq_listToCfg (n : ℕ) : (fun x => 0) = A338024H2.listToCfg (List.replicate n 0) ⋯
```

- `A338024H2.legal_of_legalList` · line 1185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.legal_of_legalList {n : ℕ} {s : List (Fin 4)} (hs : s.length = n) (d : Fin n)
  (hok : A338024H2.legalList s ↑d = true) : OMA.S_oeis_a338024.Legal (A338024H2.listToCfg s hs) d
```

- `A338024H2.awalk_of_runMovesList` · line 1200 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.awalk_of_runMovesList {n : ℕ} {P : Fin n → Fin 4 → Prop} {Pb : Fin n → Fin 4 → Bool}
  (hPb : ∀ (d : Fin n) (p : Fin 4), Pb d p = true → P d p) (mvs : List (Fin n)) (s t : List (Fin 4)) (hs : s.length = n)
  (ht : t.length = n) (hok : A338024H2.runMovesList Pb mvs s = some t) :
  A338024H2.AWalk P mvs.length (A338024H2.listToCfg s hs) (A338024H2.listToCfg t ht)
```

- `A338024H2.Pb_T23_sound` · line 1251 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.Pb_T23_sound {n : ℕ} (d : Fin (n + 2)) (p : Fin 4) (h : A338024H2.Pb_T23 d p = true) : A338024H2.P_T23 d p
```

- `A338024H2.Pb_Mpre_sound` · line 1262 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.Pb_Mpre_sound {n : ℕ} (d : Fin (n + 4)) (p : Fin 4) (h : A338024H2.Pb_Mpre d p = true) : A338024H2.P_Mpre d p
```

- `A338024H2.Pb_Mpost_sound` · line 1281 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.Pb_Mpost_sound {n : ℕ} (d : Fin (n + 4)) (p : Fin 4) (h : A338024H2.Pb_Mpost d p = true) :
  A338024H2.P_Mpost d p
```

- `A338024H2.Pb_mid_sound` · line 1296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.Pb_mid_sound {n : ℕ} (d : Fin (n + 2)) (p : Fin 4) (h : A338024H2.Pb_mid d p = true) : A338024H2.P_mid d p
```

- `A338024H2.listToCfg_eq_of_eq` · line 1338 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.listToCfg_eq_of_eq {n : ℕ} {l₁ l₂ : List (Fin 4)} {h₁ : l₁.length = n} {h₂ : l₂.length = n} (heq : l₁ = l₂) :
  A338024H2.listToCfg l₁ h₁ = A338024H2.listToCfg l₂ h₂
```

- `A338024H2.T0_BA_of_AB` · line 1354 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.T0_BA_of_AB {k : ℕ} (h : A338024H2.T0_AB_Spec (k + 2)) :
  A338024H2.AWalk A338024H2.P_T32 (A338024H2.lenT32 (k + 2)) (A338024H2.B0 (k + 2))
    (A338024H2.shiftCfg 3 (A338024H2.alt0 (k + 2)))
```

- `A338024H2.T4_AB_of_BA` · line 1366 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.T4_AB_of_BA {k : ℕ} (h : A338024H2.T4_BA_Spec (k + 2)) :
  A338024H2.AWalk A338024H2.P_T32 (A338024H2.lenT32 (k + 2)) (A338024H2.alt4 (k + 2))
    (A338024H2.shiftCfg 3 (A338024H2.B4 (k + 2)))
```

- `A338024H2.T0_AB_any` · line 1378 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.T0_AB_any {k : ℕ} (h : A338024H2.T0_AB_Spec k) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.lenT23 k) (A338024H2.alt0 k) (A338024H2.shiftCfg 3 (A338024H2.B0 k))
```

- `A338024H2.T4_BA_any` · line 1387 · verified · axioms `Quot.sound`, `propext`

```lean
A338024H2.T4_BA_any {k : ℕ} (h : A338024H2.T4_BA_Spec k) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.lenT23 k) (A338024H2.B4 k) (A338024H2.shiftCfg 3 (A338024H2.alt4 k))
```

- `A338024H2.T0_BA_any` · line 1396 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.T0_BA_any {k : ℕ} :
  A338024H2.T0_AB_Spec k →
    A338024H2.AWalk A338024H2.P_any (A338024H2.lenT32 k) (A338024H2.B0 k) (A338024H2.shiftCfg 3 (A338024H2.alt0 k))
```

- `A338024H2.T4_AB_any` · line 1410 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.T4_AB_any {k : ℕ} :
  A338024H2.T4_BA_Spec k →
    A338024H2.AWalk A338024H2.P_any (A338024H2.lenT32 k) (A338024H2.alt4 k) (A338024H2.shiftCfg 3 (A338024H2.B4 k))
```

- `A338024H2.P_addTop2_to_T23` · line 1426 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.P_addTop2_to_T23 {n : ℕ} {P : Fin n → Fin 4 → Prop} (d : Fin (n + 1 + 1)) (p : Fin 4) :
  A338024H2.consP A338024H2.P_none (A338024H2.consP A338024H2.P_none P) d p → A338024H2.P_T23 d p
```

- `A338024H2.P_step1_to_T23` · line 1435 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.P_step1_to_T23 {n : ℕ} {p0 : Fin 4} (hp0 : p0 = 3 ∨ p0 = 0) (d : Fin (n + 1 + 1)) (p : Fin 4) :
  A338024H2.consP A338024H2.P_none (A338024H2.consP (fun q => q = p0) A338024H2.P_none_all) d p → A338024H2.P_T23 d p
```

- `A338024H2.build_T` · line 1444 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.build_T (k : ℕ) : A338024H2.T0_AB_Spec k ∧ A338024H2.T4_BA_Spec k
```

- `A338024H2.walk_T0_AB` · line 1651 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_T0_AB (k : ℕ) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.lenT23 k) (A338024H2.alt0 k) (A338024H2.shiftCfg 3 (A338024H2.B0 k))
```

- `A338024H2.walk_T0_BA` · line 1654 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_T0_BA (k : ℕ) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.lenT32 k) (A338024H2.B0 k) (A338024H2.shiftCfg 3 (A338024H2.alt0 k))
```

- `A338024H2.walk_T4_BA` · line 1657 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_T4_BA (k : ℕ) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.lenT23 k) (A338024H2.B4 k) (A338024H2.shiftCfg 3 (A338024H2.alt4 k))
```

- `A338024H2.walk_T4_AB` · line 1660 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_T4_AB (k : ℕ) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.lenT32 k) (A338024H2.alt4 k) (A338024H2.shiftCfg 3 (A338024H2.B4 k))
```

- `A338024H2.walk_T0_AB_P` · line 1663 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_T0_AB_P (k : ℕ) :
  A338024H2.AWalk A338024H2.P_T23 (A338024H2.tSeq (k + 2) - 1) (A338024H2.alt0 (k + 2))
    (A338024H2.shiftCfg 3 (A338024H2.B0 (k + 2)))
```

- `A338024H2.walk_T0_BA_P` · line 1667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_T0_BA_P (k : ℕ) :
  A338024H2.AWalk A338024H2.P_T32 (A338024H2.tSeq (k + 2) - 1) (A338024H2.B0 (k + 2))
    (A338024H2.shiftCfg 3 (A338024H2.alt0 (k + 2)))
```

- `A338024H2.walk_T4_AB_P` · line 1671 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_T4_AB_P (k : ℕ) :
  A338024H2.AWalk A338024H2.P_T32 (A338024H2.tSeq (k + 2) - 1) (A338024H2.alt4 (k + 2))
    (A338024H2.shiftCfg 3 (A338024H2.B4 (k + 2)))
```

- `A338024H2.walk_T_del4` · line 1675 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_T_del4 (k : ℕ) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.tSeq (k + 2) - 1) (A338024H2.consBig 3 (A338024H2.alt4 k))
    (A338024H2.shiftCfg 3 (A338024H2.consBig 2 (A338024H2.alt4 k)))
```

- `A338024H2.walk_TB4_23` · line 1687 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_TB4_23 (m : ℕ) :
  A338024H2.AWalk A338024H2.P_T23 (A338024H2.tSeq (m + 4) - 1)
    (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.B4 (m + 2))))
    (A338024H2.shiftCfg 3 (A338024H2.consBig 3 (A338024H2.consBig 2 (A338024H2.B4 (m + 2)))))
```

- `A338024H2.walk_TB4_32` · line 1789 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_TB4_32 (m : ℕ) :
  A338024H2.AWalk A338024H2.P_T32 (A338024H2.tSeq (m + 4) - 1)
    (A338024H2.consBig 3 (A338024H2.consBig 2 (A338024H2.B4 (m + 2))))
    (A338024H2.shiftCfg 3 (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.B4 (m + 2)))))
```

- `A338024H2.walk_TB0_23` · line 1804 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_TB0_23 (m : ℕ) :
  A338024H2.AWalk A338024H2.P_T23 (A338024H2.tSeq (m + 4) - 1)
    (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.B0 (m + 2))))
    (A338024H2.shiftCfg 3 (A338024H2.consBig 3 (A338024H2.consBig 2 (A338024H2.B0 (m + 2)))))
```

- `A338024H2.walk_TB0_32` · line 1831 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_TB0_32 (m : ℕ) :
  A338024H2.AWalk A338024H2.P_T32 (A338024H2.tSeq (m + 4) - 1)
    (A338024H2.consBig 3 (A338024H2.consBig 2 (A338024H2.B0 (m + 2))))
    (A338024H2.shiftCfg 3 (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.B0 (m + 2)))))
```

- `A338024H2.walk_T_del_B0` · line 1845 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_T_del_B0 (m : ℕ) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.tSeq (m + 4) - 1) (A338024H2.consBig 3 (A338024H2.B0 (m + 2)))
    (A338024H2.shiftCfg 3 (A338024H2.consBig 2 (A338024H2.B0 (m + 2))))
```

- `A338024H2.walk_P0_AB` · line 1859 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_P0_AB (m : ℕ) :
  A338024H2.AWalk A338024H2.P_any (3 * A338024H2.tSeq (m + 2) - 1) (A338024H2.alt0 (m + 4))
    (A338024H2.shiftCfg 1 (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.B0 (m + 2)))))
```

- `A338024H2.walk_P0_BA` · line 1895 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_P0_BA (m : ℕ) :
  A338024H2.AWalk A338024H2.P_any (3 * A338024H2.tSeq (m + 2) - 1)
    (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.B0 (m + 2)))) (A338024H2.shiftCfg 1 (A338024H2.alt0 (m + 4)))
```

- `A338024H2.walk_P4_AB` · line 1930 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_P4_AB (m : ℕ) :
  A338024H2.AWalk A338024H2.P_any (3 * A338024H2.tSeq (m + 2) - 1) (A338024H2.alt4 (m + 4))
    (A338024H2.shiftCfg 1 (A338024H2.consBig 3 (A338024H2.consBig 2 (A338024H2.B4 (m + 2)))))
```

- `A338024H2.walk_T4_AB_shift1_ins3` · line 1967 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_T4_AB_shift1_ins3 (m : ℕ) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.tSeq (m + 2) - 1)
    (A338024H2.consBig 0 (A338024H2.consBig 3 (A338024H2.consBig 3 (A338024H2.shiftCfg 1 (A338024H2.alt4 m)))))
    (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.consBig 3 (A338024H2.alt4 m))))
```

- `A338024H2.walk_H` · line 1995 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_H (m : ℕ) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.hLen m) (A338024H2.shiftCfg 2 (A338024H2.alt0 (m + 5)))
    (A338024H2.alt0 (m + 5))
```

- `A338024H2.M_walk_of_Spec` · line 2151 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.M_walk_of_Spec {m : ℕ} (h : A338024H2.M_Spec m) :
  A338024H2.AWalk A338024H2.P_M (A338024H2.mLen m) (A338024H2.M_start m) (A338024H2.M_goal m)
```

- `A338024H2.M_swap23_of_Spec` · line 2160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.M_swap23_of_Spec {m : ℕ} (h : A338024H2.M_Spec m) :
  A338024H2.AWalk (A338024H2.consP (fun p => p = 1) (A338024H2.consP (fun p => p = 0) A338024H2.P_any))
    (A338024H2.mLen m)
    (A338024H2.consBig 1
      (A338024H2.consBig 0 (A338024H2.consBig 2 (A338024H2.consBig 0 (A338024H2.shiftCfg 1 (A338024H2.alt4 (m + 3)))))))
    (A338024H2.consBig 2
      (A338024H2.consBig 1 (A338024H2.consBig 3 (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.B0 (m + 2)))))))
```

- `A338024H2.P_addTop4_to_Mpre` · line 2217 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.P_addTop4_to_Mpre {n : ℕ} {P : Fin n → Fin 4 → Prop} (d : Fin (n + 1 + 1 + 1 + 1)) (p : Fin 4) :
  A338024H2.consP A338024H2.P_none
      (A338024H2.consP A338024H2.P_none (A338024H2.consP A338024H2.P_none (A338024H2.consP A338024H2.P_none P))) d p →
    A338024H2.P_Mpre d p
```

- `A338024H2.P_addTop4_to_Mpost` · line 2225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.P_addTop4_to_Mpost {n : ℕ} {P : Fin n → Fin 4 → Prop} (d : Fin (n + 1 + 1 + 1 + 1)) (p : Fin 4) :
  A338024H2.consP A338024H2.P_none
      (A338024H2.consP A338024H2.P_none (A338024H2.consP A338024H2.P_none (A338024H2.consP A338024H2.P_none P))) d p →
    A338024H2.P_Mpost d p
```

- `A338024H2.P_addTop2_to_mid` · line 2233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.P_addTop2_to_mid {n : ℕ} {P : Fin n → Fin 4 → Prop} (d : Fin (n + 1 + 1)) (p : Fin 4) :
  A338024H2.consP A338024H2.P_none (A338024H2.consP A338024H2.P_none P) d p → A338024H2.P_mid d p
```

- `A338024H2.M_rec_len_eq` · line 2239 · verified · axioms `Quot.sound`, `propext`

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

- `A338024H2.build_M_and_mid` · line 2266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.build_M_and_mid (m : ℕ) : A338024H2.M_Spec m ∧ (3 ≤ m → A338024H2.mid_Spec (m - 3))
```

- `A338024H2.walk_M` · line 2555 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_M (m : ℕ) : A338024H2.AWalk A338024H2.P_M (A338024H2.mLen m) (A338024H2.M_start m) (A338024H2.M_goal m)
```

- `A338024H2.walk_Step0_part1` · line 2560 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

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

- `A338024H2.walk_Step0_part2` · line 2653 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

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

- `A338024H2.step0_len_eq` · line 2759 · verified · axioms `Quot.sound`, `propext`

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

- `A338024H2.walk_Step0` · line 2781 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_Step0 (m : ℕ) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.step0Len m)
    (A338024H2.consBig 0 (A338024H2.consBig 1 (A338024H2.alt0 (m + 6))))
    (A338024H2.consBig 2 (A338024H2.consBig 3 (A338024H2.alt0 (m + 6))))
```

- `A338024H2.consBig_zero` · line 2789 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.consBig_zero {n : ℕ} : (A338024H2.consBig 0 fun x => 0) = fun x => 0
```

- `A338024H2.walk_W0` · line 2792 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_W0 (n : ℕ) : n ≥ 6 → A338024H2.AWalk A338024H2.P_any (A338024H2.a0Seq n) (fun x => 0) (A338024H2.alt0 n)
```

- `A338024H2.walk_W4` · line 2827 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.walk_W4 (n : ℕ) (hn : 7 ≤ n) :
  A338024H2.AWalk A338024H2.P_any (A338024H2.a4Seq n) (fun x => 0) (A338024H2.alt4 n)
```

- `A338024H2.proof_H2` · line 2874 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A338024H2.proof_H2 : OMA.R_oeis_a338024_R1.H2
```

### [`oeis-a338024.lean`](../../../filed/proofs/oeis-a338024.lean)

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

## Related problems and steps

- [oeis-a338024.R1.H3](R1.H3/README.md)
