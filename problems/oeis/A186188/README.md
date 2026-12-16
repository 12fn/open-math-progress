# oeis-a186188

A186188: Least k such that A156077^(k)(n)=1 where a^(k)=a(a^(k-1)).

[Left to Solve](https://lefttosolve.com/p/oeis-a186188) · [OEIS A186188](https://oeis.org/A186188)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T09:35:01Z
- Time spent · 8 min
- Outcome · released (known_barrier)

**Approach.** Derive an exact hitting-time recurrence, then uniform multiplicative bounds for every fixed iterate. Use them to prove the conditional value part of the Oldenburger--Kolakoski frequency conjecture from the proposed target.

**Where it broke.** The all-n iteration law implies: for every real d, Tendsto (fun n => (A156077 n : Real)/n) atTop (nhds d) forces d=1/2. This is the conditional frequency-value question in Shallit Open Problem 12 / Keane half-density conjecture. The precise implication is fully proved in A186188Work.barrier; existence of the limit is not implied by this argument.

**Salvage.** `A186188Work.kol_one`, `A186188Work.kol_two`, `A186188Work.count_one`, `A186188Work.count_zero`, `A186188Work.count_mono`, `A186188Work.count_pos`, `A186188Work.count_le`, `A186188Work.count_lt`, `A186188Work.exists_hit`, `A186188Work.exists_positive_hit`, `A186188Work.hit_spec`, `A186188Work.hit_le`, `A186188Work.hit_one`, `A186188Work.hit_count_one`, `A186188Work.hit_recurrence`, `A186188Work.iterate_le`, `A186188Work.iterate_pos`, `A186188Work.hit_iterate`, `A186188Work.hit_pow_bounds`, `A186188Work.iterate_distortion`, `A186188Work.iterate_gt_one`, `A186188Work.iterate_tendsto`, `A186188Work.iterate_ratio_limit`, `A186188Work.iterate_ratio_bounds`, `A186188Work.claim_forces_frequency_value`, `A186188Work.barrier`

**Closeness (self-estimate).** Complete Lean proof of the conditional density implication and 25 supporting lemmas; no proof of the original universal logarithmic bound.

**Recorded Lean result.** None in salvage.lean or its axiom audit. The universal target remains unproved; the barrier theorem assumes it explicitly.

**Dead-end summary.**

DEAD END: the target implies the conditional value part of the Oldenburger--Kolakoski frequency problem.

The precise implication, proved in `A186188Work.barrier` in salvage.lean, is:

    (forall n >= 1, A186188(n) is floor(log_2 n) or floor(log_2 n)+1)
      implies
    (forall real d, if A156077(n)/n tends to d, then d=1/2).

The latter is the frequency-value question in Shallit's Open Problem 12, a conditional form of Keane's half-density conjecture. This does NOT prove that the frequency exists, and no implication to existence is claimed.

Proof of the implication. Write f=A156077 and a=A186188. The first two Kolakoski letters imply 1<=f(n)<n for n>1, so every positive input reaches 1. If f(n)>1, minimality gives a(n)=1+a(f(n)). Consequently, whenever m=f^[k](n)>1, a(n)=k+a(m). The proposed target gives 2^a(x)<=2x and x<2^(a(x)+1). Combining these bounds at n and m gives

    2^k*m < 4*n,       n < 4*2^k*m.

For n>=2^(k+1), the target also ensures f^[k](n)>1. Thus each fixed iterate tends to infinity. If f(n)/n tends to d, induction and composition of limits give f^[k](n)/n -> d^k. Passing to limits in the displayed bounds yields 1/4 <= (2d)^k <= 4 for every k. If 2d<1 the powers tend to zero; if 2d>1 they are unbounded. Both are impossible, so d=1/2.

This argument has been checked by Lean. Its axiom report is exactly [propext, Classical.choice, Quot.sound]. No conjectural declaration is used: the target is an explicit hypothesis of the barrier theorem. The original definitions are included in salvage.lean so the partial results can be checked independently.

References for the barrier:
- Jeffrey Shallit, Open Problems in Automata Theory: An Idiosyncratic View, slide 38, Open Problem 12. https://cs.uwaterloo.ca/~shallit/Talks/bc4.pdf
- Abdallah Hammam, Some new Formulas for the Kolakoski Sequence A000002 (2016), introduction, explicitly separates existence of the limit from its value conditional on existence. https://pubs.sciepub.com/tjant/4/3/1/
- Elizabeth J. Kupin and Eric S. Rowland, Bounds on the frequency of 1 in the Kolakoski word, gives a nonzero error bound conditional on existence. https://arxiv.org/abs/0809.2776
- Alessandro Della Corte, Kolakoski sequence: links between recurrence, symmetry and limit density (2021), Theorem 23 supplies additional hypotheses beyond existence to derive the value 1/2. https://pisrt.org/psr-press/journals/odam/04-vol-4-2021-issue-1/kolakoski-sequence-links-between-recurrence-symmetry-and-limit-density/

Literature caution: the older PlanetMath entry and the survey Sequences close to periodic assert, without a derivation there, that existence already forces the value 1/2. This conflicts with the research treatments above. The formal implication proved here is unaffected by that conflict; the barrier classification concerns the conditional value question as posed in those research sources, not a claimed implication to the full existence-and-value conjecture.

Numerical work: exact run-length generation verifies the target for every n from 1 through 2,000,000. The first 40 letters and counts agree with direct Lean evaluation. This is numerical evidence, not a proof of the universal target. No counterexample was found.

A possible direct approach is the threshold sequence t_1=2, t_(r+1)=p(t_r), where p(j) is the position of the j-th 1. The required bounds are 2^(r-1)<=t_r<=2^r. The first terms are 2,4,7,14,28,55,112,223,447,890,1775,3546. No proof of the all-r bounds is supplied.

**Logged details.**

- 2026-12-09T09:35:01Z · released · 8m

**Lean files.** [`api.lean`](lean/unverified/api.lean), [`Salvage.lean`](lean/Salvage.lean), [`scratch.lean`](lean/scratch.lean)

## Lemma index

### [`api.lean`](lean/unverified/api.lean)

**unverified — fails.**

First error

> Unknown identifier `exists_nat_pow_gt`

No named theorems or lemmas found.

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A186188Work.kol_one` · line 41 · verified · axioms `propext`

```lean
A186188Work.kol_one : kol 1 = 1
```

- `A186188Work.kol_two` · line 42 · verified · axioms `propext`

```lean
A186188Work.kol_two : kol 2 = 2
```

- `A186188Work.count_one` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.count_one : A156077 1 = 1
```

- `A186188Work.count_zero` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.count_zero : A156077 0 = 0
```

- `A186188Work.count_mono` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.count_mono : Monotone A156077
```

- `A186188Work.count_pos` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.count_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ A156077 n
```

- `A186188Work.count_le` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.count_le (n : ℕ) : A156077 n ≤ n
```

- `A186188Work.count_lt` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.count_lt {n : ℕ} (hn : 1 < n) : A156077 n < n
```

- `A186188Work.exists_hit` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.exists_hit (n : ℕ) (hn : 1 ≤ n) : ∃ k, A156077^[k] n = 1
```

- `A186188Work.exists_positive_hit` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.exists_positive_hit (n : ℕ) (hn : 1 ≤ n) : ∃ k, 0 < k ∧ A156077^[k] n = 1
```

- `A186188Work.hit_spec` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.hit_spec (n : ℕ) (hn : 1 ≤ n) : 0 < A186188 n ∧ A156077^[A186188 n] n = 1
```

- `A186188Work.hit_le` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.hit_le {n k : ℕ} (hk : 0 < k) (hh : A156077^[k] n = 1) : A186188 n ≤ k
```

- `A186188Work.hit_one` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.hit_one : A186188 1 = 1
```

- `A186188Work.hit_count_one` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.hit_count_one {n : ℕ} (hf : A156077 n = 1) : A186188 n = 1
```

- `A186188Work.hit_recurrence` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.hit_recurrence {n : ℕ} (hf : 1 < A156077 n) : A186188 n = A186188 (A156077 n) + 1
```

- `A186188Work.iterate_le` · line 126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.iterate_le (k n : ℕ) : A156077^[k] n ≤ n
```

- `A186188Work.iterate_pos` · line 133 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.iterate_pos (k n : ℕ) (hn : 1 ≤ n) : 1 ≤ A156077^[k] n
```

- `A186188Work.hit_iterate` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.hit_iterate {k n : ℕ} (hm : 1 < A156077^[k] n) : A186188 n = k + A186188 (A156077^[k] n)
```

- `A186188Work.hit_pow_bounds` · line 153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.hit_pow_bounds (hc : A186188Work.Claim) {n : ℕ} (hn : 1 ≤ n) :
  2 ^ A186188 n ≤ 2 * n ∧ n < 2 ^ (A186188 n + 1)
```

- `A186188Work.iterate_distortion` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.iterate_distortion (hc : A186188Work.Claim) {k n : ℕ} (hm : 1 < A156077^[k] n) :
  2 ^ k * A156077^[k] n < 4 * n ∧ n < 4 * 2 ^ k * A156077^[k] n
```

- `A186188Work.iterate_gt_one` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.iterate_gt_one (hc : A186188Work.Claim) {k n : ℕ} (hn : 2 ^ (k + 1) ≤ n) : 1 < A156077^[k] n
```

- `A186188Work.iterate_tendsto` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.iterate_tendsto (hc : A186188Work.Claim) (k : ℕ) : Filter.Tendsto A156077^[k] Filter.atTop Filter.atTop
```

- `A186188Work.iterate_ratio_limit` · line 206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.iterate_ratio_limit (hc : A186188Work.Claim) {d : ℝ}
  (hd : Filter.Tendsto (fun n => ↑(A156077 n) / ↑n) Filter.atTop (nhds d)) (k : ℕ) :
  Filter.Tendsto (fun n => ↑(A156077^[k] n) / ↑n) Filter.atTop (nhds (d ^ k))
```

- `A186188Work.iterate_ratio_bounds` · line 225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.iterate_ratio_bounds (hc : A186188Work.Claim) (k : ℕ) :
  ∀ᶠ (n : ℕ) in Filter.atTop, 1 / 4 ≤ 2 ^ k * (↑(A156077^[k] n) / ↑n) ∧ 2 ^ k * (↑(A156077^[k] n) / ↑n) ≤ 4
```

- `A186188Work.claim_forces_frequency_value` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.claim_forces_frequency_value (hc : A186188Work.Claim) {d : ℝ}
  (hd : Filter.Tendsto (fun n => ↑(A156077 n) / ↑n) Filter.atTop (nhds d)) : d = 1 / 2
```

- `A186188Work.barrier` · line 267 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.barrier :
  (∀ (n : ℕ), 1 ≤ n → A186188 n = Nat.log 2 n ∨ A186188 n = Nat.log 2 n + 1) →
    ∀ (d : ℝ), Filter.Tendsto (fun n => ↑(A156077 n) / ↑n) Filter.atTop (nhds d) → d = 1 / 2
```

### [`scratch.lean`](lean/scratch.lean)

**verified.**

- `A186188Work.kol_one` · line 41 · verified · axioms `propext`

```lean
A186188Work.kol_one : kol 1 = 1
```

- `A186188Work.kol_two` · line 42 · verified · axioms `propext`

```lean
A186188Work.kol_two : kol 2 = 2
```

- `A186188Work.count_one` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.count_one : A156077 1 = 1
```

- `A186188Work.count_zero` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.count_zero : A156077 0 = 0
```

- `A186188Work.count_mono` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.count_mono : Monotone A156077
```

- `A186188Work.count_pos` · line 51 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.count_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ A156077 n
```

- `A186188Work.count_le` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.count_le (n : ℕ) : A156077 n ≤ n
```

- `A186188Work.count_lt` · line 60 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.count_lt {n : ℕ} (hn : 1 < n) : A156077 n < n
```

- `A186188Work.exists_hit` · line 73 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.exists_hit (n : ℕ) (hn : 1 ≤ n) : ∃ k, A156077^[k] n = 1
```

- `A186188Work.exists_positive_hit` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.exists_positive_hit (n : ℕ) (hn : 1 ≤ n) : ∃ k, 0 < k ∧ A156077^[k] n = 1
```

- `A186188Work.hit_spec` · line 87 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.hit_spec (n : ℕ) (hn : 1 ≤ n) : 0 < A186188 n ∧ A156077^[A186188 n] n = 1
```

- `A186188Work.hit_le` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.hit_le {n k : ℕ} (hk : 0 < k) (hh : A156077^[k] n = 1) : A186188 n ≤ k
```

- `A186188Work.hit_one` · line 94 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.hit_one : A186188 1 = 1
```

- `A186188Work.hit_count_one` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.hit_count_one {n : ℕ} (hf : A156077 n = 1) : A186188 n = 1
```

- `A186188Work.hit_recurrence` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.hit_recurrence {n : ℕ} (hf : 1 < A156077 n) : A186188 n = A186188 (A156077 n) + 1
```

- `A186188Work.iterate_le` · line 126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.iterate_le (k n : ℕ) : A156077^[k] n ≤ n
```

- `A186188Work.iterate_pos` · line 133 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.iterate_pos (k n : ℕ) (hn : 1 ≤ n) : 1 ≤ A156077^[k] n
```

- `A186188Work.hit_iterate` · line 140 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.hit_iterate {k n : ℕ} (hm : 1 < A156077^[k] n) : A186188 n = k + A186188 (A156077^[k] n)
```

- `A186188Work.hit_pow_bounds` · line 153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.hit_pow_bounds (hc : A186188Work.Claim) {n : ℕ} (hn : 1 ≤ n) :
  2 ^ A186188 n ≤ 2 * n ∧ n < 2 ^ (A186188 n + 1)
```

- `A186188Work.iterate_distortion` · line 165 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.iterate_distortion (hc : A186188Work.Claim) {k n : ℕ} (hm : 1 < A156077^[k] n) :
  2 ^ k * A156077^[k] n < 4 * n ∧ n < 4 * 2 ^ k * A156077^[k] n
```

- `A186188Work.iterate_gt_one` · line 180 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.iterate_gt_one (hc : A186188Work.Claim) {k n : ℕ} (hn : 2 ^ (k + 1) ≤ n) : 1 < A156077^[k] n
```

- `A186188Work.iterate_tendsto` · line 195 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.iterate_tendsto (hc : A186188Work.Claim) (k : ℕ) : Filter.Tendsto A156077^[k] Filter.atTop Filter.atTop
```

- `A186188Work.iterate_ratio_limit` · line 206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.iterate_ratio_limit (hc : A186188Work.Claim) {d : ℝ}
  (hd : Filter.Tendsto (fun n => ↑(A156077 n) / ↑n) Filter.atTop (nhds d)) (k : ℕ) :
  Filter.Tendsto (fun n => ↑(A156077^[k] n) / ↑n) Filter.atTop (nhds (d ^ k))
```

- `A186188Work.iterate_ratio_bounds` · line 225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.iterate_ratio_bounds (hc : A186188Work.Claim) (k : ℕ) :
  ∀ᶠ (n : ℕ) in Filter.atTop, 1 / 4 ≤ 2 ^ k * (↑(A156077^[k] n) / ↑n) ∧ 2 ^ k * (↑(A156077^[k] n) / ↑n) ≤ 4
```

- `A186188Work.claim_forces_frequency_value` · line 243 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A186188Work.claim_forces_frequency_value (hc : A186188Work.Claim) {d : ℝ}
  (hd : Filter.Tendsto (fun n => ↑(A156077 n) / ↑n) Filter.atTop (nhds d)) : d = 1 / 2
```

## Beaten and unfiled work

- [`oeis-a186188.lean`](unfiled/oeis-a186188.lean) · unfiled · Proof attempt for A186188: Least k such that A156077^(k)(n)=1 where a^(k)=a(a^(k-1)). · `type_of% @OMA.S_oeis_a186188.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
