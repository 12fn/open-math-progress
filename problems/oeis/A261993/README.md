# oeis-a261993

A261993: Number of distinct fractional parts of the numbers 1/(prime(j)-1)+...+1/(prime(k)-1) with 1 <= j <= k <= n, where the fractional p

[Left to Solve](https://lefttosolve.com/p/oeis-a261993) · [OEIS A261993](https://oeis.org/A261993)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-13T09:18:58Z
- Time spent · 6 min
- Outcome · released (known_barrier)

**Approach.** Encode each interval by a retained interval and an integer shift. The proposed cardinality makes the fractional part map injective on the retained intervals.

**Where it broke.** The lower bound requires injectivity on the retained intervals. The count implies Sun’s exact segment conjecture, the first assertion of Conjecture 4.2(i) for m = 1. For any 1 ≤ j ≤ k and 1 ≤ s ≤ t, equality of the sums of 1/(pᵢ−1) on [j,k] and [s,t] forces j = s and k = t. Choose n ≥ max(19,k,t). Equal sums force equal retained representatives by the count, then equal shifts by subtraction, hence identical intervals.

**Salvage.** `A261993.mem_dom`, `A261993.ico`, `A261993.card_dom`, `A261993.card_reps`, `A261993.term1`, `A261993.term18`, `A261993.sum25`, `A261993.sum55`, `A261993.sum1818`, `A261993.sum618`, `A261993.sum1k`, `A261993.two_mem`, `A261993.represent`, `A261993.image_eq`, `A261993.count_eq`, `A261993.upper_bound`, `A261993.count_iff`, `A261993.segments_injective`, `A261993.sun_segments_of_count`, `A261993.listed_sum`, `A261993.normal_rep`, `A261993.same_rep`, `A261993.classification_of_count`, `A261993.rep_normal`, `A261993.count_iff_classification`

**Closeness (self-estimate).** 15/100

**Dead-end summary.**

DEAD END: The count implies the exact segment conjecture of Zhi-Wei Sun,
[Conjecture 4.2(i), first assertion for m = 1](https://arxiv.org/pdf/1211.1588#page=21),
also posed separately as [MathOverflow 316456](https://mathoverflow.net/q/316456).
It asks whether the rational sums S(j,k) of 1/(pᵢ−1) for 1 ≤ j ≤ k are
pairwise distinct, including all sums starting at 1.

For n ≥ 19 retain (1,1) and all intervals starting at 2 or later except
(5,5), (18,18), (6,18). There are n(n−1)/2 − 2 retained intervals.
Every original sum is uniquely encoded by a retained interval and an
integer offset in the following sense. Use (2,k) and +1 for (1,k) with
k ≥ 2. For the three exceptions in the order above use (2,6), (2,5),
(2,17) with offset −1. Use the original interval and 0 otherwise.
The original sum equals the retained sum plus the offset, and the
interval can be recovered from this pair.

Thus the proposed count forces injectivity of fractional parts on the
retained set. Equal rational sums would have equal retained fractional
parts and hence the same retained interval. Subtracting its sum gives
equal offsets, so the original intervals coincide. Taking n at least
19 and both right endpoints settles Sun's exact segment problem.

In salvage.lean, A261993.sun_segments_of_count proves this implication.
A261993.count_iff_classification proves equivalence with the second
assertion of Conjecture 4.2(i) for m = 1. A261993.upper_bound holds
unconditionally. The remaining lower bound requires excluding every
further collision, including exact equality between disjoint intervals.

**Logged details.**

- 2026-12-13T09:18:58Z · released · 6m

**Lean files.** [`check.lean`](lean/unverified/check.lean), [`Salvage.lean`](lean/Salvage.lean), [`verify.lean`](lean/verify.lean)

## Lemma index

### [`check.lean`](lean/unverified/check.lean)

**unverified — fails.**

First error

> Unknown constant `Finset.sum_Icc_eq_sum_range`

No named theorems or lemmas found.

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A261993.mem_dom` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.mem_dom {m n j k : ℕ} : (j, k) ∈ A261993.dom m n ↔ m ≤ j ∧ j ≤ k ∧ k ≤ n
```

- `A261993.ico` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.ico (j k : ℕ) : Finset.Icc j k = Finset.Ico j (k + 1)
```

- `A261993.card_dom` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.card_dom (n : ℕ) (h : 18 < n) : (A261993.dom 2 n).card = n * (n - 1) / 2
```

- `A261993.card_reps` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.card_reps (n : ℕ) (h : 18 < n) : (A261993.reps n).card = n * (n - 1) / 2 - 2
```

- `A261993.term1` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.term1 : A261993.term 1 = 1
```

- `A261993.term18` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.term18 : A261993.term 18 = 1 / 60
```

- `A261993.sum25` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.sum25 : A261993.S (2, 5) = 61 / 60
```

- `A261993.sum55` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.sum55 : A261993.S (5, 5) = A261993.S (2, 6) - 1
```

- `A261993.sum1818` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.sum1818 : A261993.S (18, 18) = A261993.S (2, 5) - 1
```

- `A261993.sum618` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.sum618 : A261993.S (6, 18) = A261993.S (2, 17) - 1
```

- `A261993.sum1k` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.sum1k (k : ℕ) (hk : 2 ≤ k) : A261993.S (1, k) = A261993.S (2, k) + 1
```

- `A261993.two_mem` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.two_mem {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) : (2, k) ∈ A261993.reps n
```

- `A261993.represent` · line 137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.represent {n : ℕ} (hn : 18 < n) {p : A261993.Pair} (hp : p ∈ A261993.dom 1 n) :
  ∃ r ∈ A261993.reps n, ∃ b, A261993.S p = A261993.S r + ↑b ∧ A261993.recover r b = p
```

- `A261993.image_eq` · line 160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.image_eq {n : ℕ} (hn : 18 < n) :
  Finset.image A261993.F (A261993.dom 1 n) = Finset.image A261993.F (A261993.reps n)
```

- `A261993.count_eq` · line 174 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.count_eq {n : ℕ} (hn : 18 < n) : OMA.S_oeis_a261993.a n = (Finset.image A261993.F (A261993.reps n)).card
```

- `A261993.upper_bound` · line 178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.upper_bound {n : ℕ} (hn : 18 < n) : OMA.S_oeis_a261993.a n ≤ n * (n - 1) / 2 - 2
```

- `A261993.count_iff` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.count_iff {n : ℕ} (hn : 18 < n) :
  OMA.S_oeis_a261993.a n = n * (n - 1) / 2 - 2 ↔ Set.InjOn A261993.F ↑(A261993.reps n)
```

- `A261993.segments_injective` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.segments_injective {n : ℕ} (hn : 18 < n) (h : OMA.S_oeis_a261993.a n = n * (n - 1) / 2 - 2) :
  Set.InjOn A261993.S ↑(A261993.dom 1 n)
```

- `A261993.sun_segments_of_count` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.sun_segments_of_count (h : ∀ (n : ℕ), 18 < n → OMA.S_oeis_a261993.a n = n * (n - 1) / 2 - 2) {j k s t : ℕ}
  (hj : 1 ≤ j) (hjk : j ≤ k) (hs : 1 ≤ s) (hst : s ≤ t)
  (e :
    ∑ i ∈ Finset.Icc j k, 1 / (↑(OMA.S_oeis_a261993.prime i) - 1) =
      ∑ i ∈ Finset.Icc s t, 1 / (↑(OMA.S_oeis_a261993.prime i) - 1)) :
  j = s ∧ k = t
```

- `A261993.listed_sum` · line 227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.listed_sum {p q : A261993.Pair} (e : A261993.Listed p q) : A261993.S p = 1 + A261993.S q
```

- `A261993.normal_rep` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.normal_rep {n : ℕ} (hn : 18 < n) {p : A261993.Pair} (hp : A261993.Normal p) (hk : p.2 ≤ n) :
  ∃ r ∈ A261993.reps n, A261993.F r = A261993.F p ∧ (r = p ∨ A261993.Listed r p)
```

- `A261993.same_rep` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.same_rep {p q r : A261993.Pair} (hp : r = p ∨ A261993.Listed r p) (hq : r = q ∨ A261993.Listed r q)
  (hle : p.1 ≤ q.1) (hne : p ≠ q) : A261993.Listed p q
```

- `A261993.classification_of_count` · line 265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.classification_of_count (h : ∀ (n : ℕ), 18 < n → OMA.S_oeis_a261993.a n = n * (n - 1) / 2 - 2) :
  A261993.Classification
```

- `A261993.rep_normal` · line 277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.rep_normal {n : ℕ} {p : A261993.Pair} (hp : p ∈ A261993.reps n) : A261993.Normal p ∧ p ∉ A261993.exc
```

- `A261993.count_iff_classification` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.count_iff_classification :
  (∀ (n : ℕ), 18 < n → OMA.S_oeis_a261993.a n = n * (n - 1) / 2 - 2) ↔ A261993.Classification
```

### [`verify.lean`](lean/verify.lean)

**verified.**

- `A261993.mem_dom` · line 33 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.mem_dom {m n j k : ℕ} : (j, k) ∈ A261993.dom m n ↔ m ≤ j ∧ j ≤ k ∧ k ≤ n
```

- `A261993.ico` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.ico (j k : ℕ) : Finset.Icc j k = Finset.Ico j (k + 1)
```

- `A261993.card_dom` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.card_dom (n : ℕ) (h : 18 < n) : (A261993.dom 2 n).card = n * (n - 1) / 2
```

- `A261993.card_reps` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.card_reps (n : ℕ) (h : 18 < n) : (A261993.reps n).card = n * (n - 1) / 2 - 2
```

- `A261993.term1` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.term1 : A261993.term 1 = 1
```

- `A261993.term18` · line 83 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.term18 : A261993.term 18 = 1 / 60
```

- `A261993.sum25` · line 90 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.sum25 : A261993.S (2, 5) = 61 / 60
```

- `A261993.sum55` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.sum55 : A261993.S (5, 5) = A261993.S (2, 6) - 1
```

- `A261993.sum1818` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.sum1818 : A261993.S (18, 18) = A261993.S (2, 5) - 1
```

- `A261993.sum618` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.sum618 : A261993.S (6, 18) = A261993.S (2, 17) - 1
```

- `A261993.sum1k` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.sum1k (k : ℕ) (hk : 2 ≤ k) : A261993.S (1, k) = A261993.S (2, k) + 1
```

- `A261993.two_mem` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.two_mem {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) : (2, k) ∈ A261993.reps n
```

- `A261993.represent` · line 137 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.represent {n : ℕ} (hn : 18 < n) {p : A261993.Pair} (hp : p ∈ A261993.dom 1 n) :
  ∃ r ∈ A261993.reps n, ∃ b, A261993.S p = A261993.S r + ↑b ∧ A261993.recover r b = p
```

- `A261993.image_eq` · line 160 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.image_eq {n : ℕ} (hn : 18 < n) :
  Finset.image A261993.F (A261993.dom 1 n) = Finset.image A261993.F (A261993.reps n)
```

- `A261993.count_eq` · line 174 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.count_eq {n : ℕ} (hn : 18 < n) : OMA.S_oeis_a261993.a n = (Finset.image A261993.F (A261993.reps n)).card
```

- `A261993.upper_bound` · line 178 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.upper_bound {n : ℕ} (hn : 18 < n) : OMA.S_oeis_a261993.a n ≤ n * (n - 1) / 2 - 2
```

- `A261993.count_iff` · line 182 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.count_iff {n : ℕ} (hn : 18 < n) :
  OMA.S_oeis_a261993.a n = n * (n - 1) / 2 - 2 ↔ Set.InjOn A261993.F ↑(A261993.reps n)
```

- `A261993.segments_injective` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.segments_injective {n : ℕ} (hn : 18 < n) (h : OMA.S_oeis_a261993.a n = n * (n - 1) / 2 - 2) :
  Set.InjOn A261993.S ↑(A261993.dom 1 n)
```

- `A261993.sun_segments_of_count` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.sun_segments_of_count (h : ∀ (n : ℕ), 18 < n → OMA.S_oeis_a261993.a n = n * (n - 1) / 2 - 2) {j k s t : ℕ}
  (hj : 1 ≤ j) (hjk : j ≤ k) (hs : 1 ≤ s) (hst : s ≤ t)
  (e :
    ∑ i ∈ Finset.Icc j k, 1 / (↑(OMA.S_oeis_a261993.prime i) - 1) =
      ∑ i ∈ Finset.Icc s t, 1 / (↑(OMA.S_oeis_a261993.prime i) - 1)) :
  j = s ∧ k = t
```

- `A261993.listed_sum` · line 227 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.listed_sum {p q : A261993.Pair} (e : A261993.Listed p q) : A261993.S p = 1 + A261993.S q
```

- `A261993.normal_rep` · line 233 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.normal_rep {n : ℕ} (hn : 18 < n) {p : A261993.Pair} (hp : A261993.Normal p) (hk : p.2 ≤ n) :
  ∃ r ∈ A261993.reps n, A261993.F r = A261993.F p ∧ (r = p ∨ A261993.Listed r p)
```

- `A261993.same_rep` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.same_rep {p q r : A261993.Pair} (hp : r = p ∨ A261993.Listed r p) (hq : r = q ∨ A261993.Listed r q)
  (hle : p.1 ≤ q.1) (hne : p ≠ q) : A261993.Listed p q
```

- `A261993.classification_of_count` · line 265 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.classification_of_count (h : ∀ (n : ℕ), 18 < n → OMA.S_oeis_a261993.a n = n * (n - 1) / 2 - 2) :
  A261993.Classification
```

- `A261993.rep_normal` · line 277 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.rep_normal {n : ℕ} {p : A261993.Pair} (hp : p ∈ A261993.reps n) : A261993.Normal p ∧ p ∉ A261993.exc
```

- `A261993.count_iff_classification` · line 287 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A261993.count_iff_classification :
  (∀ (n : ℕ), 18 < n → OMA.S_oeis_a261993.a n = n * (n - 1) / 2 - 2) ↔ A261993.Classification
```

## Beaten and unfiled work

- [`oeis-a261993.lean`](unfiled/oeis-a261993.lean) · unfiled · Proof attempt for A261993: Number of distinct fractional parts of the numbers 1/(prime(j)-1)+...+1/(prime(k)-1) with 1 <= j <= k <= n, where the fractional p · `type_of% @OMA.S_oeis_a261993.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
