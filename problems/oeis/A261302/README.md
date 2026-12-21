# oeis-a261302

A261302: a(n+1) = abs(a(n) - gcd(a(n), 2n+1)), a(1) = 1.

[Left to Solve](https://lefttosolve.com/p/oeis-a261302) · [OEIS A261302](https://oeis.org/A261302)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T06:45:03Z
- Time spent · 145 min
- Outcome · released (gap)

**Approach.** Remove the absolute value at positive terms; set D=2*a(n)+2*n+1; accelerate unit-gcd stretches; describe each reset block by exact first-hit JumpChain states (x,C), D=3*x+C. Prove the first and second jump cases, bound any bad seed exponentially in the number of jumps, and certify a finite prefix with recursive Lucas certificates.

**Where it broke.** The remaining implication is: for all natural s,j,x,C, 1 <= s, a s = 0, JumpChain (2*s+1) j x C, 91 < j, and not Nat.Prime (3*x+C) imply Nat.minFac (3*x+C) <= x. Investigation.main_iff_jumps_over_91 proves this is equivalent to the exact target. No preservation argument for this implication through arbitrarily many nonunit jumps was obtained. The computed block ending at the 118th zero has 281 nonunit jumps, so assuming j <= 91 would be false.

**Salvage.** `Investigation.recurrence`, `Investigation.step`, `Investigation.restart`, `Investigation.gcd_odd`, `Investigation.parity`, `Investigation.zero_even`, `Investigation.zero_candidate_mod_four`, `Investigation.block_terminates`, `Investigation.zeros_unbounded`, `Investigation.remainder_bound`, `Investigation.zero_predecessor`, `Investigation.local_invariant_counterexample`, `Investigation.gcd_candidate`, `Investigation.prime_unit_step`, `Investigation.prime_stretch`, `Investigation.prime_stretch_zero`, `Investigation.unit_stretch`, `Investigation.small_remainder_zero`, `Investigation.main_iff_factor_bound`, `Investigation.unit_stretch_of_remainders`, `Investigation.prefix_step`, `Investigation.advance_stretch`, `Investigation.advance_once`, `Investigation.first_jump_prime`, `Investigation.first_jump_before_factor`, `Investigation.first_jump_positive`, `Investigation.first_jump_factor_bound`, `Investigation.square_bound_not_inductive`, `CertifiedPrefix.verified_prefix`, `CertifiedPrefix.final_zero`, `Investigation.first_jump_bound_after_zero`, `Investigation.first_hit_before_factor`, `Investigation.first_hit_offset_lt_gcd`, `Investigation.positive_second_jump_small_if_bad`, `Investigation.full_second_jump_small`, `Investigation.first_jump_geometry`, `Investigation.factor_bound_of_prefix`, `Investigation.safe_jump_from_first_geometry`, `Investigation.geometry_after_first_jump`, `SmallPrefix.verified_prefix`, `SmallPrefix.final_zero`, `Investigation.prefix_4000`, `Investigation.second_jump_bound_after_zero`, `Investigation.jump_chain_basic`, `Investigation.jump_size_bound`, `Investigation.jump_chain_C_bound`, `Investigation.jump_chain_bad_seed_bound`, `Investigation.jump_chain_follows_sequence`, `Investigation.jump_chain_safe_of_prefix`, `Investigation.gcd_complement`, `Investigation.hypothetical_composite_family`, `Investigation.phase_decomposition`, `Investigation.main_iff_jump_chains`, `Investigation.advance_unit_stretch`, `Investigation.unit_tail_stretch`, `Investigation.zeros_of_unit_tail`, `Investigation.positive_jumps_unbounded`, `Investigation.jump_chain_safe_80`, `Investigation.main_iff_long_jump_chains`, `CertifiedContinuation.verified_prefix`, `CertifiedContinuation.final_zero`, `Investigation.verified_jump_chain_bound`, `Investigation.main_iff_remaining_jump_chains`, `Investigation.chain_lower_neighbor_composite`, `Investigation.candidate_lower_neighbor_composite`, `Investigation.zero_lower_neighbor_composite`, `Investigation.jump_coprime_candidate`, `Investigation.consecutive_jump_gcds_coprime`, `Investigation.jump_chain_bad_seed_bound_sharp`, `Investigation.jump_chain_safe_of_prefix_sharp`, `Investigation.jump_chain_safe_88`, `Investigation.main_iff_jumps_over_88`, `Investigation.stronger_hypothetical_composite_family`, `CertifiedExtension.verified_prefix`, `CertifiedExtension.final_zero`, `Investigation.verified_jump_chain_bound_89`, `Investigation.main_iff_remaining_jump_chains_89`, `Investigation.jump_chain_safe_91`, `Investigation.main_iff_jumps_over_91`

**Closeness (self-estimate).** The exact theorem is unproved. CertifiedExtension.verified_prefix proves it for every n from 1 through 1534537126114113442447973454946948329686334800683193115284, the 120th zero. Investigation.jump_chain_safe_91 establishes the least-factor bound for the first 91 nonunit jumps after every actual reset, without bounding the reset index. Neither result covers arbitrary later jumps. No actual-sequence counterexample was found.

**Recorded Lean result.** No elaboration error remains in the checked component proofs. The unresolved item is a mathematical proof of the universally quantified long-jump implication, not a tactic error. All audited component declarations use only propext, Classical.choice and Quot.sound.

**Dead-end summary.**

DEAD END: The prime-at-zero theorem remains unproved; the gap is the least-factor bound after arbitrarily many nonunit gcd jumps.

For positive terms, put D=2a(n)+2n+1. A unit gcd keeps D constant. In reset coordinates (x,C), D=3x+C, a first-hit jump with offset d and gcd g sends (x,C) to (x-d-g,C+3d+g+2). The exact phase decomposition proves that the target is equivalent to

    JumpChain (2s+1) j x C, a(s)=0, s>=1, composite(3x+C)
      => minFac(3x+C)<=x.

The first two jump cases are proved. A bad state with seed p>10000 forces p<=128*4^j. Recursive Lucas certificates and exact stretch lemmas prove every zero candidate prime through

    n = 1534537126114113442447973454946948329686334800683193115284,
    2n+1 = 3069074252228226884895946909893896659372669601366386230569.

This is the 120th zero. Combining the finite prefix with the seed bound proves the invariant for j<=91 after every reset. `Investigation.main_iff_jumps_over_91` leaves precisely the displayed implication for j>91. A computed block contains 281 nonunit jumps, so a uniform 91-jump assumption is unavailable.

Additional proved results include unbounded zeros, unbounded positive nonunit jumps, parity, the first-jump primality and positivity lemmas, compositeness of D-2 for n>=3, and coprimality of consecutive nonunit gcds. They do not close the gap. The hypothetical trajectory starting at n=11373+14490t with value 7613+9660t has gcds 23,3,1,1,7585+9660t and ends at the composite 22757+28980t=7*(3251+4140t). It satisfies the strengthened local conditions, including a composite lower neighbor throughout. It is not a counterexample to the actual sequence.

The universal average-jump estimate also fails for prime reset seeds 1100213 and 4551973. Direct smaller-seed confluence fails at prime seed 857: its reduced seed 837 terminates at 2417, whereas seed 857 terminates at 2381; the lower neighbor 855 is composite. Thus neither estimate nor confluence can be inserted as an induction step.

The checked component proofs use only `propext`, `Classical.choice`, and `Quot.sound`. Their declarations are collected in `salvage.lean`. No counterexample to the exact target and no implication to a separate standard open problem was established.

All 79 named salvage results passed the axiom audit, and the constituent Lean files compiled successfully. A repeat check of the final self-contained concatenation was not completed; the component checks are recorded in `salvage-validation.json`.

**Logged details.**

- 2026-12-09T06:45:03Z · released · 145m

**Lean files.** [`Advanced.lean`](lean/unverified/Advanced.lean), [`AllAxioms.lean`](lean/unverified/AllAxioms.lean), [`CertTest.lean`](lean/unverified/CertTest.lean), [`CertifiedPrefix.lean`](lean/CertifiedPrefix.lean), [`CertifiedPrefix109.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A261302/lean/unverified/CertifiedPrefix109.lean), [`CertifiedPrefix8.lean`](lean/CertifiedPrefix8.lean), [`CertifiedPrefix80.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A261302/lean/unverified/CertifiedPrefix80.lean), [`Check.lean`](lean/unverified/Check.lean), [`Continuation117.lean`](lean/unverified/Continuation117.lean), [`CoprimeJumps.lean`](lean/unverified/CoprimeJumps.lean), [`DirectTest.lean`](lean/DirectTest.lean), [`Extension120.lean`](lean/unverified/Extension120.lean), [`Final91.lean`](lean/unverified/Final91.lean), [`FinalTail.lean`](lean/unverified/FinalTail.lean), [`Neighbor.lean`](lean/unverified/Neighbor.lean), [`Scratch.lean`](lean/Scratch.lean), [`Sharp.lean`](lean/unverified/Sharp.lean), [`StrongerCounterexample.lean`](lean/unverified/StrongerCounterexample.lean), [`Tail117.lean`](lean/unverified/Tail117.lean), [`Salvage.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A261302/lean/unverified/Salvage.lean)

## Lemma index

### [`Advanced.lean`](lean/unverified/Advanced.lean)

**unverified (not standalone, imports `CertifiedPrefix109.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'CertifiedPrefix109'

- `first_jump_bound_after_zero` · line 4 · unverified · axioms unavailable

```lean
theorem first_jump_bound_after_zero (s d : ℕ) (hs : 1 ≤ s) (hz : a s = 0)
    (hd : d < 2*s+1)
    (hprev : ∀ j < d, Nat.gcd (2*s+1-j) (3*(2*s+1)+2) = 1)
    (hg : 1 < Nat.gcd (2*s+1-d) (3*(2*s+1)+2)) :
    ¬ (2*a (s+1+d+1)+2*(s+1+d+1)+1).Prime →
    (2*a (s+1+d+1)+2*(s+1+d+1)+1).minFac ≤ a (s+1+d+1)
```

- `first_hit_before_factor` · line 33 · unverified · axioms unavailable

```lean
theorem first_hit_before_factor (x D d q : ℕ) (hq : q.Prime)
    (hqD : q ∣ D) (hprev : ∀ j < d, Nat.gcd (x-j) D = 1) :
    d ≤ x % q
```

- `first_hit_offset_lt_gcd` · line 46 · unverified · axioms unavailable

```lean
theorem first_hit_offset_lt_gcd (x D d : ℕ)
    (hprev : ∀ j < d, Nat.gcd (x-j) D = 1)
    (hg : 1 < Nat.gcd (x-d) D) : d < Nat.gcd (x-d) D
```

- `positive_second_jump_small_if_bad` · line 58 · unverified · axioms unavailable

```lean
theorem positive_second_jump_small_if_bad (x C d : ℕ)
    (hC : C ≤ 3*x+2) (hCpos : 0 < C) (hd : d < x)
    (hprev : ∀ j < d, Nat.gcd (x-j) (3*x+C) = 1)
    (hg : 1 < Nat.gcd (x-d) (3*x+C))
    (ha : 0 < x-d-Nat.gcd (x-d) (3*x+C))
    (hc : ¬ (3*(x-d-Nat.gcd (x-d) (3*x+C))+C+3*d+
      Nat.gcd (x-d) (3*x+C)+2).Prime)
    (hb : x-d-Nat.gcd (x-d) (3*x+C) <
      (3*(x-d-Nat.gcd (x-d) (3*x+C))+C+3*d+
      Nat.gcd (x-d) (3*x+C)+2).minFac) : x < 42
```

- `full_second_jump_small` · line 84 · unverified · axioms unavailable

```lean
theorem full_second_jump_small (x h t d : ℕ)
    (hh : 0 < h) (hhx : h ∣ x) (ht : t ≤ 3)
    (hd : d < x)
    (hprev : ∀ j < d, Nat.gcd (x-j) (3*x+t*h+2) = 1)
    (hg : 1 < Nat.gcd (x-d) (3*x+t*h+2))
    (hz : x-d = Nat.gcd (x-d) (3*x+t*h+2)) : x ≤ 536
```

- `first_jump_geometry` · line 120 · unverified · axioms unavailable

```lean
theorem first_jump_geometry (p d : ℕ) (hp : Odd p) (hd : d < p)
    (hprev : ∀ j < d, Nat.gcd (p-j) (3*p+2) = 1)
    (hg : 1 < Nat.gcd (p-d) (3*p+2)) :
    let h
```

- `factor_bound_of_prefix` · line 147 · unverified · axioms unavailable

```lean
theorem factor_bound_of_prefix (n N : ℕ) (hn : 1 ≤ n)
    (hN : n+a n ≤ N) (hprefix : Prefix N) :
    ¬ (2*a n+2*n+1).Prime → (2*a n+2*n+1).minFac ≤ a n
```

- `safe_jump_from_first_geometry` · line 157 · unverified · axioms unavailable

```lean
theorem safe_jump_from_first_geometry (n h t d : ℕ) (hn : 1 ≤ n)
    (hh : 0 < h) (hhx : h ∣ a n) (ht : t ≤ 3)
    (hC : 2*n+1 = a n+t*h+2) (hsize : n+a n ≤ 6*a n+3)
    (hd : d < a n)
    (hprev : ∀ j < d, Nat.gcd (a n-j) (2*a n+2*n+1) = 1)
    (hg : 1 < Nat.gcd (a n-d) (2*a n+2*n+1))
    (hsmall : Prefix 4000) :
    ¬ (2*a (n+d+1)+2*(n+d+1)+1).Prime →
      (2*a (n+d+1)+2*(n+d+1)+1).minFac ≤ a (n+d+1)
```

- `geometry_after_first_jump` · line 211 · unverified · axioms unavailable

```lean
theorem geometry_after_first_jump (s d : ℕ) (hs : 1 ≤ s) (hz : a s = 0)
    (hd : d < 2*s+1)
    (hprev : ∀ j < d, Nat.gcd (2*s+1-j) (3*(2*s+1)+2) = 1)
    (hg : 1 < Nat.gcd (2*s+1-d) (3*(2*s+1)+2)) :
    ∃ h t : ℕ, 0 < h ∧ h ∣ a (s+d+2) ∧ t ≤ 3 ∧
      2*(s+d+2)+1 = a (s+d+2)+t*h+2 ∧
      s+d+2+a (s+d+2) ≤ 6*a (s+d+2)+3
```

- `prime_2` · line 260 · unverified · axioms unavailable

```lean
theorem prime_2 : Nat.Prime 2
```

- `prime_3` · line 262 · unverified · axioms unavailable

```lean
theorem prime_3 : Nat.Prime 3
```

- `prime_5` · line 264 · unverified · axioms unavailable

```lean
theorem prime_5 : Nat.Prime 5
```

- `prime_7` · line 266 · unverified · axioms unavailable

```lean
theorem prime_7 : Nat.Prime 7
```

- `prime_11` · line 268 · unverified · axioms unavailable

```lean
theorem prime_11 : Nat.Prime 11
```

- `prime_13` · line 270 · unverified · axioms unavailable

```lean
theorem prime_13 : Nat.Prime 13
```

- `prime_17` · line 272 · unverified · axioms unavailable

```lean
theorem prime_17 : Nat.Prime 17
```

- `prime_19` · line 274 · unverified · axioms unavailable

```lean
theorem prime_19 : Nat.Prime 19
```

- `prime_23` · line 276 · unverified · axioms unavailable

```lean
theorem prime_23 : Nat.Prime 23
```

- `prime_37` · line 278 · unverified · axioms unavailable

```lean
theorem prime_37 : Nat.Prime 37
```

- `prime_47` · line 280 · unverified · axioms unavailable

```lean
theorem prime_47 : Nat.Prime 47
```

- `prime_53` · line 282 · unverified · axioms unavailable

```lean
theorem prime_53 : Nat.Prime 53
```

- `prime_61` · line 284 · unverified · axioms unavailable

```lean
theorem prime_61 : Nat.Prime 61
```

- `prime_71` · line 286 · unverified · axioms unavailable

```lean
theorem prime_71 : Nat.Prime 71
```

- `prime_73` · line 288 · unverified · axioms unavailable

```lean
theorem prime_73 : Nat.Prime 73
```

- `prime_89` · line 290 · unverified · axioms unavailable

```lean
theorem prime_89 : Nat.Prime 89
```

- `prime_101` · line 292 · unverified · axioms unavailable

```lean
theorem prime_101 : Nat.Prime 101
```

- `prime_149` · line 310 · unverified · axioms unavailable

```lean
theorem prime_149 : Nat.Prime 149
```

- `prime_179` · line 328 · unverified · axioms unavailable

```lean
theorem prime_179 : Nat.Prime 179
```

- `prime_251` · line 346 · unverified · axioms unavailable

```lean
theorem prime_251 : Nat.Prime 251
```

- `prime_281` · line 364 · unverified · axioms unavailable

```lean
theorem prime_281 : Nat.Prime 281
```

- `prime_449` · line 386 · unverified · axioms unavailable

```lean
theorem prime_449 : Nat.Prime 449
```

- `prime_563` · line 404 · unverified · axioms unavailable

```lean
theorem prime_563 : Nat.Prime 563
```

- `prime_1289` · line 422 · unverified · axioms unavailable

```lean
theorem prime_1289 : Nat.Prime 1289
```

- `prime_3761` · line 444 · unverified · axioms unavailable

```lean
theorem prime_3761 : Nat.Prime 3761
```

- `prime_11261` · line 466 · unverified · axioms unavailable

```lean
theorem prime_11261 : Nat.Prime 11261
```

- `state_0` · line 488 · unverified · axioms unavailable

```lean
theorem state_0 : a 1 = 1 ∧ Prefix 1
```

- `state_1` · line 495 · unverified · axioms unavailable

```lean
theorem state_1 : a 2 = 0 ∧ Prefix 2
```

- `state_2` · line 505 · unverified · axioms unavailable

```lean
theorem state_2 : a 3 = 5 ∧ Prefix 3
```

- `state_3` · line 509 · unverified · axioms unavailable

```lean
theorem state_3 : a 8 = 0 ∧ Prefix 8
```

- `state_4` · line 519 · unverified · axioms unavailable

```lean
theorem state_4 : a 9 = 17 ∧ Prefix 9
```

45 more declarations are in [`Advanced.lean`](lean/unverified/Advanced.lean).

### [`AllAxioms.lean`](lean/unverified/AllAxioms.lean)

**unverified (not standalone, imports `Final91.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Final91'

No named theorems or lemmas found.

### [`CertTest.lean`](lean/unverified/CertTest.lean)

**unverified — fails.**

First error

> unsolved goals
> case hd.inl
> he : 101 - 1 = 2 ^ 2 * 5 ^ 2
> hq : Nat.Prime 2
> hd : 2 ∣ 2 ^ 2
> ⊢ 100 ≠ 1

No named theorems or lemmas found.

### [`CertifiedPrefix.lean`](lean/CertifiedPrefix.lean)

**verified.**

- `Investigation.recurrence` · line 34 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.recurrence (n : ℕ) (hn : 1 ≤ n) : a (n + 1) = (↑(a n) - ↑((a n).gcd (2 * n + 1))).natAbs
```

- `Investigation.step` · line 40 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.step (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n) : a (n + 1) = a n - (a n).gcd (2 * n + 1)
```

- `Investigation.restart` · line 45 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.restart (n : ℕ) (hn : 1 ≤ n) (ha : a n = 0) : a (n + 1) = 2 * n + 1
```

- `Investigation.gcd_odd` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.gcd_odd (n : ℕ) : Odd ((a n).gcd (2 * n + 1))
```

- `Investigation.parity` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.parity (n : ℕ) : a n % 2 = n % 2
```

- `Investigation.zero_even` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.zero_even (n : ℕ) (hz : a n = 0) : n % 2 = 0
```

- `Investigation.zero_candidate_mod_four` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.zero_candidate_mod_four (n : ℕ) (hz : a n = 0) : (2 * n + 1) % 4 = 1
```

- `Investigation.block_terminates` · line 78 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.block_terminates (k n : ℕ) (hn : 1 ≤ n) (hk : a n ≤ k) : ∃ t, n ≤ t ∧ t ≤ n + k ∧ a t = 0
```

- `Investigation.zeros_unbounded` · line 91 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.zeros_unbounded (N : ℕ) : ∃ n, N < n ∧ a n = 0
```

- `Investigation.remainder_bound` · line 95 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.remainder_bound (n : ℕ) (hn : 1 ≤ n) : a n ≤ 2 * n - 1
```

- `Investigation.zero_predecessor` · line 108 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.zero_predecessor (n : ℕ) (hn : 1 ≤ n) (hz : a (n + 1) = 0) : 0 < a n ∧ a n ∣ 2 * n + 1
```

- `Investigation.local_invariant_counterexample` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.local_invariant_counterexample :
  have n := 28;
  have x := 6;
  have g := x.gcd (2 * n + 1);
  have y := x - g;
  x % 2 = n % 2 ∧
    x ≤ 2 * n - 1 ∧
      1 < g ∧
        0 < y ∧
          (2 * x + 2 * n + 1).minFac ≤ x ∧ ¬Nat.Prime (2 * y + 2 * (n + 1) + 1) ∧ y < (2 * y + 2 * (n + 1) + 1).minFac
```

- `Investigation.gcd_candidate` · line 129 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.gcd_candidate (x n : ℕ) : x.gcd (2 * x + 2 * n + 1) = x.gcd (2 * n + 1)
```

- `Investigation.prime_unit_step` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.prime_unit_step (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n) (hp : Nat.Prime (2 * a n + 2 * n + 1)) :
  a (n + 1) = a n - 1
```

- `Investigation.prime_stretch` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.prime_stretch (n k : ℕ) (hn : 1 ≤ n) (hp : Nat.Prime (2 * a n + 2 * n + 1)) (hk : k ≤ a n) :
  a (n + k) = a n - k
```

- `Investigation.prime_stretch_zero` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.prime_stretch_zero (n : ℕ) (hn : 1 ≤ n) (hp : Nat.Prime (2 * a n + 2 * n + 1)) :
  a (n + a n) = 0 ∧ Nat.Prime (2 * (n + a n) + 1)
```

- `Investigation.unit_stretch` · line 164 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.unit_stretch (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ a n)
  (hu : ∀ j < k, (OMA.S_oeis_a261302.a n - j).gcd (2 * OMA.S_oeis_a261302.a n + 2 * n + 1) = 1) : a (n + k) = a n - k
```

- `Investigation.small_remainder_zero` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.small_remainder_zero (n : ℕ) (hn : 1 ≤ n) (hm : a n < (2 * a n + 2 * n + 1).minFac) : a (n + a n) = 0
```

- `Investigation.main_iff_factor_bound` · line 185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.main_iff_factor_bound :
  (∀ (n : ℕ), 1 ≤ n → OMA.S_oeis_a261302.a n = 0 → Nat.Prime (2 * n + 1)) ↔
    ∀ (n : ℕ),
      1 ≤ n →
        ¬Nat.Prime (2 * OMA.S_oeis_a261302.a n + 2 * n + 1) →
          (2 * OMA.S_oeis_a261302.a n + 2 * n + 1).minFac ≤ OMA.S_oeis_a261302.a n
```

- `Investigation.unit_stretch_of_remainders` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.unit_stretch_of_remainders (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ a n)
  (hm : ∀ (q : ℕ), Nat.Prime q → q ∣ 2 * OMA.S_oeis_a261302.a n + 2 * n + 1 → k ≤ OMA.S_oeis_a261302.a n % q) (j : ℕ) :
  j ≤ k → OMA.S_oeis_a261302.a (n + j) = OMA.S_oeis_a261302.a n - j
```

- `Investigation.prefix_step` · line 223 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.prefix_step (n : ℕ) (h : Investigation.Prefix n) (hs : a (n + 1) = 0 → Nat.Prime (2 * (n + 1) + 1)) :
  Investigation.Prefix (n + 1)
```

- `Investigation.advance_stretch` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.advance_stretch (n x k : ℕ) (hn : 1 ≤ n) (ha : a n = x) (hprefix : Investigation.Prefix n) (hk : k ≤ x)
  (hm : ∀ (q : ℕ), Nat.Prime q → q ∣ 2 * x + 2 * n + 1 → k ≤ x % q) (hp : x = k → Nat.Prime (2 * x + 2 * n + 1)) :
  a (n + k) = x - k ∧ Investigation.Prefix (n + k)
```

- `Investigation.advance_once` · line 249 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.advance_once (n x y : ℕ) (hn : 1 ≤ n) (ha : a n = x) (hprefix : Investigation.Prefix n)
  (hy : (↑x - ↑(x.gcd (2 * n + 1))).natAbs = y) (hp : y = 0 → Nat.Prime (2 * (n + 1) + 1)) :
  a (n + 1) = y ∧ Investigation.Prefix (n + 1)
```

- `CertifiedPrefix.prime_2` · line 264 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CertifiedPrefix.prime_2 : Nat.Prime 2
```

- `CertifiedPrefix.prime_3` · line 266 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CertifiedPrefix.prime_3 : Nat.Prime 3
```

- `CertifiedPrefix.prime_5` · line 268 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CertifiedPrefix.prime_5 : Nat.Prime 5
```

- `CertifiedPrefix.prime_7` · line 270 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CertifiedPrefix.prime_7 : Nat.Prime 7
```

- `CertifiedPrefix.prime_11` · line 272 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CertifiedPrefix.prime_11 : Nat.Prime 11
```

- `CertifiedPrefix.prime_13` · line 274 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CertifiedPrefix.prime_13 : Nat.Prime 13
```

- `CertifiedPrefix.prime_17` · line 276 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CertifiedPrefix.prime_17 : Nat.Prime 17
```

- `CertifiedPrefix.prime_19` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CertifiedPrefix.prime_19 : Nat.Prime 19
```

- `CertifiedPrefix.prime_23` · line 280 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CertifiedPrefix.prime_23 : Nat.Prime 23
```

- `CertifiedPrefix.prime_29` · line 282 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CertifiedPrefix.prime_29 : Nat.Prime 29
```

- `CertifiedPrefix.prime_31` · line 284 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CertifiedPrefix.prime_31 : Nat.Prime 31
```

- `CertifiedPrefix.prime_37` · line 286 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CertifiedPrefix.prime_37 : Nat.Prime 37
```

- `CertifiedPrefix.prime_41` · line 288 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CertifiedPrefix.prime_41 : Nat.Prime 41
```

- `CertifiedPrefix.prime_43` · line 290 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CertifiedPrefix.prime_43 : Nat.Prime 43
```

- `CertifiedPrefix.prime_47` · line 292 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CertifiedPrefix.prime_47 : Nat.Prime 47
```

- `CertifiedPrefix.prime_53` · line 294 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CertifiedPrefix.prime_53 : Nat.Prime 53
```

- `CertifiedPrefix.prime_59` · line 296 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CertifiedPrefix.prime_59 : Nat.Prime 59
```

576 more declarations are in [`CertifiedPrefix.lean`](lean/CertifiedPrefix.lean).

### [`CertifiedPrefix109.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A261302/lean/unverified/CertifiedPrefix109.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `recurrence` · line 34 · unverified · axioms unavailable

```lean
theorem recurrence (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (2*n+1) : ℤ))
```

- `step` · line 40 · unverified · axioms unavailable

```lean
theorem step (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n) :
    a (n+1) = a n - Nat.gcd (a n) (2*n+1)
```

- `restart` · line 45 · unverified · axioms unavailable

```lean
theorem restart (n : ℕ) (hn : 1 ≤ n) (ha : a n = 0) :
    a (n+1) = 2*n+1
```

- `gcd_odd` · line 50 · unverified · axioms unavailable

```lean
theorem gcd_odd (n : ℕ) : Odd (Nat.gcd (a n) (2*n+1))
```

- `parity` · line 53 · unverified · axioms unavailable

```lean
theorem parity (n : ℕ) : a n % 2 = n % 2
```

- `zero_even` · line 68 · unverified · axioms unavailable

```lean
theorem zero_even (n : ℕ) (hz : a n = 0) : n % 2 = 0
```

- `zero_candidate_mod_four` · line 72 · unverified · axioms unavailable

```lean
theorem zero_candidate_mod_four (n : ℕ) (hz : a n = 0) :
    (2*n+1) % 4 = 1
```

- `block_terminates` · line 78 · unverified · axioms unavailable

```lean
theorem block_terminates (k n : ℕ) (hn : 1 ≤ n) (hk : a n ≤ k) :
    ∃ t : ℕ, n ≤ t ∧ t ≤ n + k ∧ a t = 0
```

- `zeros_unbounded` · line 91 · unverified · axioms unavailable

```lean
theorem zeros_unbounded (N : ℕ) : ∃ n, N < n ∧ a n = 0
```

- `remainder_bound` · line 95 · unverified · axioms unavailable

```lean
theorem remainder_bound (n : ℕ) (hn : 1 ≤ n) : a n ≤ 2*n-1
```

- `zero_predecessor` · line 108 · unverified · axioms unavailable

```lean
theorem zero_predecessor (n : ℕ) (hn : 1 ≤ n) (hz : a (n+1) = 0) :
    0 < a n ∧ a n ∣ 2*n+1
```

- `local_invariant_counterexample` · line 119 · unverified · axioms unavailable

```lean
theorem local_invariant_counterexample :
    let n
```

- `gcd_candidate` · line 129 · unverified · axioms unavailable

```lean
theorem gcd_candidate (x n : ℕ) :
    Nat.gcd x (2*x+2*n+1) = Nat.gcd x (2*n+1)
```

- `prime_unit_step` · line 134 · unverified · axioms unavailable

```lean
theorem prime_unit_step (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n)
    (hp : (2*a n+2*n+1).Prime) :
    a (n+1) = a n-1
```

- `prime_stretch` · line 144 · unverified · axioms unavailable

```lean
theorem prime_stretch (n k : ℕ) (hn : 1 ≤ n)
    (hp : (2*a n+2*n+1).Prime) (hk : k ≤ a n) :
    a (n+k) = a n-k
```

- `prime_stretch_zero` · line 157 · unverified · axioms unavailable

```lean
theorem prime_stretch_zero (n : ℕ) (hn : 1 ≤ n)
    (hp : (2*a n+2*n+1).Prime) :
    a (n+a n) = 0 ∧ (2*(n+a n)+1).Prime
```

- `unit_stretch` · line 164 · unverified · axioms unavailable

```lean
theorem unit_stretch (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ a n)
    (hu : ∀ j < k, Nat.gcd (a n-j) (2*a n+2*n+1) = 1) :
    a (n+k) = a n-k
```

- `small_remainder_zero` · line 179 · unverified · axioms unavailable

```lean
theorem small_remainder_zero (n : ℕ) (hn : 1 ≤ n)
    (hm : a n < (2*a n+2*n+1).minFac) : a (n+a n) = 0
```

- `main_iff_factor_bound` · line 185 · unverified · axioms unavailable

```lean
theorem main_iff_factor_bound :
    (∀ n : ℕ, 1 ≤ n → a n = 0 → (2*n+1).Prime) ↔
    (∀ n : ℕ, 1 ≤ n → ¬ (2*a n+2*n+1).Prime →
      (2*a n+2*n+1).minFac ≤ a n)
```

- `unit_stretch_of_remainders` · line 203 · unverified · axioms unavailable

```lean
theorem unit_stretch_of_remainders (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ a n)
    (hm : ∀ q : ℕ, q.Prime → q ∣ 2*a n+2*n+1 → k ≤ a n % q) :
    ∀ j ≤ k, a (n+j) = a n-j
```

- `prefix_step` · line 223 · unverified · axioms unavailable

```lean
theorem prefix_step (n : ℕ) (h : Prefix n)
    (hs : a (n+1) = 0 → (2*(n+1)+1).Prime) : Prefix (n+1)
```

- `advance_stretch` · line 230 · unverified · axioms unavailable

```lean
theorem advance_stretch (n x k : ℕ) (hn : 1 ≤ n) (ha : a n = x)
    (hprefix : Prefix n) (hk : k ≤ x)
    (hm : ∀ q : ℕ, q.Prime → q ∣ 2*x+2*n+1 → k ≤ x % q)
    (hp : x = k → (2*x+2*n+1).Prime) :
    a (n+k) = x-k ∧ Prefix (n+k)
```

- `advance_once` · line 249 · unverified · axioms unavailable

```lean
theorem advance_once (n x y : ℕ) (hn : 1 ≤ n) (ha : a n = x)
    (hprefix : Prefix n)
    (hy : Int.natAbs ((x : ℤ)-(Nat.gcd x (2*n+1) : ℤ)) = y)
    (hp : y = 0 → (2*(n+1)+1).Prime) :
    a (n+1) = y ∧ Prefix (n+1)
```

- `first_jump_prime` · line 257 · unverified · axioms unavailable

```lean
theorem first_jump_prime (p d : ℕ) (hp : Odd p) (hd : d ≤ p)
    (hprev : ∀ j < d, Nat.gcd (p-j) (3*p+2) = 1)
    (hg : 1 < Nat.gcd (p-d) (3*p+2)) : (Nat.gcd (p-d) (3*p+2)).Prime
```

- `first_jump_before_factor` · line 296 · unverified · axioms unavailable

```lean
theorem first_jump_before_factor (p d q : ℕ) (hq : q.Prime)
    (hqD : q ∣ 3*p+2) (hprev : ∀ j < d, Nat.gcd (p-j) (3*p+2) = 1) :
    d ≤ p % q
```

- `first_jump_positive` · line 309 · unverified · axioms unavailable

```lean
theorem first_jump_positive (p d : ℕ) (hp : Odd p) (hd : d < p)
    (hprev : ∀ j < d, Nat.gcd (p-j) (3*p+2) = 1)
    (hg : 1 < Nat.gcd (p-d) (3*p+2)) :
    0 < p-d-Nat.gcd (p-d) (3*p+2)
```

- `first_jump_factor_bound` · line 349 · unverified · axioms unavailable

```lean
theorem first_jump_factor_bound (p d : ℕ) (hp : Odd p) (hd : d < p)
    (hprev : ∀ j < d, Nat.gcd (p-j) (3*p+2) = 1)
    (hg : 1 < Nat.gcd (p-d) (3*p+2)) :
    let g
```

- `square_bound_not_inductive` · line 399 · unverified · axioms unavailable

```lean
theorem square_bound_not_inductive :
    let n
```

- `prime_2` · line 416 · unverified · axioms unavailable

```lean
theorem prime_2 : Nat.Prime 2
```

- `prime_3` · line 418 · unverified · axioms unavailable

```lean
theorem prime_3 : Nat.Prime 3
```

- `prime_5` · line 420 · unverified · axioms unavailable

```lean
theorem prime_5 : Nat.Prime 5
```

- `prime_7` · line 422 · unverified · axioms unavailable

```lean
theorem prime_7 : Nat.Prime 7
```

- `prime_11` · line 424 · unverified · axioms unavailable

```lean
theorem prime_11 : Nat.Prime 11
```

- `prime_13` · line 426 · unverified · axioms unavailable

```lean
theorem prime_13 : Nat.Prime 13
```

- `prime_17` · line 428 · unverified · axioms unavailable

```lean
theorem prime_17 : Nat.Prime 17
```

- `prime_19` · line 430 · unverified · axioms unavailable

```lean
theorem prime_19 : Nat.Prime 19
```

- `prime_23` · line 432 · unverified · axioms unavailable

```lean
theorem prime_23 : Nat.Prime 23
```

- `prime_29` · line 434 · unverified · axioms unavailable

```lean
theorem prime_29 : Nat.Prime 29
```

- `prime_31` · line 436 · unverified · axioms unavailable

```lean
theorem prime_31 : Nat.Prime 31
```

- `prime_37` · line 438 · unverified · axioms unavailable

```lean
theorem prime_37 : Nat.Prime 37
```

26,857 more declarations are in [`CertifiedPrefix109.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A261302/lean/unverified/CertifiedPrefix109.lean).

### [`CertifiedPrefix8.lean`](lean/CertifiedPrefix8.lean)

**verified.**

- `Investigation.recurrence` · line 34 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.recurrence (n : ℕ) (hn : 1 ≤ n) : a (n + 1) = (↑(a n) - ↑((a n).gcd (2 * n + 1))).natAbs
```

- `Investigation.step` · line 40 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.step (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n) : a (n + 1) = a n - (a n).gcd (2 * n + 1)
```

- `Investigation.restart` · line 45 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.restart (n : ℕ) (hn : 1 ≤ n) (ha : a n = 0) : a (n + 1) = 2 * n + 1
```

- `Investigation.gcd_odd` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.gcd_odd (n : ℕ) : Odd ((a n).gcd (2 * n + 1))
```

- `Investigation.parity` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.parity (n : ℕ) : a n % 2 = n % 2
```

- `Investigation.zero_even` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.zero_even (n : ℕ) (hz : a n = 0) : n % 2 = 0
```

- `Investigation.zero_candidate_mod_four` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.zero_candidate_mod_four (n : ℕ) (hz : a n = 0) : (2 * n + 1) % 4 = 1
```

- `Investigation.block_terminates` · line 78 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.block_terminates (k n : ℕ) (hn : 1 ≤ n) (hk : a n ≤ k) : ∃ t, n ≤ t ∧ t ≤ n + k ∧ a t = 0
```

- `Investigation.zeros_unbounded` · line 91 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.zeros_unbounded (N : ℕ) : ∃ n, N < n ∧ a n = 0
```

- `Investigation.remainder_bound` · line 95 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.remainder_bound (n : ℕ) (hn : 1 ≤ n) : a n ≤ 2 * n - 1
```

- `Investigation.zero_predecessor` · line 108 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.zero_predecessor (n : ℕ) (hn : 1 ≤ n) (hz : a (n + 1) = 0) : 0 < a n ∧ a n ∣ 2 * n + 1
```

- `Investigation.local_invariant_counterexample` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.local_invariant_counterexample :
  have n := 28;
  have x := 6;
  have g := x.gcd (2 * n + 1);
  have y := x - g;
  x % 2 = n % 2 ∧
    x ≤ 2 * n - 1 ∧
      1 < g ∧
        0 < y ∧
          (2 * x + 2 * n + 1).minFac ≤ x ∧ ¬Nat.Prime (2 * y + 2 * (n + 1) + 1) ∧ y < (2 * y + 2 * (n + 1) + 1).minFac
```

- `Investigation.gcd_candidate` · line 129 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.gcd_candidate (x n : ℕ) : x.gcd (2 * x + 2 * n + 1) = x.gcd (2 * n + 1)
```

- `Investigation.prime_unit_step` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.prime_unit_step (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n) (hp : Nat.Prime (2 * a n + 2 * n + 1)) :
  a (n + 1) = a n - 1
```

- `Investigation.prime_stretch` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.prime_stretch (n k : ℕ) (hn : 1 ≤ n) (hp : Nat.Prime (2 * a n + 2 * n + 1)) (hk : k ≤ a n) :
  a (n + k) = a n - k
```

- `Investigation.prime_stretch_zero` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.prime_stretch_zero (n : ℕ) (hn : 1 ≤ n) (hp : Nat.Prime (2 * a n + 2 * n + 1)) :
  a (n + a n) = 0 ∧ Nat.Prime (2 * (n + a n) + 1)
```

- `Investigation.unit_stretch` · line 164 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.unit_stretch (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ a n)
  (hu : ∀ j < k, (OMA.S_oeis_a261302.a n - j).gcd (2 * OMA.S_oeis_a261302.a n + 2 * n + 1) = 1) : a (n + k) = a n - k
```

- `Investigation.small_remainder_zero` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.small_remainder_zero (n : ℕ) (hn : 1 ≤ n) (hm : a n < (2 * a n + 2 * n + 1).minFac) : a (n + a n) = 0
```

- `Investigation.main_iff_factor_bound` · line 185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.main_iff_factor_bound :
  (∀ (n : ℕ), 1 ≤ n → OMA.S_oeis_a261302.a n = 0 → Nat.Prime (2 * n + 1)) ↔
    ∀ (n : ℕ),
      1 ≤ n →
        ¬Nat.Prime (2 * OMA.S_oeis_a261302.a n + 2 * n + 1) →
          (2 * OMA.S_oeis_a261302.a n + 2 * n + 1).minFac ≤ OMA.S_oeis_a261302.a n
```

- `Investigation.unit_stretch_of_remainders` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.unit_stretch_of_remainders (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ a n)
  (hm : ∀ (q : ℕ), Nat.Prime q → q ∣ 2 * OMA.S_oeis_a261302.a n + 2 * n + 1 → k ≤ OMA.S_oeis_a261302.a n % q) (j : ℕ) :
  j ≤ k → OMA.S_oeis_a261302.a (n + j) = OMA.S_oeis_a261302.a n - j
```

- `Investigation.prefix_step` · line 223 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.prefix_step (n : ℕ) (h : Investigation.Prefix n) (hs : a (n + 1) = 0 → Nat.Prime (2 * (n + 1) + 1)) :
  Investigation.Prefix (n + 1)
```

- `Investigation.advance_stretch` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.advance_stretch (n x k : ℕ) (hn : 1 ≤ n) (ha : a n = x) (hprefix : Investigation.Prefix n) (hk : k ≤ x)
  (hm : ∀ (q : ℕ), Nat.Prime q → q ∣ 2 * x + 2 * n + 1 → k ≤ x % q) (hp : x = k → Nat.Prime (2 * x + 2 * n + 1)) :
  a (n + k) = x - k ∧ Investigation.Prefix (n + k)
```

- `Investigation.advance_once` · line 249 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.advance_once (n x y : ℕ) (hn : 1 ≤ n) (ha : a n = x) (hprefix : Investigation.Prefix n)
  (hy : (↑x - ↑(x.gcd (2 * n + 1))).natAbs = y) (hp : y = 0 → Nat.Prime (2 * (n + 1) + 1)) :
  a (n + 1) = y ∧ Investigation.Prefix (n + 1)
```

- `Investigation.first_jump_prime` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.first_jump_prime (p d : ℕ) (hp : Odd p) (hd : d ≤ p) (hprev : ∀ j < d, (p - j).gcd (3 * p + 2) = 1)
  (hg : 1 < (p - d).gcd (3 * p + 2)) : Nat.Prime ((p - d).gcd (3 * p + 2))
```

- `Investigation.first_jump_before_factor` · line 296 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.first_jump_before_factor (p d q : ℕ) (hq : Nat.Prime q) (hqD : q ∣ 3 * p + 2)
  (hprev : ∀ j < d, (p - j).gcd (3 * p + 2) = 1) : d ≤ p % q
```

- `Investigation.first_jump_positive` · line 309 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.first_jump_positive (p d : ℕ) (hp : Odd p) (hd : d < p) (hprev : ∀ j < d, (p - j).gcd (3 * p + 2) = 1)
  (hg : 1 < (p - d).gcd (3 * p + 2)) : 0 < p - d - (p - d).gcd (3 * p + 2)
```

- `Investigation.first_jump_factor_bound` · line 349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.first_jump_factor_bound (p d : ℕ) (hp : Odd p) (hd : d < p) (hprev : ∀ j < d, (p - j).gcd (3 * p + 2) = 1)
  (hg : 1 < (p - d).gcd (3 * p + 2)) :
  have g := (p - d).gcd (3 * p + 2);
  have A := p - d - g;
  have D := 3 * p + 4 - 2 * g;
  ¬Nat.Prime D → D.minFac ≤ A
```

- `Investigation.square_bound_not_inductive` · line 399 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.square_bound_not_inductive :
  have n := 32;
  have x := 10;
  have g := x.gcd (2 * n + 1);
  have y := x - g;
  x % 2 = n % 2 ∧
    x ≤ 2 * n - 1 ∧
      1 < g ∧
        Nat.Prime g ∧
          0 < y ∧
            2 * x + 2 * n + 1 ≤ x ^ 2 ∧ ¬Nat.Prime (2 * y + 2 * (n + 1) + 1) ∧ y < (2 * y + 2 * (n + 1) + 1).minFac
```

- `Investigation.first_jump_bound_after_zero` · line 409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.first_jump_bound_after_zero (s d : ℕ) (hs : 1 ≤ s) (hz : a s = 0) (hd : d < 2 * s + 1)
  (hprev : ∀ j < d, (2 * s + 1 - j).gcd (3 * (2 * s + 1) + 2) = 1)
  (hg : 1 < (2 * s + 1 - d).gcd (3 * (2 * s + 1) + 2)) :
  ¬Nat.Prime (2 * a (s + 1 + d + 1) + 2 * (s + 1 + d + 1) + 1) →
    (2 * OMA.S_oeis_a261302.a (s + 1 + d + 1) + 2 * (s + 1 + d + 1) + 1).minFac ≤ OMA.S_oeis_a261302.a (s + 1 + d + 1)
```

- `Investigation.first_hit_before_factor` · line 438 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.first_hit_before_factor (x D d q : ℕ) (hq : Nat.Prime q) (hqD : q ∣ D)
  (hprev : ∀ j < d, (x - j).gcd D = 1) : d ≤ x % q
```

- `Investigation.first_hit_offset_lt_gcd` · line 451 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.first_hit_offset_lt_gcd (x D d : ℕ) (hprev : ∀ j < d, (x - j).gcd D = 1) (hg : 1 < (x - d).gcd D) :
  d < (x - d).gcd D
```

- `Investigation.positive_second_jump_small_if_bad` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.positive_second_jump_small_if_bad (x C d : ℕ) (hC : C ≤ 3 * x + 2) (hCpos : 0 < C) (hd : d < x)
  (hprev : ∀ j < d, (x - j).gcd (3 * x + C) = 1) (hg : 1 < (x - d).gcd (3 * x + C))
  (ha : 0 < x - d - (x - d).gcd (3 * x + C))
  (hc : ¬Nat.Prime (3 * (x - d - (x - d).gcd (3 * x + C)) + C + 3 * d + (x - d).gcd (3 * x + C) + 2))
  (hb :
    x - d - (x - d).gcd (3 * x + C) <
      (3 * (x - d - (x - d).gcd (3 * x + C)) + C + 3 * d + (x - d).gcd (3 * x + C) + 2).minFac) :
  x < 42
```

- `Investigation.full_second_jump_small` · line 489 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.full_second_jump_small (x h t d : ℕ) (hh : 0 < h) (hhx : h ∣ x) (ht : t ≤ 3) (hd : d < x)
  (hprev : ∀ j < d, (x - j).gcd (3 * x + t * h + 2) = 1) (hg : 1 < (x - d).gcd (3 * x + t * h + 2))
  (hz : x - d = (x - d).gcd (3 * x + t * h + 2)) : x ≤ 536
```

- `Investigation.first_jump_geometry` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.first_jump_geometry (p d : ℕ) (hp : Odd p) (hd : d < p) (hprev : ∀ j < d, (p - j).gcd (3 * p + 2) = 1)
  (hg : 1 < (p - d).gcd (3 * p + 2)) :
  have h := (p - d).gcd (3 * p + 2);
  have x := p - d - h;
  0 < x ∧ 0 < h ∧ h ∣ x ∧ p < 3 * x ∧ ∃ t ≤ 3, 3 * d + h + 4 = t * h + 2
```

- `Investigation.factor_bound_of_prefix` · line 552 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.factor_bound_of_prefix (n N : ℕ) (hn : 1 ≤ n) (hN : n + a n ≤ N) (hprefix : Investigation.Prefix N) :
  ¬Nat.Prime (2 * a n + 2 * n + 1) → (2 * OMA.S_oeis_a261302.a n + 2 * n + 1).minFac ≤ OMA.S_oeis_a261302.a n
```

- `Investigation.safe_jump_from_first_geometry` · line 562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.safe_jump_from_first_geometry (n h t d : ℕ) (hn : 1 ≤ n) (hh : 0 < h) (hhx : h ∣ a n) (ht : t ≤ 3)
  (hC : 2 * n + 1 = a n + t * h + 2) (hsize : n + a n ≤ 6 * a n + 3) (hd : d < a n)
  (hprev : ∀ j < d, (OMA.S_oeis_a261302.a n - j).gcd (2 * OMA.S_oeis_a261302.a n + 2 * n + 1) = 1)
  (hg : 1 < (a n - d).gcd (2 * a n + 2 * n + 1)) (hsmall : Investigation.Prefix 4000) :
  ¬Nat.Prime (2 * a (n + d + 1) + 2 * (n + d + 1) + 1) →
    (2 * OMA.S_oeis_a261302.a (n + d + 1) + 2 * (n + d + 1) + 1).minFac ≤ OMA.S_oeis_a261302.a (n + d + 1)
```

- `Investigation.geometry_after_first_jump` · line 616 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.geometry_after_first_jump (s d : ℕ) (hs : 1 ≤ s) (hz : a s = 0) (hd : d < 2 * s + 1)
  (hprev : ∀ j < d, (2 * s + 1 - j).gcd (3 * (2 * s + 1) + 2) = 1)
  (hg : 1 < (2 * s + 1 - d).gcd (3 * (2 * s + 1) + 2)) :
  ∃ h t,
    0 < h ∧
      h ∣ a (s + d + 2) ∧
        t ≤ 3 ∧ 2 * (s + d + 2) + 1 = a (s + d + 2) + t * h + 2 ∧ s + d + 2 + a (s + d + 2) ≤ 6 * a (s + d + 2) + 3
```

- `CertifiedPrefix.prime_2` · line 666 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CertifiedPrefix.prime_2 : Nat.Prime 2
```

- `CertifiedPrefix.prime_3` · line 668 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CertifiedPrefix.prime_3 : Nat.Prime 3
```

- `CertifiedPrefix.prime_5` · line 670 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
CertifiedPrefix.prime_5 : Nat.Prime 5
```

55 more declarations are in [`CertifiedPrefix8.lean`](lean/CertifiedPrefix8.lean).

### [`CertifiedPrefix80.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A261302/lean/unverified/CertifiedPrefix80.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `recurrence` · line 34 · unverified · axioms unavailable

```lean
theorem recurrence (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (2*n+1) : ℤ))
```

- `step` · line 40 · unverified · axioms unavailable

```lean
theorem step (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n) :
    a (n+1) = a n - Nat.gcd (a n) (2*n+1)
```

- `restart` · line 45 · unverified · axioms unavailable

```lean
theorem restart (n : ℕ) (hn : 1 ≤ n) (ha : a n = 0) :
    a (n+1) = 2*n+1
```

- `gcd_odd` · line 50 · unverified · axioms unavailable

```lean
theorem gcd_odd (n : ℕ) : Odd (Nat.gcd (a n) (2*n+1))
```

- `parity` · line 53 · unverified · axioms unavailable

```lean
theorem parity (n : ℕ) : a n % 2 = n % 2
```

- `zero_even` · line 68 · unverified · axioms unavailable

```lean
theorem zero_even (n : ℕ) (hz : a n = 0) : n % 2 = 0
```

- `zero_candidate_mod_four` · line 72 · unverified · axioms unavailable

```lean
theorem zero_candidate_mod_four (n : ℕ) (hz : a n = 0) :
    (2*n+1) % 4 = 1
```

- `block_terminates` · line 78 · unverified · axioms unavailable

```lean
theorem block_terminates (k n : ℕ) (hn : 1 ≤ n) (hk : a n ≤ k) :
    ∃ t : ℕ, n ≤ t ∧ t ≤ n + k ∧ a t = 0
```

- `zeros_unbounded` · line 91 · unverified · axioms unavailable

```lean
theorem zeros_unbounded (N : ℕ) : ∃ n, N < n ∧ a n = 0
```

- `remainder_bound` · line 95 · unverified · axioms unavailable

```lean
theorem remainder_bound (n : ℕ) (hn : 1 ≤ n) : a n ≤ 2*n-1
```

- `zero_predecessor` · line 108 · unverified · axioms unavailable

```lean
theorem zero_predecessor (n : ℕ) (hn : 1 ≤ n) (hz : a (n+1) = 0) :
    0 < a n ∧ a n ∣ 2*n+1
```

- `local_invariant_counterexample` · line 119 · unverified · axioms unavailable

```lean
theorem local_invariant_counterexample :
    let n
```

- `gcd_candidate` · line 129 · unverified · axioms unavailable

```lean
theorem gcd_candidate (x n : ℕ) :
    Nat.gcd x (2*x+2*n+1) = Nat.gcd x (2*n+1)
```

- `prime_unit_step` · line 134 · unverified · axioms unavailable

```lean
theorem prime_unit_step (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n)
    (hp : (2*a n+2*n+1).Prime) :
    a (n+1) = a n-1
```

- `prime_stretch` · line 144 · unverified · axioms unavailable

```lean
theorem prime_stretch (n k : ℕ) (hn : 1 ≤ n)
    (hp : (2*a n+2*n+1).Prime) (hk : k ≤ a n) :
    a (n+k) = a n-k
```

- `prime_stretch_zero` · line 157 · unverified · axioms unavailable

```lean
theorem prime_stretch_zero (n : ℕ) (hn : 1 ≤ n)
    (hp : (2*a n+2*n+1).Prime) :
    a (n+a n) = 0 ∧ (2*(n+a n)+1).Prime
```

- `unit_stretch` · line 164 · unverified · axioms unavailable

```lean
theorem unit_stretch (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ a n)
    (hu : ∀ j < k, Nat.gcd (a n-j) (2*a n+2*n+1) = 1) :
    a (n+k) = a n-k
```

- `small_remainder_zero` · line 179 · unverified · axioms unavailable

```lean
theorem small_remainder_zero (n : ℕ) (hn : 1 ≤ n)
    (hm : a n < (2*a n+2*n+1).minFac) : a (n+a n) = 0
```

- `main_iff_factor_bound` · line 185 · unverified · axioms unavailable

```lean
theorem main_iff_factor_bound :
    (∀ n : ℕ, 1 ≤ n → a n = 0 → (2*n+1).Prime) ↔
    (∀ n : ℕ, 1 ≤ n → ¬ (2*a n+2*n+1).Prime →
      (2*a n+2*n+1).minFac ≤ a n)
```

- `unit_stretch_of_remainders` · line 203 · unverified · axioms unavailable

```lean
theorem unit_stretch_of_remainders (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ a n)
    (hm : ∀ q : ℕ, q.Prime → q ∣ 2*a n+2*n+1 → k ≤ a n % q) :
    ∀ j ≤ k, a (n+j) = a n-j
```

- `prefix_step` · line 223 · unverified · axioms unavailable

```lean
theorem prefix_step (n : ℕ) (h : Prefix n)
    (hs : a (n+1) = 0 → (2*(n+1)+1).Prime) : Prefix (n+1)
```

- `advance_stretch` · line 230 · unverified · axioms unavailable

```lean
theorem advance_stretch (n x k : ℕ) (hn : 1 ≤ n) (ha : a n = x)
    (hprefix : Prefix n) (hk : k ≤ x)
    (hm : ∀ q : ℕ, q.Prime → q ∣ 2*x+2*n+1 → k ≤ x % q)
    (hp : x = k → (2*x+2*n+1).Prime) :
    a (n+k) = x-k ∧ Prefix (n+k)
```

- `advance_once` · line 249 · unverified · axioms unavailable

```lean
theorem advance_once (n x y : ℕ) (hn : 1 ≤ n) (ha : a n = x)
    (hprefix : Prefix n)
    (hy : Int.natAbs ((x : ℤ)-(Nat.gcd x (2*n+1) : ℤ)) = y)
    (hp : y = 0 → (2*(n+1)+1).Prime) :
    a (n+1) = y ∧ Prefix (n+1)
```

- `prime_2` · line 264 · unverified · axioms unavailable

```lean
theorem prime_2 : Nat.Prime 2
```

- `prime_3` · line 266 · unverified · axioms unavailable

```lean
theorem prime_3 : Nat.Prime 3
```

- `prime_5` · line 268 · unverified · axioms unavailable

```lean
theorem prime_5 : Nat.Prime 5
```

- `prime_7` · line 270 · unverified · axioms unavailable

```lean
theorem prime_7 : Nat.Prime 7
```

- `prime_11` · line 272 · unverified · axioms unavailable

```lean
theorem prime_11 : Nat.Prime 11
```

- `prime_13` · line 274 · unverified · axioms unavailable

```lean
theorem prime_13 : Nat.Prime 13
```

- `prime_17` · line 276 · unverified · axioms unavailable

```lean
theorem prime_17 : Nat.Prime 17
```

- `prime_19` · line 278 · unverified · axioms unavailable

```lean
theorem prime_19 : Nat.Prime 19
```

- `prime_23` · line 280 · unverified · axioms unavailable

```lean
theorem prime_23 : Nat.Prime 23
```

- `prime_29` · line 282 · unverified · axioms unavailable

```lean
theorem prime_29 : Nat.Prime 29
```

- `prime_31` · line 284 · unverified · axioms unavailable

```lean
theorem prime_31 : Nat.Prime 31
```

- `prime_37` · line 286 · unverified · axioms unavailable

```lean
theorem prime_37 : Nat.Prime 37
```

- `prime_41` · line 288 · unverified · axioms unavailable

```lean
theorem prime_41 : Nat.Prime 41
```

- `prime_43` · line 290 · unverified · axioms unavailable

```lean
theorem prime_43 : Nat.Prime 43
```

- `prime_47` · line 292 · unverified · axioms unavailable

```lean
theorem prime_47 : Nat.Prime 47
```

- `prime_53` · line 294 · unverified · axioms unavailable

```lean
theorem prime_53 : Nat.Prime 53
```

- `prime_59` · line 296 · unverified · axioms unavailable

```lean
theorem prime_59 : Nat.Prime 59
```

12,632 more declarations are in [`CertifiedPrefix80.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A261302/lean/unverified/CertifiedPrefix80.lean).

### [`Check.lean`](lean/unverified/Check.lean)

**unverified — fails.**

First error

> Unknown constant `ZMod.natCast_zmod_eq_zero_iff_dvd`

No named theorems or lemmas found.

### [`Continuation117.lean`](lean/unverified/Continuation117.lean)

**unverified (not standalone, imports `Advanced.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Advanced'

- `prime_5849` · line 10 · unverified · axioms unavailable

```lean
theorem prime_5849 : Nat.Prime 5849
```

- `prime_8419` · line 32 · unverified · axioms unavailable

```lean
theorem prime_8419 : Nat.Prime 8419
```

- `prime_8527` · line 58 · unverified · axioms unavailable

```lean
theorem prime_8527 : Nat.Prime 8527
```

- `prime_8641` · line 84 · unverified · axioms unavailable

```lean
theorem prime_8641 : Nat.Prime 8641
```

- `prime_8753` · line 106 · unverified · axioms unavailable

```lean
theorem prime_8753 : Nat.Prime 8753
```

- `prime_9463` · line 124 · unverified · axioms unavailable

```lean
theorem prime_9463 : Nat.Prime 9463
```

- `prime_10009` · line 150 · unverified · axioms unavailable

```lean
theorem prime_10009 : Nat.Prime 10009
```

- `prime_10169` · line 172 · unverified · axioms unavailable

```lean
theorem prime_10169 : Nat.Prime 10169
```

- `prime_10559` · line 194 · unverified · axioms unavailable

```lean
theorem prime_10559 : Nat.Prime 10559
```

- `prime_10711` · line 212 · unverified · axioms unavailable

```lean
theorem prime_10711 : Nat.Prime 10711
```

- `prime_11003` · line 242 · unverified · axioms unavailable

```lean
theorem prime_11003 : Nat.Prime 11003
```

- `prime_11287` · line 260 · unverified · axioms unavailable

```lean
theorem prime_11287 : Nat.Prime 11287
```

- `prime_11927` · line 286 · unverified · axioms unavailable

```lean
theorem prime_11927 : Nat.Prime 11927
```

- `prime_12073` · line 308 · unverified · axioms unavailable

```lean
theorem prime_12073 : Nat.Prime 12073
```

- `prime_12421` · line 330 · unverified · axioms unavailable

```lean
theorem prime_12421 : Nat.Prime 12421
```

- `prime_12697` · line 356 · unverified · axioms unavailable

```lean
theorem prime_12697 : Nat.Prime 12697
```

- `prime_13829` · line 378 · unverified · axioms unavailable

```lean
theorem prime_13829 : Nat.Prime 13829
```

- `prime_14431` · line 396 · unverified · axioms unavailable

```lean
theorem prime_14431 : Nat.Prime 14431
```

- `prime_14549` · line 426 · unverified · axioms unavailable

```lean
theorem prime_14549 : Nat.Prime 14549
```

- `prime_14563` · line 444 · unverified · axioms unavailable

```lean
theorem prime_14563 : Nat.Prime 14563
```

- `prime_14813` · line 466 · unverified · axioms unavailable

```lean
theorem prime_14813 : Nat.Prime 14813
```

- `prime_14851` · line 488 · unverified · axioms unavailable

```lean
theorem prime_14851 : Nat.Prime 14851
```

- `prime_14891` · line 514 · unverified · axioms unavailable

```lean
theorem prime_14891 : Nat.Prime 14891
```

- `prime_15161` · line 536 · unverified · axioms unavailable

```lean
theorem prime_15161 : Nat.Prime 15161
```

- `prime_15241` · line 558 · unverified · axioms unavailable

```lean
theorem prime_15241 : Nat.Prime 15241
```

- `prime_15259` · line 584 · unverified · axioms unavailable

```lean
theorem prime_15259 : Nat.Prime 15259
```

- `prime_15269` · line 606 · unverified · axioms unavailable

```lean
theorem prime_15269 : Nat.Prime 15269
```

- `prime_15359` · line 628 · unverified · axioms unavailable

```lean
theorem prime_15359 : Nat.Prime 15359
```

- `prime_15401` · line 650 · unverified · axioms unavailable

```lean
theorem prime_15401 : Nat.Prime 15401
```

- `prime_15649` · line 676 · unverified · axioms unavailable

```lean
theorem prime_15649 : Nat.Prime 15649
```

- `prime_15679` · line 698 · unverified · axioms unavailable

```lean
theorem prime_15679 : Nat.Prime 15679
```

- `prime_15749` · line 724 · unverified · axioms unavailable

```lean
theorem prime_15749 : Nat.Prime 15749
```

- `prime_15859` · line 746 · unverified · axioms unavailable

```lean
theorem prime_15859 : Nat.Prime 15859
```

- `prime_16087` · line 768 · unverified · axioms unavailable

```lean
theorem prime_16087 : Nat.Prime 16087
```

- `prime_16381` · line 794 · unverified · axioms unavailable

```lean
theorem prime_16381 : Nat.Prime 16381
```

- `prime_16603` · line 824 · unverified · axioms unavailable

```lean
theorem prime_16603 : Nat.Prime 16603
```

- `prime_16651` · line 846 · unverified · axioms unavailable

```lean
theorem prime_16651 : Nat.Prime 16651
```

- `prime_16693` · line 872 · unverified · axioms unavailable

```lean
theorem prime_16693 : Nat.Prime 16693
```

- `prime_17029` · line 898 · unverified · axioms unavailable

```lean
theorem prime_17029 : Nat.Prime 17029
```

- `prime_17333` · line 924 · unverified · axioms unavailable

```lean
theorem prime_17333 : Nat.Prime 17333
```

3,507 more declarations are in [`Continuation117.lean`](lean/unverified/Continuation117.lean).

### [`CoprimeJumps.lean`](lean/unverified/CoprimeJumps.lean)

**unverified (not standalone, imports `Advanced.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Advanced'

- `jump_coprime_candidate` · line 5 · unverified · axioms unavailable

```lean
theorem jump_coprime_candidate (x C d : ℕ) (hd : d < x)
    (hodd : Odd (3*x+C)) :
    Nat.Coprime (Nat.gcd (x-d) (3*x+C))
      (3*(x-d-Nat.gcd (x-d) (3*x+C))+C+3*d+Nat.gcd (x-d) (3*x+C)+2)
```

- `consecutive_jump_gcds_coprime` · line 24 · unverified · axioms unavailable

```lean
theorem consecutive_jump_gcds_coprime (x C d e : ℕ) (hd : d < x)
    (hodd : Odd (3*x+C)) :
    let g
```

### [`DirectTest.lean`](lean/DirectTest.lean)

**verified.**

- `test_direct` · line 4 · verified · axioms none

```lean
test_direct (z : Fin 1013) :
  (37889805583064529443159838393986217177491626570553400442 - ↑z).gcd
      113669416749193588329479515181958651532475298573295603301 =
    1
```

### [`Extension120.lean`](lean/unverified/Extension120.lean)

**unverified (not standalone, imports `Continuation117.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Continuation117'

- `prime_9311` · line 10 · unverified · axioms unavailable

```lean
theorem prime_9311 : Nat.Prime 9311
```

- `prime_11719` · line 36 · unverified · axioms unavailable

```lean
theorem prime_11719 : Nat.Prime 11719
```

- `prime_12653` · line 62 · unverified · axioms unavailable

```lean
theorem prime_12653 : Nat.Prime 12653
```

- `prime_16361` · line 80 · unverified · axioms unavailable

```lean
theorem prime_16361 : Nat.Prime 16361
```

- `prime_16703` · line 102 · unverified · axioms unavailable

```lean
theorem prime_16703 : Nat.Prime 16703
```

- `prime_17047` · line 124 · unverified · axioms unavailable

```lean
theorem prime_17047 : Nat.Prime 17047
```

- `prime_17189` · line 146 · unverified · axioms unavailable

```lean
theorem prime_17189 : Nat.Prime 17189
```

- `prime_21169` · line 164 · unverified · axioms unavailable

```lean
theorem prime_21169 : Nat.Prime 21169
```

- `prime_26371` · line 186 · unverified · axioms unavailable

```lean
theorem prime_26371 : Nat.Prime 26371
```

- `prime_29569` · line 212 · unverified · axioms unavailable

```lean
theorem prime_29569 : Nat.Prime 29569
```

- `prime_30119` · line 238 · unverified · axioms unavailable

```lean
theorem prime_30119 : Nat.Prime 30119
```

- `prime_30649` · line 260 · unverified · axioms unavailable

```lean
theorem prime_30649 : Nat.Prime 30649
```

- `prime_30983` · line 282 · unverified · axioms unavailable

```lean
theorem prime_30983 : Nat.Prime 30983
```

- `prime_32957` · line 304 · unverified · axioms unavailable

```lean
theorem prime_32957 : Nat.Prime 32957
```

- `prime_36497` · line 330 · unverified · axioms unavailable

```lean
theorem prime_36497 : Nat.Prime 36497
```

- `prime_36571` · line 348 · unverified · axioms unavailable

```lean
theorem prime_36571 : Nat.Prime 36571
```

- `prime_37993` · line 378 · unverified · axioms unavailable

```lean
theorem prime_37993 : Nat.Prime 37993
```

- `prime_38971` · line 400 · unverified · axioms unavailable

```lean
theorem prime_38971 : Nat.Prime 38971
```

- `prime_41801` · line 426 · unverified · axioms unavailable

```lean
theorem prime_41801 : Nat.Prime 41801
```

- `prime_48281` · line 452 · unverified · axioms unavailable

```lean
theorem prime_48281 : Nat.Prime 48281
```

- `prime_49477` · line 478 · unverified · axioms unavailable

```lean
theorem prime_49477 : Nat.Prime 49477
```

- `prime_49877` · line 508 · unverified · axioms unavailable

```lean
theorem prime_49877 : Nat.Prime 49877
```

- `prime_53093` · line 530 · unverified · axioms unavailable

```lean
theorem prime_53093 : Nat.Prime 53093
```

- `prime_56467` · line 552 · unverified · axioms unavailable

```lean
theorem prime_56467 : Nat.Prime 56467
```

- `prime_59083` · line 574 · unverified · axioms unavailable

```lean
theorem prime_59083 : Nat.Prime 59083
```

- `prime_61121` · line 600 · unverified · axioms unavailable

```lean
theorem prime_61121 : Nat.Prime 61121
```

- `prime_61333` · line 622 · unverified · axioms unavailable

```lean
theorem prime_61333 : Nat.Prime 61333
```

- `prime_62299` · line 648 · unverified · axioms unavailable

```lean
theorem prime_62299 : Nat.Prime 62299
```

- `prime_67699` · line 670 · unverified · axioms unavailable

```lean
theorem prime_67699 : Nat.Prime 67699
```

- `prime_69761` · line 692 · unverified · axioms unavailable

```lean
theorem prime_69761 : Nat.Prime 69761
```

- `prime_71399` · line 714 · unverified · axioms unavailable

```lean
theorem prime_71399 : Nat.Prime 71399
```

- `prime_76259` · line 736 · unverified · axioms unavailable

```lean
theorem prime_76259 : Nat.Prime 76259
```

- `prime_76303` · line 762 · unverified · axioms unavailable

```lean
theorem prime_76303 : Nat.Prime 76303
```

- `prime_77153` · line 784 · unverified · axioms unavailable

```lean
theorem prime_77153 : Nat.Prime 77153
```

- `prime_77711` · line 802 · unverified · axioms unavailable

```lean
theorem prime_77711 : Nat.Prime 77711
```

- `prime_80347` · line 828 · unverified · axioms unavailable

```lean
theorem prime_80347 : Nat.Prime 80347
```

- `prime_84533` · line 854 · unverified · axioms unavailable

```lean
theorem prime_84533 : Nat.Prime 84533
```

- `prime_84761` · line 876 · unverified · axioms unavailable

```lean
theorem prime_84761 : Nat.Prime 84761
```

- `prime_87721` · line 902 · unverified · axioms unavailable

```lean
theorem prime_87721 : Nat.Prime 87721
```

- `prime_90281` · line 932 · unverified · axioms unavailable

```lean
theorem prime_90281 : Nat.Prime 90281
```

1,127 more declarations are in [`Extension120.lean`](lean/unverified/Extension120.lean).

### [`Final91.lean`](lean/unverified/Final91.lean)

**unverified (not standalone, imports `Extension120.lean`, `Tail117.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Extension120'

- `jump_chain_safe_91` · line 5 · unverified · axioms unavailable

```lean
theorem jump_chain_safe_91 (s j x C : ℕ) (hs : 1 ≤ s) (hz : a s = 0)
    (hc : JumpChain (2*s+1) j x C) (hj : j ≤ 91) :
    ¬ (3*x+C).Prime → (3*x+C).minFac ≤ x
```

- `main_iff_jumps_over_91` · line 15 · unverified · axioms unavailable

```lean
theorem main_iff_jumps_over_91 :
    (∀ n : ℕ, 1 ≤ n → a n = 0 → (2*n+1).Prime) ↔
    (∀ s j x C : ℕ, 1 ≤ s → a s = 0 → JumpChain (2*s+1) j x C →
      91 < j → ¬ (3*x+C).Prime → (3*x+C).minFac ≤ x)
```

### [`FinalTail.lean`](lean/unverified/FinalTail.lean)

**unverified (not standalone, imports `Extension120.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Extension120'

- `chain_lower_neighbor_composite` · line 5 · unverified · axioms unavailable

```lean
theorem chain_lower_neighbor_composite {p j x C : ℕ} (hp : 3 ≤ p)
    (hc : JumpChain p j x C) : ¬ (3*x+C-2).Prime
```

- `candidate_lower_neighbor_composite` · line 33 · unverified · axioms unavailable

```lean
theorem candidate_lower_neighbor_composite (n : ℕ) (hn : 3 ≤ n) :
    ¬ (2*a n+2*n-1).Prime
```

- `zero_lower_neighbor_composite` · line 40 · unverified · axioms unavailable

```lean
theorem zero_lower_neighbor_composite (n : ℕ) (hn : 3 ≤ n) (hz : a n = 0) :
    ¬ (2*n-1).Prime
```

- `jump_coprime_candidate` · line 48 · unverified · axioms unavailable

```lean
theorem jump_coprime_candidate (x C d : ℕ) (hd : d < x)
    (hodd : Odd (3*x+C)) :
    Nat.Coprime (Nat.gcd (x-d) (3*x+C))
      (3*(x-d-Nat.gcd (x-d) (3*x+C))+C+3*d+Nat.gcd (x-d) (3*x+C)+2)
```

- `consecutive_jump_gcds_coprime` · line 67 · unverified · axioms unavailable

```lean
theorem consecutive_jump_gcds_coprime (x C d e : ℕ) (hd : d < x)
    (hodd : Odd (3*x+C)) :
    let g
```

- `jump_chain_bad_seed_bound_sharp` · line 77 · unverified · axioms unavailable

```lean
theorem jump_chain_bad_seed_bound_sharp {p j x C : ℕ} (hc : JumpChain p j x C)
    (hp : 10000 < p) (hcomp : ¬ (3*x+C).Prime) (hbad : x < (3*x+C).minFac) :
    p ≤ 128*(2^j)^2
```

- `jump_chain_safe_of_prefix_sharp` · line 104 · unverified · axioms unavailable

```lean
theorem jump_chain_safe_of_prefix_sharp (s j x C N : ℕ) (hs : 1 ≤ s) (hz : a s = 0)
    (hc : JumpChain (2*s+1) j x C) (hN0 : 15001 ≤ N)
    (hN : 192*(2^j)^2 ≤ N) (hprefix : Prefix N) :
    ¬ (3*x+C).Prime → (3*x+C).minFac ≤ x
```

- `jump_chain_safe_91` · line 126 · unverified · axioms unavailable

```lean
theorem jump_chain_safe_91 (s j x C : ℕ) (hs : 1 ≤ s) (hz : a s = 0)
    (hc : JumpChain (2*s+1) j x C) (hj : j ≤ 91) :
    ¬ (3*x+C).Prime → (3*x+C).minFac ≤ x
```

- `main_iff_jumps_over_91` · line 136 · unverified · axioms unavailable

```lean
theorem main_iff_jumps_over_91 :
    (∀ n : ℕ, 1 ≤ n → a n = 0 → (2*n+1).Prime) ↔
    (∀ s j x C : ℕ, 1 ≤ s → a s = 0 → JumpChain (2*s+1) j x C →
      91 < j → ¬ (3*x+C).Prime → (3*x+C).minFac ≤ x)
```

### [`Neighbor.lean`](lean/unverified/Neighbor.lean)

**unverified (not standalone, imports `Advanced.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Advanced'

- `chain_lower_neighbor_composite` · line 4 · unverified · axioms unavailable

```lean
theorem chain_lower_neighbor_composite {p j x C : ℕ} (hp : 3 ≤ p)
    (hc : JumpChain p j x C) : ¬ (3*x+C-2).Prime
```

- `candidate_lower_neighbor_composite` · line 32 · unverified · axioms unavailable

```lean
theorem candidate_lower_neighbor_composite (n : ℕ) (hn : 3 ≤ n) :
    ¬ (2*a n+2*n-1).Prime
```

- `zero_lower_neighbor_composite` · line 39 · unverified · axioms unavailable

```lean
theorem zero_lower_neighbor_composite (n : ℕ) (hn : 3 ≤ n) (hz : a n = 0) :
    ¬ (2*n-1).Prime
```

### [`Scratch.lean`](lean/Scratch.lean)

**verified.**

- `Investigation.recurrence` · line 34 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.recurrence (n : ℕ) (hn : 1 ≤ n) : a (n + 1) = (↑(a n) - ↑((a n).gcd (2 * n + 1))).natAbs
```

- `Investigation.step` · line 40 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.step (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n) : a (n + 1) = a n - (a n).gcd (2 * n + 1)
```

- `Investigation.restart` · line 45 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.restart (n : ℕ) (hn : 1 ≤ n) (ha : a n = 0) : a (n + 1) = 2 * n + 1
```

- `Investigation.gcd_odd` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.gcd_odd (n : ℕ) : Odd ((a n).gcd (2 * n + 1))
```

- `Investigation.parity` · line 53 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.parity (n : ℕ) : a n % 2 = n % 2
```

- `Investigation.zero_even` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.zero_even (n : ℕ) (hz : a n = 0) : n % 2 = 0
```

- `Investigation.zero_candidate_mod_four` · line 72 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.zero_candidate_mod_four (n : ℕ) (hz : a n = 0) : (2 * n + 1) % 4 = 1
```

- `Investigation.block_terminates` · line 78 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.block_terminates (k n : ℕ) (hn : 1 ≤ n) (hk : a n ≤ k) : ∃ t, n ≤ t ∧ t ≤ n + k ∧ a t = 0
```

- `Investigation.zeros_unbounded` · line 91 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.zeros_unbounded (N : ℕ) : ∃ n, N < n ∧ a n = 0
```

- `Investigation.remainder_bound` · line 95 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.remainder_bound (n : ℕ) (hn : 1 ≤ n) : a n ≤ 2 * n - 1
```

- `Investigation.zero_predecessor` · line 108 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.zero_predecessor (n : ℕ) (hn : 1 ≤ n) (hz : a (n + 1) = 0) : 0 < a n ∧ a n ∣ 2 * n + 1
```

- `Investigation.local_invariant_counterexample` · line 119 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.local_invariant_counterexample :
  have n := 28;
  have x := 6;
  have g := x.gcd (2 * n + 1);
  have y := x - g;
  x % 2 = n % 2 ∧
    x ≤ 2 * n - 1 ∧
      1 < g ∧
        0 < y ∧
          (2 * x + 2 * n + 1).minFac ≤ x ∧ ¬Nat.Prime (2 * y + 2 * (n + 1) + 1) ∧ y < (2 * y + 2 * (n + 1) + 1).minFac
```

- `Investigation.gcd_candidate` · line 129 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.gcd_candidate (x n : ℕ) : x.gcd (2 * x + 2 * n + 1) = x.gcd (2 * n + 1)
```

- `Investigation.prime_unit_step` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.prime_unit_step (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n) (hp : Nat.Prime (2 * a n + 2 * n + 1)) :
  a (n + 1) = a n - 1
```

- `Investigation.prime_stretch` · line 144 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.prime_stretch (n k : ℕ) (hn : 1 ≤ n) (hp : Nat.Prime (2 * a n + 2 * n + 1)) (hk : k ≤ a n) :
  a (n + k) = a n - k
```

- `Investigation.prime_stretch_zero` · line 157 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.prime_stretch_zero (n : ℕ) (hn : 1 ≤ n) (hp : Nat.Prime (2 * a n + 2 * n + 1)) :
  a (n + a n) = 0 ∧ Nat.Prime (2 * (n + a n) + 1)
```

- `Investigation.unit_stretch` · line 164 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.unit_stretch (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ a n)
  (hu : ∀ j < k, (OMA.S_oeis_a261302.a n - j).gcd (2 * OMA.S_oeis_a261302.a n + 2 * n + 1) = 1) : a (n + k) = a n - k
```

- `Investigation.small_remainder_zero` · line 179 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.small_remainder_zero (n : ℕ) (hn : 1 ≤ n) (hm : a n < (2 * a n + 2 * n + 1).minFac) : a (n + a n) = 0
```

- `Investigation.main_iff_factor_bound` · line 185 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.main_iff_factor_bound :
  (∀ (n : ℕ), 1 ≤ n → OMA.S_oeis_a261302.a n = 0 → Nat.Prime (2 * n + 1)) ↔
    ∀ (n : ℕ),
      1 ≤ n →
        ¬Nat.Prime (2 * OMA.S_oeis_a261302.a n + 2 * n + 1) →
          (2 * OMA.S_oeis_a261302.a n + 2 * n + 1).minFac ≤ OMA.S_oeis_a261302.a n
```

- `Investigation.unit_stretch_of_remainders` · line 203 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.unit_stretch_of_remainders (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ a n)
  (hm : ∀ (q : ℕ), Nat.Prime q → q ∣ 2 * OMA.S_oeis_a261302.a n + 2 * n + 1 → k ≤ OMA.S_oeis_a261302.a n % q) (j : ℕ) :
  j ≤ k → OMA.S_oeis_a261302.a (n + j) = OMA.S_oeis_a261302.a n - j
```

- `Investigation.prefix_step` · line 223 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.prefix_step (n : ℕ) (h : Investigation.Prefix n) (hs : a (n + 1) = 0 → Nat.Prime (2 * (n + 1) + 1)) :
  Investigation.Prefix (n + 1)
```

- `Investigation.advance_stretch` · line 230 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.advance_stretch (n x k : ℕ) (hn : 1 ≤ n) (ha : a n = x) (hprefix : Investigation.Prefix n) (hk : k ≤ x)
  (hm : ∀ (q : ℕ), Nat.Prime q → q ∣ 2 * x + 2 * n + 1 → k ≤ x % q) (hp : x = k → Nat.Prime (2 * x + 2 * n + 1)) :
  a (n + k) = x - k ∧ Investigation.Prefix (n + k)
```

- `Investigation.advance_once` · line 249 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.advance_once (n x y : ℕ) (hn : 1 ≤ n) (ha : a n = x) (hprefix : Investigation.Prefix n)
  (hy : (↑x - ↑(x.gcd (2 * n + 1))).natAbs = y) (hp : y = 0 → Nat.Prime (2 * (n + 1) + 1)) :
  a (n + 1) = y ∧ Investigation.Prefix (n + 1)
```

- `Investigation.first_jump_prime` · line 257 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.first_jump_prime (p d : ℕ) (hp : Odd p) (hd : d ≤ p) (hprev : ∀ j < d, (p - j).gcd (3 * p + 2) = 1)
  (hg : 1 < (p - d).gcd (3 * p + 2)) : Nat.Prime ((p - d).gcd (3 * p + 2))
```

- `Investigation.first_jump_before_factor` · line 296 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.first_jump_before_factor (p d q : ℕ) (hq : Nat.Prime q) (hqD : q ∣ 3 * p + 2)
  (hprev : ∀ j < d, (p - j).gcd (3 * p + 2) = 1) : d ≤ p % q
```

- `Investigation.first_jump_positive` · line 309 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.first_jump_positive (p d : ℕ) (hp : Odd p) (hd : d < p) (hprev : ∀ j < d, (p - j).gcd (3 * p + 2) = 1)
  (hg : 1 < (p - d).gcd (3 * p + 2)) : 0 < p - d - (p - d).gcd (3 * p + 2)
```

- `Investigation.first_jump_factor_bound` · line 349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.first_jump_factor_bound (p d : ℕ) (hp : Odd p) (hd : d < p) (hprev : ∀ j < d, (p - j).gcd (3 * p + 2) = 1)
  (hg : 1 < (p - d).gcd (3 * p + 2)) :
  have g := (p - d).gcd (3 * p + 2);
  have A := p - d - g;
  have D := 3 * p + 4 - 2 * g;
  ¬Nat.Prime D → D.minFac ≤ A
```

- `Investigation.square_bound_not_inductive` · line 399 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.square_bound_not_inductive :
  have n := 32;
  have x := 10;
  have g := x.gcd (2 * n + 1);
  have y := x - g;
  x % 2 = n % 2 ∧
    x ≤ 2 * n - 1 ∧
      1 < g ∧
        Nat.Prime g ∧
          0 < y ∧
            2 * x + 2 * n + 1 ≤ x ^ 2 ∧ ¬Nat.Prime (2 * y + 2 * (n + 1) + 1) ∧ y < (2 * y + 2 * (n + 1) + 1).minFac
```

- `Investigation.first_jump_bound_after_zero` · line 409 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.first_jump_bound_after_zero (s d : ℕ) (hs : 1 ≤ s) (hz : a s = 0) (hd : d < 2 * s + 1)
  (hprev : ∀ j < d, (2 * s + 1 - j).gcd (3 * (2 * s + 1) + 2) = 1)
  (hg : 1 < (2 * s + 1 - d).gcd (3 * (2 * s + 1) + 2)) :
  ¬Nat.Prime (2 * a (s + 1 + d + 1) + 2 * (s + 1 + d + 1) + 1) →
    (2 * OMA.S_oeis_a261302.a (s + 1 + d + 1) + 2 * (s + 1 + d + 1) + 1).minFac ≤ OMA.S_oeis_a261302.a (s + 1 + d + 1)
```

- `Investigation.first_hit_before_factor` · line 438 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.first_hit_before_factor (x D d q : ℕ) (hq : Nat.Prime q) (hqD : q ∣ D)
  (hprev : ∀ j < d, (x - j).gcd D = 1) : d ≤ x % q
```

- `Investigation.first_hit_offset_lt_gcd` · line 451 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.first_hit_offset_lt_gcd (x D d : ℕ) (hprev : ∀ j < d, (x - j).gcd D = 1) (hg : 1 < (x - d).gcd D) :
  d < (x - d).gcd D
```

- `Investigation.positive_second_jump_small_if_bad` · line 463 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.positive_second_jump_small_if_bad (x C d : ℕ) (hC : C ≤ 3 * x + 2) (hCpos : 0 < C) (hd : d < x)
  (hprev : ∀ j < d, (x - j).gcd (3 * x + C) = 1) (hg : 1 < (x - d).gcd (3 * x + C))
  (ha : 0 < x - d - (x - d).gcd (3 * x + C))
  (hc : ¬Nat.Prime (3 * (x - d - (x - d).gcd (3 * x + C)) + C + 3 * d + (x - d).gcd (3 * x + C) + 2))
  (hb :
    x - d - (x - d).gcd (3 * x + C) <
      (3 * (x - d - (x - d).gcd (3 * x + C)) + C + 3 * d + (x - d).gcd (3 * x + C) + 2).minFac) :
  x < 42
```

- `Investigation.full_second_jump_small` · line 489 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.full_second_jump_small (x h t d : ℕ) (hh : 0 < h) (hhx : h ∣ x) (ht : t ≤ 3) (hd : d < x)
  (hprev : ∀ j < d, (x - j).gcd (3 * x + t * h + 2) = 1) (hg : 1 < (x - d).gcd (3 * x + t * h + 2))
  (hz : x - d = (x - d).gcd (3 * x + t * h + 2)) : x ≤ 536
```

- `Investigation.first_jump_geometry` · line 525 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.first_jump_geometry (p d : ℕ) (hp : Odd p) (hd : d < p) (hprev : ∀ j < d, (p - j).gcd (3 * p + 2) = 1)
  (hg : 1 < (p - d).gcd (3 * p + 2)) :
  have h := (p - d).gcd (3 * p + 2);
  have x := p - d - h;
  0 < x ∧ 0 < h ∧ h ∣ x ∧ p < 3 * x ∧ ∃ t ≤ 3, 3 * d + h + 4 = t * h + 2
```

- `Investigation.factor_bound_of_prefix` · line 552 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.factor_bound_of_prefix (n N : ℕ) (hn : 1 ≤ n) (hN : n + a n ≤ N) (hprefix : Investigation.Prefix N) :
  ¬Nat.Prime (2 * a n + 2 * n + 1) → (2 * OMA.S_oeis_a261302.a n + 2 * n + 1).minFac ≤ OMA.S_oeis_a261302.a n
```

- `Investigation.safe_jump_from_first_geometry` · line 562 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.safe_jump_from_first_geometry (n h t d : ℕ) (hn : 1 ≤ n) (hh : 0 < h) (hhx : h ∣ a n) (ht : t ≤ 3)
  (hC : 2 * n + 1 = a n + t * h + 2) (hsize : n + a n ≤ 6 * a n + 3) (hd : d < a n)
  (hprev : ∀ j < d, (OMA.S_oeis_a261302.a n - j).gcd (2 * OMA.S_oeis_a261302.a n + 2 * n + 1) = 1)
  (hg : 1 < (a n - d).gcd (2 * a n + 2 * n + 1)) (hsmall : Investigation.Prefix 4000) :
  ¬Nat.Prime (2 * a (n + d + 1) + 2 * (n + d + 1) + 1) →
    (2 * OMA.S_oeis_a261302.a (n + d + 1) + 2 * (n + d + 1) + 1).minFac ≤ OMA.S_oeis_a261302.a (n + d + 1)
```

- `Investigation.geometry_after_first_jump` · line 616 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.geometry_after_first_jump (s d : ℕ) (hs : 1 ≤ s) (hz : a s = 0) (hd : d < 2 * s + 1)
  (hprev : ∀ j < d, (2 * s + 1 - j).gcd (3 * (2 * s + 1) + 2) = 1)
  (hg : 1 < (2 * s + 1 - d).gcd (3 * (2 * s + 1) + 2)) :
  ∃ h t,
    0 < h ∧
      h ∣ a (s + d + 2) ∧
        t ≤ 3 ∧ 2 * (s + d + 2) + 1 = a (s + d + 2) + t * h + 2 ∧ s + d + 2 + a (s + d + 2) ≤ 6 * a (s + d + 2) + 3
```

- `SmallPrefix.prime_2` · line 665 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
SmallPrefix.prime_2 : Nat.Prime 2
```

- `SmallPrefix.prime_3` · line 667 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
SmallPrefix.prime_3 : Nat.Prime 3
```

- `SmallPrefix.prime_5` · line 669 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
SmallPrefix.prime_5 : Nat.Prime 5
```

71 more declarations are in [`Scratch.lean`](lean/Scratch.lean).

### [`Sharp.lean`](lean/unverified/Sharp.lean)

**unverified (not standalone, imports `Advanced.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Advanced'

- `jump_chain_bad_seed_bound_sharp` · line 4 · unverified · axioms unavailable

```lean
theorem jump_chain_bad_seed_bound_sharp {p j x C : ℕ} (hc : JumpChain p j x C)
    (hp : 10000 < p) (hcomp : ¬ (3*x+C).Prime) (hbad : x < (3*x+C).minFac) :
    p ≤ 128*(2^j)^2
```

- `jump_chain_safe_of_prefix_sharp` · line 31 · unverified · axioms unavailable

```lean
theorem jump_chain_safe_of_prefix_sharp (s j x C N : ℕ) (hs : 1 ≤ s) (hz : a s = 0)
    (hc : JumpChain (2*s+1) j x C) (hN0 : 15001 ≤ N)
    (hN : 192*(2^j)^2 ≤ N) (hprefix : Prefix N) :
    ¬ (3*x+C).Prime → (3*x+C).minFac ≤ x
```

### [`StrongerCounterexample.lean`](lean/unverified/StrongerCounterexample.lean)

**unverified (not standalone, imports `Advanced.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Advanced'

- `stronger_hypothetical_composite_family` · line 4 · unverified · axioms unavailable

```lean
theorem stronger_hypothetical_composite_family (t : ℕ) :
    Nat.gcd (7613+9660*t) (22747+28980*t) = 23 ∧
    Nat.gcd (7590+9660*t) (22749+28980*t) = 3 ∧
    Nat.gcd (7587+9660*t) (22751+28980*t) = 1 ∧
    Nat.gcd (7586+9660*t) (22753+28980*t) = 1 ∧
    Nat.gcd (7585+9660*t) (22755+28980*t) = 7585+9660*t ∧
    ¬ (22757+28980*t).Prime ∧ ¬ (37971+48300*t).Prime
```

### [`Tail117.lean`](lean/unverified/Tail117.lean)

**unverified (not standalone, imports `Continuation117.lean`) — fails, imports an unchecked sibling.**

First error

> unknown module prefix 'Continuation117'

- `chain_lower_neighbor_composite` · line 5 · unverified · axioms unavailable

```lean
theorem chain_lower_neighbor_composite {p j x C : ℕ} (hp : 3 ≤ p)
    (hc : JumpChain p j x C) : ¬ (3*x+C-2).Prime
```

- `candidate_lower_neighbor_composite` · line 33 · unverified · axioms unavailable

```lean
theorem candidate_lower_neighbor_composite (n : ℕ) (hn : 3 ≤ n) :
    ¬ (2*a n+2*n-1).Prime
```

- `zero_lower_neighbor_composite` · line 40 · unverified · axioms unavailable

```lean
theorem zero_lower_neighbor_composite (n : ℕ) (hn : 3 ≤ n) (hz : a n = 0) :
    ¬ (2*n-1).Prime
```

- `jump_coprime_candidate` · line 48 · unverified · axioms unavailable

```lean
theorem jump_coprime_candidate (x C d : ℕ) (hd : d < x)
    (hodd : Odd (3*x+C)) :
    Nat.Coprime (Nat.gcd (x-d) (3*x+C))
      (3*(x-d-Nat.gcd (x-d) (3*x+C))+C+3*d+Nat.gcd (x-d) (3*x+C)+2)
```

- `consecutive_jump_gcds_coprime` · line 67 · unverified · axioms unavailable

```lean
theorem consecutive_jump_gcds_coprime (x C d e : ℕ) (hd : d < x)
    (hodd : Odd (3*x+C)) :
    let g
```

- `jump_chain_bad_seed_bound_sharp` · line 77 · unverified · axioms unavailable

```lean
theorem jump_chain_bad_seed_bound_sharp {p j x C : ℕ} (hc : JumpChain p j x C)
    (hp : 10000 < p) (hcomp : ¬ (3*x+C).Prime) (hbad : x < (3*x+C).minFac) :
    p ≤ 128*(2^j)^2
```

- `jump_chain_safe_of_prefix_sharp` · line 104 · unverified · axioms unavailable

```lean
theorem jump_chain_safe_of_prefix_sharp (s j x C N : ℕ) (hs : 1 ≤ s) (hz : a s = 0)
    (hc : JumpChain (2*s+1) j x C) (hN0 : 15001 ≤ N)
    (hN : 192*(2^j)^2 ≤ N) (hprefix : Prefix N) :
    ¬ (3*x+C).Prime → (3*x+C).minFac ≤ x
```

- `jump_chain_safe_88` · line 126 · unverified · axioms unavailable

```lean
theorem jump_chain_safe_88 (s j x C : ℕ) (hs : 1 ≤ s) (hz : a s = 0)
    (hc : JumpChain (2*s+1) j x C) (hj : j ≤ 88) :
    ¬ (3*x+C).Prime → (3*x+C).minFac ≤ x
```

- `main_iff_jumps_over_88` · line 136 · unverified · axioms unavailable

```lean
theorem main_iff_jumps_over_88 :
    (∀ n : ℕ, 1 ≤ n → a n = 0 → (2*n+1).Prime) ↔
    (∀ s j x C : ℕ, 1 ≤ s → a s = 0 → JumpChain (2*s+1) j x C →
      88 < j → ¬ (3*x+C).Prime → (3*x+C).minFac ≤ x)
```

- `stronger_hypothetical_composite_family` · line 157 · unverified · axioms unavailable

```lean
theorem stronger_hypothetical_composite_family (t : ℕ) :
    Nat.gcd (7613+9660*t) (22747+28980*t) = 23 ∧
    Nat.gcd (7590+9660*t) (22749+28980*t) = 3 ∧
    Nat.gcd (7587+9660*t) (22751+28980*t) = 1 ∧
    Nat.gcd (7586+9660*t) (22753+28980*t) = 1 ∧
    Nat.gcd (7585+9660*t) (22755+28980*t) = 7585+9660*t ∧
    ¬ (22757+28980*t).Prime ∧ ¬ (37971+48300*t).Prime
```

### [`Salvage.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A261302/lean/unverified/Salvage.lean)

**unverified — fails.**

First error

> 20-minute limit reached

- `recurrence` · line 34 · unverified · axioms unavailable

```lean
theorem recurrence (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (2*n+1) : ℤ))
```

- `step` · line 40 · unverified · axioms unavailable

```lean
theorem step (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n) :
    a (n+1) = a n - Nat.gcd (a n) (2*n+1)
```

- `restart` · line 45 · unverified · axioms unavailable

```lean
theorem restart (n : ℕ) (hn : 1 ≤ n) (ha : a n = 0) :
    a (n+1) = 2*n+1
```

- `gcd_odd` · line 50 · unverified · axioms unavailable

```lean
theorem gcd_odd (n : ℕ) : Odd (Nat.gcd (a n) (2*n+1))
```

- `parity` · line 53 · unverified · axioms unavailable

```lean
theorem parity (n : ℕ) : a n % 2 = n % 2
```

- `zero_even` · line 68 · unverified · axioms unavailable

```lean
theorem zero_even (n : ℕ) (hz : a n = 0) : n % 2 = 0
```

- `zero_candidate_mod_four` · line 72 · unverified · axioms unavailable

```lean
theorem zero_candidate_mod_four (n : ℕ) (hz : a n = 0) :
    (2*n+1) % 4 = 1
```

- `block_terminates` · line 78 · unverified · axioms unavailable

```lean
theorem block_terminates (k n : ℕ) (hn : 1 ≤ n) (hk : a n ≤ k) :
    ∃ t : ℕ, n ≤ t ∧ t ≤ n + k ∧ a t = 0
```

- `zeros_unbounded` · line 91 · unverified · axioms unavailable

```lean
theorem zeros_unbounded (N : ℕ) : ∃ n, N < n ∧ a n = 0
```

- `remainder_bound` · line 95 · unverified · axioms unavailable

```lean
theorem remainder_bound (n : ℕ) (hn : 1 ≤ n) : a n ≤ 2*n-1
```

- `zero_predecessor` · line 108 · unverified · axioms unavailable

```lean
theorem zero_predecessor (n : ℕ) (hn : 1 ≤ n) (hz : a (n+1) = 0) :
    0 < a n ∧ a n ∣ 2*n+1
```

- `local_invariant_counterexample` · line 119 · unverified · axioms unavailable

```lean
theorem local_invariant_counterexample :
    let n
```

- `gcd_candidate` · line 129 · unverified · axioms unavailable

```lean
theorem gcd_candidate (x n : ℕ) :
    Nat.gcd x (2*x+2*n+1) = Nat.gcd x (2*n+1)
```

- `prime_unit_step` · line 134 · unverified · axioms unavailable

```lean
theorem prime_unit_step (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n)
    (hp : (2*a n+2*n+1).Prime) :
    a (n+1) = a n-1
```

- `prime_stretch` · line 144 · unverified · axioms unavailable

```lean
theorem prime_stretch (n k : ℕ) (hn : 1 ≤ n)
    (hp : (2*a n+2*n+1).Prime) (hk : k ≤ a n) :
    a (n+k) = a n-k
```

- `prime_stretch_zero` · line 157 · unverified · axioms unavailable

```lean
theorem prime_stretch_zero (n : ℕ) (hn : 1 ≤ n)
    (hp : (2*a n+2*n+1).Prime) :
    a (n+a n) = 0 ∧ (2*(n+a n)+1).Prime
```

- `unit_stretch` · line 164 · unverified · axioms unavailable

```lean
theorem unit_stretch (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ a n)
    (hu : ∀ j < k, Nat.gcd (a n-j) (2*a n+2*n+1) = 1) :
    a (n+k) = a n-k
```

- `small_remainder_zero` · line 179 · unverified · axioms unavailable

```lean
theorem small_remainder_zero (n : ℕ) (hn : 1 ≤ n)
    (hm : a n < (2*a n+2*n+1).minFac) : a (n+a n) = 0
```

- `main_iff_factor_bound` · line 185 · unverified · axioms unavailable

```lean
theorem main_iff_factor_bound :
    (∀ n : ℕ, 1 ≤ n → a n = 0 → (2*n+1).Prime) ↔
    (∀ n : ℕ, 1 ≤ n → ¬ (2*a n+2*n+1).Prime →
      (2*a n+2*n+1).minFac ≤ a n)
```

- `unit_stretch_of_remainders` · line 203 · unverified · axioms unavailable

```lean
theorem unit_stretch_of_remainders (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ a n)
    (hm : ∀ q : ℕ, q.Prime → q ∣ 2*a n+2*n+1 → k ≤ a n % q) :
    ∀ j ≤ k, a (n+j) = a n-j
```

- `prefix_step` · line 223 · unverified · axioms unavailable

```lean
theorem prefix_step (n : ℕ) (h : Prefix n)
    (hs : a (n+1) = 0 → (2*(n+1)+1).Prime) : Prefix (n+1)
```

- `advance_stretch` · line 230 · unverified · axioms unavailable

```lean
theorem advance_stretch (n x k : ℕ) (hn : 1 ≤ n) (ha : a n = x)
    (hprefix : Prefix n) (hk : k ≤ x)
    (hm : ∀ q : ℕ, q.Prime → q ∣ 2*x+2*n+1 → k ≤ x % q)
    (hp : x = k → (2*x+2*n+1).Prime) :
    a (n+k) = x-k ∧ Prefix (n+k)
```

- `advance_once` · line 249 · unverified · axioms unavailable

```lean
theorem advance_once (n x y : ℕ) (hn : 1 ≤ n) (ha : a n = x)
    (hprefix : Prefix n)
    (hy : Int.natAbs ((x : ℤ)-(Nat.gcd x (2*n+1) : ℤ)) = y)
    (hp : y = 0 → (2*(n+1)+1).Prime) :
    a (n+1) = y ∧ Prefix (n+1)
```

- `first_jump_prime` · line 257 · unverified · axioms unavailable

```lean
theorem first_jump_prime (p d : ℕ) (hp : Odd p) (hd : d ≤ p)
    (hprev : ∀ j < d, Nat.gcd (p-j) (3*p+2) = 1)
    (hg : 1 < Nat.gcd (p-d) (3*p+2)) : (Nat.gcd (p-d) (3*p+2)).Prime
```

- `first_jump_before_factor` · line 296 · unverified · axioms unavailable

```lean
theorem first_jump_before_factor (p d q : ℕ) (hq : q.Prime)
    (hqD : q ∣ 3*p+2) (hprev : ∀ j < d, Nat.gcd (p-j) (3*p+2) = 1) :
    d ≤ p % q
```

- `first_jump_positive` · line 309 · unverified · axioms unavailable

```lean
theorem first_jump_positive (p d : ℕ) (hp : Odd p) (hd : d < p)
    (hprev : ∀ j < d, Nat.gcd (p-j) (3*p+2) = 1)
    (hg : 1 < Nat.gcd (p-d) (3*p+2)) :
    0 < p-d-Nat.gcd (p-d) (3*p+2)
```

- `first_jump_factor_bound` · line 349 · unverified · axioms unavailable

```lean
theorem first_jump_factor_bound (p d : ℕ) (hp : Odd p) (hd : d < p)
    (hprev : ∀ j < d, Nat.gcd (p-j) (3*p+2) = 1)
    (hg : 1 < Nat.gcd (p-d) (3*p+2)) :
    let g
```

- `square_bound_not_inductive` · line 399 · unverified · axioms unavailable

```lean
theorem square_bound_not_inductive :
    let n
```

- `prime_2` · line 416 · unverified · axioms unavailable

```lean
theorem prime_2 : Nat.Prime 2
```

- `prime_3` · line 418 · unverified · axioms unavailable

```lean
theorem prime_3 : Nat.Prime 3
```

- `prime_5` · line 420 · unverified · axioms unavailable

```lean
theorem prime_5 : Nat.Prime 5
```

- `prime_7` · line 422 · unverified · axioms unavailable

```lean
theorem prime_7 : Nat.Prime 7
```

- `prime_11` · line 424 · unverified · axioms unavailable

```lean
theorem prime_11 : Nat.Prime 11
```

- `prime_13` · line 426 · unverified · axioms unavailable

```lean
theorem prime_13 : Nat.Prime 13
```

- `prime_17` · line 428 · unverified · axioms unavailable

```lean
theorem prime_17 : Nat.Prime 17
```

- `prime_19` · line 430 · unverified · axioms unavailable

```lean
theorem prime_19 : Nat.Prime 19
```

- `prime_23` · line 432 · unverified · axioms unavailable

```lean
theorem prime_23 : Nat.Prime 23
```

- `prime_29` · line 434 · unverified · axioms unavailable

```lean
theorem prime_29 : Nat.Prime 29
```

- `prime_31` · line 436 · unverified · axioms unavailable

```lean
theorem prime_31 : Nat.Prime 31
```

- `prime_37` · line 438 · unverified · axioms unavailable

```lean
theorem prime_37 : Nat.Prime 37
```

31,668 more declarations are in [`Salvage.lean`](https://github.com/12fn/open-math-progress/blob/03e5d706da79b2899fa5eda3c79a22876b7d5cfd/problems/oeis/A261302/lean/unverified/Salvage.lean).
