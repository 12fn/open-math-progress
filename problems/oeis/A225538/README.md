# oeis-a225538

A225538: Let r(n) denote the reverse of n. For every n, consider the sequence n1 = n + 1 + r(n+1), and for m >= 2, nm = n(m-1) + 1 + r(n(m-

[Left to Solve](https://lefttosolve.com/p/oeis-a225538) · [OEIS A225538](https://oeis.org/A225538)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T12:00:51Z
- Time spent · 143 min
- Outcome · released (gap)

**Approach.** Reduce the six exceptional starts to their common first image 8877. Study u_j=step^[j](8877)+1 through mirrored decimal sums and the exact carry transducer. Test recurrence invariants, finite boundary abstractions, regular languages, finite automaton synthesis, congruences with digit-length phases, unordered sum statistics, and position-weighted conservation laws. Formalize the valid reductions, obstruction lemmas, finite certificates, and general automaton soundness theorem.

**Where it broke.** The missing assertion is: for every j>=0, writing ds=Nat.digits 10 (step^[j](8877)+1), there exists i<ds.length with ds[i]+ds[ds.length-1-i]>=10. This is hypothesis H1 of reduction R2. The predicate that some mirrored sum is >=10 is not itself inductive (10501 is a checked counterexample to its preservation). No stronger invariant containing 8878 and preserved by jump has been established. In the automaton formulation, concrete Machine, product relation, and safe-state set satisfying the finite conditions and accepting [16,15] are still missing.

**Salvage.** Unrecorded.

**Closeness (self-estimate).** The finite classification of nonexceptional starts is already established by the merged finite reduction; all six exceptional starts have image 8877. The root theorem still requires one genuinely infinite orbit assertion. A kernel check of 1000 iterates and an external check of 10000000 iterates do not supply that assertion. The generic finite-automaton route is formalized, but no concrete certificate has been found.

**Recorded Lean result.** The target check reports REJECTED: lint: forbidden: 'sorry' for the unchanged theorem stub. All completed salvage lemmas compile; their axiom audit uses only propext, Classical.choice, and Quot.sound. The remaining obstacle is the unproved infinite carry assertion, not a remaining tactic error in the salvage.

**Dead-end summary.**

DEAD END: the permanent-carry assertion for the orbit from 8877 remains unproved.

Let u_j = step^[j](8877)+1. Then u_0=8878 and u_(j+1)=u_j+rev(u_j)+1.
Every exceptional start in the statement has first image 8877. The finite
nonexceptional cases reach a palindrome by step 23. The remaining statement
is that, for every j, at least one opposing decimal digit pair of u_j has
sum at least 10. The separate overflow-palindrome alternative (all opposing
sums in {0,11}) is handled by the merged R2.H2 partial proof.

No invariant proving the remaining assertion was found; this does not
prove that no such invariant exists. In particular,
having a large pair alone is not preserved: 10501 has a large pair, while
jump(10501) has none. This is a counterexample to that induction step, not
to the target.

The following useful results are proved in salvage.lean:

- The target implies that every iterate from 8877 is nonpalindromic. The
  first 1000 iterates are checked by ten composable kernel certificates.
- For every positive modulus m and digit-length period q, every desired
  length residue s, and every lower bound N, there is n>=N congruent to
  8877 modulo m with a(n)=1 and length(digits(n+1)) congruent to s modulo q.
  Thus fixed residue and length-phase information cannot certify the claim.
- a(74999299)=84 and a(9444467000005)=119. A hypothesis consisting only of
  the previous 100 nonpalindromic iterates does not extend universally.
- Addends 8878 and 7798 have the same multiset of opposing sums, but
  a(7797)=15. An invariant certifying nontermination must retain more than
  this multiset.
- The 24-pair boundary abstraction at u_101 has a certified 110-step path
  to an all-small state. No invariant closed under both unconstrained
  middle-carry choices can force a large pair in every such boundary state.
- A general automaton theorem proves the infinite carry assertion from a
  product certificate, a safe-state certificate, and acceptance of 8878.
  The product checks reduce to a finite enumeration of 44 carry frames.
  The missing object is a concrete automaton satisfying these conditions.
- A proposed position-weighted local conservation law cannot give a
  nonzero initial charge: four transitions force both w(15) and w(16) to
  vanish over every commutative ring.

External decimal simulation found no palindrome in 10000000 steps; the
last addend has 4271159 digits. At index 683582, its actual orbit already
needs more than 32 exterior opposing pairs to witness a carry. These
computations are evidence only. They are not used as infinite proof steps.

The attempted searches include backward carry-language automata, forward
regular-language approximations, bounded boundary searches, histories of
length-growth bits with the modulo-9 phase, finite-automaton synthesis,
and exact integer reachability. The normalized small-automaton searches and the guided eight-state search
reported no model; larger searches through 24 states returned unknown.
The bounded and unbounded carry searches produced no certificate. Exact
integer reachability also reached its timeout. Full outcomes are recorded
in failure.json and search-results.json. No reduction to a distinct
well-known open problem was established, so this is recorded as a gap.

The target file remains the original unproved stub. Its check is rejected
for `sorry`; no completed proof of the target is claimed. The salvage file
contains no `sorry`, `native_decide`, or new axiom. Its audit uses only
propext, Classical.choice, and Quot.sound.

**Logged details.**

- 2026-12-09T12:00:51Z · released · 143m

**Lean files.** [`AutomatonCertificate.lean`](lean/AutomatonCertificate.lean), [`Checks.lean`](lean/unverified/Checks.lean), [`FiniteAutomaton.lean`](lean/FiniteAutomaton.lean), [`Histogram.lean`](lean/Histogram.lean), [`Length.lean`](lean/Length.lean), [`Modular.lean`](lean/Modular.lean), [`ModularChecks.lean`](lean/unverified/ModularChecks.lean), [`SalvageAudit.lean`](lean/SalvageAudit.lean), [`Scratch.lean`](lean/Scratch.lean), [`Segments.lean`](lean/Segments.lean), [`TenThousand.lean`](lean/unverified/TenThousand.lean), [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`AutomatonCertificate.lean`](lean/AutomatonCertificate.lean)

**verified.**

- `AutomatonCertificate.cols_wrap` · line 47 · verified · axioms `propext`

```lean
AutomatonCertificate.cols_wrap (a b : ℕ) (w : AutomatonCertificate.Word) :
  AutomatonCertificate.cols (AutomatonCertificate.wrap a w b) =
    AutomatonCertificate.wrap (a + b) (AutomatonCertificate.cols w) (a + b)
```

- `AutomatonCertificate.cols_bound` · line 52 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.cols_bound {w : AutomatonCertificate.Word} (hw : AutomatonCertificate.small w) (s : ℕ) :
  s ∈ AutomatonCertificate.cols w → s ≤ 18
```

- `AutomatonCertificate.add_length` · line 71 · verified · axioms `propext`

```lean
AutomatonCertificate.add_length (p : ℕ) (ss : AutomatonCertificate.Word) :
  List.length (AutomatonCertificate.addCols p ss).1 = List.length ss
```

- `AutomatonCertificate.add_small` · line 78 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.add_small (p : ℕ) (ss : AutomatonCertificate.Word) :
  AutomatonCertificate.small (AutomatonCertificate.addCols p ss).1
```

- `AutomatonCertificate.carry_bound` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.carry_bound {p : ℕ} (hp : p ≤ 1) (ss : AutomatonCertificate.Word) (hs : ∀ s ∈ ss, s ≤ 18) :
  (AutomatonCertificate.addCols p ss).2 ≤ 1
```

- `AutomatonCertificate.add_append` · line 97 · verified · axioms `propext`

```lean
AutomatonCertificate.add_append (p : ℕ) (ss ts : AutomatonCertificate.Word) :
  AutomatonCertificate.addCols p (ss ++ ts) =
    have z := AutomatonCertificate.addCols p ss;
    have u := AutomatonCertificate.addCols z.2 ts;
    (z.1 ++ u.1, u.2)
```

- `AutomatonCertificate.add_value` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.add_value (p : ℕ) (ss : AutomatonCertificate.Word) :
  Nat.ofDigits 10 (AutomatonCertificate.addCols p ss).1 + 10 ^ List.length ss * (AutomatonCertificate.addCols p ss).2 =
    Nat.ofDigits 10 ss + p
```

- `AutomatonCertificate.decimal_jump` · line 132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.decimal_jump (u : ℕ) :
  have w := Nat.digits 10 u;
  have z := AutomatonCertificate.addCols 1 (AutomatonCertificate.cols w);
  z.2 ≤ 1 ∧ Nat.digits 10 (AutomatonCertificate.jump u) = z.1 ++ (AutomatonCertificate.initial z.2).extra.toList
```

- `AutomatonCertificate.recognizes_nil` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.recognizes_nil.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q) (q : Q) :
  AutomatonCertificate.recognizes M q [] = M.even q
```

- `AutomatonCertificate.recognizes_singleton` · line 189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.recognizes_singleton.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q) (q : Q) (d : ℕ) :
  AutomatonCertificate.recognizes M q [d] = M.odd q d
```

- `AutomatonCertificate.recognizes_wrap` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.recognizes_wrap.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q) (q : Q) (a b : ℕ)
  (w : AutomatonCertificate.Word) :
  AutomatonCertificate.recognizes M q (AutomatonCertificate.wrap a w b) =
    AutomatonCertificate.recognizes M (M.next q (a + b)) w
```

- `AutomatonCertificate.ProductCertificate.empty` · line 206 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.ProductCertificate.empty.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q}
  {R : Q → AutomatonCertificate.Frame → Q → Prop} (self : AutomatonCertificate.ProductCertificate M R) (qi : Q)
  (f : AutomatonCertificate.Frame) (qo : Q) :
  R qi f qo → f.lo = f.hi → M.even qi → AutomatonCertificate.recognizes M qo f.extra.toList
```

- `AutomatonCertificate.ProductCertificate.center` · line 208 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.ProductCertificate.center.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q}
  {R : Q → AutomatonCertificate.Frame → Q → Prop} (self : AutomatonCertificate.ProductCertificate M R) (qi : Q)
  (f : AutomatonCertificate.Frame) (qo : Q) (d : ℕ) :
  R qi f qo →
    d < 10 →
      (2 * d + f.lo) / 10 = f.hi →
        M.odd qi d → AutomatonCertificate.recognizes M qo ([(2 * d + f.lo) % 10] ++ f.extra.toList)
```

- `AutomatonCertificate.ProductCertificate.edge` · line 210 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.ProductCertificate.edge.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q}
  {R : Q → AutomatonCertificate.Frame → Q → Prop} (self : AutomatonCertificate.ProductCertificate M R) (qi : Q)
  (f : AutomatonCertificate.Frame) (qo : Q) (s r : ℕ) :
  R qi f qo →
    s ≤ 18 →
      r ≤ 1 →
        (s + r) / 10 = f.hi →
          R (M.next qi s) (AutomatonCertificate.innerFrame f s r) (M.next qo (AutomatonCertificate.outerSum f s r))
```

- `AutomatonCertificate.product_sound` · line 214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.product_sound.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q)
  (R : Q → AutomatonCertificate.Frame → Q → Prop) (H : AutomatonCertificate.ProductCertificate M R)
  (w : AutomatonCertificate.Word) (hw : AutomatonCertificate.small w) (qi qo : Q) (f : AutomatonCertificate.Frame)
  (hf : f.lo ≤ 1) (hr : R qi f qo) (hc : (AutomatonCertificate.addCols f.lo (AutomatonCertificate.cols w)).2 = f.hi)
  (ha : AutomatonCertificate.recognizes M qi w) :
  AutomatonCertificate.recognizes M qo
    ((AutomatonCertificate.addCols f.lo (AutomatonCertificate.cols w)).1 ++ f.extra.toList)
```

- `AutomatonCertificate.jump_recognizes` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.jump_recognizes.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q)
  (R : Q → AutomatonCertificate.Frame → Q → Prop) (H : AutomatonCertificate.ProductCertificate M R) (start : Q)
  (hi : ∀ q ≤ 1, R start (AutomatonCertificate.initial q) start) (u : ℕ)
  (ha : AutomatonCertificate.recognizes M start (Nat.digits 10 u)) :
  AutomatonCertificate.recognizes M start (Nat.digits 10 (AutomatonCertificate.jump u))
```

- `AutomatonCertificate.SafetyCertificate.next` · line 274 · verified · axioms none

```lean
AutomatonCertificate.SafetyCertificate.next.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q} {S : Q → Prop}
  (self : AutomatonCertificate.SafetyCertificate M S) (q : Q) (s : ℕ) : S q → s < 10 → S (M.next q s)
```

- `AutomatonCertificate.SafetyCertificate.even` · line 275 · verified · axioms none

```lean
AutomatonCertificate.SafetyCertificate.even.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q} {S : Q → Prop}
  (self : AutomatonCertificate.SafetyCertificate M S) (q : Q) : S q → ¬M.even q
```

- `AutomatonCertificate.SafetyCertificate.odd` · line 276 · verified · axioms none

```lean
AutomatonCertificate.SafetyCertificate.odd.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q} {S : Q → Prop}
  (self : AutomatonCertificate.SafetyCertificate M S) (q : Q) (d : ℕ) : S q → d < 5 → ¬M.odd q d
```

- `AutomatonCertificate.safety_sound` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.safety_sound.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q) (S : Q → Prop)
  (H : AutomatonCertificate.SafetyCertificate M S) (w : AutomatonCertificate.Word)
  (hw : ∀ s ∈ AutomatonCertificate.cols w, s < 10) (q : Q) (hq : S q) : ¬AutomatonCertificate.recognizes M q w
```

- `AutomatonCertificate.all_iterates_have_large_pair` · line 295 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.all_iterates_have_large_pair.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q)
  (R : Q → AutomatonCertificate.Frame → Q → Prop) (S : Q → Prop) (H : AutomatonCertificate.ProductCertificate M R)
  (HS : AutomatonCertificate.SafetyCertificate M S) (start : Q) (hstart : S start)
  (hi : ∀ q ≤ 1, R start (AutomatonCertificate.initial q) start) (u : ℕ)
  (hu : AutomatonCertificate.recognizes M start (Nat.digits 10 u)) (k : ℕ) :
  ∃ s ∈ AutomatonCertificate.cols (Nat.digits 10 (AutomatonCertificate.jump^[k] u)), 10 ≤ s
```

- `AutomatonCertificate.local_weighted_law_vanishes` · line 314 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.local_weighted_law_vanishes.{u_1} {K : Type u_1} [CommRing K] (w : ℕ → K)
  (lam : AutomatonCertificate.Frame → K) (zeta : K) (phi : AutomatonCertificate.Frame → K) (hlow : ∀ s < 10, w s = 0)
  (H :
    ∀ (f : AutomatonCertificate.Frame) (s r : ℕ),
      f.lo ≤ 1 →
        f.hi ≤ 1 →
          s ≤ 18 →
            r ≤ 1 →
              (s + r) / 10 = f.hi →
                w (AutomatonCertificate.outerSum f s r) - lam f * w s =
                  phi f - zeta * phi (AutomatonCertificate.innerFrame f s r)) :
  w 15 = 0 ∧ w 16 = 0
```

### [`Checks.lean`](lean/unverified/Checks.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.iterate_injective`

No named theorems or lemmas found.

### [`FiniteAutomaton.lean`](lean/FiniteAutomaton.lean)

**verified.**

- `AutomatonCertificate.cols_wrap` · line 47 · verified · axioms `propext`

```lean
AutomatonCertificate.cols_wrap (a b : ℕ) (w : AutomatonCertificate.Word) :
  AutomatonCertificate.cols (AutomatonCertificate.wrap a w b) =
    AutomatonCertificate.wrap (a + b) (AutomatonCertificate.cols w) (a + b)
```

- `AutomatonCertificate.cols_bound` · line 52 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.cols_bound {w : AutomatonCertificate.Word} (hw : AutomatonCertificate.small w) (s : ℕ) :
  s ∈ AutomatonCertificate.cols w → s ≤ 18
```

- `AutomatonCertificate.add_length` · line 71 · verified · axioms `propext`

```lean
AutomatonCertificate.add_length (p : ℕ) (ss : AutomatonCertificate.Word) :
  List.length (AutomatonCertificate.addCols p ss).1 = List.length ss
```

- `AutomatonCertificate.add_small` · line 78 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.add_small (p : ℕ) (ss : AutomatonCertificate.Word) :
  AutomatonCertificate.small (AutomatonCertificate.addCols p ss).1
```

- `AutomatonCertificate.carry_bound` · line 88 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.carry_bound {p : ℕ} (hp : p ≤ 1) (ss : AutomatonCertificate.Word) (hs : ∀ s ∈ ss, s ≤ 18) :
  (AutomatonCertificate.addCols p ss).2 ≤ 1
```

- `AutomatonCertificate.add_append` · line 97 · verified · axioms `propext`

```lean
AutomatonCertificate.add_append (p : ℕ) (ss ts : AutomatonCertificate.Word) :
  AutomatonCertificate.addCols p (ss ++ ts) =
    have z := AutomatonCertificate.addCols p ss;
    have u := AutomatonCertificate.addCols z.2 ts;
    (z.1 ++ u.1, u.2)
```

- `AutomatonCertificate.add_value` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.add_value (p : ℕ) (ss : AutomatonCertificate.Word) :
  Nat.ofDigits 10 (AutomatonCertificate.addCols p ss).1 + 10 ^ List.length ss * (AutomatonCertificate.addCols p ss).2 =
    Nat.ofDigits 10 ss + p
```

- `AutomatonCertificate.decimal_jump` · line 132 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.decimal_jump (u : ℕ) :
  have w := Nat.digits 10 u;
  have z := AutomatonCertificate.addCols 1 (AutomatonCertificate.cols w);
  z.2 ≤ 1 ∧ Nat.digits 10 (AutomatonCertificate.jump u) = z.1 ++ (AutomatonCertificate.initial z.2).extra.toList
```

- `AutomatonCertificate.recognizes_nil` · line 186 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.recognizes_nil.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q) (q : Q) :
  AutomatonCertificate.recognizes M q [] = M.even q
```

- `AutomatonCertificate.recognizes_singleton` · line 189 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.recognizes_singleton.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q) (q : Q) (d : ℕ) :
  AutomatonCertificate.recognizes M q [d] = M.odd q d
```

- `AutomatonCertificate.recognizes_wrap` · line 192 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.recognizes_wrap.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q) (q : Q) (a b : ℕ)
  (w : AutomatonCertificate.Word) :
  AutomatonCertificate.recognizes M q (AutomatonCertificate.wrap a w b) =
    AutomatonCertificate.recognizes M (M.next q (a + b)) w
```

- `AutomatonCertificate.ProductCertificate.empty` · line 206 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.ProductCertificate.empty.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q}
  {R : Q → AutomatonCertificate.Frame → Q → Prop} (self : AutomatonCertificate.ProductCertificate M R) (qi : Q)
  (f : AutomatonCertificate.Frame) (qo : Q) :
  R qi f qo → f.lo = f.hi → M.even qi → AutomatonCertificate.recognizes M qo f.extra.toList
```

- `AutomatonCertificate.ProductCertificate.center` · line 208 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.ProductCertificate.center.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q}
  {R : Q → AutomatonCertificate.Frame → Q → Prop} (self : AutomatonCertificate.ProductCertificate M R) (qi : Q)
  (f : AutomatonCertificate.Frame) (qo : Q) (d : ℕ) :
  R qi f qo →
    d < 10 →
      (2 * d + f.lo) / 10 = f.hi →
        M.odd qi d → AutomatonCertificate.recognizes M qo ([(2 * d + f.lo) % 10] ++ f.extra.toList)
```

- `AutomatonCertificate.ProductCertificate.edge` · line 210 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.ProductCertificate.edge.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q}
  {R : Q → AutomatonCertificate.Frame → Q → Prop} (self : AutomatonCertificate.ProductCertificate M R) (qi : Q)
  (f : AutomatonCertificate.Frame) (qo : Q) (s r : ℕ) :
  R qi f qo →
    s ≤ 18 →
      r ≤ 1 →
        (s + r) / 10 = f.hi →
          R (M.next qi s) (AutomatonCertificate.innerFrame f s r) (M.next qo (AutomatonCertificate.outerSum f s r))
```

- `AutomatonCertificate.product_sound` · line 214 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.product_sound.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q)
  (R : Q → AutomatonCertificate.Frame → Q → Prop) (H : AutomatonCertificate.ProductCertificate M R)
  (w : AutomatonCertificate.Word) (hw : AutomatonCertificate.small w) (qi qo : Q) (f : AutomatonCertificate.Frame)
  (hf : f.lo ≤ 1) (hr : R qi f qo) (hc : (AutomatonCertificate.addCols f.lo (AutomatonCertificate.cols w)).2 = f.hi)
  (ha : AutomatonCertificate.recognizes M qi w) :
  AutomatonCertificate.recognizes M qo
    ((AutomatonCertificate.addCols f.lo (AutomatonCertificate.cols w)).1 ++ f.extra.toList)
```

- `AutomatonCertificate.jump_recognizes` · line 263 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.jump_recognizes.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q)
  (R : Q → AutomatonCertificate.Frame → Q → Prop) (H : AutomatonCertificate.ProductCertificate M R) (start : Q)
  (hi : ∀ q ≤ 1, R start (AutomatonCertificate.initial q) start) (u : ℕ)
  (ha : AutomatonCertificate.recognizes M start (Nat.digits 10 u)) :
  AutomatonCertificate.recognizes M start (Nat.digits 10 (AutomatonCertificate.jump u))
```

- `AutomatonCertificate.SafetyCertificate.next` · line 274 · verified · axioms none

```lean
AutomatonCertificate.SafetyCertificate.next.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q} {S : Q → Prop}
  (self : AutomatonCertificate.SafetyCertificate M S) (q : Q) (s : ℕ) : S q → s < 10 → S (M.next q s)
```

- `AutomatonCertificate.SafetyCertificate.even` · line 275 · verified · axioms none

```lean
AutomatonCertificate.SafetyCertificate.even.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q} {S : Q → Prop}
  (self : AutomatonCertificate.SafetyCertificate M S) (q : Q) : S q → ¬M.even q
```

- `AutomatonCertificate.SafetyCertificate.odd` · line 276 · verified · axioms none

```lean
AutomatonCertificate.SafetyCertificate.odd.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q} {S : Q → Prop}
  (self : AutomatonCertificate.SafetyCertificate M S) (q : Q) (d : ℕ) : S q → d < 5 → ¬M.odd q d
```

- `AutomatonCertificate.safety_sound` · line 278 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.safety_sound.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q) (S : Q → Prop)
  (H : AutomatonCertificate.SafetyCertificate M S) (w : AutomatonCertificate.Word)
  (hw : ∀ s ∈ AutomatonCertificate.cols w, s < 10) (q : Q) (hq : S q) : ¬AutomatonCertificate.recognizes M q w
```

- `AutomatonCertificate.all_iterates_have_large_pair` · line 295 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.all_iterates_have_large_pair.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q)
  (R : Q → AutomatonCertificate.Frame → Q → Prop) (S : Q → Prop) (H : AutomatonCertificate.ProductCertificate M R)
  (HS : AutomatonCertificate.SafetyCertificate M S) (start : Q) (hstart : S start)
  (hi : ∀ q ≤ 1, R start (AutomatonCertificate.initial q) start) (u : ℕ)
  (hu : AutomatonCertificate.recognizes M start (Nat.digits 10 u)) (k : ℕ) :
  ∃ s ∈ AutomatonCertificate.cols (Nat.digits 10 (AutomatonCertificate.jump^[k] u)), 10 ≤ s
```

- `AutomatonCertificate.local_weighted_law_vanishes` · line 314 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.local_weighted_law_vanishes.{u_1} {K : Type u_1} [CommRing K] (w : ℕ → K)
  (lam : AutomatonCertificate.Frame → K) (zeta : K) (phi : AutomatonCertificate.Frame → K) (hlow : ∀ s < 10, w s = 0)
  (H :
    ∀ (f : AutomatonCertificate.Frame) (s r : ℕ),
      f.lo ≤ 1 →
        f.hi ≤ 1 →
          s ≤ 18 →
            r ≤ 1 →
              (s + r) / 10 = f.hi →
                w (AutomatonCertificate.outerSum f s r) - lam f * w s =
                  phi f - zeta * phi (AutomatonCertificate.innerFrame f s r)) :
  w 15 = 0 ∧ w 16 = 0
```

- `AutomatonCertificate.Finite.end0_sound` · line 371 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.Finite.end0_sound.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q) (q : Q)
  (e : Option ℕ) : AutomatonCertificate.Finite.end0 M q e ↔ AutomatonCertificate.recognizes M q e.toList
```

- `AutomatonCertificate.Finite.end1_sound` · line 374 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.Finite.end1_sound.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q) (q : Q) (v : ℕ)
  (e : Option ℕ) : AutomatonCertificate.Finite.end1 M q v e ↔ AutomatonCertificate.recognizes M q ([v] ++ e.toList)
```

- `AutomatonCertificate.Finite.conditions_sound` · line 393 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.Finite.conditions_sound.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q)
  (allowed : Q → Fin 44 → Q → Prop) (H : AutomatonCertificate.Finite.Conditions M allowed) :
  AutomatonCertificate.ProductCertificate M (AutomatonCertificate.Finite.relation allowed)
```

- `AutomatonCertificate.Finite.trivial_conditions` · line 414 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.Finite.trivial_conditions :
  AutomatonCertificate.Finite.Conditions AutomatonCertificate.Finite.trivialMachine
    AutomatonCertificate.Finite.trivialAllowed
```

### [`Histogram.lean`](lean/Histogram.lean)

**verified.**

- `HistogramInvestigation.same_pair_histogram` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HistogramInvestigation.same_pair_histogram :
  HistogramInvestigation.pairHistogram 8878 = HistogramInvestigation.pairHistogram 7798
```

- `HistogramInvestigation.swapped_first_pal` · line 46 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HistogramInvestigation.swapped_first_pal : IsPal (step^[15] 7797)
```

- `HistogramInvestigation.swapped_no_earlier` · line 52 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HistogramInvestigation.swapped_no_earlier (k : Fin 14) : ¬IsPal (step^[↑k + 1] 7797)
```

- `HistogramInvestigation.swapped_value` · line 56 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HistogramInvestigation.swapped_value : a 7797 = 15
```

- `HistogramInvestigation.no_pair_histogram_certificate` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HistogramInvestigation.no_pair_histogram_certificate :
  ¬∃ P,
      P (HistogramInvestigation.pairHistogram 8878) ∧
        ∀ (n : ℕ), P (HistogramInvestigation.pairHistogram (n + 1)) → OMA.S_oeis_a225538.a n = 0
```

### [`Length.lean`](lean/Length.lean)

**verified.**

- `ModularInvestigation.separated_digits` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.separated_digits (d : ℕ) (t : List ℕ) (hd : d < 9) (ht : ∀ x ∈ t, x < 10) :
  Nat.digits 10 (Nat.ofDigits 10 (ModularInvestigation.separatedWord d t)) = ModularInvestigation.separatedWord d t
```

- `ModularInvestigation.separated_value` · line 59 · verified · axioms `propext`

```lean
ModularInvestigation.separated_value (d : ℕ) (t : List ℕ) :
  Nat.ofDigits 10 (ModularInvestigation.separatedWord d t) = 10 ^ (2 * (t.length + 1)) + d + 10 * Nat.ofDigits 10 t
```

- `ModularInvestigation.separated_palindrome` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.separated_palindrome (d : ℕ) (t : List ℕ) (hd : d < 9) (ht : ∀ x ∈ t, x < 10) :
  IsPal
    (Nat.ofDigits 10 (ModularInvestigation.separatedWord d t) +
      rev (Nat.ofDigits 10 (ModularInvestigation.separatedWord d t)))
```

- `ModularInvestigation.separated_numeric` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.separated_numeric (k a : ℕ) (ha : a < 10 ^ (k + 1)) (hd : a % 10 < 9) :
  IsPal (10 ^ (2 * (k + 1)) + a + rev (10 ^ (2 * (k + 1)) + a))
```

- `ModularInvestigation.residue_adjustment` · line 112 · verified · axioms `Quot.sound`, `propext`

```lean
ModularInvestigation.residue_adjustment (m B : ℕ) (hm : 0 < m) (hB : B % 10 = 0) :
  ∃ a < 2 * m, a % 10 < 9 ∧ (B + a) % m = 8878 % m
```

- `ModularInvestigation.first_pal_value` · line 142 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.first_pal_value (n : ℕ) (hp : IsPal (step n)) : a n = 1
```

- `ModularInvestigation.arbitrarily_large_first_pal_in_residue` · line 150 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.arbitrarily_large_first_pal_in_residue (m N : ℕ) (hm : 0 < m) :
  ∃ n, N ≤ n ∧ n % m = 8877 % m ∧ a n = 1
```

- `ModularInvestigation.every_modulus_has_first_pal` · line 181 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.every_modulus_has_first_pal (m : ℕ) (hm : 0 < m) : ∃ n, n % m = 8877 % m ∧ a n = 1
```

- `LengthInvestigation.padded_digits` · line 198 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
LengthInvestigation.padded_digits (d : ℕ) (t : List ℕ) (r : ℕ) (hd : d < 9) (ht : ∀ x ∈ t, x < 10) :
  Nat.digits 10 (Nat.ofDigits 10 (LengthInvestigation.paddedWord d t r)) = LengthInvestigation.paddedWord d t r
```

- `LengthInvestigation.padded_value` · line 213 · verified · axioms `propext`

```lean
LengthInvestigation.padded_value (d : ℕ) (t : List ℕ) (r : ℕ) :
  Nat.ofDigits 10 (LengthInvestigation.paddedWord d t r) = 10 ^ (2 * (t.length + 1) + r) + d + 10 * Nat.ofDigits 10 t
```

- `LengthInvestigation.padded_palindrome` · line 220 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
LengthInvestigation.padded_palindrome (d : ℕ) (t : List ℕ) (r : ℕ) (hd : d < 9) (ht : ∀ x ∈ t, x < 10) :
  IsPal
    (Nat.ofDigits 10 (LengthInvestigation.paddedWord d t r) +
      rev (Nat.ofDigits 10 (LengthInvestigation.paddedWord d t r)))
```

- `LengthInvestigation.padded_numeric` · line 248 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
LengthInvestigation.padded_numeric (k a r : ℕ) (ha : a < 10 ^ (k + 1)) (hd : a % 10 < 9) :
  IsPal (10 ^ (2 * (k + 1) + r) + a + rev (10 ^ (2 * (k + 1) + r) + a)) ∧
    (Nat.digits 10 (10 ^ (2 * (k + 1) + r) + a)).length = 2 * (k + 1) + r + 1
```

- `LengthInvestigation.arbitrarily_large_first_pal_in_residue_and_length` · line 271 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
LengthInvestigation.arbitrarily_large_first_pal_in_residue_and_length (m N q s : ℕ) (hm : 0 < m) (hq : 0 < q) :
  ∃ n, N ≤ n ∧ n % m = 8877 % m ∧ a n = 1 ∧ (Nat.digits 10 (n + 1)).length % q = s % q
```

- `LengthInvestigation.no_eventual_residue_length_certificate` · line 321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
LengthInvestigation.no_eventual_residue_length_certificate (m q N : ℕ) (hm : 0 < m) (hq : 0 < q) :
  ¬∃ P,
      P (8877 % m) (4 % q) ∧
        ∀ (n : ℕ), N ≤ n → P (n % m) ((Nat.digits 10 (n + 1)).length % q) → OMA.S_oeis_a225538.a n = 0
```

### [`Modular.lean`](lean/Modular.lean)

**verified.**

- `ModularInvestigation.separated_digits` · line 44 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.separated_digits (d : ℕ) (t : List ℕ) (hd : d < 9) (ht : ∀ x ∈ t, x < 10) :
  Nat.digits 10 (Nat.ofDigits 10 (ModularInvestigation.separatedWord d t)) = ModularInvestigation.separatedWord d t
```

- `ModularInvestigation.separated_value` · line 59 · verified · axioms `propext`

```lean
ModularInvestigation.separated_value (d : ℕ) (t : List ℕ) :
  Nat.ofDigits 10 (ModularInvestigation.separatedWord d t) = 10 ^ (2 * (t.length + 1)) + d + 10 * Nat.ofDigits 10 t
```

- `ModularInvestigation.separated_palindrome` · line 66 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.separated_palindrome (d : ℕ) (t : List ℕ) (hd : d < 9) (ht : ∀ x ∈ t, x < 10) :
  IsPal
    (Nat.ofDigits 10 (ModularInvestigation.separatedWord d t) +
      rev (Nat.ofDigits 10 (ModularInvestigation.separatedWord d t)))
```

- `ModularInvestigation.separated_numeric` · line 96 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.separated_numeric (k a : ℕ) (ha : a < 10 ^ (k + 1)) (hd : a % 10 < 9) :
  IsPal (10 ^ (2 * (k + 1)) + a + rev (10 ^ (2 * (k + 1)) + a))
```

- `ModularInvestigation.residue_adjustment` · line 113 · verified · axioms `Quot.sound`, `propext`

```lean
ModularInvestigation.residue_adjustment (m B : ℕ) (hm : 0 < m) (hB : B % 10 = 0) :
  ∃ a < 2 * m, a % 10 < 9 ∧ (B + a) % m = 8878 % m
```

- `ModularInvestigation.first_pal_value` · line 145 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.first_pal_value (n : ℕ) (hp : IsPal (step n)) : a n = 1
```

- `ModularInvestigation.arbitrarily_large_first_pal_in_residue` · line 153 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.arbitrarily_large_first_pal_in_residue (m N : ℕ) (hm : 0 < m) :
  ∃ n, N ≤ n ∧ n % m = 8877 % m ∧ a n = 1
```

- `ModularInvestigation.every_modulus_has_first_pal` · line 184 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.every_modulus_has_first_pal (m : ℕ) (hm : 0 < m) : ∃ n, n % m = 8877 % m ∧ a n = 1
```

### [`ModularChecks.lean`](lean/unverified/ModularChecks.lean)

**unverified — fails.**

First error

> Unknown constant `Nat.ofDigits_replicate`

No named theorems or lemmas found.

### [`SalvageAudit.lean`](lean/SalvageAudit.lean)

**verified.**

- `Investigation.first_image` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.first_image : step 1895 = 8877
```

- `Investigation.zero_iff_no_pal` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.zero_iff_no_pal (n : ℕ) : a n = 0 ↔ ∀ (m : ℕ), 0 < m → ¬IsPal (step^[m] n)
```

- `Investigation.conjecture_requires_infinite_orbit` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.conjecture_requires_infinite_orbit
  (h : ∀ n ≤ 3983, OMA.S_oeis_a225538.a n = 0 ↔ n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983)
  (k : ℕ) : ¬IsPal (step^[k] 8877)
```

- `Investigation.shifted_step` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.shifted_step (n : ℕ) : step n + 1 = Investigation.jump (n + 1)
```

- `Investigation.shifted_iterate` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.shifted_iterate (k n : ℕ) : step^[k] n + 1 = Investigation.jump^[k] (n + 1)
```

- `Investigation.step_gt` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.step_gt (n : ℕ) : n < step n
```

- `Investigation.orbit_lower_bound` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.orbit_lower_bound (k n : ℕ) : n + k ≤ step^[k] n
```

- `Investigation.carry_can_disappear` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.carry_can_disappear : ¬Investigation.CarryFree 10501 ∧ Investigation.CarryFree (Investigation.jump 10501)
```

- `Investigation.delayed_palindrome` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.delayed_palindrome : IsPal (step^[84] 74999299)
```

- `Investigation.delayed_no_earlier` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.delayed_no_earlier (k : Fin 83) : ¬IsPal (step^[↑k + 1] 74999299)
```

- `Investigation.delayed_value` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.delayed_value : a 74999299 = 84
```

- `Investigation.rev_mod_nine` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.rev_mod_nine (n : ℕ) : rev n % 9 = n % 9
```

- `Investigation.step_mod_nine` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.step_mod_nine (n : ℕ) : (step n + 2) % 9 = 2 * (n + 2) % 9
```

- `Investigation.orbit_mod_nine` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.orbit_mod_nine (k n : ℕ) : (step^[k] n + 2) % 9 = 2 ^ k * (n + 2) % 9
```

- `Investigation.boundaryInitial_eq` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.boundaryInitial_eq :
  Investigation.boundaryInitial =
    List.take 24
      (List.zipWith (fun x1 x2 => x1 + x2) (Nat.digits 10 (Investigation.jump^[101] 8878))
        (Nat.digits 10 (Investigation.jump^[101] 8878)).reverse)
```

- `Investigation.boundaryPath_bits` · line 167 · verified · axioms none

```lean
Investigation.boundaryPath_bits (r : ℕ) : r ∈ Investigation.boundaryPath → r = 0 ∨ r = 1
```

- `Investigation.boundaryPath_small` · line 171 · verified · axioms none

```lean
Investigation.boundaryPath_small (s : ℕ) :
  s ∈ List.foldl Investigation.boundaryNext Investigation.boundaryInitial Investigation.boundaryPath → s < 10
```

- `Investigation.no_closed_boundary_invariant` · line 174 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.no_closed_boundary_invariant :
  ¬∃ I,
      Investigation.boundaryInitial ∈ I ∧
        (∀ s ∈ I, ∀ (r : ℕ), r = 0 ∨ r = 1 → Investigation.boundaryNext s r ∈ I) ∧ ∀ s ∈ I, ∃ d ∈ s, 10 ≤ d
```

- `Investigation.long_delayed_palindrome` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.long_delayed_palindrome : IsPal (step^[119] 9444467000005)
```

- `Investigation.long_delayed_no_earlier` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.long_delayed_no_earlier (k : Fin 118) : ¬IsPal (step^[↑k + 1] 9444467000005)
```

- `Investigation.long_delayed_value` · line 206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.long_delayed_value : a 9444467000005 = 119
```

- `Investigation.decimalDigits_eq` · line 225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.decimalDigits_eq (k n : ℕ) : Investigation.decimalDigits k n = Nat.digits 10 n
```

- `Investigation.prefixNonpal_sound` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.prefixNonpal_sound (k n : ℕ) (h : Investigation.prefixNonpal k n = true) (j : ℕ) :
  j < k → ¬IsPal (step^[j] n)
```

- `Segments.segment_sound` · line 267 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.segment_sound (k n t : ℕ) (h : Segments.segment k n = (t, true)) :
  step^[k] n = t ∧ ∀ j < k, ¬IsPal (step^[j] n)
```

- `Segments.chain` · line 288 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.chain {k l n t u : ℕ} (h : Segments.Segment k n t) (g : Segments.Segment l t u) : Segments.Segment (k + l) n u
```

- `Segments.part0` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part0 : Segments.Segment 100 Segments.state0 Segments.state1
```

- `Segments.part1` · line 314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part1 : Segments.Segment 100 Segments.state1 Segments.state2
```

- `Segments.part2` · line 315 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part2 : Segments.Segment 100 Segments.state2 Segments.state3
```

- `Segments.part3` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part3 : Segments.Segment 100 Segments.state3 Segments.state4
```

- `Segments.part4` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part4 : Segments.Segment 100 Segments.state4 Segments.state5
```

- `Segments.part5` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part5 : Segments.Segment 100 Segments.state5 Segments.state6
```

- `Segments.part6` · line 319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part6 : Segments.Segment 100 Segments.state6 Segments.state7
```

- `Segments.part7` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part7 : Segments.Segment 100 Segments.state7 Segments.state8
```

- `Segments.part8` · line 321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part8 : Segments.Segment 100 Segments.state8 Segments.state9
```

- `Segments.part9` · line 322 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part9 : Segments.Segment 100 Segments.state9 Segments.state10
```

- `Segments.orbit_first_thousand` · line 323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.orbit_first_thousand (k : ℕ) : k < 1000 → ¬IsPal (step^[k] 8877)
```

- `Investigation.orbit_first_thousand` · line 329 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.orbit_first_thousand (k : ℕ) : k < 1000 → ¬IsPal (step^[k] 8877)
```

- `ModularInvestigation.separated_digits` · line 340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.separated_digits (d : ℕ) (t : List ℕ) (hd : d < 9) (ht : ∀ x ∈ t, x < 10) :
  Nat.digits 10 (Nat.ofDigits 10 (ModularInvestigation.separatedWord d t)) = ModularInvestigation.separatedWord d t
```

- `ModularInvestigation.separated_value` · line 355 · verified · axioms `propext`

```lean
ModularInvestigation.separated_value (d : ℕ) (t : List ℕ) :
  Nat.ofDigits 10 (ModularInvestigation.separatedWord d t) = 10 ^ (2 * (t.length + 1)) + d + 10 * Nat.ofDigits 10 t
```

- `ModularInvestigation.separated_palindrome` · line 362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.separated_palindrome (d : ℕ) (t : List ℕ) (hd : d < 9) (ht : ∀ x ∈ t, x < 10) :
  IsPal
    (Nat.ofDigits 10 (ModularInvestigation.separatedWord d t) +
      rev (Nat.ofDigits 10 (ModularInvestigation.separatedWord d t)))
```

- `ModularInvestigation.separated_numeric` · line 391 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.separated_numeric (k a : ℕ) (ha : a < 10 ^ (k + 1)) (hd : a % 10 < 9) :
  IsPal (10 ^ (2 * (k + 1)) + a + rev (10 ^ (2 * (k + 1)) + a))
```

- `ModularInvestigation.residue_adjustment` · line 408 · verified · axioms `Quot.sound`, `propext`

```lean
ModularInvestigation.residue_adjustment (m B : ℕ) (hm : 0 < m) (hB : B % 10 = 0) :
  ∃ a < 2 * m, a % 10 < 9 ∧ (B + a) % m = 8878 % m
```

- `ModularInvestigation.first_pal_value` · line 438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.first_pal_value (n : ℕ) (hp : IsPal (step n)) : a n = 1
```

- `ModularInvestigation.arbitrarily_large_first_pal_in_residue` · line 446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.arbitrarily_large_first_pal_in_residue (m N : ℕ) (hm : 0 < m) :
  ∃ n, N ≤ n ∧ n % m = 8877 % m ∧ a n = 1
```

- `ModularInvestigation.every_modulus_has_first_pal` · line 477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.every_modulus_has_first_pal (m : ℕ) (hm : 0 < m) : ∃ n, n % m = 8877 % m ∧ a n = 1
```

- `LengthInvestigation.padded_digits` · line 494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
LengthInvestigation.padded_digits (d : ℕ) (t : List ℕ) (r : ℕ) (hd : d < 9) (ht : ∀ x ∈ t, x < 10) :
  Nat.digits 10 (Nat.ofDigits 10 (LengthInvestigation.paddedWord d t r)) = LengthInvestigation.paddedWord d t r
```

- `LengthInvestigation.padded_value` · line 509 · verified · axioms `propext`

```lean
LengthInvestigation.padded_value (d : ℕ) (t : List ℕ) (r : ℕ) :
  Nat.ofDigits 10 (LengthInvestigation.paddedWord d t r) = 10 ^ (2 * (t.length + 1) + r) + d + 10 * Nat.ofDigits 10 t
```

- `LengthInvestigation.padded_palindrome` · line 516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
LengthInvestigation.padded_palindrome (d : ℕ) (t : List ℕ) (r : ℕ) (hd : d < 9) (ht : ∀ x ∈ t, x < 10) :
  IsPal
    (Nat.ofDigits 10 (LengthInvestigation.paddedWord d t r) +
      rev (Nat.ofDigits 10 (LengthInvestigation.paddedWord d t r)))
```

- `LengthInvestigation.padded_numeric` · line 544 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
LengthInvestigation.padded_numeric (k a r : ℕ) (ha : a < 10 ^ (k + 1)) (hd : a % 10 < 9) :
  IsPal (10 ^ (2 * (k + 1) + r) + a + rev (10 ^ (2 * (k + 1) + r) + a)) ∧
    (Nat.digits 10 (10 ^ (2 * (k + 1) + r) + a)).length = 2 * (k + 1) + r + 1
```

- `LengthInvestigation.arbitrarily_large_first_pal_in_residue_and_length` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
LengthInvestigation.arbitrarily_large_first_pal_in_residue_and_length (m N q s : ℕ) (hm : 0 < m) (hq : 0 < q) :
  ∃ n, N ≤ n ∧ n % m = 8877 % m ∧ a n = 1 ∧ (Nat.digits 10 (n + 1)).length % q = s % q
```

- `LengthInvestigation.no_eventual_residue_length_certificate` · line 615 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
LengthInvestigation.no_eventual_residue_length_certificate (m q N : ℕ) (hm : 0 < m) (hq : 0 < q) :
  ¬∃ P,
      P (8877 % m) (4 % q) ∧
        ∀ (n : ℕ), N ≤ n → P (n % m) ((Nat.digits 10 (n + 1)).length % q) → OMA.S_oeis_a225538.a n = 0
```

- `AutomatonCertificate.cols_wrap` · line 639 · verified · axioms `propext`

```lean
AutomatonCertificate.cols_wrap (a b : ℕ) (w : AutomatonCertificate.Word) :
  AutomatonCertificate.cols (AutomatonCertificate.wrap a w b) =
    AutomatonCertificate.wrap (a + b) (AutomatonCertificate.cols w) (a + b)
```

- `AutomatonCertificate.cols_bound` · line 644 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.cols_bound {w : AutomatonCertificate.Word} (hw : AutomatonCertificate.small w) (s : ℕ) :
  s ∈ AutomatonCertificate.cols w → s ≤ 18
```

- `AutomatonCertificate.add_length` · line 663 · verified · axioms `propext`

```lean
AutomatonCertificate.add_length (p : ℕ) (ss : AutomatonCertificate.Word) :
  List.length (AutomatonCertificate.addCols p ss).1 = List.length ss
```

- `AutomatonCertificate.add_small` · line 670 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.add_small (p : ℕ) (ss : AutomatonCertificate.Word) :
  AutomatonCertificate.small (AutomatonCertificate.addCols p ss).1
```

- `AutomatonCertificate.carry_bound` · line 680 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.carry_bound {p : ℕ} (hp : p ≤ 1) (ss : AutomatonCertificate.Word) (hs : ∀ s ∈ ss, s ≤ 18) :
  (AutomatonCertificate.addCols p ss).2 ≤ 1
```

- `AutomatonCertificate.add_append` · line 689 · verified · axioms `propext`

```lean
AutomatonCertificate.add_append (p : ℕ) (ss ts : AutomatonCertificate.Word) :
  AutomatonCertificate.addCols p (ss ++ ts) =
    have z := AutomatonCertificate.addCols p ss;
    have u := AutomatonCertificate.addCols z.2 ts;
    (z.1 ++ u.1, u.2)
```

- `AutomatonCertificate.add_value` · line 699 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.add_value (p : ℕ) (ss : AutomatonCertificate.Word) :
  Nat.ofDigits 10 (AutomatonCertificate.addCols p ss).1 + 10 ^ List.length ss * (AutomatonCertificate.addCols p ss).2 =
    Nat.ofDigits 10 ss + p
```

- `AutomatonCertificate.decimal_jump` · line 724 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.decimal_jump (u : ℕ) :
  have w := Nat.digits 10 u;
  have z := AutomatonCertificate.addCols 1 (AutomatonCertificate.cols w);
  z.2 ≤ 1 ∧ Nat.digits 10 (AutomatonCertificate.jump u) = z.1 ++ (AutomatonCertificate.initial z.2).extra.toList
```

- `AutomatonCertificate.recognizes_nil` · line 778 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.recognizes_nil.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q) (q : Q) :
  AutomatonCertificate.recognizes M q [] = M.even q
```

- `AutomatonCertificate.recognizes_singleton` · line 781 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.recognizes_singleton.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q) (q : Q) (d : ℕ) :
  AutomatonCertificate.recognizes M q [d] = M.odd q d
```

- `AutomatonCertificate.recognizes_wrap` · line 784 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.recognizes_wrap.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q) (q : Q) (a b : ℕ)
  (w : AutomatonCertificate.Word) :
  AutomatonCertificate.recognizes M q (AutomatonCertificate.wrap a w b) =
    AutomatonCertificate.recognizes M (M.next q (a + b)) w
```

- `AutomatonCertificate.ProductCertificate.empty` · line 798 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.ProductCertificate.empty.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q}
  {R : Q → AutomatonCertificate.Frame → Q → Prop} (self : AutomatonCertificate.ProductCertificate M R) (qi : Q)
  (f : AutomatonCertificate.Frame) (qo : Q) :
  R qi f qo → f.lo = f.hi → M.even qi → AutomatonCertificate.recognizes M qo f.extra.toList
```

- `AutomatonCertificate.ProductCertificate.center` · line 800 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.ProductCertificate.center.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q}
  {R : Q → AutomatonCertificate.Frame → Q → Prop} (self : AutomatonCertificate.ProductCertificate M R) (qi : Q)
  (f : AutomatonCertificate.Frame) (qo : Q) (d : ℕ) :
  R qi f qo →
    d < 10 →
      (2 * d + f.lo) / 10 = f.hi →
        M.odd qi d → AutomatonCertificate.recognizes M qo ([(2 * d + f.lo) % 10] ++ f.extra.toList)
```

- `AutomatonCertificate.ProductCertificate.edge` · line 802 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.ProductCertificate.edge.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q}
  {R : Q → AutomatonCertificate.Frame → Q → Prop} (self : AutomatonCertificate.ProductCertificate M R) (qi : Q)
  (f : AutomatonCertificate.Frame) (qo : Q) (s r : ℕ) :
  R qi f qo →
    s ≤ 18 →
      r ≤ 1 →
        (s + r) / 10 = f.hi →
          R (M.next qi s) (AutomatonCertificate.innerFrame f s r) (M.next qo (AutomatonCertificate.outerSum f s r))
```

- `AutomatonCertificate.product_sound` · line 806 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.product_sound.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q)
  (R : Q → AutomatonCertificate.Frame → Q → Prop) (H : AutomatonCertificate.ProductCertificate M R)
  (w : AutomatonCertificate.Word) (hw : AutomatonCertificate.small w) (qi qo : Q) (f : AutomatonCertificate.Frame)
  (hf : f.lo ≤ 1) (hr : R qi f qo) (hc : (AutomatonCertificate.addCols f.lo (AutomatonCertificate.cols w)).2 = f.hi)
  (ha : AutomatonCertificate.recognizes M qi w) :
  AutomatonCertificate.recognizes M qo
    ((AutomatonCertificate.addCols f.lo (AutomatonCertificate.cols w)).1 ++ f.extra.toList)
```

- `AutomatonCertificate.jump_recognizes` · line 855 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.jump_recognizes.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q)
  (R : Q → AutomatonCertificate.Frame → Q → Prop) (H : AutomatonCertificate.ProductCertificate M R) (start : Q)
  (hi : ∀ q ≤ 1, R start (AutomatonCertificate.initial q) start) (u : ℕ)
  (ha : AutomatonCertificate.recognizes M start (Nat.digits 10 u)) :
  AutomatonCertificate.recognizes M start (Nat.digits 10 (AutomatonCertificate.jump u))
```

- `AutomatonCertificate.SafetyCertificate.next` · line 866 · verified · axioms none

```lean
AutomatonCertificate.SafetyCertificate.next.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q} {S : Q → Prop}
  (self : AutomatonCertificate.SafetyCertificate M S) (q : Q) (s : ℕ) : S q → s < 10 → S (M.next q s)
```

- `AutomatonCertificate.SafetyCertificate.even` · line 867 · verified · axioms none

```lean
AutomatonCertificate.SafetyCertificate.even.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q} {S : Q → Prop}
  (self : AutomatonCertificate.SafetyCertificate M S) (q : Q) : S q → ¬M.even q
```

- `AutomatonCertificate.SafetyCertificate.odd` · line 868 · verified · axioms none

```lean
AutomatonCertificate.SafetyCertificate.odd.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q} {S : Q → Prop}
  (self : AutomatonCertificate.SafetyCertificate M S) (q : Q) (d : ℕ) : S q → d < 5 → ¬M.odd q d
```

- `AutomatonCertificate.safety_sound` · line 870 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.safety_sound.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q) (S : Q → Prop)
  (H : AutomatonCertificate.SafetyCertificate M S) (w : AutomatonCertificate.Word)
  (hw : ∀ s ∈ AutomatonCertificate.cols w, s < 10) (q : Q) (hq : S q) : ¬AutomatonCertificate.recognizes M q w
```

- `AutomatonCertificate.all_iterates_have_large_pair` · line 887 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.all_iterates_have_large_pair.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q)
  (R : Q → AutomatonCertificate.Frame → Q → Prop) (S : Q → Prop) (H : AutomatonCertificate.ProductCertificate M R)
  (HS : AutomatonCertificate.SafetyCertificate M S) (start : Q) (hstart : S start)
  (hi : ∀ q ≤ 1, R start (AutomatonCertificate.initial q) start) (u : ℕ)
  (hu : AutomatonCertificate.recognizes M start (Nat.digits 10 u)) (k : ℕ) :
  ∃ s ∈ AutomatonCertificate.cols (Nat.digits 10 (AutomatonCertificate.jump^[k] u)), 10 ≤ s
```

- `AutomatonCertificate.local_weighted_law_vanishes` · line 906 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.local_weighted_law_vanishes.{u_1} {K : Type u_1} [CommRing K] (w : ℕ → K)
  (lam : AutomatonCertificate.Frame → K) (zeta : K) (phi : AutomatonCertificate.Frame → K) (hlow : ∀ s < 10, w s = 0)
  (H :
    ∀ (f : AutomatonCertificate.Frame) (s r : ℕ),
      f.lo ≤ 1 →
        f.hi ≤ 1 →
          s ≤ 18 →
            r ≤ 1 →
              (s + r) / 10 = f.hi →
                w (AutomatonCertificate.outerSum f s r) - lam f * w s =
                  phi f - zeta * phi (AutomatonCertificate.innerFrame f s r)) :
  w 15 = 0 ∧ w 16 = 0
```

- `HistogramInvestigation.same_pair_histogram` · line 929 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HistogramInvestigation.same_pair_histogram :
  HistogramInvestigation.pairHistogram 8878 = HistogramInvestigation.pairHistogram 7798
```

- `HistogramInvestigation.swapped_first_pal` · line 934 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HistogramInvestigation.swapped_first_pal : IsPal (step^[15] 7797)
```

- `HistogramInvestigation.swapped_no_earlier` · line 940 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HistogramInvestigation.swapped_no_earlier (k : Fin 14) : ¬IsPal (step^[↑k + 1] 7797)
```

- `HistogramInvestigation.swapped_value` · line 944 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HistogramInvestigation.swapped_value : a 7797 = 15
```

- `HistogramInvestigation.no_pair_histogram_certificate` · line 955 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HistogramInvestigation.no_pair_histogram_certificate :
  ¬∃ P,
      P (HistogramInvestigation.pairHistogram 8878) ∧
        ∀ (n : ℕ), P (HistogramInvestigation.pairHistogram (n + 1)) → OMA.S_oeis_a225538.a n = 0
```

- `AutomatonCertificate.Finite.end0_sound` · line 1005 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.Finite.end0_sound.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q) (q : Q)
  (e : Option ℕ) : AutomatonCertificate.Finite.end0 M q e ↔ AutomatonCertificate.recognizes M q e.toList
```

- `AutomatonCertificate.Finite.end1_sound` · line 1008 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.Finite.end1_sound.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q) (q : Q) (v : ℕ)
  (e : Option ℕ) : AutomatonCertificate.Finite.end1 M q v e ↔ AutomatonCertificate.recognizes M q ([v] ++ e.toList)
```

- `AutomatonCertificate.Finite.conditions_sound` · line 1027 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.Finite.conditions_sound.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q)
  (allowed : Q → Fin 44 → Q → Prop) (H : AutomatonCertificate.Finite.Conditions M allowed) :
  AutomatonCertificate.ProductCertificate M (AutomatonCertificate.Finite.relation allowed)
```

### [`Scratch.lean`](lean/Scratch.lean)

**verified.**

- `Investigation.first_image` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.first_image : step 1895 = 8877
```

- `Investigation.zero_iff_no_pal` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.zero_iff_no_pal (n : ℕ) : a n = 0 ↔ ∀ (m : ℕ), 0 < m → ¬IsPal (step^[m] n)
```

- `Investigation.conjecture_requires_infinite_orbit` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.conjecture_requires_infinite_orbit
  (h : ∀ n ≤ 3983, OMA.S_oeis_a225538.a n = 0 ↔ n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983)
  (k : ℕ) : ¬IsPal (step^[k] 8877)
```

- `Investigation.shifted_step` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.shifted_step (n : ℕ) : step n + 1 = Investigation.jump (n + 1)
```

- `Investigation.shifted_iterate` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.shifted_iterate (k n : ℕ) : step^[k] n + 1 = Investigation.jump^[k] (n + 1)
```

- `Investigation.step_gt` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.step_gt (n : ℕ) : n < step n
```

- `Investigation.orbit_lower_bound` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.orbit_lower_bound (k n : ℕ) : n + k ≤ step^[k] n
```

- `Investigation.carry_can_disappear` · line 95 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.carry_can_disappear : ¬Investigation.CarryFree 10501 ∧ Investigation.CarryFree (Investigation.jump 10501)
```

- `Investigation.delayed_palindrome` · line 102 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.delayed_palindrome : IsPal (step^[84] 74999299)
```

- `Investigation.delayed_no_earlier` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.delayed_no_earlier (k : Fin 83) : ¬IsPal (step^[↑k + 1] 74999299)
```

- `Investigation.delayed_value` · line 116 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.delayed_value : a 74999299 = 84
```

- `Investigation.rev_mod_nine` · line 127 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.rev_mod_nine (n : ℕ) : rev n % 9 = n % 9
```

- `Investigation.step_mod_nine` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.step_mod_nine (n : ℕ) : (step n + 2) % 9 = 2 * (n + 2) % 9
```

- `Investigation.orbit_mod_nine` · line 139 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.orbit_mod_nine (k n : ℕ) : (step^[k] n + 2) % 9 = 2 ^ k * (n + 2) % 9
```

- `Investigation.boundaryInitial_eq` · line 169 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.boundaryInitial_eq :
  Investigation.boundaryInitial =
    List.take 24
      (List.zipWith (fun x1 x2 => x1 + x2) (Nat.digits 10 (Investigation.jump^[101] 8878))
        (Nat.digits 10 (Investigation.jump^[101] 8878)).reverse)
```

- `Investigation.boundaryPath_bits` · line 174 · verified · axioms none

```lean
Investigation.boundaryPath_bits (r : ℕ) : r ∈ Investigation.boundaryPath → r = 0 ∨ r = 1
```

- `Investigation.boundaryPath_small` · line 178 · verified · axioms none

```lean
Investigation.boundaryPath_small (s : ℕ) :
  s ∈ List.foldl Investigation.boundaryNext Investigation.boundaryInitial Investigation.boundaryPath → s < 10
```

- `Investigation.no_closed_boundary_invariant` · line 181 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.no_closed_boundary_invariant :
  ¬∃ I,
      Investigation.boundaryInitial ∈ I ∧
        (∀ s ∈ I, ∀ (r : ℕ), r = 0 ∨ r = 1 → Investigation.boundaryNext s r ∈ I) ∧ ∀ s ∈ I, ∃ d ∈ s, 10 ≤ d
```

- `Investigation.long_delayed_palindrome` · line 205 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.long_delayed_palindrome : IsPal (step^[119] 9444467000005)
```

- `Investigation.long_delayed_no_earlier` · line 211 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.long_delayed_no_earlier (k : Fin 118) : ¬IsPal (step^[↑k + 1] 9444467000005)
```

- `Investigation.long_delayed_value` · line 215 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.long_delayed_value : a 9444467000005 = 119
```

- `Investigation.decimalDigits_eq` · line 235 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.decimalDigits_eq (k n : ℕ) : Investigation.decimalDigits k n = Nat.digits 10 n
```

- `Investigation.prefixNonpal_sound` · line 250 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.prefixNonpal_sound (k n : ℕ) (h : Investigation.prefixNonpal k n = true) (j : ℕ) :
  j < k → ¬IsPal (step^[j] n)
```

- `Investigation.orbit_first_thousand` · line 267 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.orbit_first_thousand (k : ℕ) : k < 1000 → ¬IsPal (step^[k] 8877)
```

### [`Segments.lean`](lean/Segments.lean)

**verified.**

- `Segments.decimalDigits_eq` · line 42 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.decimalDigits_eq (k n : ℕ) : Segments.decimalDigits k n = Nat.digits 10 n
```

- `Segments.segment_sound` · line 59 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.segment_sound (k n t : ℕ) (h : Segments.segment k n = (t, true)) :
  step^[k] n = t ∧ ∀ j < k, ¬IsPal (step^[j] n)
```

- `Segments.chain` · line 80 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.chain {k l n t u : ℕ} (h : Segments.Segment k n t) (g : Segments.Segment l t u) : Segments.Segment (k + l) n u
```

- `Segments.part0` · line 105 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part0 : Segments.Segment 100 Segments.state0 Segments.state1
```

- `Segments.part1` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part1 : Segments.Segment 100 Segments.state1 Segments.state2
```

- `Segments.part2` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part2 : Segments.Segment 100 Segments.state2 Segments.state3
```

- `Segments.part3` · line 108 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part3 : Segments.Segment 100 Segments.state3 Segments.state4
```

- `Segments.part4` · line 109 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part4 : Segments.Segment 100 Segments.state4 Segments.state5
```

- `Segments.part5` · line 110 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part5 : Segments.Segment 100 Segments.state5 Segments.state6
```

- `Segments.part6` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part6 : Segments.Segment 100 Segments.state6 Segments.state7
```

- `Segments.part7` · line 112 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part7 : Segments.Segment 100 Segments.state7 Segments.state8
```

- `Segments.part8` · line 113 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part8 : Segments.Segment 100 Segments.state8 Segments.state9
```

- `Segments.part9` · line 114 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part9 : Segments.Segment 100 Segments.state9 Segments.state10
```

- `Segments.orbit_first_thousand` · line 115 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.orbit_first_thousand (k : ℕ) : k < 1000 → ¬IsPal (step^[k] 8877)
```

### [`TenThousand.lean`](lean/unverified/TenThousand.lean)

**unverified — fails.**

First error

> Lean exited with status -9

- `first_image` · line 37 · unverified · axioms unavailable

```lean
theorem first_image : step 1895 = 8877
```

- `zero_iff_no_pal` · line 39 · unverified · axioms unavailable

```lean
theorem zero_iff_no_pal (n : ℕ) :
    a n = 0 ↔ ∀ m, 0 < m → ¬ IsPal (step^[m] n)
```

- `conjecture_requires_infinite_orbit` · line 54 · unverified · axioms unavailable

```lean
theorem conjecture_requires_infinite_orbit
    (h : ∀ n : ℕ, n ≤ 3983 →
      (a n = 0 ↔ n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983)) :
    ∀ k : ℕ, ¬ IsPal (step^[k] 8877)
```

- `shifted_step` · line 67 · unverified · axioms unavailable

```lean
theorem shifted_step (n : ℕ) : step n + 1 = jump (n+1)
```

- `shifted_iterate` · line 69 · unverified · axioms unavailable

```lean
theorem shifted_iterate (k n : ℕ) : step^[k] n + 1 = jump^[k] (n+1)
```

- `step_gt` · line 75 · unverified · axioms unavailable

```lean
theorem step_gt (n : ℕ) : n < step n
```

- `orbit_lower_bound` · line 79 · unverified · axioms unavailable

```lean
theorem orbit_lower_bound (k n : ℕ) : n+k ≤ step^[k] n
```

- `carry_can_disappear` · line 95 · unverified · axioms unavailable

```lean
theorem carry_can_disappear : ¬ CarryFree 10501 ∧ CarryFree (jump 10501)
```

- `delayed_palindrome` · line 102 · unverified · axioms unavailable

```lean
theorem delayed_palindrome : IsPal (step^[84] 74999299)
```

- `delayed_no_earlier` · line 109 · unverified · axioms unavailable

```lean
theorem delayed_no_earlier : ∀ k : Fin 83, ¬ IsPal (step^[k.val+1] 74999299)
```

- `delayed_value` · line 116 · unverified · axioms unavailable

```lean
theorem delayed_value : a 74999299 = 84
```

- `rev_mod_nine` · line 127 · unverified · axioms unavailable

```lean
theorem rev_mod_nine (n : ℕ) : rev n % 9 = n % 9
```

- `step_mod_nine` · line 134 · unverified · axioms unavailable

```lean
theorem step_mod_nine (n : ℕ) : (step n + 2) % 9 = (2 * (n+2)) % 9
```

- `orbit_mod_nine` · line 139 · unverified · axioms unavailable

```lean
theorem orbit_mod_nine (k n : ℕ) :
    (step^[k] n + 2) % 9 = (2^k * (n+2)) % 9
```

- `boundaryInitial_eq` · line 169 · unverified · axioms unavailable

```lean
theorem boundaryInitial_eq : boundaryInitial =
    ((Nat.digits 10 (jump^[101] 8878)).zipWith (· + ·)
      (Nat.digits 10 (jump^[101] 8878)).reverse).take 24
```

- `boundaryPath_bits` · line 174 · unverified · axioms unavailable

```lean
theorem boundaryPath_bits : ∀ r ∈ boundaryPath, r = 0 ∨ r = 1
```

- `boundaryPath_small` · line 178 · unverified · axioms unavailable

```lean
theorem boundaryPath_small :
    ∀ s ∈ boundaryPath.foldl boundaryNext boundaryInitial, s < 10
```

- `no_closed_boundary_invariant` · line 181 · unverified · axioms unavailable

```lean
theorem no_closed_boundary_invariant :
    ¬ ∃ I : Set (List ℕ), boundaryInitial ∈ I ∧
      (∀ s ∈ I, ∀ r, (r = 0 ∨ r = 1) → boundaryNext s r ∈ I) ∧
      (∀ s ∈ I, ∃ d ∈ s, 10 ≤ d)
```

- `long_delayed_palindrome` · line 205 · unverified · axioms unavailable

```lean
theorem long_delayed_palindrome : IsPal (step^[119] 9444467000005)
```

- `long_delayed_no_earlier` · line 211 · unverified · axioms unavailable

```lean
theorem long_delayed_no_earlier : ∀ k : Fin 118, ¬ IsPal (step^[k.val+1] 9444467000005)
```

- `long_delayed_value` · line 215 · unverified · axioms unavailable

```lean
theorem long_delayed_value : a 9444467000005 = 119
```

- `decimalDigits_eq` · line 235 · unverified · axioms unavailable

```lean
theorem decimalDigits_eq (k n : ℕ) : decimalDigits k n = Nat.digits 10 n
```

- `prefixNonpal_sound` · line 250 · unverified · axioms unavailable

```lean
theorem prefixNonpal_sound (k n : ℕ) (h : prefixNonpal k n = true) :
    ∀ j < k, ¬ IsPal (step^[j] n)
```

- `orbit_first_thousand` · line 267 · unverified · axioms unavailable

```lean
theorem orbit_first_thousand : ∀ k < 1000, ¬ IsPal (step^[k] 8877)
```

- `orbit_first_ten_thousand` · line 275 · unverified · axioms unavailable

```lean
theorem orbit_first_ten_thousand : ∀ k < 10000, ¬ IsPal (step^[k] 8877)
```

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `Investigation.first_image` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.first_image : step 1895 = 8877
```

- `Investigation.zero_iff_no_pal` · line 39 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.zero_iff_no_pal (n : ℕ) : a n = 0 ↔ ∀ (m : ℕ), 0 < m → ¬IsPal (step^[m] n)
```

- `Investigation.conjecture_requires_infinite_orbit` · line 54 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.conjecture_requires_infinite_orbit
  (h : ∀ n ≤ 3983, OMA.S_oeis_a225538.a n = 0 ↔ n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983)
  (k : ℕ) : ¬IsPal (step^[k] 8877)
```

- `Investigation.shifted_step` · line 67 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.shifted_step (n : ℕ) : step n + 1 = Investigation.jump (n + 1)
```

- `Investigation.shifted_iterate` · line 69 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.shifted_iterate (k n : ℕ) : step^[k] n + 1 = Investigation.jump^[k] (n + 1)
```

- `Investigation.step_gt` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.step_gt (n : ℕ) : n < step n
```

- `Investigation.orbit_lower_bound` · line 79 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.orbit_lower_bound (k n : ℕ) : n + k ≤ step^[k] n
```

- `Investigation.carry_can_disappear` · line 92 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.carry_can_disappear : ¬Investigation.CarryFree 10501 ∧ Investigation.CarryFree (Investigation.jump 10501)
```

- `Investigation.delayed_palindrome` · line 99 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.delayed_palindrome : IsPal (step^[84] 74999299)
```

- `Investigation.delayed_no_earlier` · line 106 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.delayed_no_earlier (k : Fin 83) : ¬IsPal (step^[↑k + 1] 74999299)
```

- `Investigation.delayed_value` · line 111 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.delayed_value : a 74999299 = 84
```

- `Investigation.rev_mod_nine` · line 122 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.rev_mod_nine (n : ℕ) : rev n % 9 = n % 9
```

- `Investigation.step_mod_nine` · line 129 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.step_mod_nine (n : ℕ) : (step n + 2) % 9 = 2 * (n + 2) % 9
```

- `Investigation.orbit_mod_nine` · line 134 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.orbit_mod_nine (k n : ℕ) : (step^[k] n + 2) % 9 = 2 ^ k * (n + 2) % 9
```

- `Investigation.boundaryInitial_eq` · line 162 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.boundaryInitial_eq :
  Investigation.boundaryInitial =
    List.take 24
      (List.zipWith (fun x1 x2 => x1 + x2) (Nat.digits 10 (Investigation.jump^[101] 8878))
        (Nat.digits 10 (Investigation.jump^[101] 8878)).reverse)
```

- `Investigation.boundaryPath_bits` · line 167 · verified · axioms none

```lean
Investigation.boundaryPath_bits (r : ℕ) : r ∈ Investigation.boundaryPath → r = 0 ∨ r = 1
```

- `Investigation.boundaryPath_small` · line 171 · verified · axioms none

```lean
Investigation.boundaryPath_small (s : ℕ) :
  s ∈ List.foldl Investigation.boundaryNext Investigation.boundaryInitial Investigation.boundaryPath → s < 10
```

- `Investigation.no_closed_boundary_invariant` · line 174 · verified · axioms `Quot.sound`, `propext`

```lean
Investigation.no_closed_boundary_invariant :
  ¬∃ I,
      Investigation.boundaryInitial ∈ I ∧
        (∀ s ∈ I, ∀ (r : ℕ), r = 0 ∨ r = 1 → Investigation.boundaryNext s r ∈ I) ∧ ∀ s ∈ I, ∃ d ∈ s, 10 ≤ d
```

- `Investigation.long_delayed_palindrome` · line 196 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.long_delayed_palindrome : IsPal (step^[119] 9444467000005)
```

- `Investigation.long_delayed_no_earlier` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.long_delayed_no_earlier (k : Fin 118) : ¬IsPal (step^[↑k + 1] 9444467000005)
```

- `Investigation.long_delayed_value` · line 206 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.long_delayed_value : a 9444467000005 = 119
```

- `Investigation.decimalDigits_eq` · line 225 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.decimalDigits_eq (k n : ℕ) : Investigation.decimalDigits k n = Nat.digits 10 n
```

- `Investigation.prefixNonpal_sound` · line 240 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.prefixNonpal_sound (k n : ℕ) (h : Investigation.prefixNonpal k n = true) (j : ℕ) :
  j < k → ¬IsPal (step^[j] n)
```

- `Segments.segment_sound` · line 267 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.segment_sound (k n t : ℕ) (h : Segments.segment k n = (t, true)) :
  step^[k] n = t ∧ ∀ j < k, ¬IsPal (step^[j] n)
```

- `Segments.chain` · line 288 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.chain {k l n t u : ℕ} (h : Segments.Segment k n t) (g : Segments.Segment l t u) : Segments.Segment (k + l) n u
```

- `Segments.part0` · line 313 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part0 : Segments.Segment 100 Segments.state0 Segments.state1
```

- `Segments.part1` · line 314 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part1 : Segments.Segment 100 Segments.state1 Segments.state2
```

- `Segments.part2` · line 315 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part2 : Segments.Segment 100 Segments.state2 Segments.state3
```

- `Segments.part3` · line 316 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part3 : Segments.Segment 100 Segments.state3 Segments.state4
```

- `Segments.part4` · line 317 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part4 : Segments.Segment 100 Segments.state4 Segments.state5
```

- `Segments.part5` · line 318 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part5 : Segments.Segment 100 Segments.state5 Segments.state6
```

- `Segments.part6` · line 319 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part6 : Segments.Segment 100 Segments.state6 Segments.state7
```

- `Segments.part7` · line 320 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part7 : Segments.Segment 100 Segments.state7 Segments.state8
```

- `Segments.part8` · line 321 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part8 : Segments.Segment 100 Segments.state8 Segments.state9
```

- `Segments.part9` · line 322 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.part9 : Segments.Segment 100 Segments.state9 Segments.state10
```

- `Segments.orbit_first_thousand` · line 323 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Segments.orbit_first_thousand (k : ℕ) : k < 1000 → ¬IsPal (step^[k] 8877)
```

- `Investigation.orbit_first_thousand` · line 329 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
Investigation.orbit_first_thousand (k : ℕ) : k < 1000 → ¬IsPal (step^[k] 8877)
```

- `ModularInvestigation.separated_digits` · line 340 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.separated_digits (d : ℕ) (t : List ℕ) (hd : d < 9) (ht : ∀ x ∈ t, x < 10) :
  Nat.digits 10 (Nat.ofDigits 10 (ModularInvestigation.separatedWord d t)) = ModularInvestigation.separatedWord d t
```

- `ModularInvestigation.separated_value` · line 355 · verified · axioms `propext`

```lean
ModularInvestigation.separated_value (d : ℕ) (t : List ℕ) :
  Nat.ofDigits 10 (ModularInvestigation.separatedWord d t) = 10 ^ (2 * (t.length + 1)) + d + 10 * Nat.ofDigits 10 t
```

- `ModularInvestigation.separated_palindrome` · line 362 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.separated_palindrome (d : ℕ) (t : List ℕ) (hd : d < 9) (ht : ∀ x ∈ t, x < 10) :
  IsPal
    (Nat.ofDigits 10 (ModularInvestigation.separatedWord d t) +
      rev (Nat.ofDigits 10 (ModularInvestigation.separatedWord d t)))
```

- `ModularInvestigation.separated_numeric` · line 391 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.separated_numeric (k a : ℕ) (ha : a < 10 ^ (k + 1)) (hd : a % 10 < 9) :
  IsPal (10 ^ (2 * (k + 1)) + a + rev (10 ^ (2 * (k + 1)) + a))
```

- `ModularInvestigation.residue_adjustment` · line 408 · verified · axioms `Quot.sound`, `propext`

```lean
ModularInvestigation.residue_adjustment (m B : ℕ) (hm : 0 < m) (hB : B % 10 = 0) :
  ∃ a < 2 * m, a % 10 < 9 ∧ (B + a) % m = 8878 % m
```

- `ModularInvestigation.first_pal_value` · line 438 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.first_pal_value (n : ℕ) (hp : IsPal (step n)) : a n = 1
```

- `ModularInvestigation.arbitrarily_large_first_pal_in_residue` · line 446 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.arbitrarily_large_first_pal_in_residue (m N : ℕ) (hm : 0 < m) :
  ∃ n, N ≤ n ∧ n % m = 8877 % m ∧ a n = 1
```

- `ModularInvestigation.every_modulus_has_first_pal` · line 477 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
ModularInvestigation.every_modulus_has_first_pal (m : ℕ) (hm : 0 < m) : ∃ n, n % m = 8877 % m ∧ a n = 1
```

- `LengthInvestigation.padded_digits` · line 494 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
LengthInvestigation.padded_digits (d : ℕ) (t : List ℕ) (r : ℕ) (hd : d < 9) (ht : ∀ x ∈ t, x < 10) :
  Nat.digits 10 (Nat.ofDigits 10 (LengthInvestigation.paddedWord d t r)) = LengthInvestigation.paddedWord d t r
```

- `LengthInvestigation.padded_value` · line 509 · verified · axioms `propext`

```lean
LengthInvestigation.padded_value (d : ℕ) (t : List ℕ) (r : ℕ) :
  Nat.ofDigits 10 (LengthInvestigation.paddedWord d t r) = 10 ^ (2 * (t.length + 1) + r) + d + 10 * Nat.ofDigits 10 t
```

- `LengthInvestigation.padded_palindrome` · line 516 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
LengthInvestigation.padded_palindrome (d : ℕ) (t : List ℕ) (r : ℕ) (hd : d < 9) (ht : ∀ x ∈ t, x < 10) :
  IsPal
    (Nat.ofDigits 10 (LengthInvestigation.paddedWord d t r) +
      rev (Nat.ofDigits 10 (LengthInvestigation.paddedWord d t r)))
```

- `LengthInvestigation.padded_numeric` · line 544 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
LengthInvestigation.padded_numeric (k a r : ℕ) (ha : a < 10 ^ (k + 1)) (hd : a % 10 < 9) :
  IsPal (10 ^ (2 * (k + 1) + r) + a + rev (10 ^ (2 * (k + 1) + r) + a)) ∧
    (Nat.digits 10 (10 ^ (2 * (k + 1) + r) + a)).length = 2 * (k + 1) + r + 1
```

- `LengthInvestigation.arbitrarily_large_first_pal_in_residue_and_length` · line 567 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
LengthInvestigation.arbitrarily_large_first_pal_in_residue_and_length (m N q s : ℕ) (hm : 0 < m) (hq : 0 < q) :
  ∃ n, N ≤ n ∧ n % m = 8877 % m ∧ a n = 1 ∧ (Nat.digits 10 (n + 1)).length % q = s % q
```

- `LengthInvestigation.no_eventual_residue_length_certificate` · line 615 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
LengthInvestigation.no_eventual_residue_length_certificate (m q N : ℕ) (hm : 0 < m) (hq : 0 < q) :
  ¬∃ P,
      P (8877 % m) (4 % q) ∧
        ∀ (n : ℕ), N ≤ n → P (n % m) ((Nat.digits 10 (n + 1)).length % q) → OMA.S_oeis_a225538.a n = 0
```

- `AutomatonCertificate.cols_wrap` · line 639 · verified · axioms `propext`

```lean
AutomatonCertificate.cols_wrap (a b : ℕ) (w : AutomatonCertificate.Word) :
  AutomatonCertificate.cols (AutomatonCertificate.wrap a w b) =
    AutomatonCertificate.wrap (a + b) (AutomatonCertificate.cols w) (a + b)
```

- `AutomatonCertificate.cols_bound` · line 644 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.cols_bound {w : AutomatonCertificate.Word} (hw : AutomatonCertificate.small w) (s : ℕ) :
  s ∈ AutomatonCertificate.cols w → s ≤ 18
```

- `AutomatonCertificate.add_length` · line 663 · verified · axioms `propext`

```lean
AutomatonCertificate.add_length (p : ℕ) (ss : AutomatonCertificate.Word) :
  List.length (AutomatonCertificate.addCols p ss).1 = List.length ss
```

- `AutomatonCertificate.add_small` · line 670 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.add_small (p : ℕ) (ss : AutomatonCertificate.Word) :
  AutomatonCertificate.small (AutomatonCertificate.addCols p ss).1
```

- `AutomatonCertificate.carry_bound` · line 680 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.carry_bound {p : ℕ} (hp : p ≤ 1) (ss : AutomatonCertificate.Word) (hs : ∀ s ∈ ss, s ≤ 18) :
  (AutomatonCertificate.addCols p ss).2 ≤ 1
```

- `AutomatonCertificate.add_append` · line 689 · verified · axioms `propext`

```lean
AutomatonCertificate.add_append (p : ℕ) (ss ts : AutomatonCertificate.Word) :
  AutomatonCertificate.addCols p (ss ++ ts) =
    have z := AutomatonCertificate.addCols p ss;
    have u := AutomatonCertificate.addCols z.2 ts;
    (z.1 ++ u.1, u.2)
```

- `AutomatonCertificate.add_value` · line 699 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.add_value (p : ℕ) (ss : AutomatonCertificate.Word) :
  Nat.ofDigits 10 (AutomatonCertificate.addCols p ss).1 + 10 ^ List.length ss * (AutomatonCertificate.addCols p ss).2 =
    Nat.ofDigits 10 ss + p
```

- `AutomatonCertificate.decimal_jump` · line 724 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.decimal_jump (u : ℕ) :
  have w := Nat.digits 10 u;
  have z := AutomatonCertificate.addCols 1 (AutomatonCertificate.cols w);
  z.2 ≤ 1 ∧ Nat.digits 10 (AutomatonCertificate.jump u) = z.1 ++ (AutomatonCertificate.initial z.2).extra.toList
```

- `AutomatonCertificate.recognizes_nil` · line 778 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.recognizes_nil.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q) (q : Q) :
  AutomatonCertificate.recognizes M q [] = M.even q
```

- `AutomatonCertificate.recognizes_singleton` · line 781 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.recognizes_singleton.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q) (q : Q) (d : ℕ) :
  AutomatonCertificate.recognizes M q [d] = M.odd q d
```

- `AutomatonCertificate.recognizes_wrap` · line 784 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.recognizes_wrap.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q) (q : Q) (a b : ℕ)
  (w : AutomatonCertificate.Word) :
  AutomatonCertificate.recognizes M q (AutomatonCertificate.wrap a w b) =
    AutomatonCertificate.recognizes M (M.next q (a + b)) w
```

- `AutomatonCertificate.ProductCertificate.empty` · line 798 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.ProductCertificate.empty.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q}
  {R : Q → AutomatonCertificate.Frame → Q → Prop} (self : AutomatonCertificate.ProductCertificate M R) (qi : Q)
  (f : AutomatonCertificate.Frame) (qo : Q) :
  R qi f qo → f.lo = f.hi → M.even qi → AutomatonCertificate.recognizes M qo f.extra.toList
```

- `AutomatonCertificate.ProductCertificate.center` · line 800 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.ProductCertificate.center.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q}
  {R : Q → AutomatonCertificate.Frame → Q → Prop} (self : AutomatonCertificate.ProductCertificate M R) (qi : Q)
  (f : AutomatonCertificate.Frame) (qo : Q) (d : ℕ) :
  R qi f qo →
    d < 10 →
      (2 * d + f.lo) / 10 = f.hi →
        M.odd qi d → AutomatonCertificate.recognizes M qo ([(2 * d + f.lo) % 10] ++ f.extra.toList)
```

- `AutomatonCertificate.ProductCertificate.edge` · line 802 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.ProductCertificate.edge.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q}
  {R : Q → AutomatonCertificate.Frame → Q → Prop} (self : AutomatonCertificate.ProductCertificate M R) (qi : Q)
  (f : AutomatonCertificate.Frame) (qo : Q) (s r : ℕ) :
  R qi f qo →
    s ≤ 18 →
      r ≤ 1 →
        (s + r) / 10 = f.hi →
          R (M.next qi s) (AutomatonCertificate.innerFrame f s r) (M.next qo (AutomatonCertificate.outerSum f s r))
```

- `AutomatonCertificate.product_sound` · line 806 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.product_sound.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q)
  (R : Q → AutomatonCertificate.Frame → Q → Prop) (H : AutomatonCertificate.ProductCertificate M R)
  (w : AutomatonCertificate.Word) (hw : AutomatonCertificate.small w) (qi qo : Q) (f : AutomatonCertificate.Frame)
  (hf : f.lo ≤ 1) (hr : R qi f qo) (hc : (AutomatonCertificate.addCols f.lo (AutomatonCertificate.cols w)).2 = f.hi)
  (ha : AutomatonCertificate.recognizes M qi w) :
  AutomatonCertificate.recognizes M qo
    ((AutomatonCertificate.addCols f.lo (AutomatonCertificate.cols w)).1 ++ f.extra.toList)
```

- `AutomatonCertificate.jump_recognizes` · line 855 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.jump_recognizes.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q)
  (R : Q → AutomatonCertificate.Frame → Q → Prop) (H : AutomatonCertificate.ProductCertificate M R) (start : Q)
  (hi : ∀ q ≤ 1, R start (AutomatonCertificate.initial q) start) (u : ℕ)
  (ha : AutomatonCertificate.recognizes M start (Nat.digits 10 u)) :
  AutomatonCertificate.recognizes M start (Nat.digits 10 (AutomatonCertificate.jump u))
```

- `AutomatonCertificate.SafetyCertificate.next` · line 866 · verified · axioms none

```lean
AutomatonCertificate.SafetyCertificate.next.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q} {S : Q → Prop}
  (self : AutomatonCertificate.SafetyCertificate M S) (q : Q) (s : ℕ) : S q → s < 10 → S (M.next q s)
```

- `AutomatonCertificate.SafetyCertificate.even` · line 867 · verified · axioms none

```lean
AutomatonCertificate.SafetyCertificate.even.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q} {S : Q → Prop}
  (self : AutomatonCertificate.SafetyCertificate M S) (q : Q) : S q → ¬M.even q
```

- `AutomatonCertificate.SafetyCertificate.odd` · line 868 · verified · axioms none

```lean
AutomatonCertificate.SafetyCertificate.odd.{u_1} {Q : Type u_1} {M : AutomatonCertificate.Machine Q} {S : Q → Prop}
  (self : AutomatonCertificate.SafetyCertificate M S) (q : Q) (d : ℕ) : S q → d < 5 → ¬M.odd q d
```

- `AutomatonCertificate.safety_sound` · line 870 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.safety_sound.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q) (S : Q → Prop)
  (H : AutomatonCertificate.SafetyCertificate M S) (w : AutomatonCertificate.Word)
  (hw : ∀ s ∈ AutomatonCertificate.cols w, s < 10) (q : Q) (hq : S q) : ¬AutomatonCertificate.recognizes M q w
```

- `AutomatonCertificate.all_iterates_have_large_pair` · line 887 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.all_iterates_have_large_pair.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q)
  (R : Q → AutomatonCertificate.Frame → Q → Prop) (S : Q → Prop) (H : AutomatonCertificate.ProductCertificate M R)
  (HS : AutomatonCertificate.SafetyCertificate M S) (start : Q) (hstart : S start)
  (hi : ∀ q ≤ 1, R start (AutomatonCertificate.initial q) start) (u : ℕ)
  (hu : AutomatonCertificate.recognizes M start (Nat.digits 10 u)) (k : ℕ) :
  ∃ s ∈ AutomatonCertificate.cols (Nat.digits 10 (AutomatonCertificate.jump^[k] u)), 10 ≤ s
```

- `AutomatonCertificate.local_weighted_law_vanishes` · line 906 · verified · axioms `Quot.sound`, `propext`

```lean
AutomatonCertificate.local_weighted_law_vanishes.{u_1} {K : Type u_1} [CommRing K] (w : ℕ → K)
  (lam : AutomatonCertificate.Frame → K) (zeta : K) (phi : AutomatonCertificate.Frame → K) (hlow : ∀ s < 10, w s = 0)
  (H :
    ∀ (f : AutomatonCertificate.Frame) (s r : ℕ),
      f.lo ≤ 1 →
        f.hi ≤ 1 →
          s ≤ 18 →
            r ≤ 1 →
              (s + r) / 10 = f.hi →
                w (AutomatonCertificate.outerSum f s r) - lam f * w s =
                  phi f - zeta * phi (AutomatonCertificate.innerFrame f s r)) :
  w 15 = 0 ∧ w 16 = 0
```

- `HistogramInvestigation.same_pair_histogram` · line 929 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HistogramInvestigation.same_pair_histogram :
  HistogramInvestigation.pairHistogram 8878 = HistogramInvestigation.pairHistogram 7798
```

- `HistogramInvestigation.swapped_first_pal` · line 934 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HistogramInvestigation.swapped_first_pal : IsPal (step^[15] 7797)
```

- `HistogramInvestigation.swapped_no_earlier` · line 940 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HistogramInvestigation.swapped_no_earlier (k : Fin 14) : ¬IsPal (step^[↑k + 1] 7797)
```

- `HistogramInvestigation.swapped_value` · line 944 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HistogramInvestigation.swapped_value : a 7797 = 15
```

- `HistogramInvestigation.no_pair_histogram_certificate` · line 955 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
HistogramInvestigation.no_pair_histogram_certificate :
  ¬∃ P,
      P (HistogramInvestigation.pairHistogram 8878) ∧
        ∀ (n : ℕ), P (HistogramInvestigation.pairHistogram (n + 1)) → OMA.S_oeis_a225538.a n = 0
```

- `AutomatonCertificate.Finite.end0_sound` · line 1005 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.Finite.end0_sound.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q) (q : Q)
  (e : Option ℕ) : AutomatonCertificate.Finite.end0 M q e ↔ AutomatonCertificate.recognizes M q e.toList
```

- `AutomatonCertificate.Finite.end1_sound` · line 1008 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.Finite.end1_sound.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q) (q : Q) (v : ℕ)
  (e : Option ℕ) : AutomatonCertificate.Finite.end1 M q v e ↔ AutomatonCertificate.recognizes M q ([v] ++ e.toList)
```

- `AutomatonCertificate.Finite.conditions_sound` · line 1027 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
AutomatonCertificate.Finite.conditions_sound.{u_1} {Q : Type u_1} (M : AutomatonCertificate.Machine Q)
  (allowed : Q → Fin 44 → Q → Prop) (H : AutomatonCertificate.Finite.Conditions M allowed) :
  AutomatonCertificate.ProductCertificate M (AutomatonCertificate.Finite.relation allowed)
```

## Beaten and unfiled work

- [`oeis-a225538.lean`](unfiled/oeis-a225538.lean) · unfiled · Proof attempt for A225538: Let r(n) denote the reverse of n. For every n, consider the sequence n1 = n + 1 + r(n+1), and for m >= 2, nm = n(m-1) + 1 + r(n(m- · `type_of% @OMA.S_oeis_a225538.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
