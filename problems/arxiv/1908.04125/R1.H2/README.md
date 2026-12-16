# arxiv-1908.04125.R1.H2

[Left to Solve](https://lefttosolve.com/p/arxiv-1908.04125.R1.H2)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-14T13:05:30Z
- Time spent · 2 min
- Outcome · released (known_barrier)

**Approach.** Prove that H2 implies the minimal logarithmic signature conjecture for every finite simple group by strong induction on the order of an arbitrary finite group. Normal extensions, prime orders and exact subgroup factorizations reduce all other cases to smaller groups or explicit signatures.

**Where it broke.** In a simple group of nonprime order there is no proper nontrivial normal subgroup to support the extension step. H2 also excludes every proper subgroup pair with trivial intersection and product of orders equal to the group order. Constructing a signature of weight sum_p p v_p(|G|) for every such group is equivalent to the full MLS conjecture.

**Salvage.** `MLSBarrier.h2_iff_all_mls`, `MLSBarrier.h2_iff_simple_mls`

**Closeness (self-estimate).** 0/100

**Recorded Lean result.** None. The checked equivalences prove both reductions, leaving H2 itself unproved.

**Dead-end summary.**

DEAD END: H2 is equivalent to the minimal logarithmic signature conjecture for finite simple groups, identified as open in [González Vasco, Kahrobaei and McKemmie, §4.3](https://doi.org/10.1007/s44007-024-00096-z).

Assume H2. A least-order finite group without a minimal logarithmic signature is nontrivial and has composite order, since the empty list and the single full block handle orders one and prime respectively. A proper nontrivial normal subgroup would give signatures for both the subgroup and its quotient by minimality. Lifting the quotient blocks along a section and appending the subgroup blocks then gives a minimal signature for the group. Thus the group is simple.

If proper subgroups A and B intersect trivially and |A||B| = |G|, then A × B → G by multiplication is bijective. Concatenating their minimal signatures again gives one for G. Both constructions preserve minimality because the weight w(n) = ∑ₚ p vₚ(n) is additive on products. The least counterexample therefore satisfies all premises of H2, which rules it out.

This proves the conjecture for every finite group, hence for every finite simple group. The converse follows by specialization to the groups in H2. The checked equivalences are MLSBarrier.h2_iff_all_mls and MLSBarrier.h2_iff_simple_mls.

**Logged details.**

- 2026-12-14T13:05:30Z · released · 2m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.R_arxiv_1908_04125_R1.forall₂_map_embedding` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_arxiv_1908_04125_R1.forall₂_map_embedding {X Y : Type} (e : X ↪ Y) (α : List (Finset X)) (l : List X) :
  List.Forall₂ (fun a A => a ∈ A) l α →
    List.Forall₂ (fun a A => a ∈ A) (List.map (⇑e) l) (List.map (fun A => Finset.map e A) α)
```

- `OMA.R_arxiv_1908_04125_R1.forall₂_of_map_embedding` · line 61 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_arxiv_1908_04125_R1.forall₂_of_map_embedding {X Y : Type} (e : X ↪ Y) (α : List (Finset X)) (l : List Y) :
  List.Forall₂ (fun a A => a ∈ A) l (List.map (fun A => Finset.map e A) α) →
    ∃ l', List.Forall₂ (fun a A => a ∈ A) l' α ∧ l = List.map (⇑e) l'
```

- `OMA.R_arxiv_1908_04125_R1.forall₂_append_split` · line 78 · verified · axioms `propext`

```lean
OMA.R_arxiv_1908_04125_R1.forall₂_append_split {X Y : Type} (R : X → Y → Prop) (m₁ m₂ : List Y) (l : List X) :
  List.Forall₂ R l (m₁ ++ m₂) → ∃ l₁ l₂, l = l₁ ++ l₂ ∧ List.Forall₂ R l₁ m₁ ∧ List.Forall₂ R l₂ m₂
```

- `OMA.R_arxiv_1908_04125_R1.weight_mul` · line 91 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_arxiv_1908_04125_R1.weight_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
  ((a * b).factorization.sum fun p β => β * p) =
    (a.factorization.sum fun p β => β * p) + b.factorization.sum fun p β => β * p
```

- `OMA.R_arxiv_1908_04125_R1.prod_map_subtype` · line 98 · verified · axioms `propext`

```lean
OMA.R_arxiv_1908_04125_R1.prod_map_subtype {G : Type} [Group G] (H : Subgroup G) (k : List ↥H) :
  (List.map (⇑{ toFun := Subtype.val, inj' := ⋯ }) k).prod = ↑k.prod
```

- `OMA.R_arxiv_1908_04125_R1.mls_of_prime` · line 107 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_arxiv_1908_04125_R1.mls_of_prime {G : Type} [Group G] [Finite G] (hp : Nat.Prime (Nat.card G)) :
  ∃ α,
    OMA.S_arxiv_1908_04125.IsLogSignature α ∧
      (List.map Finset.card α).sum = (Nat.card G).factorization.sum fun p β => β * p
```

- `OMA.R_arxiv_1908_04125_R1.mls_of_normal` · line 126 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_arxiv_1908_04125_R1.mls_of_normal {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
  (hN :
    ∃ α,
      OMA.S_arxiv_1908_04125.IsLogSignature α ∧
        (List.map Finset.card α).sum = (Nat.card ↥N).factorization.sum fun p β => β * p)
  (hQ :
    ∃ β,
      OMA.S_arxiv_1908_04125.IsLogSignature β ∧
        (List.map Finset.card β).sum = (Nat.card (G ⧸ N)).factorization.sum fun p β => β * p) :
  ∃ γ,
    OMA.S_arxiv_1908_04125.IsLogSignature γ ∧
      (List.map Finset.card γ).sum = (Nat.card G).factorization.sum fun p β => β * p
```

- `OMA.R_arxiv_1908_04125_R1.main` · line 202 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.R_arxiv_1908_04125_R1.main :
  OMA.R_arxiv_1908_04125_R1.H1 → OMA.R_arxiv_1908_04125_R1.H2 → OMA.S_arxiv_1908_04125.AllMLS
```

- `MLSBarrier.exactFactorization` · line 261 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MLSBarrier.exactFactorization : OMA.R_arxiv_1908_04125_R1.H1
```

- `MLSBarrier.h2_iff_all_mls` · line 343 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MLSBarrier.h2_iff_all_mls : OMA.R_arxiv_1908_04125_R1.H2 ↔ OMA.S_arxiv_1908_04125.AllMLS
```

- `MLSBarrier.h2_iff_simple_mls` · line 349 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
MLSBarrier.h2_iff_simple_mls : OMA.R_arxiv_1908_04125_R1.H2 ↔ MLSBarrier.SimpleMLS
```

## Beaten and unfiled work

- [`arxiv-1908.04125.R1.H2.lean`](unfiled/arxiv-1908.04125.R1.H2.lean) · unfiled · Proof attempt for arxiv-1908.04125.R1.H2 · `OMA.R_arxiv_1908_04125_R1.H2` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
