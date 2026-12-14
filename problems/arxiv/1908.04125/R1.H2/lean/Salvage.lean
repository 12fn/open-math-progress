import Mathlib

/-! # Equivalence of H2 with the minimal logarithmic signature conjecture

The two results at the end use the exact factorization and extension lemmas.
The statements and prerequisite proofs are included for standalone checking.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e75e28aac8ebf1c07c7aeaa7a52668ba7c05d16e/statements/arxiv-1908.04125.lean
namespace OMA.S_arxiv_1908_04125

/-- `α = [A₁, ..., A_s]` is a logarithmic signature for `G`: every element of `G` is a
product `a₁ ⋯ a_s` with `aᵢ ∈ Aᵢ` in exactly one way. -/
def IsLogSignature {G : Type} [Group G] (α : List (Finset G)) : Prop :=
  ∀ g : G, ∃! l : List G, List.Forall₂ (fun a A => a ∈ A) l α ∧ l.prod = g

def AllMLS : Prop := ∀ (G : Type) [Group G] [Finite G],
    ∃ α : List (Finset G), IsLogSignature α ∧
      (α.map Finset.card).sum = (Nat.card G).factorization.sum (fun p β => β * p)

end OMA.S_arxiv_1908_04125

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e75e28aac8ebf1c07c7aeaa7a52668ba7c05d16e/reductions/arxiv-1908.04125.R1.lean
namespace OMA.R_arxiv_1908_04125_R1

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (A B : Subgroup G), A ⊓ B = ⊥ →
    Nat.card A * Nat.card B = Nat.card G →
    (∃ α : List (Finset A), OMA.S_arxiv_1908_04125.IsLogSignature α ∧
      (α.map Finset.card).sum = (Nat.card A).factorization.sum (fun p β => β * p)) →
    (∃ β : List (Finset B), OMA.S_arxiv_1908_04125.IsLogSignature β ∧
      (β.map Finset.card).sum = (Nat.card B).factorization.sum (fun p β => β * p)) →
    ∃ γ : List (Finset G), OMA.S_arxiv_1908_04125.IsLogSignature γ ∧
      (γ.map Finset.card).sum = (Nat.card G).factorization.sum (fun p β => β * p)

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G → ¬ (Nat.card G).Prime →
    (∀ A B : Subgroup G, A ≠ ⊤ → B ≠ ⊤ → A ⊓ B = ⊥ → Nat.card A * Nat.card B ≠ Nat.card G) →
    ∃ α : List (Finset G), OMA.S_arxiv_1908_04125.IsLogSignature α ∧
      (α.map Finset.card).sum = (Nat.card G).factorization.sum (fun p β => β * p)

-- Blocks pushed forward along an embedding.
theorem forall₂_map_embedding {X Y : Type} (e : X ↪ Y) :
    ∀ (α : List (Finset X)) (l : List X),
      List.Forall₂ (fun a A => a ∈ A) l α →
        List.Forall₂ (fun a A => a ∈ A) (l.map e) (α.map (fun A => A.map e))
  | [], l, h => by
    rw [List.forall₂_nil_right_iff] at h
    subst h
    exact List.Forall₂.nil
  | A :: α, l, h => by
    cases l with
    | nil => cases h
    | cons a l =>
      rw [List.forall₂_cons] at h
      simp only [List.map_cons]
      exact List.Forall₂.cons (Finset.mem_map_of_mem e h.1)
        (forall₂_map_embedding e α l h.2)

-- Conversely, a choice of elements from pushed-forward blocks comes from the original blocks.
theorem forall₂_of_map_embedding {X Y : Type} (e : X ↪ Y) :
    ∀ (α : List (Finset X)) (l : List Y),
      List.Forall₂ (fun a A => a ∈ A) l (α.map (fun A => A.map e)) →
        ∃ l' : List X, List.Forall₂ (fun a A => a ∈ A) l' α ∧ l = l'.map e
  | [], l, h => by
    rw [List.map_nil, List.forall₂_nil_right_iff] at h
    exact ⟨[], List.Forall₂.nil, by simp [h]⟩
  | A :: α, l, h => by
    cases l with
    | nil => cases h
    | cons y l =>
      rw [List.map_cons, List.forall₂_cons] at h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp h.1
      obtain ⟨l', hl', rfl⟩ := forall₂_of_map_embedding e α l h.2
      exact ⟨x :: l', List.Forall₂.cons hx hl', rfl⟩

-- A choice from a concatenation of block lists splits accordingly.
theorem forall₂_append_split {X Y : Type} (R : X → Y → Prop) :
    ∀ (m₁ m₂ : List Y) (l : List X), List.Forall₂ R l (m₁ ++ m₂) →
      ∃ l₁ l₂ : List X, l = l₁ ++ l₂ ∧ List.Forall₂ R l₁ m₁ ∧ List.Forall₂ R l₂ m₂
  | [], m₂, l, h => ⟨[], l, rfl, List.Forall₂.nil, h⟩
  | b :: m₁, m₂, l, h => by
    cases l with
    | nil => cases h
    | cons a l =>
      rw [List.cons_append, List.forall₂_cons] at h
      obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := forall₂_append_split R m₁ m₂ l h.2
      exact ⟨a :: l₁, l₂, rfl, List.Forall₂.cons h.1 h₁, h₂⟩

-- The weight n ↦ sum of b_j p_j over n = prod p_j ^ b_j is additive.
theorem weight_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).factorization.sum (fun p β => β * p) =
      a.factorization.sum (fun p β => β * p) + b.factorization.sum (fun p β => β * p) := by
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

-- The product of a list of subgroup elements, computed in the ambient group.
theorem prod_map_subtype {G : Type} [Group G] (H : Subgroup G) (k : List H) :
    (k.map (⟨Subtype.val, Subtype.val_injective⟩ : H ↪ G)).prod = ((k.prod : H) : G) := by
  induction k with
  | nil => simp
  | cons h k ih =>
    simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, ih]
    rfl

-- A group of prime order p has the one-block signature [G] of length p.
theorem mls_of_prime {G : Type} [Group G] [Finite G] (hp : (Nat.card G).Prime) :
    ∃ α : List (Finset G), OMA.S_arxiv_1908_04125.IsLogSignature α ∧
      (α.map Finset.card).sum = (Nat.card G).factorization.sum (fun p β => β * p) := by
  have : Fintype G := Fintype.ofFinite G
  refine ⟨[Finset.univ], ?_, ?_⟩
  · intro g
    refine ⟨[g], ⟨List.Forall₂.cons (Finset.mem_univ g) List.Forall₂.nil, by simp⟩, ?_⟩
    rintro y ⟨hy, hyp⟩
    cases y with
    | nil => cases hy
    | cons a t =>
      rw [List.forall₂_cons, List.forall₂_nil_right_iff] at hy
      obtain ⟨_, rfl⟩ := hy
      simp only [List.prod_cons, List.prod_nil, mul_one] at hyp
      rw [hyp]
  · rw [hp.factorization, Finsupp.sum_single_index (zero_mul _)]
    simp [Nat.card_eq_fintype_card]

-- Extension lemma: an MLS of a normal subgroup and one of the quotient give an MLS of G.
theorem mls_of_normal {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hN : ∃ α : List (Finset N), OMA.S_arxiv_1908_04125.IsLogSignature α ∧
      (α.map Finset.card).sum = (Nat.card N).factorization.sum (fun p β => β * p))
    (hQ : ∃ β : List (Finset (G ⧸ N)), OMA.S_arxiv_1908_04125.IsLogSignature β ∧
      (β.map Finset.card).sum = (Nat.card (G ⧸ N)).factorization.sum (fun p β => β * p)) :
    ∃ γ : List (Finset G), OMA.S_arxiv_1908_04125.IsLogSignature γ ∧
      (γ.map Finset.card).sum = (Nat.card G).factorization.sum (fun p β => β * p) := by
  obtain ⟨α, hα, hαl⟩ := hN
  obtain ⟨β, hβ, hβl⟩ := hQ
  let σ : (G ⧸ N) ↪ G := ⟨Quotient.out, Quotient.out_injective⟩
  let ι : N ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  have hσ : ∀ q : G ⧸ N, ((σ q : G) : G ⧸ N) = q := fun q => QuotientGroup.out_eq' q
  -- the image of a product of section values in the quotient
  have hmkσ : ∀ k : List (G ⧸ N), (((k.map σ).prod : G) : G ⧸ N) = k.prod := by
    intro k
    induction k with
    | nil => simp
    | cons q k ih =>
      simp only [List.map_cons, List.prod_cons, QuotientGroup.mk_mul, ih, hσ]
  have hmkι : ∀ k : List N, (((k.map ι).prod : G) : G ⧸ N) = 1 := by
    intro k
    rw [QuotientGroup.eq_one_iff]
    induction k with
    | nil => simp
    | cons n k ih =>
      simp only [List.map_cons, List.prod_cons]
      exact N.mul_mem n.2 ih
  have hvalι : ∀ k : List N, ((k.map ι).prod : G) = ((k.prod : N) : G) :=
    prod_map_subtype N
  refine ⟨β.map (fun B => B.map σ) ++ α.map (fun A => A.map ι), ?_, ?_⟩
  · intro g
    obtain ⟨k₁, ⟨hk₁, hk₁p⟩, hk₁u⟩ := hβ (g : G ⧸ N)
    set x : G := (k₁.map σ).prod with hxdef
    have hx : ((x : G) : G ⧸ N) = (g : G ⧸ N) := by rw [hxdef, hmkσ, hk₁p]
    have hn : x⁻¹ * g ∈ N := QuotientGroup.eq.mp hx
    obtain ⟨k₂, ⟨hk₂, hk₂p⟩, hk₂u⟩ := hα ⟨x⁻¹ * g, hn⟩
    refine ⟨k₁.map σ ++ k₂.map ι, ⟨?_, ?_⟩, ?_⟩
    · exact List.rel_append (forall₂_map_embedding σ β k₁ hk₁)
        (forall₂_map_embedding ι α k₂ hk₂)
    · rw [List.prod_append, ← hxdef, hvalι, hk₂p]
      simp
    · rintro l ⟨hl, hlp⟩
      obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := forall₂_append_split _ _ _ l hl
      obtain ⟨m₁, hm₁, rfl⟩ := forall₂_of_map_embedding σ β l₁ h₁
      obtain ⟨m₂, hm₂, rfl⟩ := forall₂_of_map_embedding ι α l₂ h₂
      have hq : m₁.prod = (g : G ⧸ N) := by
        have := congrArg (fun y : G => (y : G ⧸ N)) hlp
        simp only [List.prod_append, QuotientGroup.mk_mul, hmkσ, hmkι, mul_one] at this
        exact this
      have e₁ : m₁ = k₁ := hk₁u m₁ ⟨hm₁, hq⟩
      subst e₁
      have hp2 : ((m₂.prod : N) : G) = x⁻¹ * g := by
        rw [List.prod_append, ← hxdef, hvalι] at hlp
        rw [← hlp]
        group
      have e₂ : m₂ = k₂ := hk₂u m₂ ⟨hm₂, Subtype.ext hp2⟩
      subst e₂
      rfl
  · have hcard : Nat.card G = Nat.card N * Nat.card (G ⧸ N) := (Subgroup.card_mul_index N).symm
    have h0 : Nat.card N ≠ 0 := Nat.card_pos.ne'
    have h0' : Nat.card (G ⧸ N) ≠ 0 := Nat.card_pos.ne'
    rw [hcard, weight_mul h0 h0', List.map_append, List.sum_append, List.map_map,
      List.map_map, add_comm]
    congr 1
    · rw [← hαl]
      congr 1
      apply List.map_congr_left
      intro A _
      simp
    · rw [← hβl]
      congr 1
      apply List.map_congr_left
      intro B _
      simp

-- The main theorem: strong induction on the order of the group.
theorem main : H1 → H2 → OMA.S_arxiv_1908_04125.AllMLS := by
  intro h1 h2
  suffices H : ∀ n : ℕ, ∀ (G : Type) [Group G] [Finite G], Nat.card G = n →
      ∃ α : List (Finset G), OMA.S_arxiv_1908_04125.IsLogSignature α ∧
        (α.map Finset.card).sum = (Nat.card G).factorization.sum (fun p β => β * p) by
    intro G _ _
    exact H _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hn
  rcases subsingleton_or_nontrivial G with hG | hG
  · refine ⟨[], ?_, ?_⟩
    · intro g
      refine ⟨[], ⟨List.Forall₂.nil, Subsingleton.elim _ _⟩, ?_⟩
      rintro y ⟨hy, _⟩
      exact List.forall₂_nil_right_iff.mp hy
    · simp [Nat.card_unique]
  · by_cases hs : IsSimpleGroup G
    · by_cases hp : (Nat.card G).Prime
      · exact mls_of_prime hp
      · by_cases hf : ∃ A B : Subgroup G, A ≠ ⊤ ∧ B ≠ ⊤ ∧ A ⊓ B = ⊥ ∧
            Nat.card A * Nat.card B = Nat.card G
        · obtain ⟨A, B, hA, hB, hAB, hcard⟩ := hf
          have hAlt : Nat.card A < Nat.card G :=
            lt_of_le_of_ne (Subgroup.card_le_card_group A)
              (fun h => hA ((Subgroup.card_eq_iff_eq_top A).mp h))
          have hBlt : Nat.card B < Nat.card G :=
            lt_of_le_of_ne (Subgroup.card_le_card_group B)
              (fun h => hB ((Subgroup.card_eq_iff_eq_top B).mp h))
          exact h1 G A B hAB hcard (ih _ (hn ▸ hAlt) A rfl) (ih _ (hn ▸ hBlt) B rfl)
        · refine h2 G hs hp fun A B hA hB hAB hcard => hf ⟨A, B, hA, hB, hAB, hcard⟩
    · obtain ⟨N, hNn, hbot, htop⟩ : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
        by_contra hc
        apply hs
        refine IsSimpleGroup.mk fun H hH => ?_
        by_cases hb : H = ⊥
        · exact Or.inl hb
        · by_cases ht : H = ⊤
          · exact Or.inr ht
          · exact absurd ⟨H, hH, hb, ht⟩ hc
      have hcard : Nat.card N * Nat.card (G ⧸ N) = Nat.card G := Subgroup.card_mul_index N
      have hN1 : 1 < Nat.card N := (Subgroup.one_lt_card_iff_ne_bot N).mpr hbot
      have hNlt : Nat.card N < Nat.card G :=
        lt_of_le_of_ne (Subgroup.card_le_card_group N)
          (fun h => htop ((Subgroup.card_eq_iff_eq_top N).mp h))
      have hQ0 : 0 < Nat.card (G ⧸ N) := Nat.card_pos
      have hQlt : Nat.card (G ⧸ N) < Nat.card G := by
        rw [← hcard]
        exact lt_mul_of_one_lt_left hQ0 hN1
      exact mls_of_normal N (ih _ (hn ▸ hNlt) N rfl) (ih _ (hn ▸ hQlt) (G ⧸ N) rfl)

end OMA.R_arxiv_1908_04125_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e75e28aac8ebf1c07c7aeaa7a52668ba7c05d16e/proofs/arxiv-1908.04125.R1.H1.lean
namespace MLSBarrier

open OMA.R_arxiv_1908_04125_R1

theorem exactFactorization : OMA.R_arxiv_1908_04125_R1.H1 := by
  intro G _ _ A B hAB hcard hA hB
  obtain ⟨α, hα, hαl⟩ := hA
  obtain ⟨β, hβ, hβl⟩ := hB
  let ιA : A ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  let ιB : B ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  let mulAB : A × B → G := fun p => (p.1 : G) * (p.2 : G)
  have hmul_inj : Function.Injective mulAB := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    change (a₁ : G) * (b₁ : G) = (a₂ : G) * (b₂ : G) at h
    have hdiff : (a₂ : G)⁻¹ * (a₁ : G) = (b₂ : G) * (b₁ : G)⁻¹ := by
      calc
        (a₂ : G)⁻¹ * (a₁ : G) = (a₂ : G)⁻¹ * ((a₁ : G) * (b₁ : G)) * (b₁ : G)⁻¹ := by group
        _ = (a₂ : G)⁻¹ * ((a₂ : G) * (b₂ : G)) * (b₁ : G)⁻¹ := by rw [h]
        _ = (b₂ : G) * (b₁ : G)⁻¹ := by group
    have hmemA : (a₂ : G)⁻¹ * (a₁ : G) ∈ A := A.mul_mem (A.inv_mem a₂.2) a₁.2
    have hmemB : (a₂ : G)⁻¹ * (a₁ : G) ∈ B := by
      rw [hdiff]
      exact B.mul_mem b₂.2 (B.inv_mem b₁.2)
    have hmem_bot : (a₂ : G)⁻¹ * (a₁ : G) ∈ (⊥ : Subgroup G) := by
      rw [← hAB]
      exact ⟨hmemA, hmemB⟩
    have ha_one : (a₂ : G)⁻¹ * (a₁ : G) = 1 := Subgroup.mem_bot.mp hmem_bot
    have hb_one : (b₂ : G) * (b₁ : G)⁻¹ = 1 := hdiff ▸ ha_one
    have ha : a₁ = a₂ := Subtype.ext (inv_mul_eq_one.mp ha_one).symm
    have hb : b₁ = b₂ := Subtype.ext (mul_inv_eq_one.mp hb_one).symm
    exact Prod.ext ha hb
  have : Fintype G := Fintype.ofFinite G
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  have hcard_prod : Fintype.card (A × B) = Fintype.card G := by
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, hcard]
  have hmul_bij : Function.Bijective mulAB :=
    (Fintype.bijective_iff_injective_and_card mulAB).mpr ⟨hmul_inj, hcard_prod⟩
  refine ⟨α.map (fun X => X.map ιA) ++ β.map (fun Y => Y.map ιB), ?_, ?_⟩
  · intro g
    obtain ⟨⟨a, b⟩, hab⟩ := hmul_bij.2 g
    obtain ⟨k₁, ⟨hk₁, hk₁p⟩, hk₁u⟩ := hα a
    obtain ⟨k₂, ⟨hk₂, hk₂p⟩, hk₂u⟩ := hβ b
    refine ⟨k₁.map ιA ++ k₂.map ιB, ⟨?_, ?_⟩, ?_⟩
    · exact List.rel_append (forall₂_map_embedding ιA α k₁ hk₁)
        (forall₂_map_embedding ιB β k₂ hk₂)
    · rw [List.prod_append, prod_map_subtype A k₁, prod_map_subtype B k₂, hk₁p, hk₂p]
      exact hab
    · rintro l ⟨hl, hlp⟩
      obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := forall₂_append_split _ _ _ l hl
      obtain ⟨m₁, hm₁, rfl⟩ := forall₂_of_map_embedding ιA α l₁ h₁
      obtain ⟨m₂, hm₂, rfl⟩ := forall₂_of_map_embedding ιB β l₂ h₂
      have heq : mulAB (m₁.prod, m₂.prod) = mulAB (a, b) := by
        change ((m₁.prod : A) : G) * ((m₂.prod : B) : G) = (a : G) * (b : G)
        rw [← prod_map_subtype A m₁, ← prod_map_subtype B m₂, ← List.prod_append, hlp, ← hab]
      have hpair := hmul_inj heq
      have hm₁p : m₁.prod = a := congrArg Prod.fst hpair
      have hm₂p : m₂.prod = b := congrArg Prod.snd hpair
      have e₁ : m₁ = k₁ := hk₁u m₁ ⟨hm₁, hm₁p⟩
      have e₂ : m₂ = k₂ := hk₂u m₂ ⟨hm₂, hm₂p⟩
      rw [e₁, e₂]
  · have hA0 : Nat.card A ≠ 0 := Nat.card_pos.ne'
    have hB0 : Nat.card B ≠ 0 := Nat.card_pos.ne'
    rw [← hcard, weight_mul hA0 hB0, List.map_append, List.sum_append, List.map_map,
      List.map_map]
    congr 1
    · rw [← hαl]
      congr 1
      apply List.map_congr_left
      intro X _
      simp
    · rw [← hβl]
      congr 1
      apply List.map_congr_left
      intro Y _
      simp

open OMA.S_arxiv_1908_04125

/-- The minimal logarithmic signature conjecture for finite simple groups. -/
def SimpleMLS : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G →
    ∃ α : List (Finset G), IsLogSignature α ∧
      (α.map Finset.card).sum = (Nat.card G).factorization.sum (fun p β => β * p)

theorem h2_iff_all_mls : H2 ↔ AllMLS := by
  constructor
  · exact OMA.R_arxiv_1908_04125_R1.main exactFactorization
  · intro hall G _ _ _ _ _
    exact hall G

theorem h2_iff_simple_mls : H2 ↔ SimpleMLS := by
  constructor
  · intro h₂ G _ _ _
    exact h2_iff_all_mls.mp h₂ G
  · intro hs G _ _ hsimple _ _
    exact hs G hsimple

end MLSBarrier
