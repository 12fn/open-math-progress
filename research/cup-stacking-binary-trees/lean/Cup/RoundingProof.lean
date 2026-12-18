/-
Lemma 6.1 of proof.md (rounding), proved via the Tutte gadget and Birkhoff's theorem
(`exists_eq_sum_perm_of_mem_doublyStochastic` in Mathlib) instead of Hoffman-Kruskal.
-/
import Mathlib

namespace Cup

open Finset

section Bip

variable {F P : Type} [Fintype F] [Fintype P] [DecidableEq F] [DecidableEq P]

/-- The gadget matrix.  Rows: left ports `inl f` and dummies `inr ⟨a, k⟩` attached to the right node `a`;
columns: right ports `inl g` and dummies `inr ⟨a, k⟩` attached to the left node `a`. -/
def gadget (lam rho : F → P) (u : F → ℚ) (m : P → ℕ) :
    Matrix (F ⊕ (Σ a : P, Fin (m a))) (F ⊕ (Σ a : P, Fin (m a))) ℚ
  | .inl f, .inl g => if f = g then 1 - u f else 0
  | .inl f, .inr x => if lam f = x.1 then u f / m x.1 else 0
  | .inr x, .inl g => if rho g = x.1 then u g / m x.1 else 0
  | .inr _, .inr _ => 0

omit [Fintype F] [DecidableEq F] [DecidableEq P] in
theorem sigsum (m : P → ℕ) (g : P → ℚ) :
    ∑ x : (Σ a : P, Fin (m a)), g x.1 = ∑ a, (m a : ℚ) * g a := by
  rw [Fintype.sum_sigma]
  simp

/-- In a bipartite multigraph (edges `F`, left end `lam f`, right end `rho f`) with fractional weights
`u ∈ (0,1]` whose left and right degree sums are the integers `m a`, one can select edges (`ind f = 1`) with
exactly `m a` selected edges at every left node and at every right node. -/
theorem bip_select (lam rho : F → P) (u : F → ℚ) (m : P → ℕ)
    (hu0 : ∀ f, 0 < u f) (hu1 : ∀ f, u f ≤ 1)
    (hL : ∀ a, ∑ f, (if lam f = a then u f else 0) = m a)
    (hR : ∀ a, ∑ f, (if rho f = a then u f else 0) = m a) :
    ∃ ind : F → ℕ, (∀ f, ind f ≤ 1) ∧
      (∀ a, ∑ f, (if lam f = a then ind f else 0) = m a) ∧
      (∀ a, ∑ f, (if rho f = a then ind f else 0) = m a) := by
  classical
  have mpos : ∀ f, (0 : ℚ) < m (lam f) := by
    intro f
    rw [← hL (lam f)]
    have h := Finset.single_le_sum (f := fun g => if lam g = lam f then u g else 0)
      (fun g _ => by split_ifs <;> [exact (hu0 g).le; exact le_rfl]) (Finset.mem_univ f)
    simp only [if_true] at h
    exact lt_of_lt_of_le (hu0 f) h
  have mposR : ∀ f, (0 : ℚ) < m (rho f) := by
    intro f
    rw [← hR (rho f)]
    have h := Finset.single_le_sum (f := fun g => if rho g = rho f then u g else 0)
      (fun g _ => by split_ifs <;> [exact (hu0 g).le; exact le_rfl]) (Finset.mem_univ f)
    simp only [if_true] at h
    exact lt_of_lt_of_le (hu0 f) h
  have hM : gadget lam rho u m ∈ doublyStochastic ℚ (F ⊕ (Σ a : P, Fin (m a))) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨?_, ?_, ?_⟩
    · rintro (f | x) (g | y)
      · simp only [gadget]; split_ifs
        · exact sub_nonneg.2 (hu1 f)
        · exact le_rfl
      · simp only [gadget]; split_ifs
        · exact div_nonneg (hu0 f).le (Nat.cast_nonneg _)
        · exact le_rfl
      · simp only [gadget]; split_ifs
        · exact div_nonneg (hu0 g).le (Nat.cast_nonneg _)
        · exact le_rfl
      · simp [gadget]
    · rintro (f | x)
      · rw [Fintype.sum_sum_type]
        simp only [gadget]
        rw [sigsum m (fun a => if lam f = a then u f / m a else 0)]
        rw [Finset.sum_ite_eq, Finset.sum_eq_single (lam f)]
        · have := mpos f
          simp only [Finset.mem_univ, if_true]
          field_simp
          ring
        · intro b _ hb
          rw [if_neg (Ne.symm hb), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Fintype.sum_sum_type]
        simp only [gadget, Finset.sum_const_zero, add_zero]
        have hx : (0 : ℚ) < m x.1 := by
          have : 0 < m x.1 := Fin.pos x.2
          exact_mod_cast this
        have h2 : ∑ g, (if rho g = x.1 then u g / (m x.1 : ℚ) else 0)
            = (∑ g, (if rho g = x.1 then u g else 0)) / (m x.1 : ℚ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun g _ => ?_
          split_ifs <;> simp
        rw [h2, hR x.1]
        exact div_self hx.ne'
    · rintro (g | y)
      · rw [Fintype.sum_sum_type]
        simp only [gadget]
        rw [sigsum m (fun a => if rho g = a then u g / m a else 0)]
        rw [Finset.sum_ite_eq', Finset.sum_eq_single (rho g)]
        · have := mposR g
          simp only [Finset.mem_univ, if_true]
          field_simp
          ring
        · intro b _ hb
          rw [if_neg (Ne.symm hb), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Fintype.sum_sum_type]
        simp only [gadget, Finset.sum_const_zero, add_zero]
        have hx : (0 : ℚ) < m y.1 := by
          have : 0 < m y.1 := Fin.pos y.2
          exact_mod_cast this
        have h2 : ∑ f, (if lam f = y.1 then u f / (m y.1 : ℚ) else 0)
            = (∑ f, (if lam f = y.1 then u f else 0)) / (m y.1 : ℚ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun g _ => ?_
          split_ifs <;> simp
        rw [h2, hL y.1]
        exact div_self hx.ne'
  obtain ⟨w, hw0, hw1, hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  obtain ⟨σ, hσ⟩ : ∃ σ, 0 < w σ := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have : ∑ σ, w σ = 0 := Finset.sum_eq_zero (fun σ _ => le_antisymm (hcon σ) (hw0 σ))
    rw [this] at hw1
    exact zero_ne_one hw1
  have hpos : ∀ i, 0 < gadget lam rho u m i (σ i) := by
    intro i
    have h1 := congrFun (congrFun hwM i) (σ i)
    rw [← h1, Matrix.sum_apply]
    have h2 := Finset.single_le_sum
      (f := fun τ : Equiv.Perm (F ⊕ (Σ a : P, Fin (m a))) => (w τ • Equiv.Perm.permMatrix ℚ τ) i (σ i))
      (fun τ _ => by
        simp only [Matrix.smul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, smul_eq_mul]
        split_ifs
        · simpa using hw0 τ
        · simp)
      (Finset.mem_univ σ)
    refine lt_of_lt_of_le ?_ h2
    simpa [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply] using hσ
  have A1 : ∀ f g, σ (.inl f) = .inl g → f = g := by
    intro f g h
    have := hpos (.inl f)
    rw [h] at this
    simp only [gadget] at this
    by_contra hne
    rw [if_neg hne] at this
    exact lt_irrefl _ this
  have A2 : ∀ f x, σ (.inl f) = .inr x → lam f = x.1 := by
    intro f x h
    have := hpos (.inl f)
    rw [h] at this
    simp only [gadget] at this
    by_contra hne
    rw [if_neg hne] at this
    exact lt_irrefl _ this
  have A3 : ∀ x y, σ (.inr x) ≠ .inr y := by
    intro x y h
    have := hpos (.inr x)
    rw [h] at this
    simp only [gadget] at this
    exact lt_irrefl _ this
  have A4 : ∀ x g, σ (.inr x) = .inl g → rho g = x.1 := by
    intro x g h
    have := hpos (.inr x)
    rw [h] at this
    simp only [gadget] at this
    by_contra hne
    rw [if_neg hne] at this
    exact lt_irrefl _ this
  have hpre : ∀ x : (Σ a : P, Fin (m a)), ∃ f, σ (.inl f) = .inr x := by
    intro x
    rcases h : σ.symm (.inr x) with f | y
    · exact ⟨f, by rw [← h]; simp⟩
    · exact absurd (by rw [← h]; simp) (A3 y x)
  have hpost : ∀ x : (Σ a : P, Fin (m a)), ∃ g, σ (.inr x) = .inl g := by
    intro x
    rcases h : σ (.inr x) with g | y
    · exact ⟨g, rfl⟩
    · exact absurd h (A3 x y)
  choose pre hpre using hpre
  choose post hpost using hpost
  have cardL : ∀ a, (Finset.univ.filter fun f => lam f = a ∧ σ (.inl f) ≠ .inl f).card = m a := by
    intro a
    have : (Finset.univ.filter fun f => lam f = a ∧ σ (.inl f) ≠ .inl f)
        = Finset.image (fun k : Fin (m a) => pre ⟨a, k⟩) Finset.univ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        rcases h : σ (.inl f) with g | x
        · exact absurd (by rw [h, A1 f g h]) h2
        · have h3 := A2 f x h
          obtain ⟨a', k⟩ := x
          simp only at h3
          rw [h1] at h3
          subst h3
          refine ⟨k, ?_⟩
          have : σ (.inl (pre ⟨a, k⟩)) = σ (.inl f) := by rw [hpre, h]
          exact Sum.inl.inj (σ.injective this)
      · rintro ⟨k, rfl⟩
        refine ⟨A2 _ _ (hpre ⟨a, k⟩), ?_⟩
        rw [hpre]
        simp
    rw [this, Finset.card_image_of_injective]
    · simp
    · intro k k' h
      simp only at h
      have h2 : (Sum.inr ⟨a, k⟩ : F ⊕ (Σ a : P, Fin (m a))) = Sum.inr ⟨a, k'⟩ := by
        rw [← hpre ⟨a, k⟩, ← hpre ⟨a, k'⟩, h]
      have h3 := Sum.inr.inj h2
      simpa using h3
  have cardR : ∀ a, (Finset.univ.filter fun g => rho g = a ∧ σ (.inl g) ≠ .inl g).card = m a := by
    intro a
    have : (Finset.univ.filter fun g => rho g = a ∧ σ (.inl g) ≠ .inl g)
        = Finset.image (fun k : Fin (m a) => post ⟨a, k⟩) Finset.univ := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        have hs : σ (σ.symm (.inl g)) = .inl g := by simp
        rcases h : σ.symm (.inl g) with f | x
        · rw [h] at hs
          have := A1 f g hs
          subst this
          exact absurd hs h2
        · rw [h] at hs
          have h3 := A4 x g hs
          obtain ⟨a', k⟩ := x
          simp only at h3
          rw [h1] at h3
          subst h3
          refine ⟨k, ?_⟩
          have : (Sum.inl (post ⟨a, k⟩) : F ⊕ (Σ a : P, Fin (m a))) = Sum.inl g := by
            rw [← hpost, hs]
          exact Sum.inl.inj this
      · rintro ⟨k, rfl⟩
        refine ⟨A4 _ _ (hpost ⟨a, k⟩), ?_⟩
        intro h
        have := σ.injective (h.trans (hpost ⟨a, k⟩).symm)
        simp at this
    rw [this, Finset.card_image_of_injective]
    · simp
    · intro k k' h
      simp only at h
      have h2 : σ (Sum.inr ⟨a, k⟩ : F ⊕ (Σ a : P, Fin (m a))) = σ (Sum.inr ⟨a, k'⟩) := by
        rw [hpost ⟨a, k⟩, hpost ⟨a, k'⟩, h]
      have h3 := Sum.inr.inj (σ.injective h2)
      simpa using h3
  refine ⟨fun f => if σ (.inl f) ≠ .inl f then 1 else 0, ?_, ?_, ?_⟩
  · intro f; dsimp only; split_ifs <;> omega
  · intro a
    rw [← cardL a, Finset.card_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases h1 : lam f = a <;> by_cases h2 : σ (.inl f) = .inl f <;> simp [h1, h2]
  · intro a
    rw [← cardR a, Finset.card_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases h1 : rho f = a <;> by_cases h2 : σ (.inl f) = .inl f <;> simp [h1, h2]

end Bip

/-- Lemma 6.1.  `Γ` is a finite multigraph with node set `P` and edge set `E`; the edge `e` has ends `s e` and
`t e` (a loop if they coincide), so the incidence matrix has entries `[s e = a] + [t e = a]`.  If `Y` is a vector
of even non-negative integers and `x0 ≥ 0` is rational with `A x0 = Y`, then there is a non-negative integer
vector `x` with `A x = Y` and `|x e - x0 e| ≤ 2` for all `e`. -/
theorem rounding_proof {P E : Type} [Fintype P] [Fintype E] [DecidableEq P] [DecidableEq E]
    (s t : E → P) (Y : P → ℕ) (hY : ∀ a, Even (Y a)) (x0 : E → ℚ) (hx0 : ∀ e, 0 ≤ x0 e)
    (hA : ∀ a, ∑ e, (((if s e = a then 1 else 0) + (if t e = a then 1 else 0) : ℕ) : ℚ) * x0 e = Y a) :
    ∃ x : E → ℕ, (∀ a, ∑ e, ((if s e = a then 1 else 0) + (if t e = a then 1 else 0)) * x e = Y a) ∧
      ∀ e, |(x e : ℚ) - x0 e| ≤ 2 := by
  classical
  choose c hc using hY
  -- x0 = 2 (q + z)
  let q : E → ℤ := fun e => ⌊x0 e / 2⌋
  let z : E → ℚ := fun e => Int.fract (x0 e / 2)
  have hz0 : ∀ e, 0 ≤ z e := fun e => Int.fract_nonneg _
  have hz1 : ∀ e, z e < 1 := fun e => Int.fract_lt_one _
  have hq0 : ∀ e, 0 ≤ q e := fun e => Int.floor_nonneg.2 (div_nonneg (hx0 e) (by norm_num))
  have hx : ∀ e, x0 e = 2 * ((q e : ℚ) + z e) := by
    intro e
    have := Int.floor_add_fract (x0 e / 2)
    simp only [q, z]
    linarith
  let inc : P → E → ℚ := fun a e => (if s e = a then 1 else 0) + (if t e = a then 1 else 0)
  have hA' : ∀ a, ∑ e, inc a e * x0 e = 2 * (c a : ℚ) := by
    intro a
    have := hA a
    rw [hc a] at this
    push_cast at this
    simp only [inc]
    linarith
  -- the integers m a = sum_e inc (1 - z)
  let mz : P → ℤ := fun a => ∑ e, ((if s e = a then 1 else 0) + (if t e = a then 1 else 0)) * (1 + q e) - c a
  have hmz : ∀ a, (mz a : ℚ) = ∑ e, inc a e * (1 - z e) := by
    intro a
    have h1 : ∑ e, inc a e * (1 - z e) = ∑ e, inc a e * (1 + (q e : ℚ)) - (∑ e, inc a e * x0 e) / 2 := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hx e]; ring
    rw [h1, hA' a]
    simp only [mz, inc]
    push_cast
    ring
  have hmz0 : ∀ a, 0 ≤ mz a := by
    intro a
    have h : (0 : ℚ) ≤ (mz a : ℚ) := by
      rw [hmz a]
      refine Finset.sum_nonneg fun e _ => mul_nonneg ?_ (by linarith [hz1 e])
      simp only [inc]
      positivity
    exact_mod_cast h
  let m : P → ℕ := fun a => (mz a).toNat
  have hm : ∀ a, (m a : ℚ) = ∑ e, inc a e * (1 - z e) := by
    intro a
    rw [← hmz a]
    have : ((m a : ℕ) : ℤ) = mz a := Int.toNat_of_nonneg (hmz0 a)
    exact_mod_cast congrArg (Int.cast (R := ℚ)) this
  -- the double cover
  let lam : E × Bool → P := fun f => if f.2 then t f.1 else s f.1
  let rho : E × Bool → P := fun f => if f.2 then s f.1 else t f.1
  let u : E × Bool → ℚ := fun f => 1 - z f.1
  have hL : ∀ a, ∑ f, (if lam f = a then u f else 0) = m a := by
    intro a
    rw [hm a, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_bool]
    simp only [lam, u, inc, if_true, Bool.false_eq_true, if_false]
    split_ifs <;> ring
  have hR : ∀ a, ∑ f, (if rho f = a then u f else 0) = m a := by
    intro a
    rw [hm a, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_bool]
    simp only [rho, u, inc, if_true, Bool.false_eq_true, if_false]
    split_ifs <;> ring
  obtain ⟨ind, hind, hiL, hiR⟩ := bip_select lam rho u m (fun f => by simp only [u]; linarith [hz1 f.1])
    (fun f => by simp only [u]; linarith [hz0 f.1]) hL hR
  have hiL' : ∀ a, ∑ e, ((if t e = a then (ind (e, true) : ℚ) else 0) + (if s e = a then (ind (e, false) : ℚ) else 0))
      = m a := by
    intro a
    have := hiL a
    rw [Fintype.sum_prod_type] at this
    simp only [Fintype.sum_bool, lam, if_true, Bool.false_eq_true, if_false] at this
    have h2 := congrArg (Nat.cast (R := ℚ)) this
    push_cast at h2
    exact h2
  have hiR' : ∀ a, ∑ e, ((if s e = a then (ind (e, true) : ℚ) else 0) + (if t e = a then (ind (e, false) : ℚ) else 0))
      = m a := by
    intro a
    have := hiR a
    rw [Fintype.sum_prod_type] at this
    simp only [Fintype.sum_bool, rho, if_true, Bool.false_eq_true, if_false] at this
    have h2 := congrArg (Nat.cast (R := ℚ)) this
    push_cast at h2
    exact h2
  have hqn : ∀ e, (((q e).toNat : ℕ) : ℚ) = (q e : ℚ) := by
    intro e
    have : (((q e).toNat : ℕ) : ℤ) = q e := Int.toNat_of_nonneg (hq0 e)
    exact_mod_cast congrArg (Int.cast (R := ℚ)) this
  have hind' : ∀ f, (ind f : ℚ) ≤ 1 := fun f => by exact_mod_cast hind f
  have hind0 : ∀ f, (0 : ℚ) ≤ (ind f : ℚ) := fun f => Nat.cast_nonneg _
  refine ⟨fun e => 2 * (q e).toNat + (1 - ind (e, false)) + (1 - ind (e, true)), ?_, ?_⟩
  · intro a
    have key : ((∑ e, ((if s e = a then 1 else 0) + (if t e = a then 1 else 0)) *
        (2 * (q e).toNat + (1 - ind (e, false)) + (1 - ind (e, true))) : ℕ) : ℚ) = (Y a : ℚ) := by
      push_cast [Nat.cast_sub (hind _)]
      have h1 : ∑ e, (((if s e = a then 1 else 0) + (if t e = a then 1 else 0) : ℚ) *
            (2 * (((q e).toNat : ℕ) : ℚ) + (1 - (ind (e, false) : ℚ)) + (1 - (ind (e, true) : ℚ))))
          = ∑ e, (2 * (inc a e * (1 + (q e : ℚ)))
              - ((if t e = a then (ind (e, true) : ℚ) else 0) + (if s e = a then (ind (e, false) : ℚ) else 0))
              - ((if s e = a then (ind (e, true) : ℚ) else 0) + (if t e = a then (ind (e, false) : ℚ) else 0))) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hqn e]
        simp only [inc]
        split_ifs <;> ring
      rw [h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hiL' a, hiR' a, ← Finset.mul_sum]
      have h3 : ∑ e, inc a e * (1 + (q e : ℚ)) = (m a : ℚ) + c a := by
        have hmm : (m a : ℚ) = (mz a : ℚ) := (hm a).trans (hmz a).symm
        rw [hmm]
        simp only [mz, inc]
        push_cast
        ring
      rw [h3, hc a]
      push_cast
      ring
    exact_mod_cast key
  · intro e
    have h1 := hind' (e, false)
    have h2 := hind' (e, true)
    have h3 := hind0 (e, false)
    have h4 := hind0 (e, true)
    push_cast [Nat.cast_sub (hind _)]
    rw [hqn e, hx e, abs_le]
    constructor <;> linarith [hz0 e, hz1 e]

end Cup

#print axioms Cup.rounding_proof
