import Atree
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

def Avoids (S : Finset ℕ) (p : ℕ) :=
  ∃ k < p^2, k - carmichael k = p ∧ Disjoint k.primeFactors S

def Independent (S : Finset ℕ) :=
  ∀ p ∈ S, Nat.Prime p ∧ ((∃ k < p^2, k - carmichael k = p) → Avoids S p)

lemma mass_mono {s t : Finset ℕ} (hs : s ⊆ t) : mass s ≤ mass t :=
  sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity

lemma mass_nonneg (s : Finset ℕ) : 0 ≤ mass s :=
  sum_nonneg fun _ _ => by positivity

lemma primeMass_le (S : ℕ → Prop) (R : ℕ) :
    primeMass S R ≤ ∑ p ∈ Nat.primesLE (sizeR R), (1:ℝ)/p := by
  classical
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

lemma mem_omitted (P : ℕ → ℕ → Prop) {p R : ℕ} (hp : p.Prime) (he : scale p = R)
    (h : ¬ P R p) : p ∈ omitted P R := by
  classical
  have hl := scale_le p
  rw [he] at hl
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hp⟩,he,h⟩

lemma small_correction : ∀ᶠ R : ℕ in atTop, ∀ S : Finset ℕ,
    Real.exp (-(R:ℝ)) * primeMass (· ∈ S) R ≤ 1 := by
  have h := (isLittleO_pow_exp_atTop (n := 1)).bound (by norm_num : (0:ℝ) < 1/12)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,prime_mass_scale,
    eventually_ge_atTop 1] with R hr hu hR S
  rw [pow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Nat.cast_nonneg R : (0:ℝ) ≤ R)] at hr
  rw [Real.exp_neg,inv_mul_eq_div,div_le_one (Real.exp_pos _)]
  refine le_trans (primeMass_le _ _)
    (hu.trans ?_)
  linarith [show (1:ℝ) ≤ R by exact_mod_cast hR]

def Rich (S : Finset ℕ) (R : ℕ) : Prop :=
  10 * Real.log R + 2 < primeMass (· ∈ S) R

lemma avoidance_regular (S : ℕ → Finset ℕ) :
    Regular fun R p => Rich (S R) R → ¬ Avoids (S R) p := by
  let f (R q : ℕ) := if q ∈ S R then -(R:ℝ) else 0
  apply (additive_regular f (by intro R q; unfold f; split <;> linarith [Nat.cast_nonneg (α:=ℝ) R])).imp
  filter_upwards [small_correction] with R hr p _ _ h hrich hrep
  obtain ⟨k,hk,he,hdis⟩ := hrep
  have h0 : ∑ q ∈ k.primeFactors, f R q = 0 := by
    apply sum_eq_zero
    intro q hq
    exact if_neg (disjoint_left.mp hdis hq)
  have hd : drift R (f R) =
      (Real.exp (-(R:ℝ)) - 1) * primeMass (· ∈ S R) R := by
    unfold drift primeMass
    rw [sum_filter,mul_sum]
    apply sum_congr rfl
    intro q hq
    unfold f
    by_cases h : q ∈ S R <;> simp [h,div_eq_mul_inv]
    ring
  unfold Rich at hrich
  have hh := h k hk he
  rw [h0,hd] at hh
  linarith only [hh,hrich,hr (S R)]

lemma uniform_eventually {α : Type*} [Nonempty α] (P : ℕ → α → Prop)
    (h : ∀ f : ℕ → α, ∀ᶠ R : ℕ in atTop, P R (f R)) :
    ∀ᶠ R : ℕ in atTop, ∀ a, P R a := by
  classical
  have hp (R : ℕ) : ∃ a, P R a → ∀ b, P R b := by
    by_cases h : ∀ b, P R b
    · exact ⟨Classical.arbitrary _,fun _ => h⟩
    push Not at h
    obtain ⟨b,hb⟩ := h
    exact ⟨b,fun h' => (hb h').elim⟩
  choose f hf using hp
  filter_upwards [h f] with R hr
  exact hf R hr

lemma independent_block {M : ℕ}
    (hb : ∀ p > M, Nat.Prime p → ∃ k < p^2, k - carmichael k = p) :
    ∀ᶠ R : ℕ in atTop, ∀ S : Finset ℕ, Independent S → Rich S R →
      mass (S.filter (fun p => scale p = R)) ≤ 4 * (1/(R:ℝ)^2) := by
  classical
  apply uniform_eventually
  intro S
  filter_upwards [(avoidance_regular S).mass_bound,eventually_ge_atTop 1,
    level_tendsto.eventually (eventually_ge_atTop M)] with R hh hr hm hi hrich
  refine le_trans (mass_mono ?_) hh
  intro p hp
  obtain ⟨hmem,he⟩ := mem_filter.mp hp
  obtain ⟨hpr,hav⟩ := hi p hmem
  have hpos := scale_prime he hr
  have hle := scale_le p
  rw [he] at hle
  apply mem_omitted _ hpr he
  exact fun hh => hh hrich (hav (hb p (by omega) hpr))

#print axioms independent_block
