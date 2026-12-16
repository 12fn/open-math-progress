import Adensity
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def Light (s : ℕ → ℕ → Finset ℕ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ R : ℕ in atTop, ∀ Y : ℕ, sizeR (R-1) ≤ Y → Y ≤ sizeR R →
    C * (R:ℝ)^2 * Real.log (sizeR R) * (s R Y).card ≤ Y

lemma Light.union {s t : ℕ → ℕ → Finset ℕ} (hs : Light s) (ht : Light t) :
    Light (fun R Y => s R Y ∪ t R Y) := by
  intro C hc
  filter_upwards [hs (2*C) (by positivity),ht (2*C) (by positivity),
    log_size_top.eventually (eventually_ge_atTop 0)] with R h1 h2 hl Y hY hy
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr
    (card_union_le (s R Y) (t R Y))) (by positivity :
      0 ≤ C * (R:ℝ)^2 * Real.log (sizeR R))) ?_
  rw [Nat.cast_add]
  linarith only [h1 Y hY hy,h2 Y hY hy]

lemma Light.biUnion {S : Finset ℕ} {s : ℕ → ℕ → ℕ → Finset ℕ}
    (hs : ∀ l ∈ S, Light (s l)) :
    Light (fun R Y => S.biUnion (fun l => s l R Y)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro C _
    exact Eventually.of_forall (fun R Y _ _ => by simp)
  | @insert a S ha ih =>
    simp only [mem_insert,forall_eq_or_imp] at hs
    simp only [Finset.biUnion_insert]
    exact hs.1.union (ih hs.2)

lemma Light.image {s : ℕ → ℕ → Finset ℕ} (hs : Light s) (f : ℕ → ℕ) :
    Light (fun R Y => (s R Y).image f) := by
  intro C hc
  filter_upwards [hs C hc, log_size_top.eventually (eventually_ge_atTop 0)] with R h hl Y hY hy
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le)
    (by positivity : 0 ≤ C*(R:ℝ)^2 * Real.log (sizeR R))).trans (h Y hY hy)

lemma find_scale (p : ℕ) : ∃ R, 2*p ≤ sizeR R :=
  (size_tendsto.eventually (eventually_ge_atTop (2*p))).exists

noncomputable def scale (p : ℕ) := Nat.find (find_scale p)

lemma scale_le (p : ℕ) : 2*p ≤ sizeR (scale p) := Nat.find_spec (find_scale p)

lemma scale_lt {p R : ℕ} (hp : scale p = R) (hR : 1 ≤ R) : sizeR (R-1) < 2*p :=
  lt_of_not_ge (Nat.find_min (find_scale p) (show R-1 < scale p by omega))

def Regular (P : ℕ → ℕ → Prop) : Prop :=
  ∃ s, Light s ∧ ∀ᶠ R : ℕ in atTop, ∀ p, Nat.Prime p → scale p = R →
    ∀ Y, 2*p ≤ Y → Y ≤ sizeR R → p ∉ s R Y → P R p

lemma Regular.and {P Q : ℕ → ℕ → Prop} (hp : Regular P) (hq : Regular Q) :
    Regular (fun R p => P R p ∧ Q R p) := by
  obtain ⟨s,hs,h⟩ := hp
  obtain ⟨t,ht,g⟩ := hq
  refine ⟨_,hs.union ht,?_⟩
  filter_upwards [h,g] with R hR gR p hp he Y hY hy hnot
  rw [mem_union,not_or] at hnot
  exact ⟨hR p hp he Y hY hy hnot.1,gR p hp he Y hY hy hnot.2⟩

open scoped Classical in
noncomputable def omitted (P : ℕ → ℕ → Prop) (R : ℕ) :=
  (Nat.primesLE (sizeR R)).filter fun p => scale p = R ∧ ¬ P R p

lemma rank_mass {s : Finset ℕ} {X : ℕ} {A : ℝ} (_hA : 0 < A)
    (h : ∀ p ∈ s, 0 < p ∧ p ≤ X ∧ A * ((s.filter (· ≤ p)).card:ℝ) ≤ 2*p) :
    A * mass s ≤ 2 * (1 + Real.log X) := by
  let f (p : ℕ) := (s.filter (· ≤ p)).card
  have hi : StrictMonoOn f ↑s := by
    intro a ha b hb hab
    apply card_lt_card
    constructor
    · intro p hp
      obtain ⟨hm,hp⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hm,hp.trans hab.le⟩
    · intro h'
      exact hab.not_ge (mem_filter.mp (h' (mem_filter.mpr ⟨hb,le_rfl⟩))).2
  have hf (p : ℕ) (hp : p ∈ s) : 0 < f p :=
    card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,le_rfl⟩⟩
  have hsub : s.image f ⊆ Icc 1 X := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    refine mem_Icc.mpr ⟨hf p hp,?_⟩
    have hs : s ⊆ Icc 1 X := fun q hq => mem_Icc.mpr ⟨(h q hq).1,(h q hq).2.1⟩
    exact (card_filter_le ..).trans ((card_le_card hs).trans (by simp [Nat.card_Icc]))
  have hh : ∑ u ∈ Icc 1 X, (u:ℝ)⁻¹ ≤ 1 + Real.log X := by
    have h' := harmonic_le_one_add_log X
    rw [harmonic_eq_sum_Icc] at h'
    push_cast at h'
    exact h'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hh)
      (by norm_num : (0:ℝ) ≤ 2))
  rw [sum_image hi.injOn,mass,mul_sum,mul_sum]
  apply sum_le_sum
  intro p hp
  have hp0 := (h p hp).1
  have hf0 := hf p hp
  field_simp
  rw [mul_comm _ (2:ℝ)]
  exact (h p hp).2.2

lemma Regular.mass_bound {P : ℕ → ℕ → Prop} (hr : Regular P) :
    ∀ᶠ R : ℕ in atTop, mass (omitted P R) ≤ 4 * (1/(R:ℝ)^2) := by
  classical
  obtain ⟨s,hs,ht⟩ := hr
  filter_upwards [hs 1 (by norm_num),ht,eventually_ge_atTop 1,
    log_size_top.eventually (eventually_ge_atTop 1)] with R h h' hR hl
  have hlog : 0 < Real.log (sizeR R) := by linarith
  have hp (p : ℕ) (hp : p ∈ omitted P R) :
      0 < p ∧ p ≤ sizeR R ∧
        (R:ℝ)^2 * Real.log (sizeR R) * (((omitted P R).filter (· ≤ p)).card:ℝ) ≤ 2*p := by
    obtain ⟨hm,he,_⟩ := mem_filter.mp hp
    obtain ⟨hx,hpr⟩ := Nat.mem_primesLE.mp hm
    refine ⟨hpr.pos,hx,?_⟩
    have hsub : (omitted P R).filter (· ≤ p) ⊆ s R (2*p) := by
      intro q hq
      obtain ⟨hm,hqp⟩ := mem_filter.mp hq
      obtain ⟨hm,heq,hbad⟩ := mem_filter.mp hm
      have hn : q ∈ s R (2*p) := Classical.byContradiction fun ho => hbad
        (h' q (Nat.mem_primesLE.mp hm).2 heq (2*p) (by omega) (he ▸ scale_le p) ho)
      exact hn
    have hb := h (2*p) (scale_lt he hR).le (he ▸ scale_le p)
    rw [one_mul,Nat.cast_mul,Nat.cast_ofNat] at hb
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub))
      (by positivity)).trans hb
  have hb := rank_mass (by positivity) hp
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hlog
  nlinarith only [hb,hl]

open scoped Classical in
noncomputable def badWeight (P : ℕ → ℕ → Prop) (p : ℕ) : ℝ :=
  if p.Prime ∧ ¬ P (scale p) p then 1/(p:ℝ) else 0

lemma Regular.summable {P : ℕ → ℕ → Prop} (hr : Regular P) :
    Summable (badWeight P) := by
  classical
  have ha : Summable fun R => mass (omitted P R) := by
    apply Summable.of_norm_bounded_eventually
      ((Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left 4)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hr.mass_bound] with R h
    rwa [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ mass (omitted P R) from
      sum_nonneg fun _ _ => by positivity)]
  apply summable_of_sum_range_le (c := ∑' R, mass (omitted P R))
    (fun p => by unfold badWeight; split <;> positivity)
  intro n
  let s := (range n).filter (fun p => p.Prime ∧ ¬ P (scale p) p)
  unfold badWeight
  rw [← sum_filter,← sum_fiberwise_of_maps_to (g := scale) (s := s)
    (t := s.image scale) (fun _ h => mem_image_of_mem _ h)]
  refine le_trans ?_ (ha.sum_le_tsum (s.image scale) fun _ _ => sum_nonneg fun _ _ => by positivity)
  apply sum_le_sum
  intro R _
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro p hp
  obtain ⟨hm,he⟩ := mem_filter.mp hp
  obtain ⟨_,hpr,hn⟩ := mem_filter.mp hm
  subst R
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by have := scale_le p; omega,hpr⟩,rfl,hn⟩

#print axioms Regular.summable
