import Agreedy
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma bounded_blocks {s : Finset ℕ} {R₀ : ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (h : ∀ R ≥ R₀, mass (s.filter (fun p => scale p = R)) ≤ errRate R) :
    mass s ≤ mass (Nat.primesLE (sizeR R₀)) + ∑' n, errRate n := by
  let A := s.filter fun p => scale p < R₀
  let B := s.filter fun p => ¬ scale p < R₀
  have h1 : mass A ≤ mass (Nat.primesLE (sizeR R₀)) := by
    apply mass_mono
    intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    have := (scale_le p).trans (size_mono hp.le)
    exact Nat.mem_primesLE.mpr ⟨by omega,hs p hm⟩
  have h2 : mass B ≤ ∑' n, errRate n := by
    have hsum : Summable errRate :=
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 4
    unfold mass
    rw [← sum_fiberwise_of_maps_to (g := scale) (s := B)
      (t := B.image scale) (fun _ h => mem_image_of_mem _ h)]
    refine le_trans ?_ (hsum.sum_le_tsum (B.image scale) (fun _ _ => by unfold errRate; positivity))
    apply sum_le_sum
    intro R hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact (mass_mono (filter_subset_filter _ (filter_subset _ s))).trans
      (h _ (le_of_not_gt (mem_filter.mp hp).2))
  have he : mass A + mass B = mass s := sum_filter_add_sum_filter_not .. 
  exact he.symm.le.trans (add_le_add h1 h2)

lemma bounded_rain :
    ∃ D : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ F, SmallClasses n F → ∀ s : Finset ℕ,
      (∀ p ∈ s, Nat.Prime p ∧ scale p ≤ cutoff n ∧ Rainbow (palette n) F p) → mass s ≤ D := by
  obtain ⟨R₀,hR⟩ := eventually_atTop.mp rain_uniform
  refine ⟨mass (Nat.primesLE (sizeR R₀)) + ∑' n, errRate n,?_⟩
  intro n hn F hF s hs
  apply bounded_blocks (fun p hp => (hs p hp).1)
  intro R hr
  by_cases hx : R ≤ cutoff n
  · refine hR R hr n F ⟨hn,hx,hF⟩ _ ?_
    intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    exact ⟨(hs p hm).1,he,(hs p hm).2.2⟩
  · have he : s.filter (fun p => scale p = R) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hm,he⟩ := mem_filter.mp hp
      exact hx (he ▸ (hs p hm).2.1)
    rw [he,mass,sum_empty]
    unfold errRate
    positivity

lemma cutoff_top : Tendsto cutoff atTop atTop :=
  tendsto_atTop_mono (f := id) (fun n => Nat.le_mul_of_pos_right n (by positivity)) tendsto_id

lemma size_doubles (R : ℕ) : 2 * sizeR R ≤ sizeR (R+1) := by
  have h : levelR R ≤ levelR (R+1) := by unfold levelR; gcongr <;> norm_num
  unfold sizeR
  calc
    2*levelR R^exponentR R ≤ levelR R*levelR R^exponentR R :=
      Nat.mul_le_mul_right _ (level_ge R)
    _ = levelR R^(exponentR R+1) := (pow_succ' ..).symm
    _ ≤ _ := by
      have : 1 ≤ levelR (R+1) := by have := level_ge (R+1); omega
      have hh : exponentR R + 1 ≤ exponentR (R+1) := by unfold exponentR; omega
      gcongr

def oddBlock (T : ℕ) := (Nat.primesLE (sizeR (T-1))).filter (fun p => p%2=1)

lemma oddBlock_mem {p T : ℕ} (ht : 1 ≤ T) (hp : p ∈ oddBlock T) :
    p.Prime ∧ 2 < p ∧ scale p ≤ T := by
  obtain ⟨hm,ho⟩ := mem_filter.mp hp
  obtain ⟨hx,hpr⟩ := Nat.mem_primesLE.mp hm
  have h2 := (Nat.mul_le_mul_left 2 hx).trans (size_doubles (T-1))
  rw [Nat.sub_add_cancel ht] at h2
  exact ⟨hpr,by have := hpr.two_le; omega,Nat.find_min' (find_scale p) h2⟩

lemma oddBlock_large (D : ℝ) :
    ∀ᶠ T : ℕ in atTop, (T:ℝ)+D < mass (oddBlock T) := by
  obtain ⟨C,hC⟩ := mertens_nat Nat.prime_two
  have ht : Tendsto (fun T : ℕ => T-1) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [eventually_ge_atTop (x+1)] with T h
    omega
  filter_upwards [ht.eventually (size_tendsto.eventually (eventually_ge_atTop 3)),
    eventually_ge_atTop 1,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (4*(C+D)))] with T hx hT hh
  refine lt_of_lt_of_le ?_ (hC (sizeR (T-1)) hx)
  have h := loglog_range (T-1)
  rw [Nat.cast_sub hT,Nat.cast_one] at h
  push_cast
  linarith

#print axioms bounded_rain
#print axioms oddBlock_large

lemma reward_card {n : ℕ} (hn : 1 ≤ n) :
    ((palette n).card:ℝ)*reward n ≤ cutoff n := by
  have h1 : (1:ℝ) ≤ 64*n := by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have h2 : reward n ≤ n := by
    unfold reward
    nlinarith [Real.log_nonneg h1,Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) n]
  rw [palette_card,cutoff,Nat.cast_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

theorem independent_lower :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ, Independent S ∧ (∀ p ∈ S, scale p ≤ cutoff n) ∧
      reward n < mass S := by
  classical
  obtain ⟨D,hD⟩ := bounded_rain
  filter_upwards [cutoff_top.eventually (oddBlock_large D),eventually_ge_atTop 1]
    with n hh hn
  let s := oddBlock (cutoff n)
  let C := palette n
  have ht : 1 ≤ cutoff n := Nat.mul_pos hn (by positivity)
  have hs := fun p (hp : p ∈ s) => oddBlock_mem ht hp
  obtain ⟨F,hF,hsub,hcov⟩ := greedy C ⟨0,mem_range.mpr (by positivity)⟩ s
    (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩)
  by_contra! hc
  have hm (i : ℕ) (hi : i ∈ C) : mass (F i) ≤ reward n :=
    hc _ (hsub i hi).2 (fun p hp => (hs p ((hsub i hi).1 hp)).2.2)
  have h1 : mass (C.biUnion F) ≤ cutoff n := by
    refine (mass_biUnion_le C F).trans ((sum_le_sum hm).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact reward_card hn
  have h2 : mass (s \ C.biUnion F) ≤ D := by
    apply hD n hn F ⟨hF,hm⟩
    intro p hp
    obtain ⟨hp,hout⟩ := Finset.mem_sdiff.mp hp
    exact ⟨(hs p hp).1,(hs p hp).2.2,hcov p hp hout⟩
  have h3 : s ⊆ C.biUnion F ∪ (s \ C.biUnion F) := by
    intro p hp
    by_cases h : p ∈ C.biUnion F
    · exact mem_union_left _ h
    · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp,h⟩)
  exact hh.not_ge ((mass_mono h3).trans ((mass_union_le ..).trans (add_le_add h1 h2)))

lemma reward_top : Tendsto reward atTop atTop := by
  apply tendsto_atTop.2
  intro D
  filter_upwards [log_error (c := 1/2) (by norm_num) (D + Real.log 64),
    eventually_ge_atTop 1] with n hd hn
  unfold reward
  rw [Real.log_mul (by norm_num) (by positivity)]
  nlinarith [Real.log_two_gt_d9,log_nat_nonneg n,Nat.cast_nonneg (α:=ℝ) n]

theorem independent_unbounded (D : ℝ) : ∃ S : Finset ℕ, Independent S ∧ D < mass S := by
  obtain ⟨n,⟨S,hS,_,hm⟩,hD⟩ := (independent_lower.and
    (reward_top.eventually (eventually_ge_atTop D))).exists
  exact ⟨S,hS,hD.trans_lt hm⟩

#print axioms independent_lower
#print axioms independent_unbounded
