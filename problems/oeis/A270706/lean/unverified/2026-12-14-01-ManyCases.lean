import Localize
namespace A270706.Fine
open Finset Real Filter Smooth
noncomputable section
set_option exponentiation.threshold 5000

theorem cover {r m : ℕ} (hr : 12000 ≤ r)
    (ht : (tauMax (r^405):ℝ) ≤ r) (hw : penalty (r^400) ≤ r)
    (hm : m ≤ r^2020) (E : Finset ℕ) (he' : E ⊆ range m)
    (hf : ∀ n ∈ E, ¬DoubleRep n) (he : ∀ n ∈ E, mainstream r n) :
    E.card*r^395 ≤ r^1630*r^395 + 22000000000*m := by
  induction m using Nat.strong_induction_on generalizing E with
  | h m ih =>
    by_cases h : m < r^1630
    · apply le_trans _ (Nat.le_add_right ..)
      have hs := card_le_card he'
      rw [card_range] at hs
      exact Nat.mul_le_mul_right _ (hs.trans h.le)
    have hm0 : 12000 ≤ m := hr.trans ((Nat.le_self_pow (by decide : 1630 ≠ 0) _).trans
      (le_of_not_gt h))
    let u := (3*m+3)/4
    have hu : u < m := by unfold u;omega
    let S := E.filter fun n => n < u
    have hh : S ⊆ E := filter_subset ..
    have hs : S ⊆ range u := fun n hn => mem_range.mpr (mem_filter.mp hn).2
    have h1 := ih u hu (hu.le.trans hm) S hs (fun n hn => hf n (hh hn)) (fun n hn => he n (hh hn))
    have hz : ∀ n ∈ E \ S, 3*m ≤ 4*n ∧ n < m := by
      intro n hn
      obtain ⟨hn,hs⟩ := mem_sdiff.mp hn
      obtain hj := mem_range.mp (he' hn)
      have : ¬ n < u := fun hlt => hs (mem_filter.mpr ⟨hn,hlt⟩)
      unfold u at this
      omega
    have h2 := zone hr ht hw (le_of_not_gt h) hm hz
      (fun n hn => hf n (mem_sdiff.mp hn).1) (fun n hn => he n (mem_sdiff.mp hn).1)
    rw [←card_sdiff_add_card_eq_card hh,add_mul]
    have : 5*u ≤ 4*m := by unfold u;omega
    omega

theorem coarse_count {r : ℕ} (hr : 12000 ≤ r) (ht : (tauMax (r^405):ℝ) ≤ r)
    (hw : penalty (r^400) ≤ r) (hc : steady r)
    (E : Finset ℕ) (he : E ⊆ range (r^2020)) (hf : ∀ n ∈ E, ¬DoubleRep n) :
    E.card ≤ 22000000081*r^1641 := by
  obtain ⟨s,hs,ha⟩ := hc
  have h := cover hr ht hw le_rfl (E \ s) (sdiff_subset.trans he)
    (fun n hn => hf n (mem_sdiff.mp hn).1) (fun n hn =>
      ha n (mem_range.mp (he (mem_sdiff.mp hn).1)) (mem_sdiff.mp hn).2)
  have hr0 : 0 < r := by omega
  have hs' : (E \ s).card ≤ 22000000001*r^1641 := by
    apply le_of_mul_le_mul_right _ (pow_pos hr0 395)
    rw [mul_assoc,←pow_add]
    apply h.trans
    rw [←pow_add]
    have h1 := Nat.pow_le_pow_right hr0 (by decide : 1630+395 ≤ 1641+395)
    have h2 := Nat.pow_le_pow_right hr0 (by decide : 2020 ≤ 1641+395)
    omega
  have ht' := card_le_card (inter_subset_right (s₁ := E) (s₂ := s))
  have hc' := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := E) (s₂ := s))
  rw [show E \ (E ∩ s) = E \ s by ext; simp] at hc'
  omega

open A270706.Moment (magnify magnify_ge depth)

lemma scale_atTop : Tendsto (fun T : ℕ => magnify (T^100)) atTop atTop :=
  tendsto_atTop_mono (fun T => (Nat.le_self_pow (by decide : 100 ≠ 0) T).trans (magnify_ge _))
    tendsto_id

lemma scaled_count :
    ∀ᶠ T : ℕ in atTop, ∀ E : Finset ℕ, E ⊆ range (magnify (T^100)^2020) →
      (∀ n ∈ E, ¬DoubleRep n) → E.card ≤ 22000000081*magnify (T^100)^1641 := by
  filter_upwards [steady_large,scale_atTop.eventually tau_small,scale_atTop.eventually small_penalty,
    scale_atTop.eventually (eventually_ge_atTop 12000)] with T h1 h2 h3 h4
  exact coarse_count h4 h2 h3 h1


lemma round_count {N r c e : ℕ} (hr : 1 ≤ r) (hN : r^2020 ≤ c*N)
    (he : e ≤ 22000000081*r^1641) :
    e^16 ≤ (22000000081^16*c^13)*N^13 := by
  apply (Nat.pow_le_pow_left he 16).trans
  rw [mul_pow,mul_assoc,←mul_pow c N,←pow_mul]
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.pow_le_pow_left hN 13)
  rw [←pow_mul]
  exact Nat.pow_le_pow_right hr (by decide)

lemma scale_id (T : ℕ) :
    magnify (T^100)^2020 = T^((100*2^depth*2020-1)+1) := by
  rw [Nat.sub_add_cancel (by decide : 1 ≤ 100*2^depth*2020),pow_mul,pow_mul,magnify]

theorem thirteen_sixteenths :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ E : Finset ℕ, (∀ n ∈ E, n ≤ N) →
      (∀ n ∈ E, ¬DoubleRep n) → E.card^16 ≤ C*N^13 := by
  obtain ⟨t₀,ht⟩ := eventually_atTop.mp (scaled_count.and (eventually_ge_atTop 1))
  let k := 100*2^depth*2020-1
  let c := t₀^(k+1)+2^(k+1)*8
  refine ⟨22000000081^16*c^13,fun N hN E he hf => ?_⟩
  obtain ⟨t,ht₀,hlo,hhi⟩ := upper_root (k := k) (ht t₀ le_rfl).2 hN
  have hr : 1 ≤ magnify (t^100) := (ht t ht₀).2.trans
    ((Nat.le_self_pow (by decide) _).trans (magnify_ge _))
  have hh : magnify (t^100)^2020 ≤ c*N := (scale_id t).le.trans hhi
  apply round_count hr hh
  exact (ht t ht₀).1 E (fun n hn => mem_range.mpr
    ((show n < 8*N+1 by have := he n hn;omega).trans_le (hlo.trans (scale_id t).ge))) hf

end
end A270706.Fine
#print axioms A270706.Fine.thirteen_sixteenths
