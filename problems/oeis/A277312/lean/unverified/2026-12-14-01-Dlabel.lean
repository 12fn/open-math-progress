import Dupdate
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma protected_bound {W : Finset ℕ} {n T : ℕ} {b : ℝ} (hu : Horizon n T b)
    {w : ℕ → ℕ} (hw : Protected w W T) (hc : Under T W)
    (hr : ∀ p ∈ W, scale p ∈ Icc (n+1) T) :
    5000 * mass W ≤ 43 * T := by
  have ht : 0 < T := by have := hu.large; have := hu.nt; omega
  obtain ⟨F,hF,hf⟩ := spread_build hu hw hc hu.nt le_rfl
  have hp : 0 < ((range (T^2)).card:ℝ) := by rw [card_range]; positivity
  have hh : (∑ s ∈ Icc (n+1) T, (5000 * mass (sliceAt W s) - 2)) ≤ 41 * T := by
    apply le_of_mul_le_mul_left _ hp
    refine hf.trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => hu.energy_le hc (hF.1 i hi).2.1 (hF.1 i hi).1
  have he : ∑ s ∈ Icc (n+1) T, mass (sliceAt W s) = mass W :=
    sum_fiberwise_of_maps_to (g:=scale) hr (fun p => 1/(p:ℝ))
  rw [sum_sub_distrib,← mul_sum,he,sum_const,nsmul_eq_mul] at hh
  have hle : (Icc (n+1) T).card ≤ T := by rw [Nat.card_Icc]; omega
  linarith only [hh,Nat.cast_le (α:=ℝ) |>.mpr hle]

lemma Under.sub {V W : Finset ℕ} {T : ℕ} (h : Under T V) (hs : W ⊆ V) :
    Under T W := fun S hS => h S (hS.trans hs)

lemma labeled_bound {V : Finset ℕ} {n T : ℕ} {b : ℝ} (hu : Horizon n T b) {w : ℕ → ℕ}
    (hv : ∀ p ∈ V, Nat.Prime p ∧ T^10 < p ∧ 1 ≤ scale p ∧ w p < p^2 ∧
      w p - carmichael (w p) = p)
    (hb : Under T V) (hr : ∀ p ∈ V, scale p ∈ Icc (n+1) T) :
    5000 * mass V ≤ 3010 * T := by
  have ht : 2 ≤ T := by have := hu.large; have := hu.nt; omega
  have hp2 (p : ℕ) (hp : p ∈ V) :=
    lt_of_le_of_lt (ht.trans (Nat.le_self_pow (by decide) T)) (hv p hp).2.1
  obtain ⟨c,hc⟩ := label_links (s:=V) (L:=links w) (by
    intro p hp
    obtain ⟨hpr,_,hs,hk,he⟩ := hv p hp
    exact link_bounds hpr (hp2 p hp) hs hk he)
  have hW (j : ℕ) : Protected w (V.filter (fun p => c p = j)) T := by
    refine ⟨fun p hp => (hv p (mem_filter.mp hp).1).1,fun p hp => (hv p (mem_filter.mp hp).1).2.1,
      fun p hp => (hv p (mem_filter.mp hp).1).2.2.2.1,
      fun p hp => (hv p (mem_filter.mp hp).1).2.2.2.2,?_,?_⟩
    · intro p hp h
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hq,he'⟩ := mem_filter.mp h
      exact (hc p hp).2 _ (mem_insert_self ..) hq (he'.trans he.symm)
    · intro p hp q hq h
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hm,he'⟩ := mem_filter.mp h
      obtain ⟨hpr,_,_,hk,hk'⟩ := hv p hp
      refine lt_of_le_of_ne (scale_order (witness_factor_lt hpr (hp2 p hp) hk hk' hq).le) ?_
      intro heq
      exact (hc p hp).2 q (mem_insert_of_mem (mem_filter.mpr ⟨hq,heq⟩)) hm (he'.trans he.symm)
  have he : (∑ j ∈ range 70, mass (V.filter fun p => c p = j)) = mass V :=
    sum_fiberwise_of_maps_to (g:=c) (fun p hp => (hc p hp).1) (fun p => 1/(p:ℝ))
  rw [← he,mul_sum]
  refine (sum_le_sum (fun j _ => protected_bound hu (hW j) (hb.sub (filter_subset _ _))
    (fun p hp => hr p (mem_filter.mp hp).1))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast; linarith
#print axioms labeled_bound
end OMA.A277312
