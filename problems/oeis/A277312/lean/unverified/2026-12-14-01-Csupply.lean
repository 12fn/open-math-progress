import Ccolor
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

noncomputable def supply (W : Finset ℕ) (n T : ℕ) :=
  ∑ r ∈ Icc (n+1) T, mass (sliceAt W r) / r

lemma harm_steps {n T : ℕ} (hn : 2 ≤ n) (ht : n ≤ T) :
    (∑ r ∈ Icc (n+1) T, 1 / (r:ℝ)) ≤ Real.log T := by
  induction T,ht using Nat.le_induction with
  | base => simpa using log_nat_nonneg n
  | succ T ht ih =>
    rw [sum_Icc_succ_top (by omega)]
    exact (add_le_add ih le_rfl).trans (log_step_lb (by omega))

lemma supply_upper {W : Finset ℕ} {n T : ℕ} (hu : Setup n T) {w : ℕ → ℕ}
    (hw : Protected w W T) (hb : ∀ S, TailSet T S → mass S ≤ Real.log T) :
    5000 * supply W n T ≤ 3 * Real.log T := by
  obtain ⟨F,hF,hf⟩ := build_family hu hw hu.bound le_rfl
  have hn := hu.large
  have ht := hu.bound
  have hp : 0 < ((range (T^2)).card:ℝ) := by
    have : 0 < T := by omega
    rw [card_range]; positivity
  have hh : ∑ s ∈ Icc (n+1) T, gain W s ≤ Real.log T := by
    apply le_of_mul_le_mul_left _ hp
    refine hf.trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => hb (F i) ((hF.1 i hi).tail hu hw le_rfl)
  have h1 : (∑ s ∈ Icc (n+1) T, gain W s) =
      5000 * supply W n T - 2 * ∑ r ∈ Icc (n+1) T, 1/(r:ℝ) := by
    simp only [supply,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro r _
    unfold gain
    ring
  linarith [harm_steps (by omega) ht]

lemma label_supply (V : Finset ℕ) (c : ℕ → ℕ) (hc : ∀ p ∈ V, c p ∈ range 70) (n T : ℕ) :
    ∑ j ∈ range 70, supply (V.filter (fun p => c p = j)) n T = supply V n T := by
  unfold supply
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [← sum_div]
  have h := sum_fiberwise_of_maps_to (s:=sliceAt V r) (g:=c) (t:=range 70)
    (fun p hp => hc p (mem_filter.mp hp).1) (fun p => 1/(p:ℝ))
  congr 1
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro j _
  simp [sliceAt,mass,filter_filter,and_comm]

lemma supply_all {V : Finset ℕ} {n T : ℕ} (hu : Setup n T) {w : ℕ → ℕ}
    (hv : ∀ p ∈ V, Nat.Prime p ∧ T^10 < p ∧ 1 ≤ scale p ∧ w p < p^2 ∧
      w p - carmichael (w p) = p)
    (hb : ∀ S, TailSet T S → mass S ≤ Real.log T) :
    5000 * supply V n T ≤ 210 * Real.log T := by
  have ht : 2 ≤ T := by have := hu.large; have := hu.bound; omega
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
  rw [← label_supply V c (fun p hp => (hc p hp).1) n T,mul_sum]
  refine (sum_le_sum (fun j _ => supply_upper hu (hW j) hb)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast; linarith

#print axioms supply_all
