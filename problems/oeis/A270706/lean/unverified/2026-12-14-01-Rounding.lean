import Tune
namespace A270706.Fourier
open Finset Real Filter Fine
open A270706.Moment (depth magnify magnify_ge level order order_id order_even piece partition_abs)
noncomputable section
set_option exponentiation.threshold 5000

lemma between {t₀ b : ℕ} (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop, ∃ T : ℕ, t₀ ≤ T ∧ radius T^b ≤ m ∧ m ≤ radius T^(b+1) := by
  let g := 100*2^depth*b
  have hg : 0 < g := by unfold g; positivity
  let k := t₀ + 2^g
  filter_upwards [eventually_ge_atTop (k^g)] with m hm
  have hex : ∃ t : ℕ, m < t^g := ⟨m+1, (Nat.lt_succ_self _).trans_le
    (Nat.le_self_pow hg.ne' _)⟩
  let t := Nat.find hex
  have hs : m < t^g := Nat.find_spec hex
  have hk : k < t := lt_of_not_ge fun h => hs.not_ge ((Nat.pow_le_pow_left h g).trans hm)
  have ht : 0 < 2^g := by positivity
  have h₀ : t₀ ≤ t-1 := by unfold k at hk;omega
  have ht₁ : 2^g ≤ t-1 := by unfold k at hk;omega
  refine ⟨t-1,h₀,?_,?_⟩
  · rw [radius_id,←pow_mul]
    exact le_of_not_gt (Nat.find_min hex (by omega : t-1 < t))
  rw [pow_succ,radius_id,←pow_mul]
  apply hs.le.trans
  apply (Nat.pow_le_pow_left (show t ≤ (t-1)*2 by omega) g).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (ht₁.trans (Nat.le_self_pow (by decide : 100*2^depth ≠ 0) _))

lemma window_power {a e m u : ℕ} (ha : 1 ≤ a) (hu : 0 < u)
    (hm : m ≤ u^(1600*a+31)) (he : e*u^(400*a) ≤ 4400001440*m*u^5) :
    e^(4*a) ≤ 4400001440^(4*a)*m^(3*a+1) := by
  have h : (1600*a+31)*(a-1) + 5*(4*a) ≤ 400*a*(4*a) := by
    have h1 : a-1+1 = a := by omega
    nlinarith [congrArg (fun x => (1600*a+31)*x) h1]
  apply le_of_mul_le_mul_right _ (show 0 < (u^(400*a))^(4*a) by positivity)
  rw [←mul_pow]
  apply (Nat.pow_le_pow_left he (4*a)).trans
  rw [mul_pow,mul_pow,mul_assoc,mul_assoc]
  apply Nat.mul_le_mul_left
  rw [show m^(4*a) = m^(3*a+1)*m^(a-1) by rw [←pow_add,show 3*a+1+(a-1)=4*a by omega],
    mul_assoc]
  apply Nat.mul_le_mul_left
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _)).trans
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right hu h

theorem local_bound {a : ℕ} (ha : 1 ≤ a) :
    ∀ᶠ m : ℕ in atTop, ∀ E : Finset ℕ, (∀ n ∈ E, 3*m ≤ 4*n ∧ n < m) →
      (∀ n ∈ E, ¬DoubleRep n) → E.card^(4*a) ≤ 4400001440^(4*a)*m^(3*a+1) := by
  obtain ⟨t₀,ht⟩ := eventually_atTop.mp (tuned_large ha)
  filter_upwards [between (t₀ := t₀) (by omega : 0 < 1600*a+30)] with m h
  obtain ⟨T,hT,hm,hm'⟩ := h
  intro E he hf
  have hu := ht T hT
  exact window_power ha (lt_of_lt_of_le (by decide : 0 < 12000) hu.1) hm'
    (tuned_count ha hu hm hm' he hf)


lemma shrink {u m : ℕ} (hu : 5*u ≤ 4*m) (a : ℕ) :
    10^(4*a)*u^(3*a+1) ≤ 9^(4*a)*m^(3*a+1) := by
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left (show 10^2*u ≤ 9^2*m by omega) (2*a))
    (Nat.pow_le_pow_left (show u ≤ m by omega) (a+1))
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,mul_assoc,mul_assoc (9^_),←pow_add,←pow_add,
    show 2*(2*a)=4*a by ring,show 2*a+(a+1)=3*a+1 by omega] at h
  exact h

lemma recur {a l h e u m C : ℕ} (hu : 5*u ≤ 4*m) (he : e = l+h)
    (hl : l^(4*a) ≤ C*u^(3*a+1))
    (hh : h^(4*a) ≤ 4400001440^(4*a)*m^(3*a+1))
    (hc : (10*4400001440)^(4*a) ≤ C) :
    e^(4*a) ≤ C*m^(3*a+1) := by
  rcases le_or_gt e (10*h) with h1|h1
  · apply (Nat.pow_le_pow_left h1 (4*a)).trans
    rw [mul_pow]
    apply (Nat.mul_le_mul_left _ hh).trans
    rw [←mul_assoc,←mul_pow]
    exact Nat.mul_le_mul_right _ hc
  apply le_of_mul_le_mul_left _ (show 0 < 9^(4*a) by positivity)
  rw [←mul_pow]
  apply (Nat.pow_le_pow_left (show 9*e ≤ 10*l by omega) (4*a)).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ hl).trans
  rw [mul_left_comm,mul_left_comm (9^_) C]
  exact Nat.mul_le_mul_left _ (shrink hu a)

theorem all_windows {a : ℕ} (ha : 1 ≤ a) :
    ∃ C : ℕ, ∀ m : ℕ, 0 < m → ∀ E : Finset ℕ, E ⊆ range m →
      (∀ n ∈ E, ¬DoubleRep n) → E.card^(4*a) ≤ C*m^(3*a+1) := by
  obtain ⟨m₀,h₀⟩ := eventually_atTop.mp ((local_bound ha).and (eventually_ge_atTop 20))
  let C := m₀^(4*a) + (10*4400001440)^(4*a)
  refine ⟨C,?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm E he hf
    by_cases hs : m < m₀
    · have h := (card_le_card he).trans_eq (card_range _)
      apply (Nat.pow_le_pow_left (h.trans hs.le) (4*a)).trans
      exact (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right C (pow_pos hm _))
    have hn := (h₀ m (le_of_not_gt hs)).2
    let u := (3*m+3)/4
    let L := E.filter fun n => n < u
    let H := E.filter fun n => ¬n < u
    have hu : 5*u ≤ 4*m := by unfold u;omega
    have h1 := ih u (by omega) (by unfold u;omega) L (fun n h => mem_range.mpr (mem_filter.mp h).2)
      (fun n h => hf n (mem_filter.mp h).1)
    have h2 := (h₀ m (le_of_not_gt hs)).1 H (fun n h =>
      ⟨by have hh : ¬n < u := (mem_filter.mp h).2;unfold u at hh;omega,
      mem_range.mp (he (mem_filter.mp h).1)⟩) (fun n h => hf n (mem_filter.mp h).1)
    exact recur hu (show E.card = L.card + H.card from (card_filter_add_card_filter_not ..).symm)
      h1 h2 (Nat.le_add_left ..)

theorem three_quarters {a : ℕ} (ha : 1 ≤ a) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ E : Finset ℕ, (∀ n ∈ E, n ≤ N) →
      (∀ n ∈ E, ¬DoubleRep n) → E.card^(4*a) ≤ C*N^(3*a+1) := by
  obtain ⟨C,hc⟩ := all_windows ha
  refine ⟨C*2^(3*a+1),fun N hN E he hf => ?_⟩
  rw [mul_assoc,←mul_pow]
  exact hc _ (by omega) E (fun n h => mem_range.mpr (by have := he n h;omega)) hf

end
end A270706.Fourier
