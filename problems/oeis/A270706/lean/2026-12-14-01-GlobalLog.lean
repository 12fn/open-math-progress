import AtScale
namespace A270706.Average
open Finset Real Filter Smooth
noncomputable section
open scoped Classical

lemma iterate {l h e u m C : ℕ} (hu : 5*u ≤ 4*m) (he : e = l+h)
    (hl : l^4 ≤ C*u^3*room u^49)
    (hh : h^4 ≤ 20000001440^4*m^3*room m^49)
    (hc : (10*20000001440)^4 ≤ C) : e^4 ≤ C*m^3*room m^49 := by
  rcases le_or_gt e (10*h) with h1|h1
  · apply (Nat.pow_le_pow_left h1 4).trans
    rw [mul_pow]
    apply (Nat.mul_le_mul_left _ hh).trans
    rw [←mul_assoc,←mul_assoc,←mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
  apply le_of_mul_le_mul_left _ (show 0 < 9^4 by decide)
  rw [←mul_pow]
  apply (Nat.pow_le_pow_left (show 9*e ≤ 10*l by omega) 4).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ hl).trans
  rw [←mul_assoc,←mul_assoc (9^_),mul_left_comm,mul_left_comm (9^_) C]
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (room_mono (by omega)) _)
  apply Nat.mul_le_mul_left
  have h' := Nat.mul_le_mul (Nat.pow_le_pow_left (show 10^2*u ≤ 9^2*m by omega) 2)
    (show u ≤ m by omega)
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,mul_assoc,mul_assoc (9^_),←pow_succ,←pow_succ] at h'
  exact h'

lemma room_pos {m : ℕ} (hm : 0 < m) : 0 < room m := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
  exact_mod_cast (by linarith [room_lower hm] : (0:ℝ) < room m)

theorem global_log :
    ∃ C : ℕ, ∀ m : ℕ, 0 < m → ∀ E : Finset ℕ, E ⊆ range m →
      (∀ n ∈ E, few n) → E.card^4 ≤ C*m^3*room m^49 := by
  obtain ⟨m₀,h₀⟩ := eventually_atTop.mp (quarter_window.and (eventually_ge_atTop 20))
  let C := m₀^4 + (10*20000001440)^4
  refine ⟨C,?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm E he hf
    by_cases hs : m < m₀
    · have h := (card_le_card he).trans_eq (card_range _)
      apply (Nat.pow_le_pow_left (h.trans hs.le) 4).trans
      have hr := room_pos hm
      rw [mul_assoc]
      exact (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right C (by positivity))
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
    exact iterate hu (show E.card = L.card + H.card from (card_filter_add_card_filter_not ..).symm)
      h1 h2 (Nat.le_add_left ..)

theorem logarithmic :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ E : Finset ℕ, (∀ n ∈ E, n ≤ N) →
      (∀ n ∈ E, (score n).toNat^4 * room (2*n)^16 ≤ n) →
        E.card^4 ≤ C*N^3*room (2*N)^49 := by
  obtain ⟨C,hc⟩ := global_log
  refine ⟨C*2^3,fun N hN E he hf => ?_⟩
  rw [mul_assoc C,←mul_pow]
  exact hc _ (by omega) E (fun n h => mem_range.mpr (by have := he n h;omega)) hf

#print axioms logarithmic

end
end A270706.Average
