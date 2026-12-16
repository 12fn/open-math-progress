import SearchWindow
namespace A270706.Pocket
open Finset Real Filter Smooth Average Curve
open scoped Topology
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

lemma early {m k : ℕ} {a : ℕ → Prop} {b C : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ C)
    (hk : 20 ≤ k) (hw : ∀ r ≥ k, ∀ S : Finset ℕ, (∀ n ∈ S, 3*r ≤ 4*n ∧ n < r) →
      (∀ n ∈ S, a n) → (S.card:ℝ)*b ≤ C*r) (E : Finset ℕ) (he : E ⊆ range m)
    (hf : ∀ n ∈ E, a n) :
    (E.card:ℝ)*b ≤ 5*C*m + k*b := by
  induction m using Nat.strong_induction_on generalizing E with
  | h m ih =>
    by_cases hs : m < k
    · have h1 := (card_le_card he).trans ((card_range m).le.trans hs.le)
      have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr h1) hb
      exact h2.trans (le_add_of_nonneg_left (by positivity))
    let u := (3*m+3)/4
    let L := E.filter fun n => n < u
    let H := E.filter fun n => ¬n < u
    have hu : 5*u ≤ 4*m := by unfold u;omega
    have h1 := ih u (by omega) L (fun n h => mem_range.mpr (mem_filter.mp h).2)
      (fun n h => hf n (mem_filter.mp h).1)
    have h2 := hw m (by omega) H (fun n h =>
      ⟨by have hh : ¬n < u := (mem_filter.mp h).2;unfold u at hh;omega,
      mem_range.mp (he (mem_filter.mp h).1)⟩) (fun n h => hf n (mem_filter.mp h).1)
    have h3 : (E.card:ℝ) = L.card + (H.card:ℝ) := by
      exact_mod_cast (show E.card = L.card + H.card from (card_filter_add_card_filter_not ..).symm)
    have h4 : 5*(u:ℝ) ≤ 4*m := by exact_mod_cast hu
    rw [h3]
    linarith [mul_le_mul_of_nonneg_left h4 hc]

theorem rich_global {B : ℕ} (hB : Large B) :
    ∀ᶠ m : ℕ in atTop, ∀ E : Finset ℕ, E ⊆ range m →
      (∀ n ∈ E, ¬Rich n (3*B)) →
      (E.card:ℝ)*B ≤ 600000000000000*m*(penalty B)^3 := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((rich_window hB).and (eventually_ge_atTop 20))
  have hp : 0 < penalty B := by linarith [hB.hP]
  filter_upwards [eventually_ge_atTop (k*B)] with m hm E he hf
  have h1 := early (by positivity : 0 ≤ (B:ℝ)) (by positivity :
    0 ≤ (100000000000000:ℝ)*(penalty B)^3) (hk k le_rfl).2
    (fun r hr S hs hh => by linarith [(hk r hr).1 S hs hh]) E he hf
  have h2 : (k:ℝ)*B ≤ m := by exact_mod_cast hm
  linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hB.hP (n:=3))
    (Nat.cast_nonneg (α:=ℝ) m)]

end
end A270706.Pocket
