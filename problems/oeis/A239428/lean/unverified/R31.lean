import R30
namespace A239428.Wide
open OMA.S_oeis_a239428
open Triple (order order_tends count)
open Filter Finset

theorem near_or_peak {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    ∀ᶠ m : ℕ in atTop, Four.High A m →
      ∀ d : ℕ, 0 < d → d^16 ≤ order m → a (m+d) ≤ 1 →
        ∃ t, t ≤ m ∧ m ≤ t+order m ∧ m ≤ 2*t ∧ Peak B t := by
  obtain ⟨L,hL⟩ := exists_nat_gt (32*A^2*B)
  have hl : 0 < L := by exact_mod_cast (lt_trans (by positivity) hL : (0:ℝ) < L)
  filter_upwards [before_drop ha,order_tends.eventually (eventually_ge_atTop 1600),
    order_tends.eventually (eventually_ge_atTop (L^8))] with m hv hk hh
  intro hm d hd he hc
  obtain ⟨r,hr,h₁,h₂⟩ := choose_r hl (by omega) hh he
  have h₃ := hv hm d r hd hr h₂ hc
  have h₄ := Ramp.radius h₂
  have h₅ : r*d ≤ order m := (Nat.mul_le_mul_left r
    (Nat.le_self_pow (by decide : 3 ≠ 0) d)).trans h₄
  have h₆ := (Four.canonical (h := order m) hk le_rfl).2
  exact ⟨m-r*d,by omega,by omega,by omega,peak_of_growth ha hb hL hm hk h₁
    (by omega) (by omega) h₃⟩

theorem sparse_or_peak {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 →
      (∀ d : ℕ, 1 ≤ d → d^16 ≤ order (n-d) → ¬Four.High A (n-d)) ∨
        ∃ t, t ≤ n ∧ n ≤ t+2*order n ∧ n ≤ 4*t ∧ Peak B t := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (near_or_peak ha hb)
  filter_upwards [eventually_ge_atTop (2*M),eventually_gt_atTop 0] with n hn hn'
  intro hc
  by_cases h : ∀ d : ℕ, 1 ≤ d → d^16 ≤ order (n-d) → ¬Four.High A (n-d)
  · exact Or.inl h
  push Not at h
  obtain ⟨d,hd,he,hf⟩ := h
  have h₀ := (Nat.le_self_pow (by decide : 16 ≠ 0) d).trans he
  have h₁ : order (n-d) ≤ n-d := Nat.log_le_self _ _
  have h₂ : order (n-d) ≤ order n := Nat.log_mono_right (by omega)
  obtain ⟨t,ht,hu,hv,hp⟩ := hM (n-d) (by omega) hf d hd he
    (by rwa [Nat.sub_add_cancel (by omega)])
  exact Or.inr ⟨t,by omega,by omega,by omega,hp⟩

theorem eventually_good {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hs : ∀ᶠ n : ℕ in atTop, ∃ d : ℕ, 1 ≤ d ∧ d^16 ≤ order (n-d) ∧ Four.High A (n-d))
    (hu : ∀ᶠ t : ℕ in atTop, count t ^ 2 * (order t:ℝ)^3 ≤ B * (t:ℝ)^2) :
    ∀ᶠ n : ℕ in atTop, 1 < a n := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hu
  filter_upwards [hs,sparse_or_peak ha hb,eventually_ge_atTop (4*M)] with n hs hd hn
  by_contra! hc
  obtain ⟨d,h₁,h₂,h₃⟩ := hs
  rcases hd hc with h|⟨t,_,_,ht,hp⟩
  · exact h d h₁ h₂ h₃
  · exact (hM t (by omega)).not_gt hp
end A239428.Wide
#print axioms A239428.Wide.sparse_or_peak
