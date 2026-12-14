import R82
namespace A239428.Valley
open A239428.Grid A239428.Ramp
open Finset Filter
open Triple (order order_tends depth)

theorem bill_scale (N k : ℕ) :
    (len k:ℝ)^3 * bill N (width k) ≤ bill N (side k) := by
  rw [← size_eq k,bill,bill,Nat.cast_mul,Nat.cast_pow]
  have ht : 1 ≤ (len k:ℝ) := by exact_mod_cast len_pos k
  have hh : (len k:ℝ)^3 ≤ ((len k:ℝ)^3)^2 := le_self_pow₀ (one_le_pow₀ ht) (by decide)
  have he : 0 ≤ err4 N := by unfold err4 Four.error;positivity
  linarith only [mul_le_mul_of_nonneg_right hh
    (show 0 ≤ (width k:ℝ)^2*err4 N by positivity)]

theorem weighed {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, let k := order N
      ∀ t, N < t → t ≤ 2*N →
        A*(k:ℝ)^2 * (len k:ℝ)^3 *
        ((thin t (width k)).card + (2*(depth k:ℝ)+2*width k) + 4*bill N (width k)) ≤ N := by
  filter_upwards [plain (by positivity : 0 < 16*A),small_bill ha,
    weighted_thin (by positivity : 0 < 4*A),order_tends.eventually
    (eventually_ge_atTop 1600)] with N hp hb ht hk
  intro k t hl hu
  have hk' : 0 < k := by unfold k;omega
  obtain ⟨hv,hh,_⟩ := sizes hk'
  have hd : k ≤ depth k := by
    have := Triple.deep_enough hk
    unfold Triple.large at this
    unfold k
    omega
  have h₁ : (len k:ℝ)^3 * (2*(depth k:ℝ)+2*width k) ≤ k*(4*(depth k:ℝ)) := by
    exact_mod_cast Nat.mul_le_mul hv
      (show 2*depth k+2*width k ≤ 4*depth k by omega)
  have h₂ := mul_le_mul_of_nonneg_left (bill_scale N k)
    (by positivity : 0 ≤ A*(k:ℝ)^2)
  have h₃ := ht t hl hu
  have h₄ := hb _ (side_small hk')
  change 16*A*(k:ℝ)^3*depth k ≤ N at hp
  change 4*A*(k:ℝ)^2*(len k:ℝ)^3*(thin t (width k)).card ≤ N at h₃
  change 64*A*(k:ℝ)^2*bill N (side k) ≤ N at h₄
  linarith only [hp,h₂,h₃,h₄,Nat.cast_nonneg (α := ℝ) N,
    mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ A*(k:ℝ)^2)]
end A239428.Valley
