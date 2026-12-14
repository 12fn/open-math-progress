import D43
namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N Y v p d K r : ℕ}

theorem row_power (g : Gate A N Y v) (hk : 8 ≤ K) (hy : K ≤ Y) (hn : Y^160 ≤ N)
    (hv : v ≤ K) (hd : v < d) (hr : 24*r ≤ K) :
    (((rows A d).card:ℝ)*(base K*log Y)^4)^r ≤ (12*(N:ℝ))^r * burden K Y d v := by
  have h := rows_le g hk hy hn hv hd
  rw [mul_pow (_*_)] at h
  rw [← mul_assoc] at h
  have hb := paid hr Y d v
  have ht := rest_pos K Y (allowed K Y d v)
  have hu : 0 < burden K Y d v := add_pos (add_pos (Collision.positive ..) (Collision.positive ..))
    (Collision.positive ..)
  refine (le_mul_of_one_le_right (by positivity) hb).trans ?_
  rw [← mul_assoc,pow_mul,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h r) hu.le

theorem weight_sum {I : Finset ℕ} {f : ℕ → ℕ} {X : ℕ}
    (hk : 1 ≤ K) (hy : K ≤ Y) (hi : Set.InjOn f ↑I)
    (hx : ∀ d ∈ I, 0 < f d ∧ f d ≤ X) :
    ∑ d ∈ I, Collision.weight K Y (f d) ≤ X*(3:ℝ) := by
  rw [← sum_image hi]
  have hs : I.image f ⊆ Icc 1 X := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    exact mem_Icc.mpr (hx d hd)
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => (Collision.positive ..).le))
  have he : Icc 1 X = (range X).image (·+1) := by
    ext d
    simp only [mem_image,mem_Icc,mem_range]
    constructor
    · intro h
      exact ⟨d-1,by omega,by omega⟩
    · rintro ⟨i,hi,rfl⟩
      omega
  rw [he,sum_image (by intro x _ y _ he;exact Nat.add_right_cancel he)]
  exact Collision.mean hk hy _

theorem burden_sum (N v : ℕ) (hk : 1 ≤ K) (hy : K ≤ Y) :
    ∑ d ∈ Ioc v (5*N), burden K Y d v ≤ 135*(N:ℝ) := by
  have ht {f : ℕ → ℕ} (hi : Set.InjOn f ↑(Ioc v (5*N)))
      (hx : ∀ d ∈ Ioc v (5*N), 0 < f d ∧ f d ≤ 15*N) :=
    weight_sum hk hy hi hx
  simp only [burden,sum_add_distrib]
  have h₁ := ht (f := fun d => 2*d) (by intro x _ y _ he;dsimp at he;omega)
    (by intro d hd;have := mem_Ioc.mp hd;omega)
  have h₂ := ht (f := fun d => 2*d+v) (by intro x _ y _ he;dsimp at he;omega)
    (by intro d hd;have := mem_Ioc.mp hd;omega)
  have h₃ := ht (f := fun d => 2*d-v) (by
    intro x hx y hy he
    have := mem_Ioc.mp hx
    have := mem_Ioc.mp hy
    dsimp at he
    omega) (by intro d hd;have := mem_Ioc.mp hd;omega)
  push_cast at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

end A239428.Moment
