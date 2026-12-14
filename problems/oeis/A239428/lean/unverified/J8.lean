import J7
namespace A239428.Center
open OMA.S_oeis_a239428 Finset Scale Point Filter Topology
open Triple (order order_tends)
open Real (log)
open scoped Classical
noncomputable section
variable {n m i j h r x y D : ℕ} {b ε : ℝ}

def Grid (D r : ℕ) := ∀ k ≤ 2*D, |level (k*r)*log r^2-(k*r:ℕ)| ≤ (r:ℝ)

theorem grid_eventual (D : ℕ) : ∀ᶠ r in atTop, Grid D r := by
  have hh : ∀ᶠ r : ℕ in atTop, ∀ k ∈ Finset.range (2*D+1),
      |level (k*r)*log r^2-(k*r:ℕ)| ≤ (r:ℝ) :=
    (Filter.eventually_all_finset _).mpr fun k _ => level_grid k
  simpa only [Grid,Finset.mem_range,Nat.lt_succ_iff] using hh

theorem Grid.interval (hg : Grid D r) (hr : 0 < r) (hxy : x ≤ y)
    (hy : y < 2*D*r) : (y:ℝ)-x ≤ (P y-P x)*log r^2 + 4*r := by
  let k := x/r+1
  let l := y/r
  have hx₁ : x < k*r := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
  have hx₂ : k*r ≤ x+r := by
    unfold k
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have hy₁ : l*r ≤ y := Nat.div_mul_le_self ..
  have hy₂ : y < l*r+r := by
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
  rcases le_or_gt k l with h|h
  · have hl : l ≤ 2*D := ((Nat.div_lt_iff_lt_mul hr).mpr hy).le
    have hk := (abs_le.mp (hg k (h.trans hl))).2
    have hl' := (abs_le.mp (hg l hl)).1
    have h₁ := crossing (Nat.mul_le_mul_right r h)
    have h₂ : level (l*r) ≤ level (k*r) + (P y-P x) :=
      h₁.trans (add_le_add_right (sub_le_sub (P_mono hy₁) (P_mono hx₁.le)) _)
    have h₃ : ((k*r:ℕ):ℝ) ≤ x + (r:ℝ) := by exact_mod_cast hx₂
    have h₄ : (y:ℝ) ≤ (l*r:ℕ) + (r:ℝ) := by exact_mod_cast hy₂.le
    linarith only [hk,hl',h₃,h₄,mul_le_mul_of_nonneg_right h₂ (sq_nonneg (log r))]
  · have hh := Nat.mul_le_mul_right r h.le
    have he : (y:ℝ) ≤ x + 4*(r:ℝ) := by
      exact_mod_cast (show y ≤ x+4*r by omega)
    linarith only [he,mul_nonneg (sub_nonneg.mpr (P_mono hxy)) (sq_nonneg (log r))]

end
end A239428.Center
