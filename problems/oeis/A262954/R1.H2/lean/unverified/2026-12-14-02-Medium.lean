import High
namespace A262954.LogBound
open Finset Mesh DivSum
open scoped Classical
noncomputable section
variable {m n p k D H Z : ℕ}

open Local Sift Moment
open Loss (ample starter smallCount repeat_bound)
open Shield (completed)
variable {J K N b w R : ℕ}

theorem lift_medium {n Y : ℕ} {S : Finset ℕ} (hn : 2*H^4 ≤ n) (hh : 0<H)
    (hy : 1 ≤ Y) (hk : Y ≤ K) (hr : R*Y ≤ H) (hs : S ⊆ Icc 1 R)
    (ht : |band H S n| ≤ 2*(H:ℝ)/K^4) : |Arc.part H n S| ≤ 6*(H:ℝ)/Y := by
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hy.trans hk
  have hy' : (1:ℝ) ≤ Y := by exact_mod_cast hy
  have hy₀ : 0 < Y := hy
  have h₁ := unweight hn hh hs
  have h₂ := mul_le_mul ht (Arc.series_abs (8*n).sqrt) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₂
  have h₃ : 2*(R:ℝ)^2/H ≤ 2*(H:ℝ)/Y := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hr' : (R:ℝ)*Y ≤ H := by exact_mod_cast hr
    have hr₁ : (R:ℝ) ≤ H := (le_mul_of_one_le_right (by positivity) hy').trans hr'
    rw [show 2*(R:ℝ)^2*Y=2*R*(R*Y:ℝ) by ring]
    gcongr
  have h₄ : (2:ℝ)*H/(K:ℝ)^4 ≤ 2*(H:ℝ)/Y :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      ((show (Y:ℝ) ≤ K by exact_mod_cast hk).trans (le_self_pow₀ hk' (by decide)))
  rw [abs_le] at h₁ h₂ ⊢
  rw [mul_div_assoc] at h₃ h₄ ⊢
  rw [mul_div_assoc] at h₃ h₄
  rw [mul_div_assoc] at h₁ h₂
  constructor <;> linarith

theorem medium {Y : ℕ} (hj : 1000000000 ≤ J) (hh' : H ≤ K^(J+19)) {S : Finset ℕ}
    (hk : (J+19) ≤ K) (hx : ample J K) (hn : K^(4*J+73) ≤ N) (hn' : N ≤ K^(4*J+74))
    (hHN : H^4 ≤ N) (hr : Mesh.har R ≤ (K:ℝ)) (hR : R < H) (hy : 1 ≤ Y)
    (hy' : Y ≤ K) (hry : R*Y ≤ H) (hs : ∀ q ∈ S, K^2048 ≤ q ∧ q ≤ R) :
    ∃ W : Finset ℕ, H*W.card ≤ N ∧
      ∀ n ∈ range N, n ∉ W → 2*H^4 ≤ n → |Arc.part H n S| ≤ 6*H/(Y:ℝ) := by
  have hp : 0 < K := by omega
  have hS : S ⊆ Icc 1 R := fun _ h => mem_Icc.mpr
    ⟨(Nat.one_le_pow 2048 _ hp).trans (hs _ h).1,(hs _ h).2⟩
  let A := {q ∈ S | q ≤ K^128*height q}
  let B := {q ∈ S | ¬q ≤ K^128*height q}
  have hA {q : ℕ} (h : q ∈ A) := hs q (mem_filter.mp h).1
  obtain ⟨W,hW,h₁⟩ := multibig (S:=A) hj hk hx hn hHN (by omega)
    (fun q h => ⟨(hA h).1, ((hA h).2.trans_lt hR).trans_le hh'⟩)
    (fun _ h => (mem_filter.mp h).2) (fun _ h => (hA h).2.trans hR.le)
  refine ⟨W,(Nat.mul_le_mul_right _ (hh'.trans (Nat.pow_le_pow_right hp
    (show J+19 ≤ J+20 by omega)))).trans hW,?_⟩
  intro n hN hw h
  have ht : B ⊆ Icc 1 R := (filter_subset ..).trans hS
  have h₃ : |band H B n| ≤ (H:ℝ)/K^4 :=
    (abs_sum_le_sum_abs ..).trans (repeat_bound (by omega) hx
      ((mem_range.mp hN).trans_le hn') ht (fun _ h => (mem_filter.mp h).2) hr hR.le hh')
  have he : band H A n + band H B n = band H S n :=
    sum_filter_add_sum_filter_not S (fun q => q ≤ K^128*height q) _
  apply lift_medium h (by omega) hy hy' hry hS
  rw [← he]
  exact (abs_add_le ..).trans ((add_le_add (h₁ n hN hw) h₃).trans_eq (by ring))

end
end A262954.LogBound
