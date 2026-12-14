import R6ap
open OMA.S_oeis_a262954
namespace A262954
namespace Tight
open Finset Sift SplitSieve Bilinear Straight Joint
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l : ℝ} {a f : ℕ → ℝ}

def Bdd (Y X : ℕ) (a : ℕ → ℝ) := ∀ p ∈ ps Y X, |a p| ≤ 4/p

theorem abs_valid (ha : Bdd Y X a) : Valid Y X (fun p => |a p|) := by
  intro p hp
  exact ⟨by rw [abs_abs];exact ha p hp,(floor_le p).trans (abs_nonneg _)⟩

theorem vb (hy : 1 ≤ Real.log Y) (hx : 0 < X) (hl : X ≤ Y^L) (ha : Bdd Y X a) :
    V (ps Y X) a ≤ Real.exp (4*(L+7)) := by
  have h₁ : 0 < Y := by by_contra! h;rw [Nat.eq_zero_of_le_zero h] at hy;norm_num at hy
  have he : V (ps Y X) a = V (ps Y X) (fun p => |a p|) := by simp [V,w,abs_prod]
  rw [he]
  have h₀ : 0 < Real.log Y := by linarith
  apply (V_le h₁ h₀ hx (abs_valid ha)).trans
  rw [Real.exp_le_exp,div_le_iff₀ h₀]
  linarith only [RedLog.log_bound hx hl,hy]

structure Control (Y X : ℕ) : Prop where
  base : Bdd Y X Eight.model
  error : ∀ a, Bdd Y X a → ∀ p ∈ ps Y X, ∀ v,
    |part (ps Y X) a v - part ((ps Y X).erase p) a v| ≤ 0.001
  initial : ∀ t : ℝ, 0 ≤ t → |part (ps Y X) Eight.model t - 1| ≤ 0.001

theorem bdd_model (Y X : ℕ) : Bdd Y X Eight.model := by
  intro p hp
  have ht (c : Bool) : |Eight.symb c p / p| ≤ 1/p := by
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p)]
    exact div_le_div_of_nonneg_right (Eight.symb_abs ..) (by positivity)
  apply (abs_sub ..).trans
  apply (add_le_add (ht true) (ht false)).trans
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

def stable (Y L : ℕ) := 4/(Y:ℝ) ≤ spare L/100 ∧
  4*Eight.limit/Real.log Y ≤ spare L/100 ∧ cost Y L ≤ 0.001

theorem control (hy : Joint.Ready Y L) (hs : stable Y L) (hx : 0 < X) (hl : X ≤ Y^L) :
    Control Y X := by
  have hv := spare_pos L
  have h₁ : Real.exp (4*((L:ℝ)+7))*(spare L/100) ≤ 0.001 := by
    unfold spare
    field_simp
    <;> norm_num
  have h₂ (a : ℕ → ℝ) (ha : Bdd Y X a) (p) (hp : p ∈ ps Y X) :
      |a p| ≤ spare L/100 := by
    have hy' := Nat.zero_lt_of_lt hy.fine.1
    exact (ha p hp).trans ((div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by exact_mod_cast (mem_ps.mp hp).1.le : (Y:ℝ) ≤ p)).trans hs.1)
  have h₃ (a : ℕ → ℝ) (ha : Bdd Y X a) : V (ps Y X) a * (spare L/100) ≤ 0.001 :=
    (mul_le_mul_of_nonneg_right (vb hy.fine.2.1 hx hl ha) (by positivity)).trans h₁
  refine ⟨bdd_model Y X,?_,?_⟩
  · intro a ha p hp v
    apply (part_error hp a v).trans
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (h₂ a ha p hp) (V_nn _ _)).trans (h₃ _ ha)
  intro t ht
  apply le_trans _ (h₃ _ (bdd_model Y X))
  refine marked_le (h₂ _ (bdd_model Y X)) (by positivity) ?_ ht
  intro u
  rw [ps_log]
  exact (Eight.model_sum hy.fine.1 _).trans hs.2.1

end
end Tight

end A262954
