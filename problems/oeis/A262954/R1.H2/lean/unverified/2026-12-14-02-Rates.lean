import Param
namespace A262954.Taper
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k : ℕ} {u v ε : ℝ}

variable {B l : ℕ}

theorem Choice.cost (e : Choice n B k) (hu : B^(2*k+3) ≤ U) :
    Taper.cost (2*B^(k+1)) B (root n) U ≤ 8192/(B:ℝ)^2 := by
  have hp := e.pos
  have h₁ : (B:ℝ)^(2*k+3) ≤ U := by exact_mod_cast hu
  have h₂ : (B:ℝ)^(2*k+4) ≤ root n := by exact_mod_cast e.sqrt
  have h₃ : 0 < U := lt_of_lt_of_le (by positivity) hu
  have h₄ : 0 < root n := lt_of_lt_of_le (by positivity) e.sqrt
  unfold Taper.cost
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (by positivity) (by positivity)) (by norm_num : (0:ℝ) ≤ 8192))
  rw [← pow_add,show 2*k+3+(2*k+4)=(k+1)*4+3 by omega,pow_add (B:ℝ) ((k+1)*4) 3,pow_mul]
  exact le_of_eq (by ring)

theorem Choice.loss (e : Choice n B k) (hv : U ≤ root n) (hq : B^(4*k+11) ≤ 2^q) :
    Taper.loss (root n) U q ≤ 8/(B:ℝ)^2 := by
  have hp := e.pos
  have h₁ : ((root n:ℝ)+U)^2 ≤ 4*(B:ℝ)^(4*k+9) := by
    have hh : (root n)^2 ≤ 8*n+1 := Nat.le_sqrt'.mp le_rfl
    have hl : (root n+U)^2 ≤ 4*B^(4*k+9) := by
      apply le_trans (Nat.pow_le_pow_left (show root n+U ≤ 2*root n by omega) 2)
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (hh.trans e.max)
    exact_mod_cast hl
  have h₂ : (B:ℝ)^(4*k+9)*B^2 ≤ 2^q := by
    rw [← pow_add]
    exact_mod_cast hq
  rw [Taper.loss,div_pow,one_pow,← mul_div_assoc,mul_one,div_le_div_iff₀
    (by positivity) (by positivity)]
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ (sq_nonneg (B:ℝ))]

def signed (c n B k U q : ℕ) := forecast c n (root n) U +
  (low c n (root n) U (B^k) (B^(k+1)) q).re / (B:ℝ)^(k+1)

theorem Choice.bound (e : Choice n B k) (hc : c=1 ∨ c=2) (hf : ¬GoalAt n)
    (hu : B^(2*k+3) ≤ U) (hv : U ≤ root n) (hq : B^(4*k+11) ≤ 2^q) (hq' : q≤B) :
    signed c n B k U q ≤ 9/(B:ℝ) := by
  have hp := e.pos
  have ha : B^(k+1)+q*B^k ≤ 2*B^(k+1) := by
    rw [pow_succ',two_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hq') _
  have hh := necessary hc hf e.height (Nat.le_sqrt'.mp (le_refl (root n)))
    (Nat.lt_succ_sqrt' _) (lt_of_lt_of_le (by positivity) hu) hv e.divisors (by positivity) ha
  have ho : (8200:ℝ) ≤ B := by exact_mod_cast e.lo
  have h₁ : 8200/(B:ℝ)^2 ≤ 1/B := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,sq]
    gcongr
  have h₂ : 8/(B:ℝ)^(k+1) ≤ 8/B := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact_mod_cast Nat.le_self_pow (by omega : k+1≠0) B
  have h₃ : signed c n B k U q ≤ 8/(B:ℝ)^(k+1)+Taper.cost (2*B^(k+1)) B (root n) U +
      Taper.loss (root n) U q := by
    unfold signed
    push_cast at hh
    field_simp
    linarith only [hh]
  have h₄ := e.cost hu
  have h₅ := e.loss hv hq
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄ h₅ ⊢
  linarith only [h₃,h₂,h₁,h₄,h₅]

end
end A262954.Taper
