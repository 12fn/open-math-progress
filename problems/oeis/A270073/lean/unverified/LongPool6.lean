import LongEstimate6
namespace FourSquareRefinement.LongSum
open Finset Real Weight Transfer RationalSum
variable {p L d r N : ℕ}


lemma pool_count (hl : 10^11≤L) (ht : 30≤log L) (hd : 2≤d) (hu : d≤10^9) :
    L^(d+1)≤(Window.pool (L^(d+2)) (L^(d+4))).card := by
  have hp : 0<L := by omega
  have hb := Window.pool_lower (M:=L^(d+2)) (N:=L^(d+4)) (by positivity)
    (Nat.pow_le_pow_right hp (by omega))
  rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,Nat.cast_add,Nat.cast_add] at hb
  push_cast at hb
  have ha : (10:ℝ)^11≤L := by exact_mod_cast hl
  have hf : (d:ℝ)≤10^9 := by exact_mod_cast hu
  have hg : 0≤log L := by linarith
  have he : √((L:ℝ)^(d+4))≤(L:ℝ)^(d+1) := by
    apply Real.sqrt_le_iff.mpr
    rw [← pow_mul]
    exact ⟨by positivity,pow_le_pow_right₀ (by linarith) (by omega)⟩
  let n := ((Window.pool (L^(d+2)) (L^(d+4))).card:ℝ)
  have hx : 0≤n := by unfold n;positivity
  have h₁ : (L:ℝ)^(d+2)*log L≤
      n*(2*((d+4:ℝ)*log L))+4*√((L:ℝ)^(d+4))*((d+4:ℝ)*log L) := by
    apply le_trans _ hb
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have h₂ : (d+4:ℝ)*log L≤2*10^9*log L := by
    apply mul_le_mul_of_nonneg_right _ hg;linarith
  have h₃ := mul_le_mul he h₂ (by positivity) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₂ hx
  have h₅ := mul_le_mul_of_nonneg_right ha (show 0≤(L:ℝ)^(d+1)*log L by positivity)
  rw [show (L:ℝ)^(d+2)=(L:ℝ)^(d+1)*L from pow_succ _ _] at h₁
  suffices (L:ℝ)^(d+1)≤n by unfold n at this;exact_mod_cast this
  apply le_of_mul_le_mul_right _ (show 0<log L by linarith)
  linarith only [h₁,h₃,h₄,h₅,show 0≤(L:ℝ)^(d+1)*log L by positivity]

end FourSquareRefinement.LongSum
