import OrM
namespace OMA.A274721.Rotation
noncomputable section
open Polynomial ComplexConjugate
variable {N K n e i h : ℕ}

open OMA.A274721.Interpolation
variable {L : ℕ}

def ε : ℝ := 1001/1000

theorem e1 : 1 ≤ ε := by unfold ε; norm_num
theorem epos : 0 < ε := zero_lt_one.trans_le e1
theorem exp_bound {a b : ℕ} (h : 1000*a ≤ b) : (2:ℝ)^a ≤ ε^b := by
  have q := Near.power_diff (le_refl 1) e1 1000
  have t : 2 ≤ ε^1000 := by
    apply le_trans _ q
    rw [one_pow,ε]
    norm_num
  apply le_trans _ (pow_le_pow_right₀ e1 h)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) t _

theorem h_ineq (hk : 12000 ≤ K) (hn : N = 2*K+23) :
    H N ≤ (1/42:ℝ)^K * 72^K := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [H,Real.sq_sqrt (by positivity),hn,pow_add]
  calc
    _ ≤ (17/10:ℝ)^(2*K) * ε^(2*K) := by
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by norm_num)
        (by norm_num : (17/10:ℝ) ≤ 2) 23).trans (exp_bound (by omega))) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow,← mul_pow,← pow_mul,Nat.mul_comm 2 K]
      exact pow_le_pow_left₀ (by have := epos; positivity) (by unfold ε; norm_num) _

theorem upper_grid {c : GaussianInt} (sc : (J^(32*L)*c).im = -1)
    (hl : 1000 ≤ L) (he : K = 12*L) (f : Col K ↪ Lines K) :
    ‖((grid (32*L) K c).submatrix f id).det‖ ≤ cost (2*K+23) K (6*L) := by
  let E (r : Col K) := arg (32*L) (f r)
  let err (r : Col K) := A₀^E r * (twist (32*L) c ^ (f r).1.val - 1)
  have er (r : Col K) : ‖err r‖ ≤ (1/42:ℝ)^K := by
    rw [show err r = _ from rfl,norm_mul,norm_pow,unit_a,one_pow,one_mul]
    exact (tiny sc (by omega) (f r).1.isLt).trans_eq (by rw [he])
  have eq : (grid (32*L) K c).submatrix f id = m0 E (fun r => A₀^E r + err r) := by
    ext r j : 1
    cases j with
    | inl => rfl
    | inr h =>
      simp only [Matrix.submatrix_apply,grid,id_eq,Matrix.of_apply,m0,Sum.elim_inr,osc,err,E]
      ring
  rw [eq]
  exact det_bound a_bounds.1 a_bounds.2.1 a_bounds.2.2 (by omega) rfl
    (h_ineq (by omega) rfl) (fun i => arg_up (by omega) (f i))
    ((arg_inj (by omega) (by omega)).comp f.injective) er

end
end OMA.A274721.Rotation
