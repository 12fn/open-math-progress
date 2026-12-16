import SvK
namespace OMA.A274721.Split
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n e i h d R : ℕ}

theorem upper_grid {c : GaussianInt} (sc : (J^(64*R)*c).im = -1)
    (hr : 1500000 ≤ R) (hk : K = 24*R) (f : Col K ↪ Lines K)
    (hc : mag c ≤ B^(64*R)) :
    ‖((grid (64*R) K c).submatrix f id).det‖ ≤
      cost (2*K+23) K (11*R) (B^(64*R) / (45^K * mag c)) := by
  let E (r : Col K) := arg (64*R) (f r)
  let err (r : Col K) := A₀^E r * (twist (64*R) c ^ (f r).1.val - 1)
  have er (r : Col K) : ‖err r‖ ≤ B^(64*R) / (45^K * mag c) := by
    rw [show err r = _ from rfl,norm_mul,norm_pow,unit_a,one_pow,one_mul]
    exact small_error sc hr hk (f r).1.isLt
  have eq : (grid (64*R) K c).submatrix f id = m0 E (fun r => A₀^E r + err r) := by
    ext r j : 1
    cases j with
    | inl => rfl
    | inr h =>
      simp only [Matrix.submatrix_apply,grid,id_eq,Matrix.of_apply,m0,Sum.elim_inr,osc,err,E]
      ring
  rw [eq]
  have hp : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (Near.norm_short sc))
  have bp := bpos
  refine det_bound (by positivity) ?_ (by omega) rfl (fun i => arg_up (by omega) (f i))
    ((arg_inj (by omega) (by omega)).comp f.injective) er
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),← mul_assoc]
  exact mul_le_mul (a45 hr hk rfl rfl) hc hp.le (by positivity) |>.trans_eq (mul_comm _ _)

def raw (K R : ℕ) :=
  ((17:ℝ)^(16*R+200))^K * (B^(64*R))^(6*K+84) *
    cost (2*K+23) K (11*R) (1/45^K)

theorem compare {c : GaussianInt} (sc : (J^(64*R)*c).im = -1)
    (hr : 1500000 ≤ R) (hk : K = 24*R) (hc : mag c ≤ B^(64*R)) :
    1 ≤ raw K R := by
  obtain ⟨f,hf⟩ := lower_grid sc (r:=2*R) (by omega) (by omega : K = 12*(2*R)) (by omega)
  have h := upper_grid sc hr hk f hc
  have hm : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (Near.norm_short sc))
  have hb := bpos
  refine hf.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans ?_)
  rw [raw,show 8*(2*R)+200 = 16*R+200 by omega]
  unfold cost
  rw [show 6*K+84 = (5*K+84)+K by omega,pow_add (mag c),pow_add (B^(64*R)),
    div_pow,div_pow,mul_pow ((45:ℝ)^K),one_pow]
  field_simp
  gcongr

end
end OMA.A274721.Split
