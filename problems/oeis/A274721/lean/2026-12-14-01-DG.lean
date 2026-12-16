import DF
import DG0
namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
open OMA.A274721.Bands (grid group Rows E osc bounds e_bound pay lower_grid poly_cost s_cost exp1)
theorem upper_grid {c : GaussianInt} (sc : (J^(128*Q)*c).im = -1)
    (hq : 800000 ≤ Q) (hk : K+72=36*Q) (hn : N+1=92*Q)
    (f : Col K ↪ Rows Q) (hc : mag c ≤ B^(128*Q)) :
    ‖((grid (128*Q) Q K c).submatrix f id).det‖ ≤
      cost N K (22*Q) Q (B^(128*Q) / (S^Q * mag c)) := by
  let Y := E ∘ f
  let err (r : Col K) := A₀^Y r * (twist (128*Q) c ^ group (f r).1 - 1)
  have er (r : Col K) : ‖err r‖ ≤ B^(128*Q) / (S^Q * mag c) := by
    rw [show err r = _ from rfl,norm_mul,norm_pow,unit_a,one_pow,one_mul]
    exact small_error sc hq (bounds (f r).1).1
  have eq : (grid (128*Q) Q K c).submatrix f id = m0 Y (fun r => A₀^Y r + err r) := by
    ext r j : 1
    cases j with
    | inl => rfl
    | inr h =>
      simp only [Matrix.submatrix_apply,Bands.grid,id_eq,Matrix.of_apply,m0,Sum.elim_inr,Bands.osc,err,Y,
        Function.comp_apply]
      ring
  rw [eq]
  have hp : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (Near.norm_short sc))
  have sp := spos
  have tp := τ_pos
  have bp := bpos
  refine det_bound (by positivity) ?_ (by omega) hn (by omega) hk f rfl
    (fun i => e_bound hn (f i)) er
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity),← mul_assoc]
  exact (mul_le_mul (scale_S hn hk) hc hp.le (by positivity)).trans_eq (by ring)

def raw (N K Q : ℕ) :=
  (17:ℝ)^(pay Q) * (B^(128*Q))^(232*Q-K) *
    cost N K (22*Q) Q (1/S^Q)

theorem compare {c : GaussianInt} (sc : (J^(128*Q)*c).im = -1)
    (hq : 800000 ≤ Q) (hk : K+72=36*Q) (hn : N+1=92*Q) (hc : mag c ≤ B^(128*Q)) :
    2^(17*(Q*Q)) ≤ raw N K Q := by
  obtain ⟨f,hf⟩ := Gap.lower_extra sc hq hk rfl
  have h := upper_grid sc hq hk hn f hc
  have hm : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (Near.norm_short sc))
  have sp := spos
  have hb := bpos
  refine hf.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans ?_)
  unfold raw cost
  rw [show 232*Q-K = (232*Q-2*K)+K by omega,pow_add (mag c),pow_add (B^(128*Q)),
    div_pow,div_pow,mul_pow (S^Q),one_pow]
  field_simp
  gcongr

end
end OMA.A274721.Tilt
