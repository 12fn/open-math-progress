import ADswitch
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


open OMA.TotientPrimePairs

lemma tailCost_numeric {r w b m L H : ℝ} (hr : 1 ≤ r) (hb : 0 ≤ b)
    (hr' : 14*Real.exp 14*2*(1+2*b)*4*12 ≤ r)
    (hw : 0 ≤ w) (hm : 0 ≤ m) (hh : 0 ≤ H)
    (hw' : w ≤ 14*Real.exp 14*r) (hm' : m ≤ 5*r+7) (hh' : H ≤ 2*L) :
    w*(H*(1+2*(b*r)))*(4/r^4)*m ≤ L := by
  have h1 : 0 < r := by linarith
  have h2 : 0 ≤ L := by linarith
  have h3 : 1+2*(b*r) ≤ (1+2*b)*r := by linarith
  have h4 : m ≤ 12*r := by linarith
  calc
    _ ≤ (14*Real.exp 14*r)*(2*L*((1+2*b)*r))*(4/r^4)*(12*r) := by gcongr
    _ = (14*Real.exp 14*2*(1+2*b)*4*12)*L/r := by field_simp
    _ ≤ L := by rw [div_le_iff₀ h1,mul_comm L]; exact mul_le_mul_of_nonneg_right hr' h2

set_option maxRecDepth 5000 in
lemma tailCost_final :
    ∀ᶠ R : ℕ in atTop, (∑ k ∈ cyclicInputs (sizeR R), localWeight k * tailCost (sizeR R) R k)
      ≤ Real.log (sizeR R) := by
  let b := 100 * (bandBase:ℝ)
  filter_upwards [ap_initial,eventually_ge_atTop 1,
    size_tendsto.eventually (eventually_ge_atTop 1),W_linear,prime_mass_scale,
    log_size_top.eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (14*Real.exp 14*2*(1+2*b)*4*12))] with R ha hr hx hw hp hl hr'
  have hb : 0 ≤ b := mul_nonneg (by norm_num : (0:ℝ) ≤ 100) (Nat.cast_nonneg bandBase)
  exact (tailCost_total hr hx (mul_nonneg hb (Nat.cast_nonneg _)) ha).trans
    (tailCost_numeric (r:=(R:ℝ)) (by exact_mod_cast hr) hb hr' (W_pos hx).le (mass_nonneg _)
      (mass_nonneg _) hw hp ((mass_sides hx).2.trans (by linarith only [hl])))
#print axioms tailCost_final

end OMA.A277312
