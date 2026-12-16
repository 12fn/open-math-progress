import BaB
namespace OMA.A274721.Bands
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
variable {N K n Q d i h : ℕ}

def jump (h : ℕ) : ℕ := if h < 4 then 0 else if h < 28 then (h+2)/6 else 5
def band (h : ℕ) : ℕ :=
  if h < 4 then h else if h < 28 then h+1+2*jump h else h+10
def off (h : ℕ) : ℕ := band h + 2 - 8*jump h

theorem band_lower (h : ℕ) : h ≤ band h := by unfold band; split_ifs <;> omega
theorem band_hi {h : ℕ} (hh : h < 36) : band h < 46 := by
  unfold band jump; split_ifs <;> omega
theorem band_strict : StrictMono band := by
  intro i j h
  unfold band jump
  split_ifs <;> omega

theorem increasing (hn : N+1 = 92*Q) (hq : 0 < Q) {a b : ℕ} (ha : a ≤ b) (hb : b < 46) :
    (value b:ℝ)^(Q*Q) * line N Q a^2 ≤ (value a:ℝ)^(Q*Q) * line N Q b^2 := by
  induction b,ha using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    have e : (value (b+1):ℝ) = value b * (((91-b:ℕ):ℝ)/(b+1)) := by
      rw [← mul_div_assoc,eq_div_iff (by positivity)]
      exact_mod_cast (val_test (⟨b,by omega⟩ : Fin 46)).2
    rw [e,mul_pow,line_box hn (show b < 45 by omega)]
    have u := box_bound hq (show b < 45 by omega)
    rw [mul_right_comm ((value b:ℝ)^(Q*Q)),← mul_assoc ((value a:ℝ)^(Q*Q))]
    exact mul_le_mul (ih (by omega)) u (by positivity) (by positivity)

def mulN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => mulN f i * f i

theorem mulN_prod (f : ℕ → ℕ) (n : ℕ) :
    (∏ i : Fin n, f i.val) = mulN f n := by
  rw [Fin.prod_univ_eq_prod_range]
  induction n with
  | zero => simp [mulN]
  | succ n ih => rw [Finset.prod_range_succ,ih,mulN]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
theorem aux300 : (2:ℕ)^300 * mulN value 36 ≤ mulN (fun i => value (band i)) 36 := by
  decide +kernel

theorem folded (hn : N+1 = 92*Q) (hq : 0 < Q) :
    (2:ℝ)^(300*(Q*Q)) * (∏ h : Fin 36, line N Q h.val)^2 ≤
      (∏ h : Fin 36, line N Q (band h.val))^2 := by
  have t := Finset.prod_le_prod (s:=Finset.univ) (fun (h : Fin 36) _ => by exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _))
    (fun (h : Fin 36) _ => increasing hn hq (band_lower h.val) (band_hi h.isLt))
  simp only [Finset.prod_mul_distrib,Finset.prod_pow,← Nat.cast_prod,mulN_prod] at t
  have y : 0 < (mulN value 36 : ℝ) := by
    rw [← mulN_prod]
    have h : 0 < ∏ i : Fin 36, value i.val := Finset.prod_pos
      (fun i _ => (val_test (⟨i.val,by omega⟩ : Fin 46)).1)
    exact_mod_cast h
  apply le_of_mul_le_mul_left _ (pow_pos y (Q*Q))
  rw [← mul_assoc,pow_mul (2:ℝ),← mul_pow,mul_comm (mulN value 36:ℝ)]
  refine le_trans ?_ t
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast aux300) _) (sq_nonneg _)

end
end OMA.A274721.Bands
