import Choose
namespace A270706.Fine
open Finset Real Filter Smooth
noncomputable section
set_option exponentiation.threshold 5000

lemma gain_eval {r d : ℝ} (hr : 12000 ≤ r) (hd : 0 < d)
    (hl : 1+log (6*d) ≤ r^6) {A : ℝ} (ha : A ≤ r) :
    960^2 * (4*(r^405*(1+log (6*d)+r^405*(A/r^400))) * (8*(6*d)^2)) * r^395 ≤
      2200000000*d^2*(r^403)^2 := by
  have h : 0 < r := by linarith
  have h1 : r^405*(A/r^400) ≤ r^6 := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ha (by positivity : 0 ≤ r^400)) (by positivity))
    rw [←mul_div_assoc,div_le_iff₀ (by positivity),←pow_succ,←pow_add]
  calc
    _ ≤ 960^2 * (4*(r^405*(r^6+r^6)) * (8*(6*d)^2)) * r^395 := by gcongr
    _ ≤ _ := by
      ring_nf
      gcongr
      norm_num

lemma lead_eval {r A P U V : ℝ} (hr : 12000 ≤ r)
    (ha : 1/2 ≤ A) (hp : P ≤ r) (hu : 1/(4*r) ≤ U) (hv : V ≤ r^402) :
    r^403 + (1+3*(V+1) + 3840*r^400*P) ≤ r^405*(A*U) := by
  have h : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hj : r^405*(1/2*(1/(4*r))) = r^404/8 := by
    field_simp
    ring
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul ha hu (by positivity) (by linarith)) (by positivity))
  rw [hj, pow_succ r 403]
  have h1 := one_le_pow₀ (n := 403) h
  have h2 := pow_le_pow_right₀ h (by decide : 402 ≤ 403)
  have h3 : r^400*P ≤ r^403 :=
    (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ r^400)).trans
      (by rw [←pow_succ]; exact pow_le_pow_right₀ h (by decide))
  have h4 : r^402*12000 ≤ r^402*r := mul_le_mul_of_nonneg_left hr (by positivity)
  have h5 : r^400*P*12000 ≤ r^403 := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
      (by positivity : 0 ≤ r^400)) (by norm_num : (0:ℝ) ≤ 12000)).trans
    rw [←pow_succ]
    apply (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ r^401)).trans
    rw [←pow_succ]
    exact h2
  linarith [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ r^403)]

lemma log_eval {r D : ℕ} (hr : 12000 ≤ r) (hd : 0 < D) (h : D^2 ≤ 2*r^2020) :
    1+log (6*D:ℝ) ≤ (r:ℝ)^6 := by
  have hr' : 12000 ≤ (r:ℝ) := by exact_mod_cast hr
  have ht : 6*D ≤ r^2021 := by
    rw [pow_succ]
    have hh := Nat.le_self_pow (by decide : 2 ≠ 0) D
    nlinarith [Nat.mul_le_mul_left (r^2020) hr]
  have hu := log_le_log (by positivity : (0:ℝ) < 6*D)
    (show (6:ℝ)*D ≤ (r:ℝ)^2021 by exact_mod_cast ht)
  rw [Real.log_pow] at hu
  have hr1 : (1:ℝ) ≤ r := by linarith
  have hv := pow_le_pow_right₀ hr1 (by decide : 2 ≤ 6)
  push_cast at hu
  nlinarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < r by linarith)]


def mainstream (r n : ℕ) : Prop := 1/(4*(r:ℝ)) ≤ ∑ q ∈ Icc 1 (r^400), coeffMean n q

theorem zone {E : Finset ℕ} {r m : ℕ} (hr : 12000 ≤ r)
    (ht : (tauMax (r^405):ℝ) ≤ r) (hw : penalty (r^400) ≤ r)
    (hm : r^1630 ≤ m) (hm' : m ≤ r^2020)
    (hw' : ∀ n ∈ E, 3*m ≤ 4*n ∧ n < m) (hf : ∀ n ∈ E, ¬DoubleRep n)
    (he : ∀ n ∈ E, mainstream r n) :
    E.card*r^395 ≤ 4400000000*m := by
  let D := boundD m
  have hr0 : 0 < r := by omega
  have hr1 : 12000 ≤ (r:ℝ) := by exact_mod_cast hr
  obtain ⟨hx,hD,ha⟩ := setup hr hm
  have hd : 0 < D := (pow_pos hr0 _).trans_le hx
  have hD' : D^2 ≤ 2*r^2020 := hD.trans (by omega)
  have hh (n) (hn : n ∈ E) := ha n (hw' n hn).1 (hw' n hn).2
  have h1 : 10*(r^3)^6 ≤ r^405 := by
    rw [←pow_mul]
    apply (Nat.mul_le_mul_right _ (show 10 ≤ r by omega)).trans
    rw [←pow_succ']
    exact Nat.pow_le_pow_right hr0 (by decide)
  have hk : 2 ≤ r^400 := (show 2 ≤ r by omega).trans (Nat.le_self_pow (by decide) _)
  have hb := weight_interval hd
  have hl (n) (hn : n ∈ E) :
      (r:ℝ)^403 + debit (r^405) (r^3) (r^400) ≤
        (r^405:ℕ)*lead D (Icc 1 (r^400)) n := by
    have hv : ((r^405/r^3:ℕ):ℝ) ≤ (r:ℝ)^402 := by
      have e : r^405/r^3 = r^402 := by
        rw [show 405 = 402+3 by decide,pow_add,Nat.mul_div_cancel _ (by positivity)]
      rw [e,Nat.cast_pow]
    rw [debit,Smooth.loss,lead,Nat.cast_pow,Nat.cast_pow]
    exact lead_eval hr1 hb.1 hw (he n hn) hv
  have hi := exceptional (D := D) (E := E) (fun n hn => (hh n hn).1)
    (fun n hn => (hh n hn).2) h1 (by positivity) hx (pow_pos hr0 _)
    (Subset.refl (Icc 1 (r^400))) (Subset.refl _) hk
    ((Nat.pow_le_pow_right hr0 (by decide : 400 ≤ 405)).trans hx)
    hf (by positivity : 0 < (r:ℝ)^403) hl
  have hj := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (r:ℝ)^395)
  rw [cost,Smooth.budget,Nat.cast_pow,Nat.cast_pow] at hj
  have hk' := hj.trans (gain_eval hr1 (by positivity) (log_eval hr hd hD') ht)
  rw [mul_right_comm (E.card:ℝ)] at hk'
  have hr' : (E.card:ℝ) * r^395 ≤ 2200000000*(D:ℝ)^2 :=
    le_of_mul_le_mul_right hk' (by positivity)
  have hb' : E.card*r^395 ≤ 2200000000*D^2 := by exact_mod_cast hr'
  change D^2 ≤ 2*m at hD
  omega

end
end A270706.Fine
