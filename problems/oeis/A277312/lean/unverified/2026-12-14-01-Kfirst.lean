import Ktriple
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def AcceptPart (u v : ℕ) : Prop :=
  Squarefree (u*v) ∧ v.primeFactors.card = parcelN ∧
    Nat.Prime (gapPrime (u*v)) ∧ u*v < (gapPrime (u*v))^2

open scoped Classical in
noncomputable def codeClass (Y : ℕ) (z : List ℕ) :=
  (Icc 1 Y).filter fun w => codeParts (z.headD 0) w = z ∧ AcceptPart (z.headD 0) w

noncomputable def missedCodes (R Y : ℕ) :=
  (tripleRows R Y).biUnion fun z =>
    (firstTerms (2^R) (codeClass Y z)).image (fun w => gapPrime (z.headD 0 * w))

lemma missed_light : Light missedCodes := by
  intro C hc
  filter_upwards [light_factor hc,loglog_upper,log_size_top.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with R hf hu hx hr Y hY hy
  have hY0 : 0 < Y := by
    have h' := block_lower hr
    have := level_ge R
    omega
  have he := triple_count hy hY0 hx hu hr
  have hc' : (missedCodes R Y).card ≤ (tripleRows R Y).card * 2^R := by
    refine card_biUnion_le.trans ?_
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun z _ => card_image_le.trans (firstTerms_le _ _)
  have h1 := Nat.cast_le (α:=ℝ) |>.mpr hc'
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h1
  have h2 : Real.exp (10*R) * 2^R ≤ Real.exp (25*R) := by
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_exp,Real.log_pow]
    nlinarith [Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) R]
  refine (mul_le_mul hf h1 (by positivity) (Real.exp_pos _).le).trans ?_
  linarith only [he,mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℝ) (tripleRows R Y).card)]

open scoped Classical in
noncomputable def replacements (u v : ℕ) :=
  (Ico 1 v).filter fun w =>
    Squarefree (u*w) ∧ w.primeFactors.card = parcelN ∧ w.totient = v.totient ∧
    carmichael w = carmichael v ∧ Nat.Prime (u*w - carmichael (u*v)) ∧
    u*w < (u*w - carmichael (u*v))^2

lemma replace_member {u v w Y : ℕ} (hs : Squarefree (u*v))
    (h : w ∈ codeClass Y (codeParts u v)) (hw : w < v) :
    w ∈ replacements u v := by
  classical
  obtain ⟨h1,he,h2⟩ := mem_filter.mp h
  change codeParts u w = codeParts u v at he
  change AcceptPart u w at h2
  obtain ⟨hs',hwc,hpr,hlt⟩ := h2
  have hu : 0 < u := Nat.pos_of_ne_zero (fun he => hs.ne_zero (by simp [he]))
  have hφ : w.totient = v.totient :=
    Nat.eq_of_mul_eq_mul_left hu ((code_prod u w).symm.trans
      ((congrArg List.prod he).trans (code_prod u v)))
  have hl : carmichael w = carmichael v := (List.cons.inj (List.cons.inj he).2).1
  have hh : carmichael (u*w) = carmichael (u*v) := by
    rw [carmichael_mul (Nat.coprime_of_squarefree_mul hs'),
      carmichael_mul (Nat.coprime_of_squarefree_mul hs),hl]
  unfold gapPrime at hpr hlt
  rw [hh] at hpr hlt
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Icc.mp h1).1,hw⟩,hs',hwc,hφ,hl,hpr,hlt⟩
#print axioms missed_light
#print axioms replace_member

end OMA.A277312
