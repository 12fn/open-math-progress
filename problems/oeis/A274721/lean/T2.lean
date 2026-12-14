import MatrixAux

namespace OMA.A274721.Interpolation
noncomputable section
open Polynomial ComplexConjugate
variable {l k D n : ℕ}

def entry (e h : ℕ) : ℂ := α^e * (e.choose h : ℂ)

def model (n l k D : ℕ) : Matrix (Row k D) (Col l) ℂ[X] :=
  Matrix.of fun r i => match r,i with
    | .inl h,.inl j => C (ι ((remq k (0+j.val)).coeff h.val))
    | .inl h,.inr j => C (ι ((remq k (n+j.val)).coeff h.val))
    | .inr h,.inl j => C (entry j.val h.val)
    | .inr h,.inr j => C (entry (n+j.val) h.val) * (1+X)

theorem cell_deg (r : Row k D) (i : Col l) :
    (model n l k D r i).natDegree ≤ if weighted r then 1 else 0 := by
  cases r <;> cases i <;> simp [model,weighted]
  compute_degree!

def minorPoly (n : ℕ) (f : Col l ↪ Row k D) : ℂ[X] :=
  ((model n l k D).submatrix f id).det

theorem minor_deg (n : ℕ) (f : Col l ↪ Row k D) :
    (minorPoly n f).natDegree ≤ (selected f).card := by
  rw [minorPoly,Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have h : (∑ i, if weighted (f (σ i)) then (1:ℕ) else 0) = (selected f).card := by
    rw [Equiv.sum_comp σ (fun j => if weighted (f j) then (1:ℕ) else 0)]
    simp [Finset.sum_boole,selected]
  apply natDegree_mul_le.trans
  rw [natDegree_intCast,zero_add]
  apply (natDegree_prod_le _ _).trans
  rw [← h]
  exact Finset.sum_le_sum fun _ _ => cell_deg _ _

def delta (n : ℕ) (c : GaussianInt) := twist n c - 1

theorem jet_scale (i : Fin l) (h : ℕ) {c : GaussianInt} (hc : c ≠ 0) :
    ι (jet l n (star c) h i.val) =
      (ι (star J)^(l-1) * ι c) * (entry (n+i.val) h * (1+delta n c)) := by
  rw [entry,delta,add_sub_cancel,twist,jet]
  simp only [map_mul,map_pow,map_natCast,pow_add]
  have he : ι (star J)^(l-1) = ι (star J)^(l-1-i.val) * ι (star J)^i.val := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [he]
  have hn : ι c ≠ 0 := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr hc
  have := alpha_ne
  have := pi_ne
  have := pibar_ne
  unfold α
  rw [div_pow,div_pow]
  field_simp


theorem jet_scale_base (i : Fin l) (h : ℕ) (c : GaussianInt) :
    ι (jet l 0 c h i.val) =
      (ι (star J)^(l-1) * ι c) * entry i.val h := by
  have he : ι (star J)^(l-1) = ι (star J)^(l-1-i.val) * ι (star J)^i.val := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [jet,entry,he,α,div_pow]
  simp only [map_mul,map_pow,map_natCast,zero_add]
  have := pibar_ne
  field_simp

theorem cell_scale {c : GaussianInt} (hc : c ≠ 0) (r : Row k D) (i : Col l) :
    ι (mat n l k D c r i) =
    (if weighted r then ι (star J)^(l-1) * ι c else 1) *
      (model n l k D r i).eval (delta n c) := by
  cases r with
  | inl h => cases i <;> simp [mat,model,weighted]
  | inr h =>
    cases i with
    | inl j => simpa [mat,model,weighted] using jet_scale_base j h.val c
    | inr j => simpa [mat,model,weighted] using jet_scale (n:=n) j h.val hc

theorem minor_scale (n : ℕ) (f : Col l ↪ Row k D) {c : GaussianInt} (hc : c ≠ 0) :
    ι ((mat n l k D c).submatrix f id).det =
      (ι (star J)^(l-1) * ι c)^(selected f).card * (minorPoly n f).eval (delta n c) := by
  let u : Col l → ℂ := fun i => if weighted (f i) then ι (star J)^(l-1) * ι c else 1
  have hu : ∏ i, u i = (ι (star J)^(l-1) * ι c)^(selected f).card := by
    rw [← Finset.prod_const,selected,Finset.prod_filter]
  rw [← hu,minorPoly,← coe_evalRingHom, RingHom.map_det, RingHom.map_det,← Matrix.det_mul_column]
  congr 1
  ext i j : 1
  exact cell_scale hc _ _

theorem delta_identity (n : ℕ) {c : GaussianInt} (h : Short n c) :
    delta n c * ι (J^n*c) = 2 * Complex.I := by
  have ne : c ≠ 0 := by
    intro e
    have := h.1
    simp [e] at this
  have hn : ι c ≠ 0 := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr ne
  have he : star (J^n*c) - J^n*c = 2*I := by
    have hh := h.1
    apply Zsqrtd.ext <;> simp only [Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_star,
      Zsqrtd.im_star,hh] <;> norm_num [I]
  have e := congrArg ι he
  rw [map_sub,star_mul,star_pow,map_mul,map_mul,map_pow,map_pow,map_mul,map_I,map_ofNat] at e
  rw [← e,delta,twist,α,map_mul,map_pow,div_pow]
  have hp := pi_ne
  have hb := pibar_ne
  field_simp


theorem length_bound {c : GaussianInt} (h : Short n c) (hn : 1 < n) :
    ‖ι (J^n*c)‖ ≤ (5:ℝ)^n := by
  have he : (J^n*c).norm.natAbs ≤ (5^n)^2 := by
    rw [Zsqrtd.norm_mul,norm_power,Int.natAbs_mul,Int.natAbs_pow]
    exact h.2.2.trans (Nat.pow_le_pow_left (limit_spec hn).1.le 2)
  have e : ‖ι (J^n*c)‖^2 ≤ ((5:ℝ)^n)^2 := by
    change mag (J^n*c)^2 ≤ _
    rw [mag_sq,← GaussianInt.abs_natCast_norm]
    exact_mod_cast he
  exact le_of_sq_le_sq e (by positivity)

theorem length_star : ‖ι (star J)‖ = ‖ι J‖ := by
  change ‖((star J : GaussianInt) : ℂ)‖ = _
  rw [GaussianInt.toComplex_star,Complex.norm_conj]

theorem length_eq : ‖ι J‖ = Real.sqrt 17 := by
  rw [← Real.sqrt_sq (norm_nonneg (ι J))]
  change Real.sqrt (mag J ^ 2) = _
  rw [mag_sq,show J.norm = 17 by decide]
  norm_num

def weight (P : ℂ[X]) (t n : ℕ) : ℝ :=
   ∑ s ∈ Finset.range (t+1), ‖P.coeff s‖ * 2^s * ((5:ℝ)^n)^(t-s)

theorem weight_bound {P : ℂ[X]} {t : ℕ} (hd : P.natDegree ≤ t)
    {B : ℝ} {z : ℂ} (hb : 0 ≤ B) (hb' : B ≤ (5:ℝ)^n) (hz : ‖z‖ * B = 2) :
    ‖P.eval z‖ * B^t ≤ weight P t n := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hb t)).trans
  rw [Finset.sum_mul,weight]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [norm_mul,norm_pow]
  calc
    _ = ‖P.coeff i‖ * (‖z‖ * B)^i * B^(t-i) := by
      rw [mul_pow,mul_assoc,mul_assoc,mul_assoc,← pow_add,Nat.add_sub_of_le hi']
    _ ≤ _ := by rw [hz]; gcongr

def bound (n : ℕ) (f : Col l ↪ Row k D) : ℝ :=
  (Real.sqrt 17 ^ (l-1))^(selected f).card *
    weight (minorPoly n f) (selected f).card n

theorem minor_upper (f : Col l ↪ Row k D) {c : GaussianInt} (h : Short n c) (hn : 1 < n) :
    mag ((mat n l k D c).submatrix f id).det * (Real.sqrt 17 ^ n)^(selected f).card ≤
      bound n f := by
  have ne : c ≠ 0 := by
    intro e
    have := h.1
    simp [e] at this
  have b := congrArg (fun z : ℂ => ‖z‖) (delta_identity n h)
  simp only [norm_mul, Complex.norm_I,Complex.norm_ofNat,mul_one] at b
  have hh := weight_bound (minor_deg n f) (norm_nonneg _) (length_bound h hn) b
  rw [map_mul,map_pow,norm_mul,norm_pow,length_eq] at hh
  unfold mag
  change ‖ι _‖ * _ ≤ _
  rw [minor_scale n f ne,norm_mul,norm_pow,norm_mul,norm_pow,length_star,length_eq,bound]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  exact le_of_eq (by rw [mul_pow,mul_pow]; ring)


theorem necessary_minor {c : GaussianInt} (h : Short n c) (hn : 1 < n)
    (hl : 0 < l) (hln : l ≤ n) (hk : 0 < k) (hd : 0 < D) (hc' : 2*l+2 ≤ 2*k+D) :
    ∃ f : Col l ↪ Row k D, (17:ℝ)^fee (selected f).card *
      (Real.sqrt 17 ^ n)^(selected f).card ≤ bound n f := by
  have ne : c ≠ 0 := by
    intro e
    have := h.1
    simp [e] at this
  obtain ⟨f,hf⟩ := large_minor n ne hl hln hk hd hc'
  exact ⟨f,(mul_le_mul_of_nonneg_right hf (by positivity)).trans (minor_upper f h hn)⟩

def Good (n l k D : ℕ) : Prop :=
  0 < l ∧ l ≤ n ∧ 0 < k ∧ 0 < D ∧ 2*l+2 ≤ 2*k+D ∧
    ∀ f : Col l ↪ Row k D, bound n f < (17:ℝ)^fee (selected f).card *
      (Real.sqrt 17 ^ n)^(selected f).card

theorem no_exception (hn : 1 < n) (hg : Good n l k D) : ¬Exception n := by
  rintro e
  obtain ⟨c,hc⟩ := (criterion hn).mp e
  obtain ⟨hl,hln,hk,hd,hcount,h⟩ := hg
  obtain ⟨f,hf⟩ := necessary_minor hc hn hl hln hk hd hcount
  exact (h f).not_ge hf

open OMA.S_oeis_a274721

theorem from_interpolation (cover : ∀ n : ℕ, 105000000 < n → ∃ l k D, Good n l k D) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra h
  have e : Exception n := ⟨hn,h⟩
  obtain ⟨l,k,D,p⟩ := cover n (exception_large e)
  exact no_exception hn p e

end
end OMA.A274721.Interpolation

#print axioms OMA.A274721.Interpolation.from_interpolation
