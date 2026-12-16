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

theorem delta_identity (n : ℕ) {c : GaussianInt} (h : (J^n*c).im = -1) :
    delta n c * ι (J^n*c) = 2 * Complex.I := by
  have ne : c ≠ 0 := by
    intro e
    have := h
    simp [e] at this
  have hn : ι c ≠ 0 := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr ne
  have he : star (J^n*c) - J^n*c = 2*I := by
    have hh := h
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
  have b := congrArg (fun z : ℂ => ‖z‖) (delta_identity n h.1)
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


namespace OMA.A274721.Near
noncomputable section
open OMA.A274721.Interpolation Polynomial ComplexConjugate
def A₀ := α^1821
def d := A₀ - 1
theorem norm_pi : ‖ι J‖ ^ 2 = 17 := by
  rw [length_eq, Real.sq_sqrt (by norm_num)]
theorem norm_alpha : ‖α‖ = 1 := by
  rw [α,norm_div,length_star,div_self (norm_ne_zero_iff.mpr pi_ne)]
theorem unit_a : ‖A₀‖ = 1 := by rw [A₀,norm_pow,norm_alpha,one_pow]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
theorem return_calc :
    let z := J^1821 - star J^1821
    (17:ℤ)^1821 ≤ 65536^2*z.norm ∧ 44000^2*z.norm ≤ 17^1821 := by
  decide +kernel

set_option exponentiation.threshold 2000 in
theorem return_est : (1:ℝ) ≤ 65536*‖d‖ ∧ 44000*‖d‖ ≤ 1 := by
  have h := return_calc
  let z := J^1821 - star J^1821
  have h' : (17:ℝ)^1821 ≤ 65536^2*(z.norm:ℝ) ∧
      (44000:ℝ)^2*(z.norm:ℝ) ≤ 17^1821 := by exact_mod_cast h
  have e : z.norm = ‖d‖^2 * (17:ℝ)^1821 := by
    have e' : ι z = d * ι (star J)^1821 := by
      rw [show z = _ from rfl,map_sub,map_pow,map_pow,d,A₀,α,div_pow]
      have := pibar_ne
      field_simp
    rw [← mag_sq]
    change ‖ι z‖^2 = _
    rw [e',norm_mul,mul_pow,norm_pow,length_star,← pow_mul,Nat.mul_comm 1821,
      pow_mul,norm_pi]
  rw [e,← mul_assoc,← mul_assoc] at h'
  have p : (0:ℝ)<17^1821 := by positivity
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow]
    exact (le_mul_iff_one_le_left p).mp h'.1
  · apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow]
    exact (mul_le_iff_le_one_left p).mp h'.2


theorem d_ne : d ≠ 0 := by
  intro h
  have e := return_est.1
  norm_num [h] at e

theorem a_ne : A₀ ≠ 0 := norm_pos_iff.mp (by rw [unit_a]; norm_num)

theorem a_one : A₀ ≠ 1 := sub_ne_zero.mp d_ne

theorem norm_short {n : ℕ} {c : GaussianInt} (h : (J^n*c).im = -1) : c ≠ 0 := by
  intro e
  have := h
  simp [e] at this

theorem norm_w {n : ℕ} {c : GaussianInt} (h : (J^n*c).im = -1) : ‖twist n c‖ = 1 := by
  have e : ι (star c) = conj (ι c) := GaussianInt.toComplex_star c
  rw [twist,e,norm_div,Complex.norm_conj,norm_mul,norm_pow,norm_alpha,one_pow,mul_one,
    div_self (norm_ne_zero_iff.mpr ((map_ne_zero_iff ι
      GaussianInt.toComplex_injective).mpr (norm_short h)))]

theorem diff_w {n : ℕ} {c : GaussianInt} (h : (J^n*c).im = -1) :
    ‖twist n c - 1‖ * 4^n ≤ 2 := by
  have e := congrArg (fun z : ℂ => ‖z‖) (delta_identity n h)
  simp only [delta,norm_mul, Complex.norm_I,Complex.norm_ofNat,mul_one,map_mul,map_pow,
    norm_pow] at e
  refine le_trans ?_ (le_of_eq e)
  have h1 : 1 ≤ ‖ι c‖ := mag_lb (norm_short h)
  have h2 : 4 ≤ ‖ι J‖ := by nlinarith [norm_pi,norm_nonneg (ι J)]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by norm_num) h2 n).trans
    (le_mul_of_one_le_right (by positivity) h1)) (norm_nonneg _)

theorem diff_pow (z : ℂ) (hz : ‖z‖ = 1) (j : ℕ) :
    ‖z^j - 1‖ ≤ j * ‖z-1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,show z^j*z-1 = (z^j-1)*z + (z-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,hz,mul_one,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add_left ih _

theorem tiny {K n : ℕ} {c : GaussianInt} (h : (J^n*c).im = -1)
    (hk : 7 ≤ K) (hn : 14*K ≤ n) {j : ℕ} (hj : j < 1900) :
    ‖twist n c ^ j - 1‖ * 4^(13*K) ≤ 1 := by
  have e : (j:ℝ) * 2 ≤ 4^K := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hk)
    have : (j:ℝ) < 1900 := by exact_mod_cast hj
    linarith
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 4^K by positivity)
  rw [one_mul,mul_assoc,← pow_add,show 13*K+K=14*K by omega]
  calc
    _ ≤ ((j:ℝ)*‖twist n c - 1‖)*4^n := by
      exact mul_le_mul (diff_pow _ (norm_w h) _) (pow_le_pow_right₀ (by norm_num) hn)
        (by positivity) (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (diff_w h)
      (by positivity : (0:ℝ) ≤ j)).trans e


def bin (t h : ℕ) : ℂ := t.choose h
def shift (K t h : ℕ) : ℂ := Ring.choose ((t:ℂ)-K) h

theorem shift_zero (K t : ℕ) : shift K t 0 = 1 := Ring.choose_zero_right _

theorem shift_high {K t : ℕ} (ht : K ≤ t) (h : ℕ) :
    shift K t h = bin (t-K) h := by
  unfold shift bin
  rw [← Nat.cast_sub ht,Ring.choose_natCast]

theorem shift_vand (K t h : ℕ) :
    ∑ a ∈ Finset.range (h+1), shift K 0 (h-a) * bin t a = shift K t h := by
  have e := Ring.add_choose_eq h (Commute.all (t:ℂ) (-(K:ℂ)))
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Ring.choose (t:ℂ) a * Ring.choose (-(K:ℂ)) b) h] at e
  simp only [Ring.choose_natCast] at e
  unfold shift bin
  simp only [Nat.cast_zero,zero_add,sub_eq_add_neg]
  rw [e]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem shift_bound {K a : ℕ} (hk : 0 < K) (ha : a ≤ K) :
    ‖shift K 0 a‖ ≤ (4:ℝ)^K := by
  rw [shift,Nat.cast_zero,zero_sub,Ring.choose_neg]
  have e : (K:ℂ)+a-1 = ↑(K+a-1 : ℕ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ K+a),Nat.cast_add,Nat.cast_one]
  rw [e,Ring.choose_natCast]
  have h : (K+a-1).choose a ≤ 4^K := by
    apply (Nat.choose_le_two_pow _ _).trans
    rw [show 4=(2:ℕ)^2 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  rcases Int.units_eq_one_or (a:ℤ).negOnePow with r|r <;>
    rw [r] <;> simp <;> exact_mod_cast h


end
end OMA.A274721.Near


namespace OMA.A274721.Near
noncomputable section
open OMA.A274721.Interpolation

def M (K : ℕ) : ℝ := (5/2:ℝ)^K
def U (K : ℕ) : ℝ := (101/100:ℝ)^K
def v : ℝ := 16*‖d‖

theorem M_pos (K : ℕ) : 0 < M K := by unfold M; positivity
theorem U_ge (K : ℕ) : 1 ≤ U K := one_le_pow₀ (by norm_num)
theorem v_pos : 0 < v := mul_pos (by norm_num) (norm_pos_iff.mpr d_ne)
theorem v_up : v * 102 ≤ 1/2 := by unfold v; linarith [return_est.2]
theorem v_low : 1 ≤ (4:ℝ)^6 * v := by unfold v; linarith [return_est.1]

theorem bin_major (e t : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ‖bin e t‖ * r^t ≤ (r+1)^e := by
  by_cases ht : t ≤ e
  · rw [add_pow]
    have h := Finset.single_le_sum
      (f:=fun j => r^j * (1:ℝ)^(e-j) * (e.choose j:ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
    rw [bin,Complex.norm_natCast,mul_comm]
    simpa only [one_pow,mul_one] using h
  · rw [bin,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,norm_zero,zero_mul]
    positivity

variable {K e h : ℕ}

theorem bin_bound (he : e ≤ 15*K) (t : ℕ) : ‖bin e t‖ ≤ M K * 16^t := by
  have b := bin_major e t (show 0 ≤ (1/16:ℝ) by norm_num)
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at b
  apply b.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ((16:ℝ)⁻¹+1)^(15*K) := pow_le_pow_right₀ (by norm_num) he
    _ ≤ M K := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem high_bound (hh : h ≤ K) (u : ℕ) : ‖bin (h+u) h‖ ≤ U K * 102^u := by
  have H := bin_major (h+u) h (show (0:ℝ) ≤ 101 by norm_num)
  rw [show (101:ℝ)+1 = 102 by norm_num,pow_add] at H
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<101^h)
  refine H.trans ?_
  rw [mul_right_comm (U K)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← div_le_iff₀ (by positivity),← div_pow]
  exact (pow_le_pow_left₀ (by positivity) (by norm_num : (102/101:ℝ)≤101/100) h).trans
    (pow_le_pow_right₀ (by norm_num) hh)

theorem half_geom (m : ℕ) : ∑ i ∈ Finset.range m, (1/2:ℝ)^i ≤ 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ',pow_zero]
    simp only [pow_succ',← Finset.mul_sum]
    linarith

def term (K e h t : ℕ) := shift K t h * d^t * bin e t

theorem term_high (he : e ≤ 15*K) (hh : h ≤ K) (u : ℕ) :
    ‖term K e h (K+h+u)‖ ≤ M K * U K * v^(K+h) * (1/2:ℝ)^u := by
  rw [term,shift_high (by omega : K ≤ K+h+u),show K+h+u-K=h+u by omega,
    norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ U K * 102^u * ‖d‖^(K+h+u) * (M K * 16^(K+h+u)) := by
      have := M_pos K
      have := U_ge K
      gcongr
      · exact high_bound hh _
      · exact bin_bound he _
    _ = M K * U K * v^(K+h) * (v * 102)^u := by
      rw [v,pow_add _ (K+h),pow_add _ (K+h)]
      simp only [mul_pow]
      ring
    _ ≤ _ := by
      have := M_pos K
      have := U_ge K
      have := v_pos
      gcongr
      exact v_up


def totalTerm (K e h : ℕ) := ∑ t ∈ Finset.range (e+1), term K e h t
def firstTerm (K e h : ℕ) := ∑ t ∈ Finset.range K, term K e h t

theorem tail_identity (K e h : ℕ) :
    totalTerm K e h - firstTerm K e h =
      ∑ i ∈ Finset.range (e+1), term K e h (K+h+i) := by
  have a : totalTerm K e h = ∑ t ∈ Finset.range (K+h+(e+1)), term K e h t := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro t _ ht
    simp only [Finset.mem_range] at ht
    simp [term,bin,Nat.choose_eq_zero_of_lt (by omega : e<t)]
  have b : firstTerm K e h = ∑ t ∈ Finset.range (K+h), term K e h t := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro t ht ht'
    simp only [Finset.mem_range] at ht ht'
    rw [term,shift_high (by omega),bin,Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [a,b,Finset.sum_range_add _ (K+h),add_sub_cancel_left]

theorem tail_bound (he : e ≤ 15*K) (hh : h ≤ K) :
    ‖totalTerm K e h - firstTerm K e h‖ ≤ 2 * M K * U K * v^(K+h) := by
  rw [tail_identity]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (s:=Finset.range (e+1)) (fun u _ => term_high he hh u)).trans ?_
  rw [← Finset.mul_sum]
  have := M_pos K
  have := U_ge K
  have := v_pos
  exact (mul_le_mul_of_nonneg_left (half_geom (e+1)) (by positivity)).trans_eq (by ring)

theorem expand_bin (e a : ℕ) :
    (d/A₀)^a * (A₀^e * bin e a) =
    ∑ t ∈ Finset.range (e+1), bin t a * d^t * bin e t := by
  by_cases h : a ≤ e
  · have eq : (d/A₀)^a * (A₀^e * bin e a) = d^a * bin e a * A₀^(e-a) := by
      rw [div_pow,show A₀^e = A₀^a * A₀^(e-a) by rw [← pow_add,Nat.add_sub_of_le h]]
      have := a_ne
      field_simp
    have first : ∑ t ∈ Finset.range a, bin t a * d^t * bin e t = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      simp [bin,Nat.choose_eq_zero_of_lt (Finset.mem_range.mp ht)]
    rw [eq,show e+1=a+(e-a+1) by omega,Finset.sum_range_add,first,zero_add]
    rw [show A₀^(e-a) = (d+1)^(e-a) by rw [d,sub_add_cancel],add_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have b : bin e (a+j)*bin (a+j) a = bin e a * bin (e-a) j := by
      unfold bin
      exact_mod_cast (by simpa only [Nat.add_sub_cancel_left] using
        (Nat.choose_mul (n:=e) (s:=a) (k:=a+j) (by omega)) :
        e.choose (a+j)*(a+j).choose a = e.choose a*(e-a).choose j)
    rw [one_pow,mul_one,pow_add]
    unfold bin at *
    linear_combination -(d^a * d^j) * b
  · have a' : e < a := by omega
    rw [bin,Nat.choose_eq_zero_of_lt a',Nat.cast_zero,mul_zero,mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro t ht
    have := Finset.mem_range.mp ht
    simp [bin,Nat.choose_eq_zero_of_lt (by omega : t<a)]

def factor (K h a : ℕ) := shift K 0 (h-a) * (d/A₀)^a

theorem total_identity (K e h : ℕ) :
    ∑ a ∈ Finset.range (h+1), factor K h a * (A₀^e * bin e a) = totalTerm K e h := by
  simp only [factor,mul_assoc (shift K 0 _),expand_bin,Finset.mul_sum]
  rw [Finset.sum_comm,totalTerm]
  apply Finset.sum_congr rfl
  intro t _
  rw [term,← shift_vand,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring


theorem factor_bound (he : e ≤ 15*K) (hk : 0 < K) (hh : h ≤ K)
    (a : ℕ) :
    ‖factor K h a * (A₀^e * bin e a)‖ ≤ 4^K * M K * (1/2:ℝ)^a := by
  rw [factor,norm_mul,norm_mul,norm_pow,norm_div,norm_mul,norm_pow,unit_a,one_pow,
    div_one,one_mul]
  have := M_pos K
  calc
    _ ≤ (4:ℝ)^K * ‖d‖^a * (M K * 16^a) := by
      gcongr
      · exact shift_bound hk (by omega)
      · exact bin_bound he _
    _ = 4^K * M K * v^a := by rw [v,mul_pow]; ring
    _ ≤ _ := by
      have := v_pos
      gcongr
      linarith [v_up]

theorem total_bound (he : e ≤ 15*K) (hk : 0 < K) (hh : h ≤ K) :
    ‖totalTerm K e h‖ ≤ 2 * 4^K * M K := by
  rw [← total_identity]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (s:=Finset.range (h+1)) (fun u _ =>
    factor_bound he hk hh u)).trans ?_
  rw [← Finset.mul_sum]
  have := M_pos K
  exact (mul_le_mul_of_nonneg_left (half_geom (h+1)) (by positivity)).trans_eq (by ring)

theorem error_scale {t : ℝ} (ht : t * 4^(13*K) ≤ 1) (hh : h ≤ K) :
    t * 4^K ≤ v^(K+h) := by
  have hv := v_pos
  have hv' : v ≤ 1 := by linarith [v_up]
  calc
    _ ≤ v^(2*K) := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < 4^(12*K) by positivity)
      rw [mul_assoc,← pow_add,show K+12*K=13*K by omega,
        show 12*K=6*(2*K) by omega,pow_mul _ 6,← mul_pow,mul_comm v]
      exact ht.trans (one_le_pow₀ v_low)
    _ ≤ _ := pow_le_pow_of_le_one hv.le hv' (by omega)

def tailSize (K h : ℕ) : ℝ := 4 * M K * U K * v^(K+h)

theorem combined_bound {n j : ℕ} {c : GaussianInt} (sc : (J^n*c).im = -1)
    (he : e ≤ 15*K) (hk : 7 ≤ K) (hn : 14*K ≤ n) (hh : h ≤ K) (hj : j < 1900) :
    ‖twist n c ^ j * totalTerm K e h - firstTerm K e h‖ ≤ tailSize K h := by
  rw [show twist n c ^ j * totalTerm K e h - firstTerm K e h =
    (twist n c ^ j - 1) * totalTerm K e h + (totalTerm K e h - firstTerm K e h) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have e1 := error_scale (tiny sc hk hn hj) hh
  have hM := M_pos K
  have hU := U_ge K
  have hv := v_pos
  have e2 : ‖twist n c ^ j - 1‖ * ‖totalTerm K e h‖ ≤ 2 * M K * U K * v^(K+h) := by
    calc
      _ ≤ ‖twist n c ^ j - 1‖ * (2 * 4^K * M K) :=
        mul_le_mul_of_nonneg_left (total_bound he (by omega) hh) (norm_nonneg _)
      _ = 2 * M K * (‖twist n c ^ j - 1‖ * 4^K) := by ring
      _ ≤ 2 * M K * v^(K+h) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hU) (by positivity)
  unfold tailSize
  exact (add_le_add e2 (tail_bound he hh)).trans_eq (by ring)

end
end OMA.A274721.Near


namespace OMA.A274721.Near
noncomputable section
open OMA.A274721.Interpolation Polynomial

variable {K n : ℕ}

def poly (x : Fin K → ℂ) : ℂ[X] :=
  ∑ h, C (x h / (h.val.factorial:ℂ)) * descPochhammer ℂ h.val

theorem poly_deg (x : Fin K → ℂ) (hk : 0 < K) : (poly x).natDegree < K := by
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt hk (by decide : 0 < 1))
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  rw [descPochhammer_natDegree]
  omega

theorem poly_eval (x : Fin K → ℂ) (e : ℕ) :
    (poly x).eval (e:ℂ) = ∑ h, bin e h.val * x h := by
  rw [poly,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,bin]
  have f : (i.val.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i.val
  field_simp

theorem poly_inj (x : Fin K → ℂ) (z : poly x = 0) : x = 0 := by
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have h := poly_eval x j.val
    rw [z,eval_zero,Finset.sum_eq_single j] at h
    · simpa [bin] using h.symm
    · intro i _ e
      rcases lt_or_gt_of_ne e with r|r
      · rw [ih i r,Pi.zero_apply,mul_zero]
      · simp [bin,Nat.choose_eq_zero_of_lt (show j.val < i.val from r)]
    · simp

abbrev Lines (K : ℕ) := Fin 1900 × Fin (K/920+1)
abbrev Steps (K : ℕ) := Fin 1900 × Fin (K/920)

def start (n j : ℕ) := (n*j+1820)/1821
def arg (n : ℕ) (r : Lines K) := start n r.1.val + r.2.val
def base (s : Steps K) : Lines K := (s.1,s.2.castSucc)
def nextLine (s : Steps K) : Lines K := (s.1,s.2.succ)
def remExp (n : ℕ) (r : Lines K) := 1821 * arg n r - n*r.1.val

theorem arg_step (s : Steps K) (n : ℕ) : arg n (nextLine s) = arg n (base s) + 1 := by
  simp [arg,nextLine,base,add_assoc]

theorem arg_bounds (n : ℕ) (r : Lines K) (hk : 100000 ≤ K) :
    n*r.1.val ≤ 1821*arg n r ∧ 1821*arg n r ≤ n*r.1.val+2*K := by
  unfold arg start
  omega

theorem arg_upper (r : Lines K) (hk : 100000 ≤ K) (hn : n/14 = K) : arg n r ≤ 15*K := by
  have a := (arg_bounds n r hk).2
  have b := Nat.mul_le_mul_left n (show r.1.val ≤ 1900 by omega)
  omega

theorem arg_mono (hk : 100000 ≤ K) (hn : 14*K ≤ n) {r s : Lines K}
    (h : r.1 < s.1) : arg n r < arg n s := by
  have a := (arg_bounds n r hk).2
  have b := (arg_bounds n s hk).1
  have q := Nat.mul_le_mul_left n (show r.1.val+1 ≤ s.1.val from h)
  rw [Nat.mul_add,Nat.mul_one] at q
  omega

theorem arg_inj (hk : 100000 ≤ K) (hn : 14*K ≤ n) :
    Function.Injective (arg (K:=K) n) := by
  intro r s he
  have a : r.1 = s.1 := by
    rcases lt_trichotomy r.1 s.1 with h|h|h
    · exact False.elim ((arg_mono hk hn h).ne he)
    · exact h
    · exact False.elim ((arg_mono hk hn h).ne he.symm)
  unfold arg at he
  rw [a] at he
  exact Prod.ext a (Fin.ext (Nat.add_left_cancel he))

theorem nodes_inj (hk : 100000 ≤ K) (hn : 14*K ≤ n) :
    Function.Injective (fun s : Steps K => (arg n (base s) : ℂ)) := by
  intro r s h
  change (arg n (base r):ℂ) = arg n (base s) at h
  have p := arg_inj hk hn (show arg n (base r) = arg n (base s) by exact_mod_cast h)
  have hh := congrArg Prod.fst p
  have hh2 := congrArg (fun t : Lines K => t.2.val) p
  exact Prod.ext hh (Fin.ext hh2)

theorem many_steps (hk : 100000 ≤ K) : 2*K < Fintype.card (Steps K) := by
  simp only [Steps,Fintype.card_prod,Fintype.card_fin]
  omega


def osc (n : ℕ) (c : GaussianInt) (r : Lines K) : ℂ := A₀^arg n r * twist n c ^ r.1.val

theorem osc_step (n : ℕ) (c : GaussianInt) (s : Steps K) :
    osc n c (nextLine s) = A₀ * osc n c (base s) := by
  rw [osc,osc,arg_step,pow_succ',mul_assoc]
  rfl

theorem osc_ne {c : GaussianInt} (sc : (J^n*c).im = -1) (r : Lines K) :
    osc n c r ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ a_ne) (pow_ne_zero _ (twist_ne n (norm_short sc)))

def cross (F G : ℂ[X]) : ℂ[X] :=
  taylor 1 F * G - C A₀ * (F * taylor 1 G)

theorem cross_zero {F G : ℂ[X]} (eq : cross F G = 0) : F = 0 ∨ G = 0 := by
  rw [cross,sub_eq_zero] at eq
  have e := congrArg leadingCoeff eq
  simp only [leadingCoeff_mul,leadingCoeff_taylor,leadingCoeff_C] at e
  by_contra! h
  have hm : F.leadingCoeff * G.leadingCoeff ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr h.1) (leadingCoeff_ne_zero.mpr h.2)
  exact a_one (mul_right_cancel₀ hm (e.symm.trans (one_mul _).symm))

theorem cross_degree {F G : ℂ[X]} (hf : F.natDegree < K) (hg : G.natDegree < K) :
    (cross F G).natDegree ≤ 2*K := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply natDegree_mul_le.trans
    rw [natDegree_taylor]; omega
  · apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le.trans
    rw [natDegree_taylor]; omega

theorem no_relation {F G : ℂ[X]} {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : 100000 ≤ K) (hn : 14*K ≤ n) (hf : F.natDegree < K) (hg : G.natDegree < K)
    (rel : ∀ r : Lines K, F.eval (arg n r : ℂ) + osc n c r * G.eval (arg n r : ℂ) = 0) :
    F = 0 ∧ G = 0 := by
  have z : cross F G = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj hk hn) _
      ((cross_degree hf hg).trans_lt (many_steps hk))
    intro s
    rw [cross,eval_sub,eval_mul,eval_mul,eval_mul,eval_C,taylor_eval,taylor_eval]
    have e := rel (nextLine s)
    rw [osc_step,arg_step,Nat.cast_succ] at e
    linear_combination (G.eval (arg n (base s):ℂ)) * e -
      (A₀ * G.eval ((arg n (base s):ℂ)+1)) * rel (base s)
  rcases cross_zero z with f|g
  · refine ⟨f,eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj hk hn) ?_
      (by have := many_steps hk; omega)⟩
    intro s
    simpa only [f,eval_zero,zero_add,mul_eq_zero,osc_ne sc,false_or] using rel (base s)
  · refine ⟨eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (nodes_inj hk hn) ?_
      (by have := many_steps hk; omega),g⟩
    intro s
    simpa only [g,eval_zero,mul_zero,add_zero] using rel (base s)


def den (K : ℕ) (c : GaussianInt) := (star J)^(2*K) * c^1900

def numerator (n : ℕ) (c : GaussianInt) (r : Lines K) :=
  J^remExp n r * (star J)^(2*K-remExp n r) * (star c)^r.1.val * c^(1900-r.1.val)

theorem num_id {c : GaussianInt} (sc : (J^n*c).im = -1) (hk : 100000 ≤ K) (r : Lines K) :
    ι (numerator n c r) = ι (den K c) * osc n c r := by
  obtain ⟨lo,up⟩ := arg_bounds n r hk
  have hr : remExp n r ≤ 2*K := by unfold remExp; omega
  have he : 1821 * arg n r = remExp n r + n*r.1.val := by unfold remExp; omega
  have ha := alpha_ne
  have hb := pibar_ne
  have hc := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (norm_short sc)
  simp only [numerator,den,osc,twist,A₀,← pow_mul α 1821,he,map_mul,map_pow,
    pow_add α,pow_mul α n,div_pow,mul_pow (ι c)]
  have eq : ι (star J)^(2*K) = ι (star J)^(2*K-remExp n r) * ι (star J)^(remExp n r) := by
    rw [← pow_add,Nat.sub_add_cancel hr]
  have eq' : ι c^1900 = ι c^(1900-r.1.val) * ι c^r.1.val := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [eq,eq']
  field_simp
  rw [α,div_pow]
  field_simp

def integral (n K : ℕ) (c : GaussianInt) : Matrix (Lines K) (Col K) GaussianInt :=
  Matrix.of fun r i => match i with
    | .inl h => ((arg n r).choose h.val : GaussianInt)
    | .inr h => numerator n c r * ((arg n r).choose h.val : GaussianInt)

def grid (n K : ℕ) (c : GaussianInt) : Matrix (Lines K) (Col K) ℂ :=
  Matrix.of fun r i => match i with
    | .inl h => bin (arg n r) h.val
    | .inr h => osc n c r * bin (arg n r) h.val

def scaleCol (c : GaussianInt) : Col K → ℂ := Sum.elim (fun _ => 1) (fun _ => ι (den K c))

theorem integral_scale {c : GaussianInt} (sc : (J^n*c).im = -1) (hk : 100000 ≤ K)
    (r : Lines K) (i : Col K) :
    ι (integral n K c r i) = scaleCol c i * grid n K c r i := by
  cases i <;> simp [integral,grid,scaleCol,bin,map_natCast,num_id sc hk,mul_assoc]

theorem grid_inj {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : 100000 ≤ K) (hn : 14*K ≤ n)
    (x : Col K → ℂ) (hx : (grid n K c).mulVec x = 0) : x = 0 := by
  let a : Fin K → ℂ := fun i => x (.inl i)
  let b : Fin K → ℂ := fun i => x (.inr i)
  have rel : ∀ r : Lines K, (poly a).eval (arg n r : ℂ) +
      osc n c r * (poly b).eval (arg n r : ℂ) = 0 := by
    intro r
    rw [poly_eval,poly_eval,Finset.mul_sum]
    have e := congrFun hx r
    simpa only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,grid,
      Matrix.of_apply,mul_assoc,Pi.zero_apply] using e
  obtain ⟨ha,hb⟩ := no_relation sc hk hn (poly_deg a (by omega)) (poly_deg b (by omega)) rel
  funext j
  cases j with
  | inl i => exact congrFun (poly_inj a ha) i
  | inr i => exact congrFun (poly_inj b hb) i


theorem scale_ne {c : GaussianInt} (sc : (J^n*c).im = -1) (i : Col K) :
    scaleCol c i ≠ 0 := by
  cases i with
  | inl => exact one_ne_zero
  | inr =>
    change ι (den K _) ≠ 0
    rw [den,map_mul,map_pow,map_pow]
    exact mul_ne_zero (pow_ne_zero _ pibar_ne)
      (pow_ne_zero _ ((map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr
        (norm_short sc)))

theorem integral_inj {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : 100000 ≤ K) (hn : 14*K ≤ n)
    (x : Col K → ℂ) (hx : ((integral n K c).map ι).mulVec x = 0) :
    x = 0 := by
  have a := grid_inj sc hk hn (fun i => scaleCol c i * x i) (by
    funext r
    have e := congrFun hx r
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,integral_scale sc hk] at e
    simp only [Matrix.mulVec,dotProduct]
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro i _
    ring)
  funext i
  exact (mul_eq_zero.mp (congrFun a i)).resolve_left (scale_ne sc i)

theorem den_abs (K : ℕ) (c : GaussianInt) :
    ‖ι (den K c)‖ = 17^K * mag c ^ 1900 := by
  rw [den,map_mul,map_pow,map_pow,norm_mul,norm_pow,norm_pow,length_star,pow_mul,norm_pi]
  rfl

theorem lower_grid {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hk : 100000 ≤ K) (hn : 14*K ≤ n) :
    ∃ f : Col K ↪ Lines K, 1 ≤ (17^K * mag c ^ 1900)^K *
      ‖((grid n K c).submatrix f id).det‖ := by
  obtain ⟨f,hf⟩ := minor_exists _ (integral_inj sc hk hn)
  refine ⟨f, (mag_lb hf).trans_eq ?_⟩
  have u : ι.mapMatrix ((integral n K c).submatrix f id) =
      Matrix.of (fun i j : Col K =>
        scaleCol c j * ((grid n K c).submatrix f id) i j) := by
    ext i j : 1
    exact integral_scale sc hk _ _
  change ‖ι _‖ = _
  rw [RingHom.map_det,u,Matrix.det_mul_row,Fintype.prod_sum_type]
  simp only [scaleCol,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,norm_mul,norm_pow]
  rw [den_abs]

end
end OMA.A274721.Near


namespace OMA.A274721.Near
noncomputable section
open OMA.A274721.Interpolation
variable {K n : ℕ}

def upper (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun a h => if a.val ≤ h.val then factor K h.val a.val else 0

def lower (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun t h => -(shift K t.val h.val * d^t.val)

def trMat (K : ℕ) : Matrix (Col K) (Col K) ℂ :=
  Matrix.fromBlocks 1 (lower K) 0 (upper K)

theorem det_trMat (K : ℕ) : ‖(trMat K).det‖ = ∏ h : Fin K, ‖d‖^h.val := by
  have ht : (upper K).IsUpperTriangular := by
    intro i j hij
    change j.val < i.val at hij
    exact if_neg (not_le_of_gt hij)
  rw [trMat,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,
    Matrix.det_of_isUpperTriangular ht,norm_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [upper,factor,shift_zero,unit_a]

theorem upper_act (K e : ℕ) (h : Fin K) (z : ℂ) :
    ∑ a : Fin K, (A₀^e * z * bin e a.val) * upper K a h =
      z * totalTerm K e h.val := by
  let g (a : ℕ) := if a ≤ h.val then factor K h.val a * (A₀^e * bin e a) else 0
  have e1 : ∑ a ∈ Finset.range K, g a = totalTerm K e h.val := by
    rw [← total_identity]
    have e2 : ∑ a ∈ Finset.range (h.val+1), g a = ∑ a ∈ Finset.range K, g a := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro a _ ha
      simp only [Finset.mem_range] at ha
      exact if_neg (by omega)
    rw [← e2]
    apply Finset.sum_congr rfl
    intro a ha
    exact if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
  rw [← e1,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [upper,Matrix.of_apply,g]
  split <;> ring

theorem lower_act (K e : ℕ) (h : Fin K) :
    ∑ t : Fin K, bin e t.val * lower K t h = -firstTerm K e h.val := by
  rw [firstTerm,← Fin.sum_univ_eq_sum_range,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [lower,Matrix.of_apply,term]
  ring

def sub (n : ℕ) (c : GaussianInt) (f : Col K ↪ Lines K) :=
  (grid n K c).submatrix f id

theorem left_col (n : ℕ) (c : GaussianInt) (f : Col K ↪ Lines K) (i : Col K)
    (h : Fin K) : (sub n c f * trMat K) i (.inl h) = bin (arg n (f i)) h.val := by
  simp [Matrix.mul_apply,Fintype.sum_sum_type,trMat,Matrix.one_apply,sub,grid]

theorem right_col (n : ℕ) (c : GaussianInt) (f : Col K ↪ Lines K) (i : Col K)
    (h : Fin K) : (sub n c f * trMat K) i (.inr h) =
      twist n c ^ (f i).1.val * totalTerm K (arg n (f i)) h.val -
        firstTerm K (arg n (f i)) h.val := by
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,trMat,
    Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₂,sub,Matrix.submatrix_apply,id_eq,
    grid,Matrix.of_apply,osc,lower_act,upper_act]
  ring


theorem det_estimate {I : Type} [Fintype I] [DecidableEq I] (B : Matrix I I ℂ)
    (W : I → ℝ) (hb : ∀ i j, ‖B i j‖ ≤ W j) :
    ‖B.det‖ ≤ (Fintype.card I).factorial * ∏ j, W j := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm I, ∏ j, W j := by
      apply Finset.sum_le_sum
      intro σ _
      have es : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
      rw [norm_mul,es,one_mul,norm_prod]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hb (σ i) i)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,nsmul_eq_mul]

def widths (K : ℕ) : Col K → ℝ :=
  Sum.elim (fun i => M K * 16^i.val) (fun i => tailSize K i.val)

theorem width_bound {c : GaussianInt} (sc : (J^n*c).im = -1) (hk : 100000 ≤ K) (hn : n/14 = K)
    (f : Col K ↪ Lines K) (i j : Col K) : ‖(sub n c f * trMat K) i j‖ ≤ widths K j := by
  have he := arg_upper (f i) hk hn
  cases j with
  | inl h => rw [left_col]; exact bin_bound he h.val
  | inr h =>
    rw [right_col]
    exact combined_bound sc he (by omega) (by omega) (by omega) (f i).1.isLt

def coeffBase : ℝ := (5/2)^2 * (101/100) * (16*16/44000)

theorem width_product (K : ℕ) :
    ∏ j : Col K, widths K j ≤ (4*coeffBase^K)^K * ‖(trMat K).det‖ := by
  let S := ∑ h : Fin K, h.val
  have e : S*2 = K*(K-1) := by
    unfold S
    rw [Fin.sum_univ_eq_sum_range (fun j => j),Finset.sum_range_id_mul_two]
  have v1 : ∏ h : Fin K, (16:ℝ)^(h.val*2) ≤ (16^K)^K := by
    rw [Finset.prod_pow_eq_pow_sum,← Finset.sum_mul,← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    change S*2 ≤ _
    rw [e]
    exact Nat.mul_le_mul_left _ (by omega)
  have vb : M K * M K * U K * v^K * 16^K ≤ coeffBase^K := by
    rw [M,U,← mul_pow,← mul_pow,← mul_pow,← mul_pow]
    have := v_pos
    apply pow_le_pow_left₀ (by positivity)
    unfold v coeffBase
    linarith [return_est.2]
  rw [det_trMat,Fintype.prod_sum_type,← Finset.prod_mul_distrib]
  let T := 4 * (M K * M K * U K * v^K)
  have id1 (h : Fin K) : widths K (.inl h) * widths K (.inr h) =
      T * 16^(h.val*2) * ‖d‖^h.val := by
    change M K * 16^h.val * tailSize K h.val = _
    rw [tailSize,pow_add,pow_mul]
    unfold T
    rw [show v^h.val = 16^h.val * ‖d‖^h.val from mul_pow _ _ _]
    ring
  simp only [id1,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ht : 0 ≤ T := by have := M_pos K; have := U_ge K; have := v_pos; unfold T; positivity
  apply (mul_le_mul_of_nonneg_left v1 (pow_nonneg ht K)).trans
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [show T * 16^K = 4 * (M K * M K * U K * v^K * 16^K) by unfold T; ring]
  gcongr


theorem upper_grid {c : GaussianInt} (sc : (J^n*c).im = -1) (hk : 100000 ≤ K)
    (hn : n/14 = K) (f : Col K ↪ Lines K) :
    ‖(sub n c f).det‖ ≤ ((2*K).factorial:ℝ) * (4*coeffBase^K)^K := by
  have h := det_estimate _ _ (width_bound sc hk hn f)
  rw [Matrix.det_mul,norm_mul,show Fintype.card (Col K) = 2*K by simp [Col,two_mul]] at h
  have pos : 0 < ‖(trMat K).det‖ := by
    rw [det_trMat]
    apply Finset.prod_pos
    exact fun i _ => pow_pos (norm_pos_iff.mpr d_ne) _
  apply (mul_le_mul_iff_left₀ pos).mp
  rw [mul_assoc _ _ ‖(trMat K).det‖]
  exact h.trans (mul_le_mul_of_nonneg_left (width_product K) (by positivity))

theorem factor_est (hk : 200 ≤ K) : 16 * (K:ℝ)^2 ≤ (11/10:ℝ)^K := by
  induction K, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ (11/10:ℝ),Nat.cast_succ]
    have a : (200:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (by positivity : (0:ℝ) ≤ k)]

theorem total_est {z : ℝ} (hk : 100000 ≤ K) (hz : 0 ≤ z) (hc : z ≤ (6/5:ℝ)^K) :
    (17^K * z)^K * (((2*K).factorial:ℝ) * (4*coeffBase^K)^K) < 1 := by
  have e : ((2*K).factorial:ℝ) ≤ ((2*(K:ℝ))^2)^K := by
    rw [← pow_mul]
    exact_mod_cast Nat.factorial_le_pow (2*K)
  have hp : 0 < coeffBase := by unfold coeffBase; positivity
  have a : 0 < K := by omega
  calc
    _ ≤ (17^K * (6/5:ℝ)^K)^K * (((2*(K:ℝ))^2)^K * (4*coeffBase^K)^K) := by gcongr
    _ = (16 * (K:ℝ)^2 * (17*(6/5)*coeffBase)^K)^K := by
      rw [← mul_pow,← mul_pow,← mul_pow]
      congr 1
      simp only [mul_pow]
      ring
    _ ≤ ((11/10:ℝ)^K * (17*(6/5)*coeffBase)^K)^K := by
      have h := factor_est (show 200 ≤ K by omega)
      gcongr
    _ < 1 := by
      rw [← mul_pow,← pow_mul]
      exact pow_lt_one₀ (by positivity) (by unfold coeffBase; norm_num)
        (Nat.mul_ne_zero a.ne' a.ne')

theorem exponential {c : GaussianInt} (sc : (J^n*c).im = -1) (hn : 105000000 < n) :
    (6/5:ℝ)^(n/14) < mag c ^ 1900 := by
  let K := n/14
  have hk : 100000 ≤ K := by unfold K; omega
  obtain ⟨f,hf⟩ := lower_grid sc hk (by unfold K; omega)
  have b := upper_grid sc hk rfl f
  by_contra! hc
  have hm : 0 ≤ mag c := norm_nonneg _
  have e := total_est hk (pow_nonneg hm 1900) hc
  exact e.not_ge (hf.trans (mul_le_mul_of_nonneg_left b (by positivity)))

end
end OMA.A274721.Near


