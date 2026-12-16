import Eighth
open OMA.S_oeis_a262982 Finset
namespace Sun262982.Spread
open Products Frequencies Averages Variance Residues Periods Blocks
open scoped ComplexConjugate
variable {N q : ℕ} [NeZero N] [NeZero q]

def delta (x : ℕ) := (x+1)^4-x^4
def slab (x : ℕ) := Ico (x^4) ((x+1)^4)

noncomputable def part (x : ℕ) (k : ZMod N) := wave (slab x) id k / (delta x:ℂ)
noncomputable def smooth (t : ℕ) (k : ZMod N) := ∑ x ∈ xs t, part x k

lemma delta_formula (x : ℕ) : delta x = 4*x^3+6*x^2+4*x+1 := by
  unfold delta
  exact Nat.sub_eq_of_eq_add (by ring)

lemma delta_pos (x : ℕ) : 0 < delta x := by rw [delta_formula];omega

lemma delta_lower (x : ℕ) : x^3 ≤ delta x := by rw [delta_formula];omega

lemma delta_mono : Monotone delta := by
  intro x y h
  rw [delta_formula,delta_formula]
  gcongr

lemma slab_size (x : ℕ) : #(slab x) = delta x := Nat.card_Ico ..

lemma part_norm (x : ℕ) (k : ZMod N) : ‖part x k‖ ≤ 1 := by
  have := delta_pos x
  rw [part,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul,← slab_size]
  exact wave_norm ..

lemma smooth_norm (t : ℕ) (k : ZMod N) : ‖smooth t k‖ ≤ t := by
  simpa only [smooth,xs_card] using norm_sum_unit (xs t) (fun i => part_norm i k)

lemma smooth_error {t : ℕ} (k : ZMod N) {R : ℝ} (ht : 0 < t)
    (hk : (t:ℝ)^4*‖phase k 1-1‖ ≤ R) : ‖quartic t k - smooth t k‖ ≤ 32*R := by
  have he (x : ℕ) (hx : x ∈ xs t) :
      ‖phase k (x^4)-part x k‖ ≤ 32*R/(t:ℝ) := by
    have hdx := delta_pos x
    have heq : phase k (x^4)-part x k =
        (∑ j ∈ slab x, (phase k (x^4)-phase k j))/(delta x:ℂ) := by
      rw [part,wave,sum_sub_distrib,sum_const,slab_size,nsmul_eq_mul,sub_div,
        mul_div_cancel_left₀ _ (by exact_mod_cast hdx.ne' : (delta x:ℂ) ≠ 0)]
      rfl
    rw [heq,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ slab x, 32*R/(t:ℝ) := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
        have hu := fourth_steps (show x ≤ x+1 by omega)
          (show x+1 ≤ 2*t from (mem_Ico.mp hx).2)
        rw [Nat.add_sub_cancel_left,mul_one] at hu
        have hu' : t*(j-x^4) ≤ 32*t^4 := (Nat.mul_le_mul_left t
          (show j-x^4 ≤ 32*t^3 by omega)).trans (le_of_eq (by ring))
        rw [norm_sub_rev,le_div_iff₀ (by positivity),mul_comm]
        simpa only [Nat.cast_ofNat] using phase_error k hj hu' hk
      _ = _ := by rw [sum_const,nsmul_eq_mul,slab_size,mul_comm]
  rw [quartic,wave,smooth,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum he).trans
  rw [sum_const,nsmul_eq_mul,xs_card,mul_div_cancel₀ _ (by positivity)]


lemma disjoint_slabs {x y i : ℕ} (hx : i ∈ slab x) (hy : i ∈ slab y) : x = y := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hx
  obtain ⟨h₃,h₄⟩ := mem_Ico.mp hy
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim ((h₂.trans_le (Nat.pow_le_pow_left (show x+1 ≤ y from h) 4)).not_ge h₃)
  · exact h
  · exact False.elim ((h₄.trans_le (Nat.pow_le_pow_left (show y+1 ≤ x from h) 4)).not_ge h₁)

omit [NeZero N] in
lemma slab_N {t x : ℕ} (hN : 18*t^4 < N) (hx : x ∈ xs t) :
    ∀ i ∈ slab x, i < N := by
  intro i hi
  have h := Nat.pow_le_pow_left (show x+1 ≤ 2*t from (mem_Ico.mp hx).2) 4
  have := (mem_Ico.mp hi).2
  nlinarith

lemma part_disjoint {t x y : ℕ} (hN : 18*t^4 < N) (hx : x ∈ xs t)
    (hy : y ∈ xs t) (he : y ≠ x) :
    ∑ k : ZMod N, part x k * conj (part y k) = 0 := by
  simp only [part,map_div₀,div_mul_div_comm,← sum_div]
  rw [wave_inner _ _ id id (slab_N hN hx) (slab_N hN hy)]
  have hh : {p ∈ slab x ×ˢ slab y | id p.1 = id p.2} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨i,j⟩ h
    obtain ⟨h,hj⟩ := mem_filter.mp h
    change i = j at hj
    subst j
    exact he (disjoint_slabs (mem_product.mp h).2 (mem_product.mp h).1)
  rw [hh];simp

lemma smooth_inner {t : ℕ} (hN : 18*t^4 < N) :
    ∑ k : ZMod N, ‖smooth t k‖^2 = ∑ x ∈ xs t, ∑ k : ZMod N, ‖part x k‖^2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj',smooth,map_sum,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm,sum_eq_single_of_mem x hx]
  exact fun y hy he => part_disjoint hN hx hy he

lemma smooth_energy {t : ℕ} (hN : 18*t^4 < N) (ht : 0 < t) :
    (t:ℝ)^2*∑ k : ZMod N, ‖smooth t k‖^2 ≤ N := by
  rw [smooth_inner hN,mul_sum]
  calc
    _ ≤ ∑ _x ∈ xs t, (N:ℝ)/t := by
      apply sum_le_sum
      intro x hx
      simp only [part,norm_div,Complex.norm_natCast,div_pow,← sum_div]
      rw [target_energy (slab_N hN hx),slab_size]
      have hd : (t:ℝ)^3 ≤ delta x := by
        exact_mod_cast (Nat.pow_le_pow_left (mem_Ico.mp hx).1 3).trans (delta_lower x)
      have := delta_pos x
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    _ = _ := by rw [sum_const,nsmul_eq_mul,xs_card,mul_div_cancel₀ _ (by positivity)]


lemma endpoints (k : ZMod N) (x : ℕ) : part x k*(phase k 1-1) =
    (phase k ((x+1)^4)-phase k (x^4))/(delta x:ℂ) := by
  rw [part,div_mul_eq_mul_div,wave,sum_mul]
  simp only [id_eq,mul_sub,mul_one,← phase_add]
  rw [slab,sum_Ico_eq_sub,sum_range_sub,sum_range_sub]
  · ring
  exact Nat.pow_le_pow_left (Nat.le_succ _) _

lemma variation {t u : ℕ} (hu : t ≤ u) (k : ZMod N) :
    ‖(∑ x ∈ Ico t u, part x k*(phase k 1-1)) - phase k (u^4)/(delta u:ℂ)‖ ≤
      2/(delta t:ℝ) - 1/(delta u:ℝ) := by
  induction u,hu using Nat.le_induction with
  | base =>
    simp [phase_norm,div_eq_mul_inv]
    linarith
  | succ u hu ih =>
    let r := phase k ((u+1)^4)
    have he : ‖r/(delta u:ℂ) - r/(delta (u+1):ℂ)‖ =
        1/(delta u:ℝ) - 1/(delta (u+1):ℝ) := by
      have hi := delta_pos u
      have h := one_div_le_one_div_of_le (Nat.cast_pos.mpr hi : 0 < (delta u:ℝ))
        (Nat.cast_le.mpr (delta_mono (Nat.le_succ u)))
      rw [show r/(delta u:ℂ) - r/(delta (u+1):ℂ) =
          r*((1/(delta u:ℝ)-1/(delta (u+1):ℝ):ℝ):ℂ) by push_cast;ring,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr h),phase_norm,one_mul]
    rw [sum_Ico_succ_top hu,endpoints]
    have hf := norm_add_le ((∑ x ∈ Ico t u, part x k*(phase k 1-1)) - phase k (u^4)/(delta u:ℂ))
      (r/(delta u:ℂ) - r/(delta (u+1):ℂ))
    rw [he] at hf
    apply le_trans _ (hf.trans (by linarith : _ ≤ 2/(delta t:ℝ) - 1/(delta (u+1):ℝ)))
    apply le_of_eq
    congr 1
    unfold r
    ring

lemma smooth_derivative (t : ℕ) (k : ZMod N) :
    (t:ℝ)^3*‖smooth t k*(phase k 1-1)‖ ≤ 2 := by
  have h := variation (show t ≤ 2*t by omega) k
  have h' := norm_sub_le_norm_sub_add_norm_sub
    ((∑ x ∈ Ico t (2*t), part x k*(phase k 1-1))) (phase k ((2*t)^4)/(delta (2*t):ℂ)) 0
  rw [sub_zero,sub_zero,norm_div,Complex.norm_natCast,phase_norm] at h'
  rw [smooth,xs,sum_mul]
  have ht := delta_pos t
  refine (mul_le_mul_of_nonneg_right (show (t:ℝ)^3 ≤ delta t by exact_mod_cast delta_lower t)
    (norm_nonneg _)).trans ?_
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  linarith


lemma shift_est {s : ℕ} (hs : s < N) (t : ℕ) :
    (t:ℝ)^6*∑ k : ZMod N, ‖smooth t k*(phase k s-1)‖^2 ≤ 4*N*s := by
  have he (k : ZMod N) : phase k s-1 = (phase k 1-1)*wave (range s) id k := by
    rw [wave]
    have he (i : ℕ) : phase k (id i) = phase k 1^i := by rw [← phase_mul,one_mul]; rfl
    simp_rw [he]
    rw [mul_comm,geom_sum_mul,← phase_mul,one_mul]
  have hi : ∀ j ∈ range s, j < N := fun _ h => (mem_range.mp h).trans hs
  rw [mul_sum]
  calc
    _ ≤ ∑ k : ZMod N, 4*‖wave (range s) id k‖^2 := by
      refine sum_le_sum fun k _ => ?_
      rw [he,← mul_assoc,norm_mul,mul_pow,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have h := pow_le_pow_left₀ (by positivity) (smooth_derivative t k) 2
      rw [mul_pow,← pow_mul] at h
      norm_num at h
      simpa only [norm_mul] using h
    _ = _ := by rw [← mul_sum,target_energy hi,card_range,mul_assoc]

lemma small_kernel {t L w : ℕ} (hw : L*w < N) :
    (t:ℝ)^6 * ∑ b : ZMod N, ‖smooth t b*kernel w L b‖^2 ≤ 4*N*(L:ℝ)^2*(L*w:ℝ) := by
  have h (k : ZMod N) : ‖smooth t k * kernel w L k‖^2 ≤
      L * ∑ j ∈ Icc 1 L, ‖smooth t k*(phase k (j*w)-1)‖^2 := by
    rw [kernel,mul_sum]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    simpa using sum_mul_sq_le_sq_mul_sq (R := ℝ) (Icc 1 L) 1
      (fun j => ‖smooth t k*(phase k (j*w)-1)‖)
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun k _ => h k)) (by positivity)).trans
  rw [← mul_sum,sum_comm,mul_left_comm]
  conv_lhs => rhs;rw [mul_sum]
  calc
    _ ≤ (L:ℝ)*∑ _j ∈ Icc 1 L, 4*N*((L*w:ℕ):ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro i hi
      have hh := Nat.mul_le_mul_right w (mem_Icc.mp hi).2
      exact (shift_est (hh.trans_lt hw) t).trans (by gcongr)
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc];simp;ring

lemma centre_kernel (hd : q ∣ N) (a : ZMod q) (b : ZMod N) {w : ℕ}
    (hw : q ∣ w) (L : ℕ) : kernel w L (centre N a+b) = kernel w L b := by
  apply sum_congr rfl
  intro j _
  have he : phase a (j*w) = 1 := by
    rw [phase,(ZMod.natCast_eq_zero_iff ..).mpr (dvd_mul_of_dvd_right hw j),
      zero_mul,AddChar.map_zero_eq_one]
  rw [phase_freq,centre_phase hd,he,one_mul]

#print axioms small_kernel
