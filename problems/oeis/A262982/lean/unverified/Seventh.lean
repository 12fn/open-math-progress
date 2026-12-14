import Sixth
open OMA.S_oeis_a262982 Finset
namespace Sun262982.Periods
open Products Frequencies Averages Variance Residues
open scoped ComplexConjugate
variable {N q : ℕ} [NeZero N] [NeZero q]

lemma translate (f : ℕ → ℂ) (d n : ℕ) :
    (∑ j ∈ range n, f (d+j)) + ∑ j ∈ range d, f j =
    (∑ j ∈ range d, f (n+j)) + ∑ j ∈ range n, f j := by
  rw [add_comm,← sum_range_add,add_comm _ (∑ j ∈ range n, f j),← sum_range_add,add_comm d n]

lemma period_sum {f : ℕ → ℂ} {n : ℕ} (hf : ∀ j, f (n+j) = f j) (d : ℕ) :
    ∑ j ∈ range n, f (d+j) = ∑ j ∈ range n, f j := by
  have h := translate f d n
  simp_rw [hf] at h
  exact add_right_cancel (h.trans (add_comm ..))

lemma repeat_sum {f : ℕ → ℂ} {n : ℕ} (hf : ∀ j, f (n+j) = f j) (d : ℕ) :
    ∑ j ∈ range (d*n), f j = (d:ℂ)*∑ j ∈ range n, f j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul,sum_range_add,period_sum hf,ih,Nat.cast_succ,add_mul,one_mul]

noncomputable def average (n : ℕ) (f : ℕ → ℂ) := (∑ i ∈ range n, f i)/(n:ℂ)

noncomputable def G4 (a : ZMod q) := average q fun j => phase a (j^4)
noncomputable def G2 (a : ZMod q) := average (2*q) fun j => phase a (tri j)

lemma is_periodic (a : ZMod q) {x y : ℕ} (h : x ≡ y [MOD q]) :
    phase a x = phase a y := by rw [phase,phase,(ZMod.natCast_eq_natCast_iff ..).mpr h]

lemma four_period (a : ZMod q) (j : ℕ) : phase a ((q+j)^4) = phase a (j^4) :=
  is_periodic a (Nat.ModEq.pow 4 (by simp [Nat.ModEq]))

lemma tri_add (i j : ℕ) : tri (i+j) = tri i+tri j+i*j := by
  nlinarith only [tri_twice i,tri_twice j,tri_twice (i+j)]

lemma tri_period (a : ZMod q) (j : ℕ) : phase a (tri (2*q+j)) = phase a (tri j) := by
  apply is_periodic
  rw [tri_add,show tri (2*q) = q*(2*q+1) by nlinarith only [tri_twice (2*q)],
    mul_assoc, mul_comm 2 (q*j)]
  simp [Nat.ModEq,mul_assoc]


lemma phase_one {a : ZMod q} (ha : IsUnit a) (h : ℕ) :
    phase a h = 1 ↔ q ∣ h := by
  rw [phase, ← (ZMod.stdAddChar (N := q)).map_zero_eq_one,ZMod.injective_stdAddChar.eq_iff]
  rw [← ZMod.natCast_eq_zero_iff]
  exact ⟨fun he => ha.mul_right_cancel (by rw [zero_mul,he]),fun he => by rw [he,zero_mul]⟩

lemma triangular_corr (a : ZMod q) (h : ℕ) :
    ∑ z ∈ range (2*q), phase a (tri (h+z)) * conj (phase a (tri z)) =
    phase a (tri h) * ∑ z ∈ range (2*q), phase a h ^ z := by
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [tri_add,phase_add,phase_add,phase_mul,
    show ∀ w u v : ℂ, w*u*v*conj u = w*v*(u*conj u) from fun _ _ _ => by ring,
    Complex.mul_conj',phase_norm]
  simp

lemma triangular_zero {a : ZMod q} (ha : IsUnit a) (h : ℕ) (hh : ¬q ∣ h) :
    ∑ z ∈ range (2*q), phase a (tri (h+z)) * conj (phase a (tri z)) = 0 := by
  rw [triangular_corr]
  apply mul_eq_zero_of_right
  apply (mul_eq_zero.mp (show (∑ z ∈ range (2*q), phase a h ^ z) * (phase a h-1) = 0 by
    rw [geom_sum_mul,← phase_mul,(phase_one ha _).mpr (dvd_mul_of_dvd_right (dvd_mul_left ..) _),
      sub_self])).resolve_right (sub_ne_zero.mpr (mt (phase_one ha h).mp hh))

lemma triangular_energy (a : ZMod q) :
    ((‖∑ j ∈ range (2*q), phase a (tri j)‖^2:ℝ):ℂ) =
    ∑ h ∈ range (2*q), ∑ z ∈ range (2*q), phase a (tri (h+z))*conj (phase a (tri z)) := by
  rw [Complex.ofReal_pow,← Complex.mul_conj',map_sum,mul_sum,sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← sum_mul,← period_sum (f := fun z => phase a (tri z)) (tri_period a) z]
  simp_rw [add_comm z]

lemma triangular_bound {a : ZMod q} (ha : IsUnit a) :
    q*‖G2 a‖^2 ≤ 1 := by
  let f (h : ℕ) := ∑ z ∈ range (2*q), phase a (tri (h+z))*conj (phase a (tri z))
  have hc : ({h ∈ range (2*q) | q ∣ h} : Finset ℕ) ⊆ {0,q} := by
    intro h hh
    obtain ⟨hh,⟨j,rfl⟩⟩ := mem_filter.mp hh
    have : j < 2 := Nat.lt_of_mul_lt_mul_left (by rw [mul_comm q 2];exact mem_range.mp hh)
    interval_cases j <;> simp
  have hn : ‖∑ h ∈ range (2*q), f h‖ ≤ 4*(q:ℝ) := by
    rw [← sum_subset (filter_subset (fun h => q ∣ h) _) (by
      intro i hi hi'
      exact triangular_zero ha i fun h => hi' (mem_filter.mpr ⟨hi,h⟩))]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _h ∈ {h ∈ range (2*q) | q ∣ h}, (2:ℝ)*q := by
        refine sum_le_sum fun h _ => (norm_sum_le _ _).trans ?_
        simp [phase_norm]
      _ ≤ ∑ _h ∈ ({0,q} : Finset ℕ), (2:ℝ)*q :=
        sum_le_sum_of_subset_of_nonneg hc (fun _ _ _ => by positivity)
      _ = _ := by rw [sum_pair (NeZero.ne q).symm];ring
  change ‖∑ h ∈ range (2*q), ∑ z ∈ range (2*q), _‖ ≤ _ at hn
  rw [← triangular_energy a, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hn
  rw [G2,average,norm_div,Complex.norm_natCast,div_pow,← mul_div_assoc,
    div_le_iff₀ (by have := NeZero.pos q; positivity)]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg q : (0:ℝ) ≤ q)]


lemma avg_bound {n : ℕ} {f : ℕ → ℂ} (hf : ∀ j, ‖f j‖ ≤ 1) :
    ‖average n f‖ ≤ 1 := by
  rcases n.eq_zero_or_pos with rfl | h
  · simp [average]
  rw [average,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  apply (norm_sum_le _ _).trans
  simpa using sum_le_sum (s := range n) (fun i _ => hf i)

lemma quartic_period (a : ZMod q) {t : ℕ} (hd : q ∣ t) :
    quartic t a = (t:ℂ)*G4 a := by
  have hp (j : ℕ) : phase a ((t+j)^4) = phase a (j^4) := by
    apply is_periodic
    apply Nat.ModEq.pow
    simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_right j
  rw [quartic,wave,xs,sum_Ico_eq_sum_range,show 2*t-t=t by omega]
  simp_rw [hp]
  obtain ⟨r,rfl⟩ := hd
  rw [mul_comm q r,repeat_sum (f := fun j => phase a (j^4)) (four_period a),G4,average]
  push_cast
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  field_simp

lemma large_multiple {a : ZMod q} (ha : IsUnit a) {H : ℕ} (hh : 0 < H) (hhq : 24*H^7 < q) :
    ∃ t, 64*H^4 ≤ t ∧ q ∣ t ∧ ¬ Near a t H := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image (Icc 1 (24*H^7)) (fun i => ‖phase a i-1‖)
    (nonempty_Icc.mpr (by have := Nat.one_le_pow 7 H hh;omega))
  have hi' : 0 < ‖phase a i-1‖ := by
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    intro h
    have := Nat.le_of_dvd (mem_Icc.mp hi).1 ((phase_one ha i).mp h)
    have := (mem_Icc.mp hi).2
    omega
  obtain ⟨r,hr⟩ := exists_nat_gt (216*(H:ℝ)^15/‖phase a i-1‖)
  let t := q*(r+64*H^4)
  have ht : r+64*H^4 ≤ t := Nat.le_mul_of_pos_left _ (NeZero.pos _)
  refine ⟨t,by omega,dvd_mul_right ..,?_⟩
  rintro ⟨m,hm,he⟩
  have h' : (r:ℝ) ≤ (t:ℝ)^4 := by
    exact_mod_cast (le_trans (show r ≤ t by omega) (Nat.le_self_pow (by decide : 4 ≠ 0) _))
  exact (not_lt_of_ge (le_trans (mul_le_mul h' (hmin m hm) (norm_nonneg _) (by positivity)) he))
    ((div_lt_iff₀ hi').mp hr)

lemma small_denominator {a : ZMod q} (ha : IsUnit a) {H : ℕ} (hh : 0 < H)
    (hhq : 24*H^7 < q) : (H:ℝ)*‖G4 a‖^8 ≤ 1024 := by
  obtain ⟨t,ht,hd,hn⟩ := large_multiple ha hh hhq
  have h := weyl_bound a hh ht hn
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  rw [quartic_period a hd,norm_mul,Complex.norm_natCast,mul_pow,mul_comm ((t:ℝ)^8),
    ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (by positivity)

def scale : ℕ := 24*2^7*1024^7

theorem complete_fourth {a : ZMod q} (ha : IsUnit a) :
    (q:ℝ)*‖G4 a‖^56 ≤ scale := by
  have hq := NeZero.pos q
  obtain ⟨H,_,h₁,h₂⟩ := floor_aux (fun i => 24*i^7) (by decide)
    (fun i => Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (Nat.lt_succ_self i)
      (by decide)) (by decide)) (q-1) q (by
        have := Nat.le_self_pow (by decide : 7 ≠ 0) q;omega)
  by_cases hh : H = 0
  · have hl : q ≤ 24 := by subst H;norm_num at h₂;omega
    have hq' : (q:ℝ) ≤ 24 := by exact_mod_cast hl
    have h : ‖G4 a‖ ≤ 1 := avg_bound fun _ => (phase_norm ..).le
    have h' : ‖G4 a‖^56 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
    exact (mul_le_mul hq' h' (by positivity) (by norm_num)).trans (by norm_num [scale])
  have hh' : 0 < H := by omega
  have hs := small_denominator ha hh' (by omega)
  have hq' : (q:ℝ) ≤ 24*(2*(H:ℝ))^7 := by
    exact_mod_cast (show q ≤ 24*(2*H)^7 from (show q ≤ 24*(H+1)^7 by omega).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  calc
    _ ≤ 24*(2*(H:ℝ))^7*‖G4 a‖^56 := by gcongr
    _ = 24*2^7*((H:ℝ)*‖G4 a‖^8)^7 := by ring
    _ ≤ 24*2^7*(1024:ℝ)^7 := by gcongr
    _ = _ := by norm_num [scale]

#print axioms complete_fourth
