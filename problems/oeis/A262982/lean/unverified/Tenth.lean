import Ninth
open OMA.S_oeis_a262982 Finset
namespace Sun262982.Major
open Products Frequencies Averages Variance Residues Periods Blocks Spread
open scoped ComplexConjugate
variable {N q : ℕ} [NeZero N] [NeZero q]

lemma div_exists (j : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ q : ℕ, 0 < j → (#q.divisors:ℝ)^j ≤ c*q := by
  refine ⟨↑((j^j)^(2^j):ℕ), by positivity, fun q hj => ?_⟩
  exact_mod_cast divisor_power q j hj

noncomputable def rc (j : ℕ) : ℝ := (div_exists j).choose
noncomputable def root (q : ℕ) : ℝ := (q:ℝ)^((1:ℝ)/56)
noncomputable def den (q : ℕ) : ℝ := q*root q
noncomputable def C : ℝ := 1+rc 168*(scale:ℝ)^2

lemma rc_nonneg (j : ℕ) : 0 ≤ rc j := (div_exists j).choose_spec.1
lemma C_nonneg : 0 ≤ C := by unfold C; have := rc_nonneg 168; positivity

lemma root_pos (q : ℕ) (hq : 0 < q) : 0 < root q := by unfold root; positivity
lemma den_pos (q : ℕ) (hq : 0 < q) : 0 < den q := mul_pos (Nat.cast_pos.mpr hq) (root_pos q hq)

lemma root_pow (q : ℕ) : (root q)^56 = q := by
  rw [root,← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma div_cast (q j : ℕ) (hj : 0 < j) : (#q.divisors:ℝ)^j ≤ rc j*q := by
  exact (div_exists j).choose_spec.2 q hj

lemma absorb {x D : ℝ} (hx : 0 ≤ x) (_hD : 0 ≤ D)
    (hd : D^168 ≤ rc 168*q) (hh : q*x^56 ≤ scale) :
    root q*D^3*x^2 ≤ C := by
  have hq := NeZero.pos q
  have hc := rc_nonneg 168
  have h₁ : (root q*D^3*x^2)^56 ≤ rc 168*(scale:ℝ)^2 := by
    rw [mul_pow,mul_pow,root_pow,← pow_mul,← pow_mul]
    calc
      _ ≤ (q:ℝ)*(rc 168*q)*x^(2*56) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity)
      _ = rc 168*(q*x^56)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) hc
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  by_contra! h
  have h' := pow_le_pow_right₀ (hC.trans h.le) (by decide : (1:ℕ) ≤ 56)
  rw [pow_one] at h'
  unfold C at h
  linarith

lemma complete {a : ZMod q} (ha : IsUnit a) :
    den q * (#q.divisors:ℝ)^3 * (‖G4 a‖^2*‖G2 a‖^2) ≤ C := by
  have h := absorb (q := q) (norm_nonneg _) (by positivity)
    (div_cast q 168 (by decide)) (complete_fourth ha)
  rw [den]
  calc
    _ = (root q * (#q.divisors:ℝ)^3 * ‖G4 a‖^2)*(q*‖G2 a‖^2) := by ring
    _ ≤ C*1 := mul_le_mul h (triangular_bound ha) (by positivity) C_nonneg
    _ = _ := mul_one _


noncomputable def units (q : ℕ) [NeZero q] : Finset (ZMod q) := by
  classical
  exact univ.filter IsUnit

lemma units_mem {a : ZMod q} : a ∈ units q ↔ IsUnit a := by
  classical
  simp [units]

noncomputable def localTerm (t : ℕ) (a : ZMod q) (b : ZMod N) :=
  G4 a * G2 a * primeSum t (centre N a+b)

theorem local_bound (hd : q ∣ N) (b : ZMod N) {t : ℕ} (ht : 1 < t) (hqt : q ≤ t) :
    den q*(Real.log t)^2 * ∑ a ∈ units q, ‖localTerm t a b‖^2 ≤
      173400*C*(t:ℝ)^4 := by
  have hq := NeZero.pos q
  have hδ : 0 < #q.divisors := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hq.ne'⟩⟩
  have hc := C_nonneg
  apply le_of_mul_le_mul_right _ (show 0 < (#q.divisors:ℝ)^3 by positivity)
  rw [mul_sum,sum_mul]
  calc
    _ ≤ ∑ a ∈ units q, C*‖primeSum t (centre N a+b)‖^2*(Real.log t)^2 := by
      refine sum_le_sum fun a ha => ?_
      have hh := complete (units_mem.mp ha)
      simp only [localTerm,norm_mul,mul_pow]
      convert! mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh (sq_nonneg ‖primeSum t (centre N a+b)‖))
        (sq_nonneg (Real.log t)) using 1
      ring
    _ ≤ ∑ a : ZMod q, C*‖primeSum t (centre N a+b)‖^2*(Real.log t)^2 :=
      sum_le_univ_sum_of_nonneg (fun _ => by positivity)
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum,mul_assoc]
      convert! mul_le_mul_of_nonneg_left (primes_on_arcs hd b ht hqt) hc using 1
      ring

noncomputable def model (t w L : ℕ) (a : ZMod q) (b : ZMod N) :=
  localTerm t a b * smooth t b * triSum t b * conj (kernel w L (centre N a+b))

lemma combine_error {u v r s : ℂ} {A B X Y : ℝ} (ha : ‖u-r‖ ≤ A)
    (hb : ‖v-s‖ ≤ B) (hx : ‖r‖ ≤ X) (hy : ‖v‖ ≤ Y) :
    ‖u*v-r*s‖ ≤ A*Y+X*B := by
  rw [show u*v-r*s = (u-r)*v+r*(v-s) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  have := (norm_nonneg _).trans ha
  have := (norm_nonneg _).trans hx
  exact add_le_add (mul_le_mul ha hy (norm_nonneg _) (by assumption))
    (mul_le_mul hx hb (norm_nonneg _) (by assumption))


lemma model_error {t : ℕ} (w L : ℕ) (hd : q ∣ N) (a : ZMod q) (b : ZMod N)
    (hqt : q ≤ t) {R : ℝ} (hr : 1 ≤ R) (hb : (t:ℝ)^4*‖phase b 1-1‖ ≤ R) :
    ‖coeff t w L (centre N a+b)-model t w L a b‖ ≤ 600*q*R*(t:ℝ)^4*L := by
  let k := centre N a+b
  have hq := NeZero.pos q
  have ht := hq.trans_le hqt
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hG : ‖G4 a‖ ≤ 1 := avg_bound fun _ => (phase_norm ..).le
  have h₁ : ‖quartic t k - G4 a*smooth t b‖ ≤ 290*q*R := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (G4 a*quartic t b) _).trans
    rw [← mul_sub,norm_mul]
    have h := quartic_blocks hd a b hqt hb
    push_cast at h
    have he := mul_le_mul hG (smooth_error b ht hb) (norm_nonneg _) zero_le_one
    unfold k
    nlinarith only [he,h,mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg q : (0:ℝ) ≤ q),
      mul_le_mul_of_nonneg_right hq' (show 0 ≤ R by linarith)]
  have h₂ : ‖triSum t k - G2 a*triSum t b‖ ≤ 10*q*R := by
    have h := triangular_blocks hd a b hqt hb
    push_cast at h
    unfold k
    nlinarith only [h,mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  have h₃ : ‖G4 a*smooth t b‖ ≤ (t:ℝ) := by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul hG (smooth_norm t b) (norm_nonneg _) zero_le_one
  have hh := combine_error h₁ h₂ h₃ (tri_norm t k)
  have h₄ : ‖quartic t k * triSum t k - (G4 a*smooth t b)*(G2 a*triSum t b)‖ ≤
      300*q*R*(t:ℝ)^2 := by
    refine hh.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left (show (t:ℝ) ≤ (t:ℝ)^2 by nlinarith)
      (show 0 ≤ (q:ℝ)*R by positivity)]
  rw [coeff,binary_split,model,localTerm]
  change ‖quartic t k * (primeSum t k * triSum t k) * conj (kernel w L k) -
      G4 a * G2 a * primeSum t k * smooth t b * triSum t b * conj (kernel w L k)‖ ≤ _
  rw [show quartic t k * (primeSum t k * triSum t k) * conj (kernel w L k) -
      G4 a * G2 a * primeSum t k * smooth t b * triSum t b * conj (kernel w L k) =
      (quartic t k*triSum t k-(G4 a*smooth t b)*(G2 a*triSum t b))*primeSum t k*
        conj (kernel w L k) by ring,norm_mul,norm_mul,Complex.norm_conj]
  convert! mul_le_mul (mul_le_mul h₄ (prime_norm t k) (norm_nonneg _) (by positivity))
    (kernel_norm w L k) (norm_nonneg _) (by positivity) using 1
  ring


noncomputable def fluctuation (t w L q : ℕ) (b : ZMod N) : ℝ :=
  if q ∣ w then ‖smooth t b * kernel w L b‖^2 else ‖smooth t b‖^2 * (2*L:ℝ)^2

lemma fluctuation_nn (t w L q : ℕ) (b : ZMod N) : 0 ≤ fluctuation t w L q b := by
  unfold fluctuation
  split <;> positivity

lemma fluctuation_le (hd : q ∣ N) (t w L : ℕ) (b : ZMod N) (a : ZMod q) :
    ‖model t w L a b‖^2 ≤ ‖localTerm t a b‖^2*(t:ℝ)^4*fluctuation t w L q b := by
  have h : ‖smooth t b‖^2 * ‖kernel w L (centre N a+b)‖^2 ≤ fluctuation t w L q b := by
    rw [fluctuation]
    split
    · rename_i hw
      rw [centre_kernel hd a b hw,norm_mul,mul_pow]
    · gcongr;exact kernel_norm ..
  rw [model,norm_mul,norm_mul,norm_mul,Complex.norm_conj,mul_pow,mul_pow,mul_pow]
  have h' := pow_le_pow_left₀ (norm_nonneg _) (tri_norm t b) 2
  rw [← pow_mul] at h'
  convert! mul_le_mul (mul_le_mul_of_nonneg_left h' (sq_nonneg ‖localTerm t a b‖)) h
    (by positivity) (by positivity) using 1
  ring

lemma fluctuation_energy {t w L : ℕ} (hN : 18*t^4 < N) (ht : 0 < t)
    (hw : L*w < t^4) {q : ℕ} {η : ℝ} (_hη : 0 ≤ η)
    (h : (q ∣ w ∧ (L:ℝ)*w ≤ η*t^4) ∨ 1 ≤ η) :
    (t:ℝ)^2 * ∑ b : ZMod N, fluctuation t w L q b ≤ 4*N*(L:ℝ)^2*η := by
  by_cases hd : q ∣ w
  · simp only [fluctuation,if_pos hd]
    have hl : (L:ℝ)*w ≤ η*t^4 := by
      rcases h with h|h
      · exact h.2
      · exact le_trans (show (L:ℝ)*w ≤ (t:ℝ)^4 by exact_mod_cast hw.le)
          (le_mul_of_one_le_left (by positivity) h)
    apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ)^4 by positivity)
    rw [← mul_assoc,← pow_add]
    have h' := small_kernel (N := N) (t := t) (show L*w < N by omega)
    apply h'.trans
    convert! mul_le_mul_of_nonneg_left hl
      (show (0:ℝ) ≤ 4*N*(L:ℝ)^2 by positivity) using 1;ring
  · have h₁ : 1 ≤ η := h.resolve_left fun hh => hd hh.1
    simp only [fluctuation,if_neg hd,← sum_mul]
    rw [← mul_assoc]
    convert! mul_le_mul (smooth_energy hN ht)
      (show (2*(L:ℝ))^2 ≤ (2*(L:ℝ))^2*η from le_mul_of_one_le_right (by positivity) h₁)
      (by positivity) (by positivity) using 1
    ring


lemma model_at_offset {t : ℕ} (ht : 1 < t) (w L : ℕ) (hd : q ∣ N)
    (hqt : q ≤ t) (b : ZMod N) :
    den q*(Real.log t)^2 * ∑ a ∈ units q, ‖model t w L a b‖^2 ≤
      173400*C*(t:ℝ)^8*fluctuation t w L q b := by
  have hd' := den_pos q (NeZero.pos q)
  have hf := fluctuation_nn t w L q b
  apply (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := units q) (fun a _ => fluctuation_le hd t w L b a)) (by positivity)).trans
  rw [← sum_mul,← sum_mul,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hf
  convert! mul_le_mul_of_nonneg_right (local_bound hd b ht hqt) (show 0 ≤ (t:ℝ)^4 by positivity)
    using 1
  ring

noncomputable def baseMass (N t L : ℕ) : ℝ := N*(t:ℝ)^6*L^2
lemma baseMass_nn (N t L : ℕ) : 0 ≤ baseMass N t L := by unfold baseMass;positivity

theorem model_total {t w L : ℕ} (hN : 18*t^4 < N) (ht : 1 < t)
    (hw : L*w < t^4) (hd : q ∣ N) (hqt : q ≤ t) {η : ℝ} (hη : 0 ≤ η)
    (h : (q ∣ w ∧ (L:ℝ)*w ≤ η*t^4) ∨ 1 ≤ η) :
    (Real.log t)^2 * (∑ b : ZMod N, ∑ a ∈ units q, ‖model t w L a b‖^2) ≤
      693600*C*baseMass N t L*(η/den q) := by
  have h₁ := sum_le_sum (s := univ) fun b _ => model_at_offset ht w L hd hqt b
  rw [← mul_sum,← mul_sum] at h₁
  rw [← mul_div_assoc,le_div_iff₀ (den_pos q (NeZero.pos q)),mul_comm,← mul_assoc]
  apply h₁.trans
  have := C_nonneg
  unfold baseMass
  convert! mul_le_mul_of_nonneg_left (fluctuation_energy hN (by omega) hw hη h)
    (show 0 ≤ 173400*C*(t:ℝ)^6 by positivity) using 1 <;> ring

#print axioms model_total
