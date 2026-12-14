import Seventh
open OMA.S_oeis_a262982 Finset
namespace Sun262982.Blocks
open Products Frequencies Averages Variance Residues Periods
open scoped ComplexConjugate
variable {N q : ℕ} [NeZero N] [NeZero q]

lemma norm_sum_unit {α : Type} {f : α → ℂ} (s : Finset α) (h : ∀ i, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ #s :=
  (norm_sum_le _ _).trans (by simpa using sum_le_sum (s := s) (fun i _ => h i))

lemma shift (f : ℕ → ℂ) (hf : ∀ j, ‖f j‖ ≤ 1) (d n : ℕ) :
    ‖(∑ j ∈ range n, f j) - ∑ j ∈ range n, f (d+j)‖ ≤ 2*d := by
  have he : (∑ j ∈ range n, f j) - ∑ j ∈ range n, f (d+j) =
      (∑ j ∈ range d, f j) - ∑ j ∈ range d, f (n+j) := by
    have hh := translate f d n
    linear_combination -1 * hh
  rw [he]
  apply (norm_sub_le ..).trans
  have h := norm_sum_unit (range d) hf
  have h' := norm_sum_unit (f := fun j => f (n+j)) (range d) (fun j => hf _)
  rw [card_range] at h h'
  linarith

lemma shift_slow (f g : ℕ → ℂ) (hf : ∀ j, ‖f j‖ = 1) (hg : ∀ j, ‖g j‖ = 1)
    (d n : ℕ) {E : ℝ} (hn : 0 < n)
    (he : ∀ j < n, (n:ℝ)*‖g (d+j)-g j‖ ≤ E) :
    ‖(∑ j ∈ range n, f j*g j) - ∑ j ∈ range n, f (d+j)*g j‖ ≤ 2*d+E := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ j ∈ range n, f (d+j)*g (d+j)) _).trans ?_
  apply add_le_add (shift (fun i => f i*g i) (by simp [hf,hg]) d n)
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ range n, E/n := by
      apply sum_le_sum
      intro i hi
      rw [← mul_sub,norm_mul,hf,one_mul,le_div_iff₀ (by positivity),mul_comm]
      exact he i (mem_range.mp hi)
    _ = E := by simp;field_simp

lemma blocks (f g : ℕ → ℂ) (hf : ∀ j, ‖f j‖ = 1) (hg : ∀ j, ‖g j‖ = 1)
    {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (hp : ∀ i, f (d+i) = f i)
    {E : ℝ} (he : ∀ h < d, ∀ j < n, (n:ℝ)*‖g (h+j)-g j‖ ≤ E) :
    ‖(∑ j ∈ range n, f j*g j) - average d f * ∑ j ∈ range n, g j‖ ≤ 2*d+E := by
  let F := ∑ j ∈ range n, f j*g j
  have ha : (d:ℂ)*(F - average d f * ∑ j ∈ range n, g j) =
      ∑ h ∈ range d, (F - ∑ j ∈ range n, f (h+j)*g j) := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_comm,mul_sub,← mul_assoc,
      average,mul_div_cancel₀ _ (by exact_mod_cast hd.ne' : (d:ℂ) ≠ 0),mul_sum]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ·
      rw [← sum_mul,← period_sum hp j]; simp_rw [add_comm j]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by positivity)
  rw [← Complex.norm_natCast,← norm_mul,ha,Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ?_
  conv_rhs => rw [← nsmul_eq_mul,← card_range d,← sum_const,card_range]
  exact sum_le_sum fun h hh => (shift_slow f g hf hg h n hn (he h (mem_range.mp hh))).trans
    (by have := mem_range.mp hh;gcongr)


lemma phase_step (k : ZMod N) {x y : ℕ} (h : x ≤ y) :
    ‖phase k y-phase k x‖ ≤ ((y-x:ℕ):ℝ)*‖phase k 1-1‖ := by
  have he : phase k y-phase k x = (phase k 1^(y-x)-1)*phase k x := by
    rw [← phase_mul,one_mul,sub_mul,one_mul,← phase_add,Nat.sub_add_cancel h]
  rw [he,norm_mul,phase_norm,mul_one]
  exact telescoping (phase_norm ..) _

lemma phase_error (k : ZMod N) {n t x y A : ℕ} {R : ℝ}
    (h : x ≤ y) (hxy : n*(y-x) ≤ A*t^4)
    (hk : (t:ℝ)^4*‖phase k 1-1‖ ≤ R) :
    (n:ℝ)*‖phase k y-phase k x‖ ≤ A*R := by
  calc
    _ ≤ (n:ℝ)*(((y-x:ℕ):ℝ)*‖phase k 1-1‖) :=
      mul_le_mul_of_nonneg_left (phase_step k h) (by positivity)
    _ ≤ A*t^4*‖phase k 1-1‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hxy) (norm_nonneg _)
    _ ≤ _ := by rw [mul_assoc];gcongr

lemma wave_blocks (hd : q ∣ N) (a : ZMod q) (b : ZMod N) (p : ℕ → ℕ)
    {T n : ℕ} (hT : 0 < T) (hn : 0 < n) (l : ℕ)
    (hp : ∀ i, phase a (p (T+i)) = phase a (p i)) {E : ℝ}
    (he : ∀ h < T, ∀ j < n, (n:ℝ)*‖phase b (p (l+(h+j)))-phase b (p (l+j))‖ ≤ E) :
    ‖wave (Ico l (l+n)) p (centre N a+b) -
       average T (fun i => phase a (p i))*wave (Ico l (l+n)) p b‖ ≤ 2*T+E := by
  have hh := blocks (fun i => phase a (p (l+i))) (fun i => phase b (p (l+i)))
    (fun _ => phase_norm ..) (fun _ => phase_norm ..) hT hn
    (fun i => by rw [add_left_comm,hp]) he
  simp only [wave,sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,phase_freq,centre_phase hd]
  simpa only [average,period_sum (f := fun i => phase a (p i)) hp l] using hh

lemma quartic_blocks (hd : q ∣ N) (a : ZMod q) (b : ZMod N) {t : ℕ}
    (hqt : q ≤ t) {R : ℝ} (hb : (t:ℝ)^4*‖phase b 1-1‖ ≤ R) :
    ‖quartic t (centre N a+b)-G4 a*quartic t b‖ ≤ 2*q+↑(256*q:ℕ)*R := by
  have ht := (NeZero.pos q).trans_le hqt
  rw [quartic,quartic,xs, two_mul]
  apply wave_blocks hd a b (·^4) (NeZero.pos _) ht t (four_period a)
  intro h hh i hi
  apply phase_error _ (Nat.pow_le_pow_left (by omega) _) _ hb
  have hv := fourth_steps (d := t+i) (u := t+(h+i)) (t := 2*t) (by omega) (by omega)
  rw [show t+(h+i)-(t+i) = h by omega] at hv
  have hh' := Nat.mul_le_mul_left (32*(2*t)^3) hh.le
  have hl : (t+(h+i))^4-(t+i)^4 ≤ 32*(2*t)^3*q := by omega
  exact (Nat.mul_le_mul_left t hl).trans (le_of_eq (by ring))


lemma triangular_blocks (hd : q ∣ N) (a : ZMod q) (b : ZMod N) {t : ℕ}
    (hqt : q ≤ t) {R : ℝ} (hb : (t:ℝ)^4*‖phase b 1-1‖ ≤ R) :
    ‖triSum t (centre N a+b)-G2 a*triSum t b‖ ≤ 2*↑(2*q:ℕ)+↑(6*q:ℕ)*R := by
  have ht := (NeZero.pos q).trans_le hqt
  have hI : Icc 1 (t^2) = Ico 1 (1+t^2) := by ext; simp; omega
  rw [triSum,triSum,hI]
  apply wave_blocks hd a b tri (by have := NeZero.pos q;positivity) (by positivity) 1 (tri_period a)
  intro h hh i hi
  rw [← add_assoc,add_comm 1 h,add_assoc,tri_add]
  apply phase_error _ (by omega) _ hb
  have hu : tri h ≤ h*t^2*2 := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) t
    have hw := Nat.mul_le_mul_left h (by omega : h+1 ≤ 4*t^2)
    nlinarith only [hw,tri_twice h]
  have hv := Nat.mul_le_mul_left h (show 1+i ≤ t^2 by omega)
  have hl : tri h + tri (1+i) + h*(1+i) - tri (1+i) ≤ 3*h*t^2 := by rw [mul_assoc];omega
  apply (Nat.mul_le_mul_left (t^2) hl).trans
  nlinarith only [Nat.mul_le_mul_right (t^4) hh.le]

lemma wave_norm {α : Type} (A : Finset α) (f : α → ℕ) (k : ZMod N) :
    ‖wave A f k‖ ≤ #A := norm_sum_unit _ fun _ => (phase_norm ..).le

lemma quartic_norm (t : ℕ) (k : ZMod N) : ‖quartic t k‖ ≤ t := by
  simpa only [quartic,xs_card] using wave_norm (xs t) (·^4) k

lemma tri_norm (t : ℕ) (k : ZMod N) : ‖triSum t k‖ ≤ (t:ℝ)^2 := by
  apply (wave_norm ..).trans
  rw [← Nat.cast_pow,Nat.cast_le,Nat.card_Icc];omega

lemma prime_norm (t : ℕ) (k : ZMod N) : ‖primeSum t k‖ ≤ (t:ℝ)^2 := by
  apply (wave_norm ..).trans
  rw [← Nat.cast_pow,Nat.cast_le]
  apply le_trans (b := #(Icc 1 (t^2))) _ (by simp)
  apply card_le_card
  intro p hp
  obtain ⟨hp,hp'⟩ := Nat.mem_primesLE.mp hp
  exact mem_Icc.mpr ⟨hp'.pos,hp⟩

#print axioms triangular_blocks
