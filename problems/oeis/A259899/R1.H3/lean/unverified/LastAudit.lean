import salvage

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation _root_.HeightSwitch.Uniform

lemma integral_multiple (s : ℝ) (L d g : ℕ) (gl : g ∣ L) (gd : g ∣ d) :
    let a := r s (L+d)+1
    let b := r s (L+2*d)
    let c := r s (L+3*d)+1
    ∃ z : ℤ, (g:ℝ)*z = d*(4*b-3*a-c) - 2*(L+d:ℝ)*(c-2*b+a) := by
  let i : ℤ := 1-first (L+d)
  let j : ℤ := -(first (L+2*d):ℤ)
  let k : ℤ := 1-first (L+3*d)
  obtain ⟨l,hl⟩ := gl
  obtain ⟨t,ht⟩ := gd
  refine ⟨(t:ℤ)*(4*j-3*i-k)-2*((l:ℤ)+t)*(k-2*j+i),?_⟩
  subst L d
  dsimp only [r,x,i,j,k]
  push_cast
  ring

lemma multiple_bound {L d g u a b c : ℝ}
    (hl : huge ≤ L) (hd : 0 ≤ d) (hg : 1 ≤ g) (hd' : 32*d ≤ g*L^2)
    (hu : L^2*u < 0.105) (hb : L^2*b < 0.105)
    (ha : 0 < a) (hc : 0 < c) (ht : 3*a+c ≤ u+3*b) :
    |d*(4*b-3*a-c) - 2*(L+d)*(c-2*b+a)| < g := by
  have hL : 32 ≤ L := (by norm_num [huge] : (32:ℝ) ≤ huge).trans hl
  have h₁ := mul_le_mul_of_nonneg_left ht (sq_nonneg L)
  have h₂ := mul_pos (show 0 < L^2 by have : 0 < L := (by linarith); positivity) ha
  have h₃ := mul_pos (show 0 < L^2 by have : 0 < L := (by linarith); positivity) hc
  have h₄ : |L^2*(4*b-3*a-c)| ≤ 8 := by
    rw [abs_le]; constructor <;> linarith only [hu,hb,h₁,h₂,h₃]
  have h₅ : |L^2*(c-2*b+a)| ≤ 4 := by
    rw [abs_le]; constructor <;> linarith only [hu,hb,h₁,h₂,h₃]
  apply lt_of_mul_lt_mul_left (a := L^2) _ (sq_nonneg _)
  rw [← abs_of_nonneg (sq_nonneg L),← abs_mul,abs_of_nonneg (sq_nonneg L),
    show L^2*(d*(4*b-3*a-c)-2*(L+d)*(c-2*b+a)) =
      d*(L^2*(4*b-3*a-c))-2*(L+d)*(L^2*(c-2*b+a)) by ring]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul,abs_mul (2*(L+d)),abs_of_nonneg hd,abs_of_nonneg (by linarith : 0 ≤ 2*(L+d))]
  have hh : 32*L ≤ g*L^2 := by
    have hf := mul_le_mul_of_nonneg_left hL (show 0 ≤ L by linarith)
    linarith only [hf,le_mul_of_one_le_left (sq_nonneg L) hg]
  linarith only [hd',hh,hL,mul_le_mul_of_nonneg_left h₄ hd,
    mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 2*(L+d) by linarith)]

theorem common_step (L d g : ℕ) (hg : 1 ≤ g) (gl : g ∣ L) (gd : g ∣ d) (hl : 3 ≤ L) (hd : 32*d ≤ g*L^2) :
    third L d ≤ 3 := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  by_contra! hh
  obtain ⟨he,ht⟩ := ordered hk hm hl (by omega : 4 ≤ third L d)
  obtain ⟨h₁,h₂⟩ := forward_order hk hm hl (by omega) he.le
  obtain ⟨hL,hD⟩ := size h₁ h₂
  have hu : (L:ℝ)^2 * r (K^2) (L+2*d) < 0.105 := by
    rcases le_total 0 (r (K^2) (L+2*d)) with h|h
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by gcongr; omega) h)
        (left_small hk hm (by omega : 3 ≤ L+2*d))
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h).trans_lt (by norm_num)
  have ha := multiple_bound hL (Nat.cast_nonneg (α := ℝ) d) (by exact_mod_cast hg : (1:ℝ) ≤ g) (by exact_mod_cast hd)
    (left_small hk hm hl) hu (right_positive hk hm (by omega : 3 ≤ L+d))
    (right_positive hk hm (by omega : 3 ≤ L+3*d)) ht
  obtain ⟨z,hz⟩ := integral_multiple (K^2) L d g gl gd
  rw [← hz] at ha
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) g)] at ha
  have hp : (0:ℝ) < g := by exact_mod_cast hg
  have ht' : |(z:ℝ)| < 1 := lt_of_mul_lt_mul_left (by rwa [mul_one]) hp.le
  have hb : |z| < 1 := by exact_mod_cast ht'
  rw [abs_lt] at hb
  have hf : z = 0 := by omega
  rw [hf,Int.cast_zero,mul_zero] at hz
  obtain ⟨c,hc⟩ := common hk hm
  have hx := (transport hk hm hl (by omega : L ≤ L+d) hc).2
  have hy := (transport hk hm hl (by omega : L ≤ L+2*d) hc).1
  have h₃ := (transport hk hm hl (by omega : L ≤ L+3*d) hc).2
  push_cast at hx hy h₃
  exact curved hL hD hc.1 hx hy h₃ hz.symm


theorem cubic {L t : ℕ} (hl : 3 ≤ L) (ht : 32*t ≤ L^2) : third L (t*L) ≤ 3 :=
  common_step L (t*L) L (by omega) dvd_rfl (dvd_mul_left L t) hl
    (by linarith only [Nat.mul_le_mul_left L ht])

end
end HeightSwitch.Four

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Filter
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma jump_multiple {L : ℕ} (hl : 3 ≤ L) (hc : (first L:ℝ) < x (K^2) L)
    (ha : Irrational (1/K^2)) (M : ℕ) :
    ∃ t : ℕ, M < t ∧ third L (t*L) = 4 := by
  let δ := x (K^2) L - first L
  have hd : 0 < δ := sub_pos.mpr hc
  have hu : δ ≤ 1 := by unfold δ; linarith only [(first_bounds hk hm hl).1]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (asymptotic_lower hk hm (show 0 < δ/64 by positivity))
  have hα := ha.natCast_mul (pow_ne_zero 2 (by omega : L ≠ 0))
  rw [Nat.cast_pow] at hα
  obtain ⟨t,ht,A,b,ha',hb'⟩ := joint hα (-21*δ/32) (6*δ/16) (N+M+1)
    (show 0 < δ/2048 by positivity)
  let a : ℤ := 2*A
  let d := t*L
  have hd' : N+M+1 ≤ d := ht.trans (Nat.le_mul_of_pos_right t (by omega))
  have h₁ : |2*L*d*(1/K^2)-a+21*δ/16| < δ/1024 := by
    rw [abs_lt] at ha'
    unfold d a
    push_cast
    rw [abs_lt]
    constructor <;> linarith only [ha']
  have h₂ : |(d:ℝ)^2*(1/K^2)-b-6*δ/16| < δ/1024 := by
    unfold d
    push_cast
    rw [abs_lt] at hb' ⊢
    constructor <;> linarith only [hb',hd]
  rw [abs_lt] at h₁ h₂
  have test (k : ℕ) (hh : N ≤ L+k*d) (z : ℤ)
      (hz : (z:ℝ)-1+δ/64 < δ+k*(2*L*d*(1/K^2)-a)+(k:ℝ)^2*((d:ℝ)^2*(1/K^2)-b) ∧
        δ+k*(2*L*d*(1/K^2)-a)+(k:ℝ)^2*((d:ℝ)^2*(1/K^2)-b) ≤ z) :
      (first (L+k*d):ℤ) = offset L a b k + z := by
    apply ceil_correct (hN _ hh) (first_bounds hk hm (by omega)).2
    rw [rem_eq]
    exact hz
  refine ⟨t,by omega,?_⟩
  have t₁ := test 1 (by omega) 1 (by push_cast; constructor <;> linarith only [h₁,h₂,hd,hu])
  have t₂ := test 2 (by omega) 0 (by push_cast; constructor <;> linarith only [h₁,h₂,hd,hu])
  have t₃ := test 3 (by omega) 1 (by push_cast; constructor <;> linarith only [h₁,h₂,hd,hu])
  rw [trip t₁ t₂ t₃]
  norm_num

lemma echo_multiple {L : ℕ} (hl : 3 ≤ L) (hc : (first L:ℝ) < x (K^2) L)
    (ha : ¬ Irrational (1/K^2)) (M : ℕ) :
    ∃ t : ℕ, M < t ∧ (∃ z : ℤ, (↑(t*L:ℕ):ℝ)*(1/K^2) = z) ∧ third L (t*L) = 1 := by
  let δ := x (K^2) L - first L
  have hd : 0 < δ := sub_pos.mpr hc
  have hu : δ ≤ 1 := by unfold δ; linarith only [(first_bounds hk hm hl).1]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (asymptotic_lower hk hm (half_pos hd))
  obtain ⟨q,hq⟩ := Classical.not_not.mp ha
  let t := (N+M+1)*q.den
  let d := t*L
  let z : ℤ := ↑(N+M+1)*q.num*L
  have ht : N+M+1 ≤ t := Nat.le_mul_of_pos_right _ q.den_pos
  have hd' : N+M+1 ≤ d := ht.trans (Nat.le_mul_of_pos_right t (by omega))
  have he : (d:ℝ)*(1/K^2) = z := by
    have h : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    rw [← hq,Rat.cast_def]
    unfold d z t
    push_cast
    field_simp
  have test (k : ℕ) (hh : N ≤ L+k*d) :
      (first (L+k*d):ℤ) = offset L (2*L*z) (d*z) k + 1 := by
    apply ceil_correct (hN _ hh) (first_bounds hk hm (by omega)).2
    rw [rem_eq]
    push_cast
    rw [mul_assoc (2*(L:ℝ)) d, pow_two (d:ℝ), mul_assoc (d:ℝ) d, he]
    simp only [sub_self,mul_zero,add_zero,zero_add]
    exact ⟨by change δ/2 < δ; linarith,hu⟩
  refine ⟨t,by omega,⟨z,he⟩,?_⟩
  rw [trip (test 1 (by omega)) (test 2 (by omega)) (test 3 (by omega))]
  norm_num

def Multiples : Prop := ∀ L t : ℕ, 10^2048 ≤ L → L^2 < 32*t →
  third L (t*L) ≠ 4 ∧ (third L (t*L) = 1 → ¬ Aligned (t*L))

omit hk hm in
theorem last_test : H3 ↔ Multiples := by
  obtain ⟨X,hx,hM,_⟩ := scale_exists
  constructor
  · intro h L t hl ht
    exact integer_obstruction.mp h L (t*L) hl
      (ht.trans_le (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))))
  · intro h
    rw [h3_first hx hM]
    intro L hl
    by_contra! he
    have hu : 10^2048 ≤ L := by
      by_contra! hL
      have h₁ : 10^2048 ≤ (18:ℕ)*10^2047 := by
        rw [show (10:ℕ)^2048=10^2047*10 by rw [← pow_succ],mul_comm 18]
        exact Nat.mul_le_mul_left _ (by decide)
      obtain ⟨ht,hw⟩ := first_spec hl
      have hh := Wide.Lattice.known_prefix hx hM (show 1 ≤ L-2 by omega)
        (show L-2+2 < Wide.Lattice.limit by have := Wide.power_limit; omega) ht hw
      rw [as_ceil _ hl,Nat.ceil_le] at hh
      exact he.not_ge hh
    by_cases ha : Irrational (1/X^2)
    · obtain ⟨t,ht,ht'⟩ := jump_multiple hx hM hl he ha (L^2)
      exact (h L t hu (by omega)).1 ht'
    · obtain ⟨t,ht,ha',ht'⟩ := echo_multiple hx hM hl he ha (L^2)
      exact (h L t hu (by omega)).2 ht' ((aligned_iff hx hM).mpr ha')

end
end HeightSwitch.Four

end

#print axioms HeightSwitch.Wide.through_4096
#print axioms HeightSwitch.Wide.integer_test
#print axioms HeightSwitch.Wide.prefix_4096
#print axioms HeightSwitch.Four.last_test
#print axioms HeightSwitch.Four.cubic
#print axioms HeightSwitch.Four.common_step
#print axioms HeightSwitch.Four.moderate
#print axioms HeightSwitch.Four.lower
#print axioms HeightSwitch.Four.upper
#print axioms HeightSwitch.Uniform.sandwich
#print axioms HeightSwitch.RationalTest.exact_certificate
#print axioms HeightSwitch.Repeat.twice_criterion
#print axioms HeightSwitch.Uniform.distant
#print axioms HeightSwitch.RowGap.separation
#print axioms HeightSwitch.Four.integer_obstruction
