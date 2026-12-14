import Divisor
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
