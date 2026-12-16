import FourD
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Filter
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation

def offset (L : ℕ) (a b : ℤ) (k : ℕ) : ℤ := (first L:ℤ) + k*a + (k:ℤ)^2*b

lemma trip {L d : ℕ} {a b i j k : ℤ}
    (hi : (first (L+1*d):ℤ) = offset L a b 1+i)
    (hj : (first (L+2*d):ℤ) = offset L a b 2+j)
    (hk : (first (L+3*d):ℤ) = offset L a b 3+k) :
    third L d = k-3*j+3*i := by
  rw [one_mul] at hi
  rw [third,hi,hj,hk]
  unfold offset; push_cast; ring

lemma rem_eq (s : ℝ) (L d : ℕ) (a b : ℤ) (k : ℕ) :
    x s (L+k*d) - offset L a b k =
      (x s L-first L) + k*(2*L*d*(1/s)-a) + (k:ℝ)^2*((d:ℝ)^2*(1/s)-b) := by
  unfold x offset
  push_cast
  ring

lemma ceil_correct {L d k : ℕ} {s ε : ℝ} {a b z : ℤ}
    (hl : x s (L+k*d) - ε ≤ first (L+k*d)) (hu : (first (L+k*d):ℝ) < x s (L+k*d) + 1)
    (he : (z:ℝ)-1+ε < x s (L+k*d)-offset L a b k ∧
      x s (L+k*d)-offset L a b k ≤ z) :
    (first (L+k*d):ℤ) = offset L a b k + z := by
  have h : |(first (L+k*d):ℝ) - (offset L a b k + (z:ℝ))| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have h' : |(first (L+k*d):ℤ) - (offset L a b k + z)| < 1 := by exact_mod_cast h
  rw [abs_lt] at h'
  omega

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma jump {L : ℕ} (hl : 3 ≤ L) (hc : (first L:ℝ) < x (K^2) L)
    (ha : Irrational (1/K^2)) (M : ℕ) :
    ∃ d : ℕ, M < d ∧ third L d = 4 := by
  let δ := x (K^2) L - first L
  have hd : 0 < δ := sub_pos.mpr hc
  have hu : δ ≤ 1 := by unfold δ; linarith only [(first_bounds hk hm hl).1]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (asymptotic_lower hk hm (show 0 < δ/64 by positivity))
  obtain ⟨d,hd',a,b,h₁,h₂⟩ := hit ha L hl (N+M+1) hd
  rw [abs_lt] at h₁ h₂
  have test (k : ℕ) (hh : N ≤ L+k*d) (z : ℤ)
      (hz : (z:ℝ)-1+δ/64 < δ+k*(2*L*d*(1/K^2)-a)+(k:ℝ)^2*((d:ℝ)^2*(1/K^2)-b) ∧
        δ+k*(2*L*d*(1/K^2)-a)+(k:ℝ)^2*((d:ℝ)^2*(1/K^2)-b) ≤ z) :
      (first (L+k*d):ℤ) = offset L a b k + z := by
    apply ceil_correct (hN _ hh) (first_bounds hk hm (by omega)).2
    rw [rem_eq]
    exact hz
  refine ⟨d,by omega,?_⟩
  have t₁ := test 1 (by omega) 1 (by push_cast; constructor <;> linarith only [h₁,h₂,hd,hu])
  have t₂ := test 2 (by omega) 0 (by push_cast; constructor <;> linarith only [h₁,h₂,hd,hu])
  have t₃ := test 3 (by omega) 1 (by push_cast; constructor <;> linarith only [h₁,h₂,hd,hu])
  rw [trip t₁ t₂ t₃]
  norm_num

lemma echo {L : ℕ} (hl : 3 ≤ L) (hc : (first L:ℝ) < x (K^2) L)
    (ha : ¬ Irrational (1/K^2)) (M : ℕ) :
    ∃ d : ℕ, M < d ∧ (∃ z : ℤ, (d:ℝ)*(1/K^2) = z) ∧ third L d = 1 := by
  let δ := x (K^2) L - first L
  have hd : 0 < δ := sub_pos.mpr hc
  have hu : δ ≤ 1 := by unfold δ; linarith only [(first_bounds hk hm hl).1]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (asymptotic_lower hk hm (half_pos hd))
  obtain ⟨q,hq⟩ := Classical.not_not.mp ha
  let d := (N+M+1)*q.den
  let z : ℤ := ↑(N+M+1)*q.num
  have hd' : N+M+1 ≤ d := Nat.le_mul_of_pos_right _ q.den_pos
  have he : (d:ℝ)*(1/K^2) = z := by
    have h : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    rw [← hq,Rat.cast_def]
    unfold d z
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
  refine ⟨d,by omega,⟨z,he⟩,?_⟩
  rw [trip (test 1 (by omega)) (test 2 (by omega)) (test 3 (by omega))]
  norm_num

end
end HeightSwitch.Four
