import BigFinal
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Filter
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation
def third (L d : ℕ) : ℤ :=
  (first (L+3*d):ℤ) - 3*first (L+2*d)+3*first (L+d)-first L

def Regular (s : ℝ) : Prop := ∀ L d : ℕ, 3 ≤ L → 1 ≤ d →
  third L d ≤ 3 ∧ ((∃ z : ℤ, (d:ℝ)*(1/s) = z) → third L d = 0)

lemma joint {α : ℝ} (ha : Irrational α) (v w : ℝ) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, N ≤ d ∧ ∃ a b : ℤ, |d*α-a-v| < ε ∧ |(d:ℝ)^2*α-b-w| < ε := by
  obtain ⟨t,_,z,hz⟩ := irrational_squares ha v 1 (half_pos he)
  let u := t^2
  have hz' : |u*α-z-v| < ε/2 := by unfold u; push_cast; exact hz
  obtain ⟨m,hm,p,q,hp,hq⟩ := Repeat.joint_phase ha (w-(u:ℝ)^2*α) N
    (show 0 < ε/(4*u+2) by positivity)
  rw [lt_div_iff₀ (by positivity)] at hp hq
  have hp' : |m*α-p| < ε/2 := by
    linarith only [hp,mul_nonneg (Nat.cast_nonneg (α := ℝ) u) (abs_nonneg (m*α-p))]
  have hq' : |(m:ℝ)^2*α-q-(w-(u:ℝ)^2*α)| < ε/2 := by
    linarith only [hq,mul_nonneg (Nat.cast_nonneg (α := ℝ) u)
      (abs_nonneg ((m:ℝ)^2*α-q-(w-(u:ℝ)^2*α)))]
  refine ⟨m+u,by omega,p+z,q+2*u*p,?_,?_⟩
  · push_cast
    rw [show ((m:ℝ)+u)*α-(p+z)-v=(m*α-p)+(u*α-z-v) by ring]
    refine (abs_add_le _ _).trans_lt ?_
    linarith only [hp',hz']
  · push_cast
    rw [show ((m:ℝ)+u)^2*α-(q+2*u*p)-w =
      2*u*(m*α-p)+((m:ℝ)^2*α-q-(w-(u:ℝ)^2*α)) by ring]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*u)]
    linarith only [hp,hq',abs_nonneg (m*α-p)]

lemma hit {α : ℝ} (ha : Irrational α) (L : ℕ) (hl : 3 ≤ L) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ d : ℕ, N ≤ d ∧ ∃ a b : ℤ,
      |2*L*d*α-a+21*δ/16| < δ/1024 ∧ |(d:ℝ)^2*α-b-6*δ/16| < δ/1024 := by
  have hp : (3:ℝ) ≤ L := by exact_mod_cast hl
  have hq : (0:ℝ) < L := by linarith
  obtain ⟨d,hu,a,b,h₁,h₂⟩ := joint ha (-21*δ/16/(2*L)) (6*δ/16) N
    (show 0 < δ/(2048*L) by positivity)
  refine ⟨d,hu,2*L*a,b,?_,h₂.trans_le (by gcongr; linarith)⟩
  push_cast
  rw [show 2*(L:ℝ)*d*α-2*L*a+21*δ/16 =
      2*L*(d*α-a- -21*δ/16/(2*L)) by field_simp; ring,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*L)]
  rw [lt_div_iff₀ (by positivity)] at h₁
  linarith only [h₁]

end
end HeightSwitch.Four
