import DTorus
open Filter
namespace HeightSwitch.Repeat
noncomputable section

lemma steps {J r : ℝ} (hj : 1 ≤ J) (hl : 1 < 2*J*r) (hu : J*r < 1) (u : ℝ) :
    ∃ t : ℕ, (t:ℝ) ≤ 2*J ∧ |t*r - Int.fract u| < r := by
  have h : 0 < r := pos_of_mul_pos_right (by linarith only [hl] : 0 < 2*J*r) (by linarith)
  let t := ⌊Int.fract u/r⌋₊
  have h₁ : (t:ℝ) ≤ Int.fract u/r := Nat.floor_le (div_nonneg (Int.fract_nonneg _) h.le)
  have h₂ : Int.fract u/r < (t:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ h] at h₁
  rw [div_lt_iff₀ h] at h₂
  refine ⟨t,le_of_mul_le_mul_right ?_ h,?_⟩
  · linarith only [h₁,Int.fract_lt_one u,hl]
  · rw [abs_lt]
    constructor <;> linarith only [h₁,h₂,h]

lemma forward {α : ℝ} (ha : Irrational α) {J M : ℝ} (hj : 1 ≤ J) (hm : 1 ≤ M) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ ∃ p : ℤ, 1 < 2*J*(2*M*(k*α-p)) ∧ J*(2*M*(k*α-p)) < 1 := by
  have hj' : 0 < J := by linarith
  have hm' : 0 < M := by linarith
  obtain ⟨k,hk,p,hp⟩ := irrational_squares ha (3/(8*J*M)) (N+1)
    (show 0 < 1/(8*J*M) by positivity)
  rw [abs_lt] at hp
  have h₁ := hp.1
  have h₂ := hp.2
  field_simp at h₁ h₂
  refine ⟨k^2,by nlinarith,p,?_⟩
  push_cast
  constructor <;> linarith only [h₁,h₂]

lemma joint_phase {α : ℝ} (ha : Irrational α) (β : ℝ) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, N ≤ d ∧ ∃ z w : ℤ, |(d:ℝ)*α-z| < ε ∧ |(d:ℝ)^2*α-w-β| < ε := by
  obtain ⟨J,hj⟩ := exists_nat_gt (4/ε+1)
  have hj' : (1:ℝ) ≤ J := by linarith [show 0 < 4/ε by positivity]
  have hj0 : (0:ℝ) < J := by linarith
  have hej : 4 < (J:ℝ)*ε := (div_lt_iff₀ he).mp (by linarith)
  obtain ⟨M,hM,z,w,hz,hw⟩ := joint_tiny α 1 (show 0 < ε/(16*(J:ℝ)^2) by positivity)
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨k,hk,p,hl,hu⟩ := forward ha hj' hm N
  let r := 2*(M:ℝ)*(k*α-p)
  have hl' : 1 < 2*J*r := hl
  have hu' : J*r < 1 := hu
  have hr : 0 < r := pos_of_mul_pos_right (by linarith only [hl'] : 0 < 2*J*r) (by positivity)
  have hr' : 4*r < ε := lt_of_mul_lt_mul_left (a := (J:ℝ)) (by linarith only [hu',hej]) hj0.le
  have hp : 0 < k*α-p := pos_of_mul_pos_right hr (by positivity : (0:ℝ) ≤ 2*M)
  have hp' : |k*α-p| ≤ r := by
    rw [abs_of_pos hp]
    exact le_mul_of_one_le_left hp.le (by linarith : (1:ℝ) ≤ 2*M)
  let u := β - (k:ℝ)^2*α
  obtain ⟨t,ht,ht'⟩ := steps hj' hl' hu' u
  have bound {v a : ℝ} (hv : |v| < ε/(16*(J:ℝ)^2)) (ha : 0 ≤ a) (hb : a ≤ 4*J^2) :
      |a*v| ≤ ε/4 := by
    rw [abs_mul,abs_of_nonneg ha]
    rw [lt_div_iff₀ (by positivity)] at hv
    linarith only [hv,mul_le_mul_of_nonneg_right hb (abs_nonneg v)]
  have h₁ := bound hz (Nat.cast_nonneg t) (by nlinarith)
  have h₂ := bound hw (sq_nonneg (t:ℝ)) (by nlinarith [Nat.cast_nonneg (α := ℝ) t])
  refine ⟨k+t*M,by omega,p+t*z,(t:ℤ)^2*w+2*t*M*p-⌊u⌋,?_,?_⟩
  · push_cast
    rw [show ((k:ℝ)+t*M)*α-(p+t*z) = (k*α-p)+t*(M*α-z) by ring]
    linarith only [abs_add_le (k*α-p) (t*(M*α-z)), hp',h₁,hr',he]
  · push_cast
    rw [show ((k:ℝ)+t*M)^2*α-((t:ℝ)^2*w+2*t*M*p-⌊u⌋)-β =
        (t*r - Int.fract u) + (t:ℝ)^2*((M:ℝ)^2*α-w) by unfold r Int.fract u; ring]
    refine (abs_add_le _ _).trans_lt ?_
    linarith only [h₂,ht',hr',he]

end
end HeightSwitch.Repeat
