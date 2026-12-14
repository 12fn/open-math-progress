import First
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Filter
namespace HeightSwitch.Dilation
noncomputable section

lemma dilate_phase (α : ℝ) {δ : ℝ} (hd : 0 < δ) (N : ℕ) :
    ∃ D : ℕ, N ≤ D ∧ ∃ z : ℤ, 0 ≤ z-((D:ℝ)^2-1)*α ∧ z-((D:ℝ)^2-1)*α < δ := by
  by_cases hi : Irrational α
  · obtain ⟨D,hD,z,hz⟩ := irrational_squares hi (α-δ/2) N (half_pos hd)
    rw [abs_lt] at hz
    exact ⟨D,hD,z,by linarith,by linarith⟩
  · obtain ⟨y,hy⟩ := Classical.not_not.mp hi
    have hp : 0 < (y.den:ℝ) := by exact_mod_cast y.den_pos
    let D := y.den*N+1
    have hD : N ≤ D := by unfold D; have := Nat.le_mul_of_pos_left N y.den_pos; omega
    refine ⟨D,hD,y.num*N*((D:ℤ)+1),?_⟩
    have he : ((y.num*N*((D:ℤ)+1):ℤ):ℝ) - ((D:ℝ)^2-1)*α = 0 := by
      unfold D
      rw [← hy,Rat.cast_def]
      push_cast
      field_simp
      ring
    rw [he]
    exact ⟨le_rfl,hd⟩

def delta (s : ℝ) (D : ℕ) (z : ℤ) := z-((D:ℝ)^2-1)*(1/s)

lemma x_mul (s : ℝ) (D L : ℕ) (z : ℤ) :
    x s (D*L) = x s L + ((z:ℝ) - delta s D z)*L^2 := by
  unfold x delta
  push_cast
  ring

def gain (D L : ℕ) : ℤ := (first (D*L) : ℤ) - first L

def Balanced : Prop :=
  ∀ L J N : ℕ, 3 ≤ L → 3 ≤ J → ∃ D : ℕ, N ≤ D ∧ 1 ≤ D ∧
    ∃ z : ℤ, gain D L ≤ z*L^2 ∧ z*J^2 ≤ gain D J

lemma large {L D : ℕ} (hL : 3 ≤ L) (hD : 1 ≤ D) : 3 ≤ D*L :=
  hL.trans (Nat.le_mul_of_pos_left L hD)

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma match_gain (ht : H3) {L : ℕ} (hl : 3 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D : ℕ, 1 ≤ D → ∀ z : ℤ,
      0 ≤ delta (K^2) D z → delta (K^2) D z < ε → gain D L = z*L^2 := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨ha,hb⟩ := on_law hk hm ht hl
  refine ⟨(1-((first L:ℝ)-x (K^2) L))/L^2,div_pos (by linarith) (by positivity),?_⟩
  intro D hD z h0 h1
  rw [lt_div_iff₀ (by positivity)] at h1
  obtain ⟨hc,hd⟩ := on_law hk hm ht (large hl hD)
  rw [x_mul _ D L z] at hc hd
  have he : |(gain D L : ℝ) - ((z*L^2:ℤ):ℝ)| < 1 := by
    unfold gain
    push_cast
    rw [abs_lt]
    constructor <;> linarith only [ha,h1,hc,hd,mul_nonneg h0 (sq_nonneg (L:ℝ))]
  have hf : |gain D L-z*L^2| < 1 := by exact_mod_cast he
  rw [abs_lt] at hf
  omega

theorem pair_repeat (ht : H3) (L J N : ℕ) (hl : 3 ≤ L) (hj : 3 ≤ J) :
    ∃ D : ℕ, N ≤ D ∧ 1 ≤ D ∧ ∃ z : ℤ, gain D L = z*L^2 ∧ gain D J = z*J^2 := by
  obtain ⟨ε,he,h₁⟩ := match_gain hk hm ht hl
  obtain ⟨δ,hd,h₂⟩ := match_gain hk hm ht hj
  obtain ⟨D,hD,z,h0,h1⟩ := dilate_phase (1/K^2) (lt_min he hd) (N+1)
  have h : 1 ≤ D := by omega
  exact ⟨D,by omega,h,z,h₁ D h z h0 (lt_min_iff.mp h1).1,h₂ D h z h0 (lt_min_iff.mp h1).2⟩

theorem from_pairs (hp : Balanced) : H3 := by
  rw [h3_first hk hm]
  intro L hl
  by_contra! hw
  let ε := (x (K^2) L - first L)/2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (asymptotic_lower hk hm he)
  obtain ⟨j,hj⟩ := exists_nat_gt (2*(L:ℝ)^2/ε)
  let J := j+3
  have hJ : 3 ≤ J := by omega
  have hj' : 2*(L:ℝ)^2 < ε*J^2 := by
    rw [div_lt_iff₀ he] at hj
    have hq : (j:ℝ) ≤ (J:ℝ)^2 := by unfold J; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    exact hj.trans_le (by rw [mul_comm]; gcongr)
  obtain ⟨D,hD,h1,z,hz,hy⟩ := hp L J N hl hJ
  have ha := hN (D*L) (hD.trans (Nat.le_mul_of_pos_right D (by omega)))
  rw [x_mul _ D L z] at ha
  have hb : ε ≤ delta (K^2) D z * L^2 := by
    have ht : (first (D*L):ℝ)-first L ≤ (z:ℝ)*L^2 := by unfold gain at hz; exact_mod_cast hz
    unfold ε at *
    linarith only [ha,ht]
  have hc : delta (K^2) D z * J^2 < 2 := by
    have ht : (z:ℝ)*J^2 ≤ (first (D*J):ℝ)-first J := by unfold gain at hy; exact_mod_cast hy
    have hu := (first_bounds hk hm (large hJ h1)).2
    rw [x_mul _ D J z] at hu
    linarith only [hu,ht,(first_bounds hk hm hJ).1]
  have hL : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  linarith only [hj',mul_le_mul_of_nonneg_right hb (sq_nonneg (J:ℝ)),
    mul_lt_mul_of_pos_right hc (sq_pos_of_pos hL)]

omit hk hm in
theorem integer_criterion : H3 ↔ Balanced := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  refine ⟨?_,from_pairs hk hm⟩
  intro ht L J N hl hj
  obtain ⟨D,hD,h1,z,hz,hy⟩ := pair_repeat hk hm ht L J N hl hj
  exact ⟨D,hD,h1,z,hz.le,hy.ge⟩

end
end HeightSwitch.Dilation
