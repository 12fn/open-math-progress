import Scale
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Filter
namespace HeightSwitch.Gaps
open Threshold
noncomputable section

def A (n : ℕ) : ℤ := ((modalHeight n:ℤ)+1)^2
def R (s : ℝ) (n : ℕ) : ℝ := A n-s*n-shiftQ s
def Bad (s : ℝ) (n : ℕ) := 1 ≤ n ∧ ¬ Local.Pass n (guess s n)

lemma bad_sharp {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n : ℕ} (h : Bad (K^2) n) : 0 < R (K^2) n ∧ (n:ℝ)*R (K^2) n < cutoff 2 := by
  have he := mt (Local.pass_iff h.1 (guess (K^2) n)).mpr h.2
  let j := modalHeight n - 1
  obtain ⟨⟨hl,_⟩,hn⟩ := Isolation.miss_position hk hm h.1 he
  change 18*10^99 < j+2 at hl
  change n = previous (K^2) j at hn
  have ha := (mode_spec n h.1).1
  have hj : j+1 = modalHeight n := Nat.sub_add_cancel ha
  have hw : dyckHeightCount n j < dyckHeightCount n (j+1) := by
    rw [hj]
    exact mode_strict n j h.1 (by omega) (by omega)
  have hg : grid (K^2) j < cutoff 2 := by
    apply lt_of_not_ge
    intro hf
    have ht := (sharp_late hk hm hl tight_cert).2 hf
    have hh := (late_iff hk hm (by omega : 100 < j)).mp ht
    rw [← hn] at hh
    exact hw.not_ge hh
  have hv : R (K^2) n = residual (K^2) (previous (K^2) j) j := by
    unfold R A residual
    rw [← hn,← hj]
    push_cast
    ring
  obtain ⟨_,hp,_,hr,_⟩ := grid_facts hk hm j (by omega)
  rw [hv,hr]
  refine ⟨by positivity,?_⟩
  have hf : (n:ℝ)*K^2 ≤ ((j:ℝ)+2)^2 := by
    have hu : 0 < residual (K^2) n j := by rw [hn,hr]; positivity
    unfold residual at hu
    linarith only [hu,(shift_range hk hm).1]
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hf hp.le).trans_lt hg

lemma bad_residual {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n : ℕ} (h : Bad (K^2) n) : 0 < R (K^2) n ∧ (n:ℝ)*R (K^2) n < 0.105 := by
  obtain ⟨hl,hu⟩ := bad_sharp hk hm h
  exact ⟨hl,hu.trans (by linarith only [edge_bounds.2.2.2])⟩

lemma area {i j k x y z : ℝ} (hi : 0 < i) (hij : i < j) (hjk : j < k)
    (h1 : j ≤ 3.52*i) (h2 : k ≤ 3.52*j)
    (hx : 0 < x ∧ i*x < 0.105) (hy : 0 < y ∧ j*y < 0.105)
    (hz : 0 < z ∧ k*z < 0.105) :
    |(k-j)*x + (j-i)*z - (k-i)*y| < 1 := by
  rw [abs_lt]
  constructor
  · linarith only [mul_pos (sub_pos.mpr hjk) hx.1, mul_pos (sub_pos.mpr hij) hz.1,
      mul_pos hi hy.1, mul_le_mul_of_nonneg_right h2 hy.1.le, hy.2]
  have h0 := mul_pos (sub_pos.mpr (hij.trans hjk)) hy.1
  rcases le_or_gt k (2*j) with hk|hk
  · linarith only [mul_le_mul_of_nonneg_right (show k-j ≤ 3.52*i by linarith) hx.1.le,
      mul_le_mul_of_nonneg_right (show j-i ≤ k by linarith) hz.1.le, hx.2,hz.2,h0]
  · linarith only [mul_le_mul_of_nonneg_right (show k-j ≤ 2.52*3.52*i by linarith) hx.1.le,
      mul_le_mul_of_nonneg_right (show 2*(j-i) ≤ k by linarith) hz.1.le,hx.2,hz.2,h0]

def NearPair (i j : ℕ) := i < j ∧ 25*j ≤ 88*i

lemma on_line {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j k : ℕ} (hi : Bad (K^2) i) (hj : Bad (K^2) j) (hu : Bad (K^2) k)
    (hij : NearPair i j) (hjk : NearPair j k) :
    ((k:ℝ)-j)*R (K^2) i + (j-i:ℝ)*R (K^2) k - (k-i:ℝ)*R (K^2) j = 0 := by
  have h1 : (25:ℝ)*j ≤ 88*i := by exact_mod_cast hij.2
  have h2 : (25:ℝ)*k ≤ 88*j := by exact_mod_cast hjk.2
  have h := area (i := i) (j := j) (k := k)
    (by exact_mod_cast (show 0 < i from hi.1)) (by exact_mod_cast hij.1)
    (by exact_mod_cast hjk.1) (by linarith) (by linarith)
    (bad_residual hk hm hi) (bad_residual hk hm hj) (bad_residual hk hm hu)
  let d : ℤ := ((k:ℤ)-j)*A i + (j-i:ℤ)*A k - (k-i:ℤ)*A j
  have he : ((k:ℝ)-j)*R (K^2) i + (j-i:ℝ)*R (K^2) k - (k-i:ℝ)*R (K^2) j = (d:ℝ) := by
    unfold d R
    push_cast
    ring
  rw [he] at h ⊢
  have hd : |d| < 1 := by exact_mod_cast h
  rw [abs_lt] at hd
  exact_mod_cast (show d = 0 by omega)

lemma line_step {s a b : ℝ} {i j k : ℕ}
    (hi : R s i = a*i+b) (hj : R s j = a*j+b) (hij : i < j)
    (h : ((k:ℝ)-j)*R s i + (j-i:ℝ)*R s k - (k-i:ℝ)*R s j = 0) :
    R s k = a*k+b := by
  rw [hi,hj] at h
  apply mul_left_cancel₀ (sub_ne_zero.mpr (show (j:ℝ) ≠ i by exact_mod_cast hij.ne'))
  linarith only [h]

lemma unbounded_impossible {s a b : ℝ}
    (h : ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ R s m = a*m+b ∧ 0 < R s m ∧ (m:ℝ)*R s m < 0.105) :
    False := by
  rcases le_or_gt 0 a with ha|ha
  · obtain ⟨i,_,hi,hp,_⟩ := h 0
    obtain ⟨N,hN⟩ := exists_nat_gt (0.105/R s i)
    rw [div_lt_iff₀ hp] at hN
    obtain ⟨j,hj,hj',_,hu⟩ := h (i+N)
    have ht : (i:ℝ) ≤ j := by exact_mod_cast (show i ≤ j by omega)
    have hv : (N:ℝ) ≤ j := by exact_mod_cast (show N ≤ j by omega)
    have hh : R s i ≤ R s j := by rw [hi,hj']; gcongr
    exact hu.not_ge (hN.le.trans (mul_le_mul hv hh hp.le (Nat.cast_nonneg _)))
  · obtain ⟨N,hN⟩ := exists_nat_gt (b/(-a))
    rw [div_lt_iff₀ (by linarith)] at hN
    obtain ⟨j,hj,hj',hp,_⟩ := h N
    have ht : (N:ℝ) ≤ j := by exact_mod_cast hj
    linarith only [hp,hj',hN,mul_le_mul_of_nonpos_left ht ha.le]

theorem long_intervals {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (N : ℕ) : ∃ M : ℕ, N ≤ M ∧ 1 ≤ M ∧
      ∀ n : ℕ, M ≤ n → 2*n ≤ 7*M → Local.Pass n (guess (K^2) n) := by
  by_contra! h
  have step (i : ℕ) (hi : N+200 ≤ i) : ∃ j : ℕ, NearPair i j ∧ Bad (K^2) j := by
    obtain ⟨j,hj,hj',hf⟩ := h (i+1) (by omega) (by omega)
    exact ⟨j,⟨by omega,by omega⟩,by omega,hf⟩
  obtain ⟨u,⟨hu,_⟩,bu⟩ := step (N+200) le_rfl
  obtain ⟨v,huv,bv⟩ := step u (by omega)
  let a := (R (K^2) v-R (K^2) u)/((v:ℝ)-u)
  let b := R (K^2) u-a*u
  have aux (M : ℕ) : ∃ i j : ℕ, N+200 ≤ i ∧ M ≤ i ∧ NearPair i j ∧
      Bad (K^2) i ∧ Bad (K^2) j ∧ R (K^2) i = a*i+b ∧ R (K^2) j = a*j+b := by
    induction M with
    | zero =>
      refine ⟨u,v,by omega,by omega,huv,bu,bv,by unfold b; ring,?_⟩
      have hp : (v:ℝ) ≠ u := by exact_mod_cast huv.1.ne'
      have ht : a*((v:ℝ)-u) = R (K^2) v-R (K^2) u := div_mul_cancel₀ _ (sub_ne_zero.mpr hp)
      unfold b
      linarith only [ht]
    | succ M ih =>
      obtain ⟨i,j,hi,hM,hij,bi,bj,li,lj⟩ := ih
      have hj := hij.1
      obtain ⟨k,hjk,bk⟩ := step j (by omega)
      exact ⟨j,k,by omega,by omega,hjk,bj,bk,lj,
        line_step li lj hj (on_line hk hm bi bj bk hij hjk)⟩
  apply unbounded_impossible (s := K^2) (a := a) (b := b)
  intro M
  obtain ⟨i,_,_,hi,_,bi,_,li,_⟩ := aux M
  exact ⟨i,hi,li,bad_residual hk hm bi⟩

end
end HeightSwitch.Gaps
