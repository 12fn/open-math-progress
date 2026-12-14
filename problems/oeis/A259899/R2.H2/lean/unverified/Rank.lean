import Edge
namespace HeightSwitch.Descent
open OMA.S_oeis_a259899 Endpoints Records Threshold
noncomputable section

def frac (x : ℝ) := x + 1 - ⌈x⌉
def arg (s : ℝ) (L : ℕ) := ((L:ℝ)^2-shiftQ s)/s
def level (s : ℝ) (L : ℕ) := frac (arg s L)

lemma frac_range (x : ℝ) : 0 < frac x ∧ frac x ≤ 1 := by
  unfold frac
  constructor <;> linarith only [Int.ceil_lt_add_one x,Int.le_ceil x]

lemma frac_eq {x y : ℝ} {z : ℤ} (he : x-y = z) : frac x = frac y := by
  rw [sub_eq_iff_eq_add.mp he,frac,frac,Int.ceil_intCast_add]
  push_cast; ring

lemma same_rem {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 2 ≤ h) : level (K^2) (h+2) = remainder (K^2) h := by
  have hr := (grid_facts hk hm h hh).2
  let x := arg (K^2) (h+2)
  let z := boundary (K^2) (shiftQ (K^2)) h
  have he : remainder (K^2) h = x+1-z := by
    simp only [x,z,arg,remainder,Nat.cast_add,Nat.cast_ofNat]
  have hz : ⌈x⌉ = z := by
    have hi := hr.1
    have hj := hr.2.1
    rw [he] at hi hj
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  change frac x = _
  rw [frac,hz,Int.cast_natCast,he]

def approx (L : ℕ) := (100000000*L^2+176653974)/267996985

lemma small_table : ∀ L : Fin 103,
    267996987*approx L + 300000 < 100000000*L.val^2+176650970 ∧
    100000000*L.val^2+176653974 < 267996985*(approx L+1) := by decide +kernel

variable {K : ℝ} {i j L : ℕ}

lemma small (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hl : L < 103) : 1/1000 < level (K^2) L := by
  let n := approx L
  have ha : 267996987*(n:ℝ)+300000 < 100000000*(L:ℝ)^2+176650970 :=
    by exact_mod_cast (small_table ⟨L,hl⟩).1
  have hb : 100000000*(L:ℝ)^2+176653974 < 267996985*((n:ℝ)+1) :=
    by exact_mod_cast (small_table ⟨L,hl⟩).2
  obtain ⟨hs,hs'⟩ := precise_scale hk hm
  obtain ⟨hq,hq'⟩ := precise_shift hk hm
  unfold sLo at hs
  unfold sHi at hs'
  unfold qLo at hq
  unfold qHi at hq'
  have lo : (n:ℝ)-2+1/1000 < arg (K^2) L := by
    rw [arg,lt_div_iff₀ (sq_pos_of_pos hk)]
    linarith only [ha,hs,hs',hq',mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg n)]
  have hi : arg (K^2) L < (n:ℝ)-1 := by
    rw [arg,div_lt_iff₀ (sq_pos_of_pos hk)]
    linarith only [hb,hs,hs',hq,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)]
  have he : ⌈arg (K^2) L⌉ = (n:ℤ)-1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith only [lo,hi]
  rw [level,frac,he]
  push_cast; linarith only [lo]

lemma level_grid (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i : ℕ} (hi : 2 ≤ i) : grid (K^2) i = ((i+2:ℕ):ℝ)^2 * level (K^2) (i+2) := by
  rw [same_rem hk hm i hi]
  simp [grid]

lemma inherit_late (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : 18*10^99 < i+2) (hij : i < j)
    (ht : lateTest (K^2) i) (hg : grid (K^2) i + 10^95/X i ≤ grid (K^2) j) :
    lateTest (K^2) j := by
  by_cases hj : grid (K^2) j < 0.11
  · have gi : grid (K^2) i < 0.11 := by linarith [show 0 < 10^95/X i from div_pos (by norm_num) (Xpos i)]
    obtain ⟨m,_,_,h₁⟩ := candidate_exists hk hm hi gi
    have hl : 18*10^99 < j+2 := by omega
    obtain ⟨m',_,_,h₂⟩ := candidate_exists hk hm hl hj
    exact propagate hk hm (m := m) (m₂ := m') ⟨hi,h₁,gi⟩ ⟨hl,h₂,hj⟩ le_rfl hij.le ht hg
  · exact (sharp_late hk hm (by omega : 18*10^99 < j+2) tight_cert).2
      (by linarith only [hj,edge_bounds.2.2.2])

lemma inherit_rem (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : 18*10^99 < i+2) (hij : i < j)
    (ht : lateTest (K^2) i) (hf : level (K^2) (i+2) ≤ level (K^2) (j+2)) :
    lateTest (K^2) j := by
  have hlow : 1/10 < grid (K^2) i :=
    lt_trans (by linarith only [edge_bounds.2.2.1]) ((sharp_late hk hm hi tight_cert).1 ht)
  have hx : 10^96 ≤ X j-X i := by
    have hu : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    have hl : 18*10^99 < (i:ℝ)+2 := by exact_mod_cast hi
    unfold X
    linarith only [hl,pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)+1+2)
      (add_le_add_left hu 2) 2]
  rw [same_rem hk hm i (by omega),same_rem hk hm j (by omega)] at hf
  have h1 := mul_le_mul_of_nonneg_left hf (Xpos j).le
  have h2 := mul_le_mul_of_nonneg_right hx (show 0 ≤ grid (K^2) i by linarith)
  apply inherit_late hk hm hi hij ht
  rw [← le_sub_iff_add_le',div_le_iff₀ (Xpos i)]
  change 10^95 ≤ (X j*remainder (K^2) j-X i*remainder (K^2) i)*X i
  change 1/10 < X i*remainder (K^2) i at hlow
  change (10:ℝ)^96*(X i*remainder (K^2) i) ≤ _*(X i*remainder (K^2) i) at h2
  linarith only [h2,hlow,mul_le_mul_of_nonneg_right h1 (Xpos i).le]

lemma prefix_level (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hl : L ≤ 18*10^99) (hj : 18*10^99 < j+2)
    (he : level (K^2) L ≤ level (K^2) (j+2)) : lateTest (K^2) j := by
  apply (late_bounds hk hm (by omega : 100 < j)).2
  rw [level_grid hk hm (by omega)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  by_cases hs : L < 103
  · have hf := small hk hm hs
    have hg : (20:ℝ) ≤ (j+2:ℕ) := by exact_mod_cast (by omega : 20 ≤ j+2)
    exact le_trans (by norm_num : (0.18:ℝ) ≤ 20^2*(1/1000))
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) hg 2) hf.le (by norm_num) (sq_nonneg _))
  let i := L-2
  have hi : i+2 = L := by unfold i; omega
  have h1 := Lattice.grid_prefix hk hm i (by omega) ((hi.le.trans hl).trans_lt Lattice.covered)
  rw [level_grid hk hm (by omega),hi] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast hl.trans hj.le : (L:ℝ) ≤ (j+2:ℕ)) 2) (frac_range _).1.le)

def Minimum (s : ℝ) (L : ℕ) : Prop := ∀ i < L, level s L < level s i

theorem h2_iff_minima (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    OMA.R_oeis_a259899_R2.H2 ↔
      ∀ j : ℕ, 18*10^99 < j+2 → Minimum (K^2) (j+2) → lateTest (K^2) j := by
  rw [← law_iff_h2]
  constructor
  · exact fun h j hj _ => (law_iff_late hk hm).mp h j (by omega)
  intro h
  apply (law_iff_late hk hm).mpr
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hh
    rcases lt_or_ge (18*10^99) (j+2) with hj|hj
    · by_cases ht : Minimum (K^2) (j+2)
      · exact h j hj ht
      unfold Minimum at ht
      push Not at ht
      obtain ⟨L,hL,he⟩ := ht
      rcases le_or_gt L (18*10^99) with hl|hl
      · exact prefix_level hk hm hl hj he
      let i := L-2
      have hi : i+2 = L := by unfold i; omega
      rw [← hi] at he
      exact inherit_rem hk hm (by omega) (by omega) (ih i (by omega) (by omega)) he
    · apply (late_bounds hk hm hh).2
      exact Lattice.grid_prefix hk hm j hh (hj.trans_lt Lattice.covered)

lemma half_period {m : ℕ} {p : ℤ} {s : ℝ} (hm : 0 < m)
    (hp : (m:ℝ)/s = p) (hr : Minimum s L) : 2*L ≤ m := by
  by_contra! hh
  let i := ((L:ℤ)-m).natAbs
  have hi : i < L := by unfold i; omega
  have hsq : (i:ℝ)^2 = ((L:ℝ)-m)^2 := by
    have he : (i:ℝ) = |(L:ℝ)-m| := by unfold i; simp
    rw [he,sq_abs]
  have he : arg s L - arg s i = (((2*(L:ℤ)-m)*p : ℤ):ℝ) := by
    unfold arg
    rw [hsq]
    push_cast
    rw [← hp]
    ring
  exact (hr i hi).ne (frac_eq he)

theorem finite_rational {m : ℕ} {p : ℤ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hl : 0 < m) (hp : (m:ℝ)/K^2 = p) :
    OMA.R_oeis_a259899_R2.H2 ↔
      ∀ j : ℕ, 18*10^99 < j+2 → 2*(j+2) ≤ m → lateTest (K^2) j := by
  constructor
  · exact fun h j _ _ => (law_iff_late hk hm).mp (law_iff_h2.mpr h) j (by omega)
  · exact fun h => (h2_iff_minima hk hm).mpr fun j hj hr => h j hj (half_period hl hp hr)

end
end HeightSwitch.Descent
