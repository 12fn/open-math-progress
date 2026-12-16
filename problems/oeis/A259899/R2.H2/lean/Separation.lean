import Tight
namespace HeightSwitch.Root
open OMA.S_oeis_a259899 Threshold Endpoints Descent Real Records Bounds
noncomputable section
variable {K : ℝ} {i j : ℕ}

lemma first_spacing (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : 100 < i) (hij : i < j) (hj : 18*10^99 < j+2)
    (hti : lateTest (K^2) i) (htj : ¬lateTest (K^2) j) :
    0.10471295*(X j-X i) <
      X i*X j*(remainder (K^2) i-remainder (K^2) j) := by
  let s := K^2
  have hjg : grid s j < cutoff 2 :=
    lt_of_not_ge (mt (sharp_late hk hm hj tight_cert).2 htj)
  have ha : 0 < (X j-X i)*(grid s i-0.10471295) + X i*(grid s i-grid s j) := by
    rcases le_or_gt (i+2) (18*10^99) with h|h
    · have h0 : 0.18 ≤ grid s i :=
        Lattice.grid_prefix hk hm i hi (h.trans_lt Lattice.covered)
      exact add_pos (mul_pos (sub_pos.mpr (Xmono hij)) (by linarith only [h0]))
        (mul_pos (Xpos _) (by linarith only [h0,hjg,edge_bounds.1]))
    have h0 : 10^100 ≤ X j-X i := by
      have hu : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
      have hl : 18*10^99 < (i:ℝ)+2 := by exact_mod_cast h
      unfold X
      linarith only [hl,pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)+1+2)
        (add_le_add_left hu 2) 2]
    have h1 : 1/10^9 < grid s i-0.10471295 := by
      unfold s
      linarith only [(sharp_late hk hm h tight_cert).1 hti, edge_bounds.2.2.1]
    have h2 : grid s j < centerCut s + 10^90/X i :=
      lt_of_lt_of_le (lt_of_not_ge (mt (refine_test hk hm hj).2 htj))
        (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (Xpos _) (Xmono hij).le))
    have h3 : grid s j-grid s i < 2*10^90/X i := by
      have ht : centerCut s-10^90/X i < grid s i := (refine_test hk hm h).1 hti
      simp only [div_eq_mul_inv] at h2 ht ⊢
      linarith
    rw [lt_div_iff₀ (Xpos _)] at h3
    linarith only [h3,mul_le_mul h0 h1.le (by norm_num) (by linarith only [h0])]
  change 0 < (X j-X i)*(X i*remainder (K^2) i-0.10471295) +
      X i*(X i*remainder (K^2) i-X j*remainder (K^2) j) at ha
  linarith only [ha]

def Spaced (s : ℝ) (j : ℕ) : Prop :=
  ∀ i : ℕ, 100 < i → i < j → ∀ z : ℤ, (X j-X i)/s ≤ z →
    0.10471295*(X j-X i) < X i*X j*((z:ℝ) - (X j-X i)/s)

lemma first_spaced (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hj : 18*10^99 < j+2) (htj : ¬lateTest (K^2) j)
    (hi : ∀ i, 100 < i → i < j → lateTest (K^2) i) :
    Spaced (K^2) j := by
  intro i hi' hij z hz
  apply (first_spacing hk hm hi' hij hj (hi i hi' hij) htj).trans_le
  apply mul_le_mul_of_nonneg_left _ (mul_pos (Xpos i) (Xpos j)).le
  let b := boundary (K^2) (shiftQ (K^2))
  have he : remainder (K^2) i-remainder (K^2) j =
      ((b j:ℝ)-b i)-(X j-X i)/K^2 := by
    unfold b remainder X
    ring
  have hn : ((b j:ℝ)-b i) < z+1 := by
    linarith only [(grid_facts hk hm i (by omega)).2.2.1,
      (grid_facts hk hm j (by omega)).2.1,hz,he]
  have hn' : (b j:ℤ)-b i < z+1 := by exact_mod_cast hn
  rw [he]
  exact sub_le_sub (by exact_mod_cast (by omega : (b j:ℤ)-b i ≤ z)) le_rfl

end
end HeightSwitch.Root
