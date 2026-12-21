import Peak

/-! The local maximum for an arbitrary finite superposition of powers.
The center term is separated off as c. The functions a and b are
the coordinates of all the other directions in the chosen chart. -/
noncomputable section
namespace HyperPeak
open Finset
set_option maxHeartbeats 900000
variable {ι : Type*} [Fintype ι] (a b d : ι → ℂ)

def tailSum (m : ℕ) (z : ℂ) : ℂ :=
  ∑ i, d i * (a i + b i*z)^m

def chart (c : ℂ) (n : ℕ) (z : ℂ) : ℂ := c + tailSum a b d n z

def slope (n : ℕ) : ℂ := ∑ i, (d i * b i) * a i ^ (n-1)

private theorem tailDeriv (m : ℕ) (z : ℂ) :
    HasDerivAt (tailSum a b d m)
      ((m:ℂ) * tailSum a b (d*b) (m-1) z) z := by
  unfold tailSum
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  have hd := ((hasDerivAt_id' z).const_mul (b i)).const_add (a i)
  convert! (hd.fun_pow m).const_mul (d i) using 1
  simp only [Pi.mul_apply]
  ring

theorem chartMax (n : ℕ) (c : ℂ) :
    ∃ y : ℂ, ‖y‖ ≤ 1/(n:ℝ) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1/(n:ℝ) → score (chart a b d c n) n z ≤ score (chart a b d c n) n y := by
  have hc : Continuous (chart a b d c n) := by
    unfold chart tailSum
    fun_prop
  have hs : Continuous (score (chart a b d c n) n) := by
    unfold score
    exact (hc.norm.pow _).div (by fun_prop) (fun z => by positivity)
  obtain ⟨y, hy, hm⟩ := (isCompact_closedBall (0:ℂ) (1/(n:ℝ))).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hs.continuousOn
  exact ⟨y, by simpa [Metric.mem_closedBall] using hy, fun z hz =>
    hm (show z ∈ Metric.closedBall (0:ℂ) (1/(n:ℝ)) by simpa [Metric.mem_closedBall] using hz)⟩

private theorem tailBound {n m : ℕ} {E q : ℝ} {z : ℂ} {e : ι → ℂ}
    (ha : ∀ i, ‖a i‖ + 1/(n:ℝ) ≤ q) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hE : (∑ i, ‖d i‖)*q^(n-2) ≤ E)
    (hz : ‖z‖ ≤ 1/(n:ℝ)) (he : ∀ i, ‖e i‖ ≤ ‖d i‖) (hm : n-2 ≤ m) :
    ‖tailSum a b e m z‖ ≤ E := by
  rw [Finset.sum_mul] at hE
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum ?_).trans hE)
  intro i _
  have hq' : ‖a i + b i*z‖ ≤ q := by
    refine (norm_add_le ..).trans (le_trans ?_ (ha i))
    rw [norm_mul]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg z) (hb i)).trans hz)
  rw [norm_mul, norm_pow]
  exact mul_le_mul (he i) ((pow_le_pow_left₀ (norm_nonneg _) hq' m).trans
    (pow_le_pow_of_le_one hq.1 hq.2 hm)) (by positivity) (norm_nonneg _)

/-- The estimate for the actual sum of powers. The real bound q can be
ρ + 1/n, and E can be 16 L ρ^n for all sufficiently large n. -/
theorem chartPeak {n : ℕ} {c y : ℂ} {E q : ℝ}
    (hn : 2 ≤ n) (hc : 0 < ‖c‖)
    (ha : ∀ i, ‖a i‖ + 1/(n:ℝ) ≤ q) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hE : (∑ i, ‖d i‖)*q^(n-2) ≤ E) (hsmall : 64*n*E ≤ ‖c‖)
    (hy : ‖y‖ ≤ 1/(n:ℝ))
    (hm : ∀ z : ℂ, ‖z‖ ≤ 1/(n:ℝ) → score (chart a b d c n) n z ≤ score (chart a b d c n) n y) :
    let A := chart a b d c n 0
    let B := slope a b d n
    ‖y‖ ≤ 4*‖B‖ / ‖A‖ ∧
    |score (chart a b d c n) n y - ‖A‖^2 - n*‖B‖^2| ≤
      2*n*‖B‖^2*((n:ℝ)*E*(‖c‖+2*E))/‖A‖^2 := by
  let P := chart a b d c n
  let Q := fun z => (n:ℂ) * tailSum a b (d*b) (n-1) z
  let W := fun z => (n:ℂ) * ((↑(n-1):ℂ)*tailSum a b (d*b*b) (n-1-1) z)
  let B := slope a b d n
  have hN : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := by linarith
  have he : 0 ≤ E := by
    have := hq.1
    exact le_trans (by positivity) hE
  have h1 : ∀ i, ‖(d*b) i‖ ≤ ‖d i‖ := by
    intro i; rw [Pi.mul_apply, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb i)
  have h2 : ∀ i, ‖(d*b*b) i‖ ≤ ‖d i‖ := by
    intro i; rw [Pi.mul_apply, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hb i)).trans (h1 i)
  have hw (z : ℂ) (hz : ‖z‖ ≤ 1/(n:ℝ)) : ‖W z‖ ≤ n*((n:ℝ)*E) := by
    simp only [W, norm_mul, norm_natCast]
    have ht := tailBound a b d (m := n-1-1) ha hb hq hE hz h2 (by omega)
    gcongr
    exact Nat.sub_le _ _
  have hp (z : ℂ) (hz : ‖z‖ ≤ 1/(n:ℝ)) : ‖P z - c‖ ≤ E := by
    simp only [P, chart, add_sub_cancel_left]
    exact tailBound a b d ha hb hq hE hz (fun _ => le_rfl) (by omega)
  have hq' (z : ℂ) (hz : ‖z‖ ≤ 1/(n:ℝ)) : ‖Q z‖ ≤ n*E := by
    simp only [Q, norm_mul, norm_natCast]
    exact mul_le_mul_of_nonneg_left (tailBound a b d ha hb hq hE hz h1 (by omega)) hpos.le
  have hB : ‖B‖ ≤ E := by
    have hj := tailBound a b d (z := 0) (m := n-1) ha hb hq hE (by simp) h1 (by omega)
    simpa [tailSum, B, slope] using hj
  have hA : ‖c‖ - E ≤ ‖P 0‖ := by
    have hj := hp 0 (by simp)
    linarith [norm_le_norm_add_norm_sub (P 0) c]
  have hcE : 64*E ≤ ‖c‖ := by nlinarith
  have ha' : 0 < ‖P 0‖ := by linarith
  apply peakBound (Q := Q) (W := W) (by omega) ha' _ _ _ _ _ _ _ hy hm
  · simp [Q, tailSum, slope]
  · rw [div_le_div_iff₀ ha' hpos]
    nlinarith
  · have hsq : ‖B‖^2 ≤ E^2 := by gcongr
    linarith [mul_le_mul_of_nonneg_left hsq hpos.le, show 0 ≤ (n:ℝ)*E*‖c‖ by positivity]
  · have hs : (‖c‖-E)^2 ≤ ‖P 0‖^2 := by gcongr; linarith
    nlinarith [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ ‖c‖+2*E by positivity),
      mul_nonneg (show 0 ≤ ‖c‖-64*E by linarith) hc.le]
  · intro z _
    exact (tailDeriv a b d n z).const_add c
  · intro z _
    exact (tailDeriv a b (d*b) (n-1) z).const_mul (n:ℂ)
  · intro z hz
    have hv : ‖P z‖ ≤ ‖c‖+E := by linarith [norm_sub_norm_le (P z) c, hp z hz]
    calc
      _ ≤ (‖c‖+E)*(n*((n:ℝ)*E)) + ((n:ℝ)*E)^2 := by
        exact add_le_add (mul_le_mul hv (hw z hz) (norm_nonneg _) (by positivity))
          (pow_le_pow_left₀ (norm_nonneg _) (hq' z hz) 2)
      _ = _ := by ring

end HyperPeak
