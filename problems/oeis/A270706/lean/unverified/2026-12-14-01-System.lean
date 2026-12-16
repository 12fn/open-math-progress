import Walk
namespace A270706.Grid
open Finset Real Filter Sift
noncomputable section
set_option exponentiation.threshold 5000

def seq (up : Bool) (i : ℕ) := if up then hi i else lo i
def level (c : ℝ) (i B : ℕ) := ∀ n X M a : ℕ, 0 < M → M ≤ X →
    (∀ p ∈ small B, M.Coprime p) → (i:ℝ)*log B ≤ 40*log ((X:ℝ)/M) →
    ∀ up : Bool, drift up n X M a B ≤ mass n X M B * (c * seq up i)

def holds (c : ℝ) : Prop := ∀ᶠ B : ℕ in atTop, ∀ i ∈ Icc 50 2400, level c i B

lemma simple_lower {c : ℝ} (hc : bot ≤ c) {i : ℕ} (h : lo i = Sift.unit)
    (n X M a B : ℕ) : drift false n X M a B ≤ mass n X M B * (c*seq false i) := by
  have he : 1 ≤ c*Sift.unit := (div_le_iff₀ (by unfold Sift.unit; positivity)).mp hc
  simp only [seq,Bool.false_eq_true,if_false,h,drift]
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (le_mul_of_one_le_right (mass_nn ..) he)

lemma lifted {n X M b p B i : ℕ} {c : ℝ} (_hc : bot ≤ c)
    (_hb : 1 < b) (_hb' : b ≤ p) (hp : p+1 ∈ small B)
    (hM : 0 < M) (hX : M ≤ X) (hco : ∀ q ∈ small B, M.Coprime q)
    (hi : 90 ≤ i) (hh : (i:ℝ)*log B ≤ 40*log ((X:ℝ)/M))
    (hold : level c (i-40) p) (r : ℕ) (up : Bool) :
    drift up n X (M*(p+1)) r p ≤ mass n X (M*(p+1)) p * (c*seq up (i-40)) := by
  obtain ⟨hle,hpi,_⟩ := small_spec.mp hp
  have hp1 : 0 < p := by omega
  have hx : 0 < X := by omega
  have h1 := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp1)
  have h2 : log p ≤ log (↑(p+1:ℕ):ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ p)
  have h3 : log (↑(p+1:ℕ):ℝ) ≤ log B := Real.log_le_log (by positivity) (by exact_mod_cast hle)
  have h4 : (90:ℝ) ≤ i := by exact_mod_cast hi
  have h5 : log (↑(p+1:ℕ):ℝ) ≤ log ((X:ℝ)/M) := by nlinarith
  have h6 := (Real.log_le_log_iff (by positivity) (by positivity)).mp h5
  rw [le_div_iff₀ (by positivity),mul_comm] at h6
  have hx' : M*(p+1) ≤ X := by exact_mod_cast h6
  apply hold _ _ _ _ (by positivity) hx' _ _ up
  · intro q hq
    have hq' := small_spec.mp hq
    refine Nat.coprime_mul_iff_left.mpr ⟨hco q (small_mono (by omega) hq),?_⟩
    exact (Nat.coprime_primes hpi.1 hq'.2.1.1).mpr (by omega)
  · rw [Nat.cast_mul,←div_div,Real.log_div (by positivity) (by positivity),
      Nat.cast_sub (by omega : 40 ≤ i)]
    push_cast only [Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left (h2.trans h3)
      (by linarith : (0:ℝ) ≤ (i:ℝ)-40)]

lemma propagate {m m' θ d d' f g e : ℝ} (hm : 0 ≤ m) (he : 0 ≤ e)
    (hg : 0 ≤ g) (h1 : m-m' ≤ θ*m)
    (h2 : d' ≤ d + (m-m')*e) (h3 : d ≤ m*f)
    (h4 : f + θ*e ≤ (1-θ)*g) : d' ≤ m'*g := by
  linarith [mul_le_mul_of_nonneg_right h1 he,mul_le_mul_of_nonneg_right h1 hg,
    mul_le_mul_of_nonneg_left h4 hm]


lemma next_level {c : ℝ} (hc : bot ≤ c) (hold : holds (c+delta))
    {i : ℕ} (hi : 50 ≤ i) (hh : i < 2400) : ∀ᶠ B : ℕ in atTop, level c i B := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp hold
  filter_upwards [cut hi hh m] with B h
  obtain ⟨b,hb,hb1,hb',hx,hd⟩ := h
  intro n X M a hM hX hco hsize up
  have hc' := hc.trans (le_add_of_nonneg_right delta_pos.le (a := c))
  have hc0 := bot_pos.trans_le hc
  obtain ⟨h1,h2,h3⟩ := steps hi hh hc
  by_cases h0 : up = false ∧ lo i = Sift.unit
  · rw [h0.1]
    exact simple_lower hc h0.2 ..
  have hl : (c+delta)*seq up (i+1) + tol i*((c+delta)*seq (!up) (i-40)) ≤
      (1-tol i)*(c*seq up i) := by
    cases up
    · exact (h2.resolve_left fun he => h0 ⟨rfl,he⟩).2
    · exact h1
  have hp (p : ℕ) (hbp : b ≤ p) (hpr : p+1 ∈ small B) (r : ℕ) :
      drift (!up) n X (M*(p+1)) r p ≤ mass n X (M*(p+1)) p*((c+delta)*seq (!up) (i-40)) := by
    by_cases he : 90 ≤ i
    · exact lifted hc' hb1 hbp hpr hM hX hco he hsize
        (hm p (hb.trans hbp) (i-40) (mem_Icc.mpr (by constructor <;> omega))) r _
    · have ht : up = true := by
        cases up
        · exact False.elim (h0 ⟨rfl,h2.resolve_right fun h => he h.1⟩)
        · rfl
      rw [ht]
      exact simple_lower hc' (h3 (by omega)) ..
  obtain ⟨_,h4,h5⟩ := walk hb1 hb' hco a hp
  have h6 := hm b hb (i+1) (mem_Icc.mpr (by constructor <;> omega)) n X M a hM hX
    (fun p h => hco p (small_mono hb' h)) (by rw [Nat.cast_succ];exact hx.trans hsize) up
  have hp0 := delta_pos
  refine propagate (mass_nn ..) (by positivity) (by positivity) ?_ h5 h6 hl
  apply le_of_mul_le_mul_right _ (Real.log_pos (by exact_mod_cast hb1 : (1:ℝ) < b))
  exact h4.trans ((mul_le_mul_of_nonneg_left hd (mass_nn ..)).trans_eq (by ring))

#check Filter.eventually_all_finset
#check Filter.eventually_all_finite
#check exists_nat_gt

end
end A270706.Grid
