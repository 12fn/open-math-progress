import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Quaternion

/-! Times and signed areas in units of 2π. The offset is 1/5. -/
namespace Gate
open Real Quaternion
noncomputable section

def freq : ℝ := √(26/25 : ℝ)
def turns (t a : ℝ) : ℝ := √(a^2 + (t/5)^2)
def target (p a : ℝ) : Prop := ∃ j : ℤ, a = p + j
def Constant (p t a : ℝ) : Prop :=
  0 < t ∧ |a| ≤ t ∧ target p a ∧ sin (π * turns t a) = 0

def best (p : ℝ) : ℝ := 5 * √(1-p^2)

theorem freq_sq : freq ^ 2 = 26/25 := Real.sq_sqrt (by norm_num)
theorem freq_bounds : 1019/1000 < freq ∧ freq < 51/50 := by
  have h : 0 ≤ freq := sqrt_nonneg _
  constructor <;> nlinarith [freq_sq]

lemma full (t a : ℝ) (e : a^2 + (t/5)^2 = 1) :
    sin (π * turns t a) = 0 := by
  simp [turns, e]

theorem best_ok {p : ℝ} (hp : 0 < p) (hu : p ≤ 1/400) :
    Constant p (best p) p ∧ 4 < best p ∧ best p ≤ 5 := by
  have hr : 0 ≤ 1 - p^2 := by nlinarith
  have he := Real.sq_sqrt hr
  have hn := Real.sqrt_nonneg (1 - p^2)
  have lo : 4 < best p := by unfold best; nlinarith
  refine ⟨⟨by linarith, ?_, ⟨0, by simp⟩, full _ _ ?_⟩, lo, ?_⟩
  · rw [abs_of_pos hp]; linarith
  · unfold best; linarith
  · unfold best; nlinarith

theorem lower {p t a : ℝ} (hp : 0 < p) (hu : p ≤ 1/400)
    (hc : Constant p t a) : best p ≤ t := by
  obtain ⟨ht, ha, ⟨j, rfl⟩, hz⟩ := hc
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hz
  have en : (n : ℝ) = turns t (p + j) := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    rw [hn, mul_comm]
  have pos : (0 : ℝ) < n := by rw [en]; unfold turns; positivity
  have h1 : (1 : ℝ) ≤ n := by
    have : (0 : ℤ) < n := by exact_mod_cast pos
    have : (1 : ℤ) ≤ n := by omega
    exact_mod_cast this
  have eq : (n : ℝ)^2 = (p + j)^2 + (t/5)^2 := by
    rw [en]; exact Real.sq_sqrt (by positivity)
  have hsq := (sq_le_sq₀ (abs_nonneg _) ht.le).mpr ha
  rw [sq_abs] at hsq
  have hgap : |p + (j : ℝ)| < (n : ℝ) - p := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by linarith : 0 ≤ (n : ℝ) - p)).mp
    rw [sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) pos.le,
      mul_nonneg (sub_nonneg.mpr h1) pos.le]
  rw [abs_lt] at hgap
  have jl : -n < j := by
    have : -(n : ℝ) < j := by linarith
    exact_mod_cast this
  have ju : j < n := by
    have : (j : ℝ) < n := by linarith
    exact_mod_cast this
  have jl' : -(n : ℝ) + 1 ≤ j := by exact_mod_cast (show -n + 1 ≤ j by omega)
  have ju' : (j : ℝ) ≤ n - 1 := by exact_mod_cast (show j ≤ n - 1 by omega)
  have hj : (p + j)^2 ≤ (n - 1 + p)^2 := by
    rw [← sq_abs (p + j)]
    apply (sq_le_sq₀ (abs_nonneg _) (by linarith : 0 ≤ (n : ℝ) - 1 + p)).mpr
    rw [abs_le]; constructor <;> linarith
  unfold best
  have hr : 0 ≤ 1 - p^2 := by nlinarith
  apply (sq_le_sq₀ (by positivity) ht.le).mp
  nlinarith [Real.sq_sqrt hr, mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 1-p by linarith)]

/-- The detuned lift of a saturated pulse, with sign s. -/
def bang (s t : ℝ) : ℍ[ℝ] :=
  ⟨cos (π * freq * t), -s * sin (π * freq * t) / freq, 0,
      -sin (π * freq * t) / (5 * freq)⟩

lemma unitBang (s t : ℝ) (hs : s^2 = 1) : normSq (bang s t) = 1 := by
  rw [normSq_def']
  simp only [bang]
  have hf : 0 < freq := by linarith [freq_bounds.1]
  field_simp
  ring_nf
  rw [hs, freq_sq]
  linarith [sin_sq_add_cos_sq (freq * π * t)]

lemma pair (a b : ℝ) (h :
    25 * cos (π*freq*(a-b)) + cos (π*freq*(a+b)) = 0) :
    (bang (-1) b * bang 1 a)^2 = -1 := by
  have hr : (bang (-1) b * bang 1 a).re = 0 := by
    rw [re_mul]
    simp only [bang]
    rw [mul_sub, mul_add, cos_sub, cos_add] at h
    have hf : 0 < freq := by linarith [freq_bounds.1]
    field_simp
    ring_nf
    rw [freq_sq]
    rw [mul_comm π freq] at h
    linarith
  have hs := Quaternion.sq_eq_neg_normSq.mpr hr
  rw [map_mul, unitBang (-1) b (by norm_num), unitBang 1 a (by norm_num)] at hs
  simpa using hs

def Four (p a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ target p (2*(a-b)) ∧ (bang (-1) b * bang 1 a)^2 = -1

lemma cos_bound {p : ℝ} (hp : 0 < p) (hu : p ≤ 1/400) :
    -1 ≤ -25 * cos (π * freq * ((p+1)/2)) ∧
    -25 * cos (π * freq * ((p+1)/2)) ≤ 1 := by
  let x := π * freq * ((p+1)/2) - π/2
  have he : π * freq * ((p+1)/2) = π/2 + x := by unfold x; ring
  rw [he, cos_add, cos_pi_div_two, sin_pi_div_two]
  obtain ⟨hl, hh⟩ := freq_bounds
  have hb : 1 < freq*(p+1) ∧ freq*(p+1) < 1023/1000 := by
    constructor <;> nlinarith
  have xl : 0 ≤ x := by unfold x; nlinarith [pi_pos]
  have xu : x ≤ 1/25 := by unfold x; nlinarith [pi_pos, pi_lt_d2]
  have sx := sin_nonneg_of_nonneg_of_le_pi xl (by linarith [pi_gt_three])
  constructor <;> linarith [Real.sin_le xl]

theorem four_beats_constants {p : ℝ} (hp : 0 < p) (hu : p ≤ 1/400) :
    freq * p < 1 ∧ ∃ a b, Four p a b ∧ 2*(a-b) = p+1 ∧ 2*(a+b) < 4 ∧
      ∀ t c, Constant p t c → 2*(a+b) < t := by
  obtain ⟨hl, hh⟩ := freq_bounds
  have hf : 0 < freq := by linarith
  have hpf : 0 < π * freq := by positivity
  let d := (p+1)/2
  let c := -25 * cos (π*freq*d)
  let s := (2*π - arccos c) / (π*freq)
  have hs : π*freq*s = 2*π - arccos c := by
    unfold s; field_simp
  have hd : d < s := by
    apply (lt_div_iff₀ hpf).mpr
    have he : d*freq < 1 := by unfold d; nlinarith
    nlinarith [pi_pos, arccos_le_pi c]
  have hs' : s < 2 := by
    apply (div_lt_iff₀ hpf).mpr
    nlinarith [pi_pos, arccos_nonneg c]
  have hd0 : 0 < d := by unfold d; positivity
  let a := (s+d)/2
  let b := (s-d)/2
  have sub : a-b = d := by unfold a b; ring
  have add : a+b = s := by unfold a b; ring
  refine ⟨by nlinarith, a, b, ⟨by linarith, by linarith, ⟨1, ?_⟩, pair a b ?_⟩,
    by rw [sub]; unfold d; ring, by linarith, ?_⟩
  · rw [sub]; unfold d; norm_num; ring
  · rw [sub, add, hs, cos_two_pi_sub, cos_arccos (cos_bound hp hu).1 (cos_bound hp hu).2]
    unfold d
    ring
  · intro t v h
    linarith [lower hp hu h, (best_ok hp hu).2.1]

#print axioms four_beats_constants

def cycleTime : ℝ := 1 / freq

theorem two_fixed_area {p : ℝ} (hp : 0 < p) (hu : p ≤ 1/400) :
    ∃ t a, 0 < cycleTime ∧ 0 < t ∧ |a| < t ∧ cycleTime + a = p ∧
      turns cycleTime cycleTime = 1 ∧ turns t a = 1 ∧ cycleTime + t < 5/2 ∧
      ∀ s b, Constant p s b → cycleTime + t < s := by
  obtain ⟨hl, hh⟩ := freq_bounds
  have hf : 0 < freq := by linarith
  have lo : 98/100 < cycleTime := by
    apply (lt_div_iff₀ hf).mpr; linarith
  have hi : cycleTime < 1 := by
    apply (div_lt_iff₀ hf).mpr; linarith
  have e : cycleTime^2 + (cycleTime/5)^2 = 1 := by
    unfold cycleTime; field_simp; linarith [freq_sq]
  let a := p - cycleTime
  have aa : a^2 < cycleTime^2 := by unfold a; nlinarith
  have ab : 97/100 < -a := by unfold a; linarith
  have hr : 0 ≤ 1-a^2 := by nlinarith
  let t := 5*√(1-a^2)
  have ht : 0 ≤ t := by unfold t; positivity
  have te : a^2 + (t/5)^2 = 1 := by unfold t; linarith [Real.sq_sqrt hr]
  have ha : |a| < t := by
    apply (sq_lt_sq₀ (abs_nonneg _) ht).mp
    rw [sq_abs]; linarith
  have th : t < 3/2 := by nlinarith
  refine ⟨t, a, by linarith, lt_of_le_of_lt (abs_nonneg a) ha, ha, by unfold a; ring,
    ?_, ?_, by linarith, ?_⟩
  · simp [turns, e]
  · simp [turns, te]
  · intro s b hc
    linarith [lower hp hu hc, (best_ok hp hu).2.1]

#print axioms best_ok
#print axioms lower
#print axioms two_fixed_area

/- The two lifts for one pulse, with time t and signed area a. -/
def resonant (a : ℝ) : ℍ[ℝ] := ⟨cos (π*a), -sin (π*a), 0, 0⟩

def detuned (t a : ℝ) : ℍ[ℝ] :=
  ⟨cos (π * turns t a), -a * sin (π * turns t a) / turns t a, 0,
    -(t/5) * sin (π * turns t a) / turns t a⟩

def Meets (p : ℝ) (q r : ℍ[ℝ]) : Prop :=
  (q = resonant p ∨ q = -resonant p) ∧ (r = 1 ∨ r = -1)

lemma res_mul (a b : ℝ) : resonant a * resonant b = resonant (a+b) := by
  apply Quaternion.ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul] <;> simp [resonant, mul_add, cos_add, sin_add]

lemma sat {s t : ℝ} (hs : s^2 = 1) (ht : 0 < t) :
    detuned t (s*t) = bang s t := by
  have hf : 0 < freq := by linarith [freq_bounds.1]
  have he : turns t (s*t) = freq*t := by
    unfold turns
    rw [← Real.sqrt_sq (show 0 ≤ freq*t by positivity)]
    congr 1
    rw [mul_pow, mul_pow, hs, freq_sq]
    ring
  ext <;> simp [detuned, bang, he, ← mul_assoc] <;> field_simp

lemma one_turn {t a : ℝ} (h : turns t a = 1) : detuned t a = -1 := by
  ext <;> simp [detuned, h]

lemma necessary {p t a : ℝ} (ht : 0 < t) (ha : |a| ≤ t)
    (h : Meets p (resonant a) (detuned t a)) : Constant p t a := by
  obtain ⟨h1, h2⟩ := h
  have hz : sin (π*a - π*p) = 0 := by
    rw [sin_sub]
    rcases h1 with h|h
    · have e := congrArg (fun q : ℍ[ℝ] => q.re) h
      have g := congrArg (fun q : ℍ[ℝ] => q.imI) h
      change cos (π*a) = cos (π*p) at e
      change -sin (π*a) = -sin (π*p) at g
      rw [e, neg_inj.mp g]; ring
    · have e := congrArg (fun q : ℍ[ℝ] => q.re) h
      have g := congrArg (fun q : ℍ[ℝ] => q.imI) h
      change cos (π*a) = -cos (π*p) at e
      change -sin (π*a) = - -sin (π*p) at g
      rw [e, neg_inj.mp g]; ring
  obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.mp hz
  refine ⟨ht, ha, ⟨j, ?_⟩, ?_⟩
  · apply mul_left_cancel₀ Real.pi_ne_zero
    linarith
  · have hk : (detuned t a).imK = 0 := by rcases h2 with h|h <;> simp [h]
    have hn : 0 < turns t a := by unfold turns; positivity
    simp only [detuned] at hk
    field_simp at hk
    simpa [ht.ne'] using hk

theorem lift_comparison {p : ℝ} (hp : 0 < p) (hu : p ≤ 1/400) :
    freq * p < 1 ∧
    Meets p (resonant p) (detuned (best p) p) ∧ |p| ≤ best p ∧ 0 < best p ∧
    (∀ t c, 0 < t → |c| ≤ t → Meets p (resonant c) (detuned t c) → best p ≤ t) ∧
    (∃ a b, 0 < a ∧ 0 < b ∧ 2*(a+b) < best p ∧
      Meets p ((resonant (-b) * resonant a)^2) ((detuned b (-b) * detuned a a)^2)) ∧
    (∃ t c, 0 < cycleTime ∧ 0 < t ∧ |c| < t ∧ cycleTime + c = p ∧ cycleTime+t < best p ∧
      Meets p (resonant c * resonant cycleTime)
        (detuned t c * detuned cycleTime cycleTime)) := by
  obtain ⟨cut, a, b, ⟨ha, hb, _, hpair⟩, wind, _, hf⟩ := four_beats_constants hp hu
  have bc := (best_ok hp hu).1
  obtain ⟨t, c, hl, ht, hc, area, h₁, h₂, _, htime⟩ := two_fixed_area hp hu
  refine ⟨cut, ⟨Or.inl rfl, Or.inr (one_turn ?_)⟩, bc.2.1, bc.1,
    fun _ _ h k l => lower hp hu (necessary h k l), ?_,
    ⟨t, c, hl, ht, hc, area, htime _ _ bc, ?_⟩⟩
  · have hr := Real.sq_sqrt (show 0 ≤ 1-p^2 by nlinarith)
    unfold turns best
    rw [show p^2 + (5*√(1-p^2)/5)^2 = 1 by linarith, sqrt_one]
  · refine ⟨a, b, ha, hb, hf _ _ bc, Or.inr ?_, ?_⟩
    · rw [res_mul, sq, res_mul, show -b+a+(-b+a) = p+1 by linarith]
      apply Quaternion.ext <;> simp only [re_neg, imI_neg, imJ_neg, imK_neg] <;> simp [resonant, mul_add, cos_add, sin_add]
    · have hneg := sat (s := -1) (by norm_num) hb
      have hpos := sat (s := 1) (by norm_num) ha
      rw [neg_one_mul] at hneg
      rw [one_mul] at hpos
      exact Or.inr (by rw [hneg, hpos, hpair])
  · rw [res_mul, add_comm c, area, one_turn h₁, one_turn h₂]
    have hm : (-1 : ℍ[ℝ]) * (-1) = 1 := (neg_mul_neg (1 : ℍ[ℝ]) 1).trans (one_mul _)
    exact ⟨Or.inl rfl, Or.inl hm⟩

#print axioms lift_comparison
end
end Gate
