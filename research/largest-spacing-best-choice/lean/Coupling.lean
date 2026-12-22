import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open MeasureTheory Set

namespace Spacing
variable {Ω : Type*}

-- Times 0,...,N. Observation N never enters an optional decision.
abbrev Stream (Ω : Type*) := ℕ → Ω → ℝ

abbrev history (Y : Stream Ω) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ j : ℕ, ⨆ _ : j ≤ k, MeasurableSpace.comap (Y j) inferInstance

def legal (N : ℕ) (Y : Stream Ω) (τ : Ω → ℕ) : Prop :=
  (∀ ω, τ ω ≤ N) ∧ ∀ k < N, MeasurableSet[history Y k] {ω | τ ω ≤ k}

structure Split (N : ℕ) (E D S : Stream Ω) : Prop where
  start : ∀ ω, S 0 ω = 1
  pos : ∀ i ≤ N, ∀ ω, 0 < S i ω
  step : ∀ i < N, ∀ ω, S (i+1) ω = S i ω * Real.exp (-(E i ω / ((N-i : ℕ) : ℝ)))
  take : ∀ i < N, ∀ ω, D i ω = S i ω - S (i+1) ω
  last : ∀ ω, D N ω = S N ω

variable {N : ℕ} {E D S : Stream Ω}

lemma seen (Y : Stream Ω) {j k : ℕ} (h : j ≤ k) :
    Measurable[history Y k] (Y j) :=
  measurable_iff_comap_le.mpr (le_iSup_of_le j (le_iSup_of_le h le_rfl))

lemma Split.inverse (s : Split N E D S) {i : ℕ} (hi : i < N) (ω : Ω) :
    E i ω = - Real.log (S (i+1) ω / S i ω) * ((N-i : ℕ) : ℝ) := by
  have hp := (s.pos i hi.le ω).ne'
  have hm : ((N-i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hi).ne'
  rw [s.step i hi, mul_div_cancel_left₀ _ hp, Real.log_exp, neg_neg, div_mul_cancel₀ _ hm]

theorem Split.histories (s : Split N E D S) {k : ℕ} (hk : k < N) :
    history D k = history E k := by
  have hS (j : ℕ) (hj : j ≤ k+1) :
      Measurable[history E k] (S j) ∧ Measurable[history D k] (S j) := by
    induction j with
    | zero =>
      rw [show S 0 = fun _ => 1 from funext s.start]
      exact ⟨measurable_const, measurable_const⟩
    | succ i ih =>
      have ik : i ≤ k := Nat.le_of_succ_le_succ hj
      have hi := lt_of_le_of_lt ik hk
      obtain ⟨he, hd⟩ := ih (Nat.le_trans ik (Nat.le_succ _))
      constructor
      · rw [show S (i+1) = _ from funext (s.step i hi)]
        exact he.mul (((seen E ik).div_const _).neg.exp)
      · rw [show S (i+1) = fun ω => S i ω - D i ω by
              funext ω; rw [s.take i hi]; ring]
        exact hd.sub (seen D ik)
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun ik => measurable_iff_comap_le.mp ?_
    rw [show D i = _ from funext (s.take i (lt_of_le_of_lt ik hk))]
    exact (hS i (Nat.le.step ik)).1.sub (hS (i+1) (Nat.succ_le_succ ik)).1
  · refine iSup_le fun i => iSup_le fun ik => measurable_iff_comap_le.mp ?_
    rw [show E i = _ from funext (s.inverse (lt_of_le_of_lt ik hk))]
    exact (((hS (i+1) (Nat.succ_le_succ ik)).2.div
      (hS i (Nat.le.step ik)).2).log.neg).mul_const _

theorem Split.rules (s : Split N E D S) (τ : Ω → ℕ) :
    legal N D τ ↔ legal N E τ := by
  unfold legal
  refine and_congr_right fun _ => forall_congr' fun k => forall_congr' fun hk => ?_
  rw [s.histories hk]

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

noncomputable def value (N : ℕ) (Y : Stream Ω) (winner : Ω → ℕ) : ℝ :=
  sSup {p : ℝ | ∃ τ, legal N Y τ ∧ μ.real {ω | τ ω = winner ω} = p}

lemma value_le {Y Z : Stream Ω} {I J : Ω → ℕ}
    (transfer : ∀ τ, legal N Y τ → legal N Z τ) :
    value μ N Y I ≤ value μ N Z J + μ.real {ω | I ω ≠ J ω} := by
  have force (Y : Stream Ω) : legal N Y (fun _ => N) := by
    refine ⟨fun _ => le_rfl, fun k hk => ?_⟩
    simp [Nat.not_le_of_lt hk]
  apply csSup_le
  · exact ⟨_, _, force Y, rfl⟩
  rintro _ ⟨τ, hτ, rfl⟩
  have le : μ.real {ω | τ ω = J ω} ≤ value μ N Z J := by
    unfold value
    refine le_csSup ?_ ⟨τ, transfer τ hτ, rfl⟩
    refine ⟨μ.real univ, ?_⟩
    rintro _ ⟨σ, _, rfl⟩
    exact measureReal_mono (subset_univ _)
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add_left le _))
  intro ω h
  simp only [mem_ofPred, mem_union] at *
  by_cases hij : I ω = J ω
  · exact Or.inl (h.trans hij)
  · exact Or.inr hij

theorem comparison (s : Split N E D S) (I J : Ω → ℕ) :
    |value μ N D I - value μ N E J| ≤ μ.real {ω | I ω ≠ J ω} := by
  have h₁ := value_le μ (I:=I) (J:=J) (fun τ => (s.rules τ).mp)
  have h₂ := value_le μ (I:=J) (J:=I) (fun τ => (s.rules τ).mpr)
  rw [show {ω | J ω ≠ I ω} = {ω | I ω ≠ J ω} by ext; simp [ne_comm]] at h₂
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

-- A is a lower bound on the gap to every other coordinate.
def Gap (N : ℕ) (X : Stream Ω) (I : Ω → ℕ) (A : Ω → ℝ) : Prop :=
  ∀ ω, I ω ≤ N ∧ 0 ≤ A ω ∧ ∀ j ≤ N, I ω ≠ j → A ω ≤ X (I ω) ω - X j ω

def risk (X Y : Stream Ω) (I : Ω → ℕ) (A : Ω → ℝ) : Set Ω :=
  {ω | A ω ≤ (X (I ω) ω - Y (I ω) ω)}

theorem gapBound {X Y : Stream Ω} {I J : Ω → ℕ} {A B : Ω → ℝ}
    (hx : Gap N X I A) (hy : Gap N Y J B) :
    μ.real {ω | I ω ≠ J ω} ≤ μ.real (risk X Y I A) + μ.real (risk Y X J B) := by
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro ω h
  change I ω ≠ J ω at h
  change A ω ≤ _ ∨ B ω ≤ _
  have a := (hx ω).2.2 _ (hy ω).1 h
  have b := (hy ω).2.2 _ (hx ω).1 (Ne.symm h)
  by_contra! h'
  linarith [h'.1,h'.2]

-- Deterministic estimates used before conditioning on the nonwinning variables.
lemma capped {z w m d L : ℝ} (hz : 0 ≤ z) (hL : z ≤ L) (hm : 0 < m) (hd : 0 ≤ d)
    (h : m * (z - w) ≤ z * (d + z)) :
    z - w ≤ L * (d + L) / m := by
  rw [le_div_iff₀ hm, mul_comm]
  exact h.trans (mul_le_mul hL (by linarith) (by linarith) (hz.trans hL))

lemma xError {z m t L : ℝ} (hz : 0 ≤ z) (hL : z ≤ L) (hm : 0 < m) (ht : 0 < t) :
    z - m * Real.log (1 + z/t) ≤ L * (max (t-m) 0 + L) / m := by
  apply capped hz hL hm (le_max_right _ _)
  have ht' : 0 < t+z := by linarith
  have hl := Real.log_le_sub_one_of_pos (show 0 < (1 + z/t)⁻¹ by positivity)
  rw [Real.log_inv, show (1 + z/t)⁻¹ = t/(t+z) by field_simp] at hl
  have lb : z/(t+z) ≤ Real.log (1+z/t) := by
    have he : z/(t+z)+t/(t+z)=1 := by field_simp; ring
    linarith
  have hs := le_max_left (t-m) (0:ℝ)
  have hq : m * (z - m * (z/(t+z))) ≤ z * (t+z-m) := by
    rw [show m * (z - m * (z/(t+z))) =
        z * (t+z-m) - z * (t+z-m)^2 / (t+z) by field_simp; ring]
    exact sub_le_self _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left lb (sq_nonneg m), mul_le_mul_of_nonneg_left hs hz]

lemma eError {z m a L : ℝ} (hz : 0 ≤ z) (hL : z ≤ L) (hm : 0 < m) (ha : 0 < a) :
    z - a * (1 - Real.exp (-(z/m))) ≤ L * (max (m-a) 0 + L) / m := by
  apply capped hz hL hm (le_max_right _ _)
  have hm' : 0 < m+z := by linarith
  have lb : z/(m+z) ≤ 1 - Real.exp (-(z/m)) := by
    rw [Real.exp_neg]
    have hh := one_div_le_one_div_of_le (show 0 < z/m+1 by positivity)
      (Real.add_one_le_exp (z/m))
    rw [one_div, show 1/(z/m+1) = m/(m+z) by field_simp; ring] at hh
    have he : z/(m+z)+m/(m+z)=1 := by field_simp; ring
    linarith
  have hs := le_max_left (m-a) (0:ℝ)
  have hq : m * (z - a * (z/(m+z))) ≤ m * z / (m+z) * (max (m-a) 0 + z) := by
    rw [show m * (z - a * (z/(m+z))) = m * z / (m+z) * (m-a+z) by field_simp; ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hq' : m*z/(m+z) ≤ z := by rw [div_le_iff₀ hm']; nlinarith
  have h := hq.trans (mul_le_mul_of_nonneg_right hq' (add_nonneg (le_max_right _ _) hz))
  nlinarith [mul_le_mul_of_nonneg_left lb (mul_nonneg hm.le ha.le)]


noncomputable def scaled (G : Ω → ℝ) (D : Stream Ω) : Stream Ω :=
  fun i ω => G ω * D i ω

noncomputable def radius (N : ℕ) (L : ℝ) (d : Stream Ω) : Stream Ω :=
  fun i ω => L * (d i ω + L) / ((N-i : ℕ) : ℝ)

noncomputable def excess (N : ℕ) (G : Ω → ℝ) (S : Stream Ω) : Stream Ω :=
  fun i ω => max (G ω * S (i+1) ω - ((N-i : ℕ) : ℝ)) 0

noncomputable def deficit (N : ℕ) (G : Ω → ℝ) (S : Stream Ω) : Stream Ω :=
  fun i ω => max (((N-i : ℕ) : ℝ) - G ω * S i ω) 0

omit [MeasurableSpace Ω] in
lemma distortion {G : Ω → ℝ} (s : Split N E D S) (g : ∀ ω, 0 < G ω)
    (e : ∀ i < N, ∀ ω, 0 ≤ E i ω) (L : ℝ) (i : ℕ) (hi : i < N) (ω : Ω) :
    (scaled G D i ω ≤ L → scaled G D i ω - E i ω ≤ radius N L (excess N G S) i ω) ∧
    (E i ω ≤ L → E i ω - scaled G D i ω ≤ radius N L (deficit N G S) i ω) := by
  have hm : 0 < ((N-i : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hi
  have ha := s.pos i hi.le ω
  have ht := s.pos (i+1) hi ω
  have hg := g ω
  have he := e i hi ω
  have hd : 0 ≤ scaled G D i ω := by
    have hu := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg he hm.le))
    unfold scaled
    rw [s.take i hi, s.step i hi]
    exact mul_nonneg hg.le (sub_nonneg.mpr (mul_le_of_le_one_right ha.le hu))
  constructor
  · intro hl
    have h := xError hd hl hm (mul_pos hg ht)
    have id : 1 + scaled G D i ω / (G ω * S (i+1) ω) = (S (i+1) ω / S i ω)⁻¹ := by
      unfold scaled
      rw [s.take i hi]
      field_simp
      ring
    rw [id, Real.log_inv, mul_comm _ (-Real.log _), ← s.inverse hi ω] at h
    exact h
  · intro hl
    have h := eError he hl hm (mul_pos hg ha)
    have id : scaled G D i ω =
        G ω * S i ω * (1 - Real.exp (-(E i ω / ((N-i : ℕ) : ℝ)))) := by
      unfold scaled
      rw [s.take i hi, s.step i hi]
      ring
    rw [id]
    exact h

-- Probability inputs for a single marginal law.
structure Marginal (N : ℕ) (L tail : ℝ) (cost : ℕ → ℝ)
    (X : Stream Ω) (I : Ω → ℕ) (A : Ω → ℝ) (R : Stream Ω) : Prop where
  gap : Gap N X I A
  exception : μ.real {ω | I ω = N ∨ L < X (I ω) ω} ≤ tail
  small : ∀ i < N, μ.real {ω | I ω = i ∧ A ω ≤ R i ω} ≤ cost i

lemma marginalBound {L tail : ℝ} {cost : ℕ → ℝ} {X Y R : Stream Ω}
    {I : Ω → ℕ} {A : Ω → ℝ} (h : Marginal μ N L tail cost X I A R)
    (err : ∀ i < N, ∀ ω, X i ω ≤ L → X i ω - Y i ω ≤ R i ω) :
    μ.real (risk X Y I A) ≤ tail + ∑ i ∈ Finset.range N, cost i := by
  let bad := {ω | I ω = N ∨ L < X (I ω) ω}
  let small := fun i => {ω | I ω = i ∧ A ω ≤ R i ω}
  have sub : risk X Y I A ⊆ bad ∪ ⋃ i ∈ Finset.range N, small i := by
    intro ω hω
    by_cases b : I ω = N ∨ L < X (I ω) ω
    · exact Or.inl b
    push Not at b
    have hi := lt_of_le_of_ne (h.gap ω).1 b.1
    exact Or.inr (mem_iUnion₂.mpr ⟨I ω, Finset.mem_range.mpr hi, rfl,
      le_trans hω (err _ hi ω b.2)⟩)
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (add_le_add h.exception ?_))
  exact (measureReal_biUnion_finset_le _ small).trans
    (Finset.sum_le_sum fun i hi => h.small i (Finset.mem_range.mp hi))

theorem reduction {G : Ω → ℝ} {L tail : ℝ} {cost : ℕ → ℝ} {I K : Ω → ℕ}
    {A B : Ω → ℝ} (s : Split N E D S) (g : ∀ ω, 0 < G ω)
    (e : ∀ i < N, ∀ ω, 0 ≤ E i ω)
    (hx : Marginal μ N L tail cost (scaled G D) I A (radius N L (excess N G S)))
    (he : Marginal μ N L tail cost E K B (radius N L (deficit N G S))) :
    |value μ N D I - value μ N E K| ≤ 2 * (tail + ∑ i ∈ Finset.range N, cost i) := by
  refine (comparison μ s I K).trans ((gapBound μ hx.gap he.gap).trans ?_)
  rw [two_mul]
  exact add_le_add (marginalBound μ hx (fun i hi ω => (distortion s g e L i hi ω).1))
    (marginalBound μ he (fun i hi ω => (distortion s g e L i hi ω).2))

#print axioms comparison
#print axioms gapBound
#print axioms distortion
#print axioms reduction
end Spacing
