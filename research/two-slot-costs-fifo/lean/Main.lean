import Data

noncomputable def ratio (w : ℝ) := max 2 (F w)

variable {σ : Type} {w z : ℝ} {p : Cache ℕ}

theorem general_lower (hw : 1 ≤ w) (hw' : w ≤ 3) (hp : p.1 ≠ p.2)
    {A : Rule σ} {s : σ} (hc : Comp w z A s p) : ratio w ≤ z := by
  rcases le_total w (5/3) with h|h
  · rw [ratio,max_eq_left (by unfold F; linarith : F w ≤ 2)]
    exact lower_bound verified0 (sound_low hw h true) hw (i:=0) (by decide +kernel) (by simp [InPhase]) hp hc
  · rw [ratio,max_eq_right (by unfold F; linarith : 2 ≤ F w)]
    exact lower_bound verified1 (sound_mid h hw') hw (i:=0) (by decide +kernel) (by simp [InPhase]) hp hc

variable {i : ℕ}

theorem fifo_lower (hi : i < 2) (hw : 1 ≤ w) (hp : p.1 ≠ p.2)
    (hc : Comp w z fifo i p) : ratio w ≤ z := by
  rcases le_total w 3 with h|h
  · exact general_lower hw h hp hc
  rw [ratio,max_eq_right (by unfold F; linarith : 2 ≤ F w)]
  have hh : InPhase fifo true 2 alt i i := by
    intro _
    exact ⟨id,(Nat.mod_eq_of_lt hi).symm,fun k c x hx => by simp [fifo,cycleRule,hx]⟩
  have hi6 : i < data2.length := by
    have h6 : data2.length = 6 := by decide +kernel
    omega
  exact lower_bound verified2 (sound_ray h) hw hi6 hh hp hc

theorem fifo_upper (hi : i < 2) (hw : 1 ≤ w) (hp : p.1 ≠ p.2) :
    Comp w (ratio w) fifo i p := by
  rcases le_total w (5/3) with h|h
  · rw [ratio,max_eq_left (by unfold F; linarith : F w ≤ 2)]
    exact upper_bound verified3 (sound_low hw h false) (by norm_num) hp hi
  · rw [ratio,max_eq_right (by unfold F; linarith : 2 ≤ F w)]
    exact upper_bound verified4 (sound_tang h) (by unfold F; linarith) hp hi

theorem policy_upper (hw : 3 ≤ w) (hp : p.1 ≠ p.2) :
    Comp w (G w) policy 0 p :=
  upper_bound verified5 (sound_improve hw) (by unfold G; linarith) hp (by decide)

theorem policy_lower (hw : 3 ≤ w) (hp : p.1 ≠ p.2)
    (hc : Comp w z policy 0 p) : G w ≤ z := by
  have hh : InPhase policy true 5 five 0 0 := by
    intro _
    exact ⟨id,rfl,fun k c x hx => by simp [policy,cycleRule,hx]⟩
  exact lower_bound verified6 (sound_pinned hw) (by linarith) (by decide +kernel : 0 < data6.length) hh hp hc

def Loses (i : ℕ) (w : ℝ) (p : Cache ℕ) :=
  ∃ (σ : Type) (A : Rule σ) (s : σ) (r : ℝ), Comp w r A s p ∧
    ∀ z, Comp w z fifo i p → r < z

theorem boundary (hi : i < 2) (hw : 1 ≤ w) (hp : p.1 ≠ p.2) : Loses i w p ↔ 3 < w := by
  constructor
  · rintro ⟨τ,A,s,r,hc,h⟩
    by_contra! hw'
    exact (not_lt_of_ge (general_lower hw hw' hp hc)) (h _ (fifo_upper hi hw hp))
  · intro h
    refine ⟨ℕ,policy,0,G w,policy_upper h.le hp,?_⟩
    intro z hz
    have hEvidence := (le_max_right (2:ℝ) (F w)).trans (fifo_lower hi hw hp hz)
    unfold G
    unfold F at hEvidence
    linarith

theorem first_boundary (hi : i < 2) (hp : p.1 ≠ p.2) :
    IsGLB {w : ℝ | 1 ≤ w ∧ Loses i w p} 3 ∧
    ¬ ∃ x, IsLeast {w : ℝ | 1 ≤ w ∧ Loses i w p} x := by
  constructor
  · constructor
    · intro x hx
      exact ((boundary hi hx.1 hp).mp hx.2).le
    · intro x hx
      by_contra! h
      have hw : (1:ℝ) ≤ (3+x)/2 := by linarith
      have := hx (show (3+x)/2 ∈ {w : ℝ | 1 ≤ w ∧ Loses i w p} from
        ⟨hw,(boundary hi hw hp).mpr (by linarith)⟩)
      linarith
  · rintro ⟨x,hx,hmin⟩
    have h := (boundary hi hx.1 hp).mp hx.2
    have hw : (1:ℝ) ≤ (3+x)/2 := by linarith
    have := hmin (show (3+x)/2 ∈ {w : ℝ | 1 ≤ w ∧ Loses i w p} from
      ⟨hw,(boundary hi hw hp).mpr (by linarith)⟩)
    linarith

#print axioms boundary
#print axioms first_boundary
#print axioms policy_upper
#print axioms policy_lower
#print axioms general_lower
#print axioms fifo_upper
#print axioms fifo_lower
