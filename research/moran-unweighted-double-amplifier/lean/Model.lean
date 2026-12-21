import Mathlib

/-! Finite horizon fixation probabilities and strict drift comparison. -/
open Finset Filter Topology
noncomputable section
namespace Moran
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

abbrev State (V : Type) := V → Bool

def bit (x : State V) (v : V) : ℝ := if x v then 1 else 0
def move (x : State V) (v u : V) : State V := Function.update x v (x u)
def seed (v : V) : State V := fun i => decide (i = v)
def mixed (x : State V) := ∃ i j, x i = true ∧ x j = false
def Avg (f : State V → ℝ) := (∑ v, f (seed v)) / Fintype.card V

abbrev Rates (V : Type) := State V → V → V → ℝ
variable (R : Rates V)
def total (x : State V) := ∑ v, ∑ u, R x v u
def step (f : State V → ℝ) (x : State V) :=
  (∑ v, ∑ u, R x v u * f (move x v u)) / total R x
def drift (f : State V → ℝ) (x : State V) :=
  ∑ v, ∑ u, R x v u * (f (move x v u) - f x)
def hit : ℕ → State V → ℝ
  | 0, x => if x = (fun _ => true) then 1 else 0
  | t+1, x => step R (hit t) x
def fixProb (x : State V) := ⨆ t, hit R t x

structure Good : Prop where
  nn : ∀ x v u, 0 ≤ R x v u
  pos : ∀ x, 0 < total R x

variable {R}
omit [Nonempty V] in
theorem constant_step (h : Good R) (f : State V → ℝ) (b : Bool) :
    step R f (fun _ => b) = f (fun _ => b) := by
  have e (v u : V) : move (fun _ => b) v u = (fun _ => b) := by
    ext i
    simp [move, Function.update_apply]
  simp only [step, e, ← sum_mul]
  exact mul_div_cancel_left₀ _ (h.pos _).ne'

theorem homogeneous (h : Good R) (b : Bool) :
    fixProb R (fun _ => b) = if b then 1 else 0 := by
  have l (t : ℕ) : hit R t (fun _ => b) = if b then 1 else 0 := by
    induction t with
    | zero =>
      cases b
      · have n : (fun _ : V => false) ≠ (fun _ => true) :=
          fun e => by simpa using congrFun e (Classical.arbitrary V)
        simp [hit, n]
      · simp [hit]
    | succ t ih => rw [hit, constant_step h, ih]
  simp [fixProb, l]

omit [Nonempty V] in
theorem harmonic (h : Good R) (x : State V) : drift R (fixProb R) x = 0 := by
  have mono {f g : State V → ℝ} (a : f ≤ g) : step R f ≤ step R g := by
    intro y
    exact div_le_div_of_nonneg_right (sum_le_sum fun v _ =>
      sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (a _) (h.nn y v u)) (h.pos y).le
  have cons (c : ℝ) : step R (fun _ => c) = (fun _ => c) := by
    funext y
    simp only [step, ← sum_mul]
    exact mul_div_cancel_left₀ _ (h.pos _).ne'
  have bnd (t : ℕ) : hit R t ≤ (fun _ => 1) := by
    induction t with
    | zero => intro y; simp [hit]; split <;> simp
    | succ t ih => exact (mono ih).trans (cons 1).le
  have up (t : ℕ) : hit R t ≤ hit R (t+1) := by
    induction t with
    | zero =>
      intro y
      rw [hit, hit]
      split
      · subst y
        rw [constant_step h]
        simp [hit]
      · have h₀ : (fun _ => (0:ℝ)) ≤ hit R 0 := by intro z; simp [hit]; split <;> simp
        exact ((cons 0).symm.le.trans (mono h₀)) y
    | succ t ih => exact mono ih
  have lim (y : State V) : Tendsto (fun t => hit R t y) atTop (𝓝 (fixProb R y)) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun t => up t y))
      ⟨1, by rintro _ ⟨n,rfl⟩; exact bnd n y⟩
  have l : Tendsto (fun t => hit R (t+1) x) atTop (𝓝 (step R (fixProb R) x)) := by
    simp only [hit, step]
    exact (tendsto_finsetSum _ (fun v _ => tendsto_finsetSum _
      (fun u _ => (lim _).const_mul _))).div_const _
  have e := tendsto_nhds_unique l ((lim x).comp (tendsto_add_atTop_nat 1))
  change step R (fixProb R) x = fixProb R x at e
  rw [step, div_eq_iff (h.pos x).ne'] at e
  simp only [drift, mul_sub, sum_sub_distrib, ← sum_mul]
  exact sub_eq_zero.mpr (e.trans (mul_comm _ _))

theorem compareDrift (h : Good R) (f : State V → ℝ) (z : ℝ)
    (hf : ∀ b : Bool, f (fun _ => b) = if b then 1 else 0)
    (hd : ∀ x, mixed x → 0 < z * drift R f x) (x : State V) :
    z * f x ≤ z * fixProb R x := by
  obtain ⟨y, _, hy⟩ := exists_max_image univ
    (fun y => z * f y - z * fixProb R y) univ_nonempty
  by_cases m : mixed y
  · have b : z * drift R f y ≤ z * drift R (fixProb R) y := by
      simp only [drift, mul_sum]
      refine sum_le_sum fun v _ => sum_le_sum fun u _ => ?_
      rw [mul_left_comm z, mul_left_comm z (R _ _ _)]
      exact mul_le_mul_of_nonneg_left (by
        linarith [hy (move y v u) (mem_univ _)]) (h.nn y v u)
    rw [harmonic h, mul_zero] at b
    exact False.elim ((hd y m).not_ge b)
  · have c : ∃ b, y = (fun _ => b) := by
      by_cases e : ∃ i, y i = true
      · obtain ⟨i, hi⟩ := e
        exact ⟨true, funext fun j => by
          cases hj : y j
          · exact (m ⟨i,j,hi,hj⟩).elim
          · rfl⟩
      · exact ⟨false, funext fun i => Bool.eq_false_iff.mpr fun hi => e ⟨i,hi⟩⟩
    obtain ⟨b, rfl⟩ := c
    have p := hy x (mem_univ x)
    rw [hf, homogeneous h, sub_self] at p
    exact sub_nonpos.mp p
end Moran
