import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- The Bellman transform only uses one-dimensional laws.
   The pointwise prophet comparison uses the original joint law. -/
namespace Terminal
noncomputable section

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

def bell (c : ℝ) : List (Ω → ℝ) → ℕ → ℝ
  | [], 0 => 0
  | [], _+1 => c
  | _::_, 0 => 0
  | X::xs, j+1 =>
      ∫ w, max (bell c xs (j+1)) (X w + bell c xs j) ∂μ

@[simp] lemma zero (c : ℝ) (xs : List (Ω → ℝ)) : bell μ c xs 0 = 0 := by
  cases xs <;> rfl

def Good (xs : List (Ω → ℝ)) := ∀ X ∈ xs, Integrable X μ

lemma good_cons {X : Ω → ℝ} {xs} (g : Good μ (X::xs)) :
    Integrable X μ ∧ Good μ xs :=
  ⟨g X (by simp), fun Y h => g Y (List.mem_cons_of_mem X h)⟩

variable [IsProbabilityMeasure μ]

lemma intMax {X : Ω → ℝ} (h : Integrable X μ) (v b : ℝ) :
    Integrable (fun w => max v (X w + b)) μ :=
  (integrable_const v).sup (h.add (integrable_const b))

lemma intOne {X : Ω → ℝ} (h : Integrable X μ) (v : ℝ) :
    Integrable (fun w => max v (X w)) μ :=
  (integrable_const v).sup h

omit [IsProbabilityMeasure μ] in
lemma unit (c : ℝ) (xs : List (Ω → ℝ)) (X : Ω → ℝ) :
    bell μ c (X::xs) 1 = ∫ w, max (bell μ c xs 1) (X w) ∂μ := by
  rw [bell]
  simp

lemma prepend {X : Ω → ℝ} (h : Integrable X μ) (c : ℝ) (xs : List (Ω → ℝ)) (j : ℕ) :
    bell μ c xs j ≤ bell μ c (X::xs) j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [bell]
    have z := integral_mono (integrable_const (bell μ c xs (j+1)))
      (intMax μ h (bell μ c xs (j+1)) (bell μ c xs j)) (fun _ => le_max_left _ _)
    simpa using z

lemma gap {xs : List (Ω → ℝ)} (g : Good μ xs) (j : ℕ) :
    bell μ 0 xs (j+1) ≤ bell μ 0 xs 1 + bell μ 0 xs j := by
  induction xs with
  | nil => cases j <;> simp [bell]
  | cons X xs ih =>
    obtain ⟨h, hs⟩ := good_cons μ g
    calc
      _ ≤ ∫ w, max (bell μ 0 xs 1) (X w) + bell μ 0 xs j ∂μ := by
        rw [bell]
        apply integral_mono (intMax μ h _ _)
          ((intOne μ h _).add (integrable_const _))
        intro w
        simp only [Pi.add_apply]
        rw [← max_add_add_right]
        exact max_le_max (ih hs) le_rfl
      _ = bell μ 0 (X::xs) 1 + bell μ 0 xs j := by
        rw [integral_add (intOne μ h _) (integrable_const _), unit]
        simp
      _ ≤ _ := add_le_add le_rfl (prepend μ h 0 xs j)

def cap : List (Ω → ℝ) → List (Ω → ℝ)
  | [] => []
  | X::xs => (fun w => min (X w) (bell μ 0 xs 1)) :: cap xs

omit [IsProbabilityMeasure μ] in
lemma cap_step (x v b u c : ℝ) (hv : v ≤ u + b) :
    max (v+c-u) (min x u + (b+c-u)) =
    max v (x+b) + c - max u x := by
  rcases le_total x u with h|h
  · rw [min_eq_left h, max_eq_left h, ← max_add_add_right, ← max_sub_sub_right]
    congr 1
    ring
  · rw [min_eq_right h, max_eq_right h, max_eq_right (show v ≤ x+b by linarith),
      max_eq_right (show v+c-u ≤ u+(b+c-u) by linarith)]
    ring

theorem compensate {xs : List (Ω → ℝ)} (g : Good μ xs) (c : ℝ)
    (hc : bell μ 0 xs 1 ≤ c) (j : ℕ) :
    bell μ c (cap μ xs) (j+1) = bell μ 0 xs (j+1) + c - bell μ 0 xs 1 := by
  induction xs generalizing j with
  | nil => simp [cap, bell]
  | cons X xs ih =>
    obtain ⟨h, hs⟩ := good_cons μ g
    have hu := (prepend μ h 0 xs 1).trans hc
    rw [cap]
    cases j with
    | zero =>
      rw [unit, ih hs hu 0]
      simp only [Nat.zero_add, add_sub_cancel_left]
      have H : ∀ w, max c (min (X w) (bell μ 0 xs 1)) = c :=
        fun w => max_eq_left ((min_le_right _ _).trans hu)
      simp [H]
    | succ j =>
      rw [bell, ih hs hu (j+1), ih hs hu j]
      simp_rw [cap_step _ _ _ _ _ (gap μ hs (j+1))]
      rw [integral_sub,
        integral_add (intMax μ h _ _) (integrable_const c), unit μ 0 xs X,
        bell]
      · simp
      · exact (intMax μ h _ _).add (integrable_const c)
      · exact intOne μ h _

def top : List (Ω → ℝ) → ℕ → Ω → ℝ
  | [], _, _ => 0
  | _::_, 0, _ => 0
  | X::xs, j+1, w => max (top xs (j+1) w) (X w + top xs j w)

def charge : List (Ω → ℝ) → Ω → ℝ
  | [], _ => 0
  | X::xs, w => max (bell μ 0 xs 1) (X w) - bell μ 0 xs 1 + charge xs w

omit [IsProbabilityMeasure μ] in
lemma charge_nn (xs : List (Ω → ℝ)) (w : Ω) : 0 ≤ charge μ xs w := by
  induction xs with
  | nil => exact le_rfl
  | cons X xs ih =>
    rw [charge]
    exact add_nonneg (sub_nonneg.mpr (le_max_left _ _)) ih

omit [IsProbabilityMeasure μ] in
lemma loss (xs : List (Ω → ℝ)) (w : Ω) (j : ℕ) :
    top xs j w ≤ top (cap μ xs) j w + charge μ xs w := by
  induction xs generalizing j with
  | nil => simp [cap, top, charge]
  | cons X xs ih =>
    cases j with
    | zero =>
      simpa only [cap, top, zero_add] using charge_nn μ (X::xs) w
    | succ j =>
      rw [cap, top, top, ← max_add_add_right, charge]
      refine max_le_max ?_ ?_
      · linarith [ih (j+1), le_max_left (bell μ 0 xs 1) (X w)]
      · linarith [ih j, min_add_max (X w) (bell μ 0 xs 1),
          max_comm (X w) (bell μ 0 xs 1)]

lemma charge_mean {xs : List (Ω → ℝ)} (g : Good μ xs) :
    Integrable (charge μ xs) μ ∧ (∫ w, charge μ xs w ∂μ) = bell μ 0 xs 1 := by
  induction xs with
  | nil =>
    constructor
    · exact integrable_const _
    · simp [charge, bell]
  | cons X xs ih =>
    obtain ⟨h, hs⟩ := good_cons μ g
    obtain ⟨hi, he⟩ := ih hs
    have hi' := (intOne μ h (bell μ 0 xs 1)).sub' (integrable_const (bell μ 0 xs 1))
    constructor
    · exact hi'.add hi
    · simp only [charge]
      rw [integral_add hi' hi, integral_sub (intOne μ h _) (integrable_const _), he, unit]
      simp

lemma cap_good {xs : List (Ω → ℝ)} (g : Good μ xs) : Good μ (cap μ xs) := by
  induction xs with
  | nil => exact g
  | cons X xs ih =>
    obtain ⟨h, hs⟩ := good_cons μ g
    intro Y hy
    rw [cap, List.mem_cons] at hy
    rcases hy with rfl|hy
    · exact h.inf (integrable_const _)
    · exact ih hs Y hy

lemma top_int {xs : List (Ω → ℝ)} (g : Good μ xs) (j : ℕ) :
    Integrable (top xs j) μ := by
  induction xs generalizing j with
  | nil => exact integrable_const _
  | cons X xs ih =>
    obtain ⟨h, hs⟩ := good_cons μ g
    cases j with
    | zero => exact integrable_const _
    | succ j => exact (ih hs (j+1)).sup (h.add (ih hs j))

theorem prophet {xs : List (Ω → ℝ)} (g : Good μ xs) (j : ℕ) :
    (∫ w, top xs j w ∂μ) ≤ (∫ w, top (cap μ xs) j w ∂μ) + bell μ 0 xs 1 := by
  obtain ⟨hi, he⟩ := charge_mean μ g
  have ht := top_int μ (cap_good μ g) j
  rw [← he, ← integral_add ht hi]
  exact integral_mono (top_int μ g j) (ht.add hi) (fun w => loss μ xs w j)

theorem initial {xs : List (Ω → ℝ)} (g : Good μ xs) (j : ℕ) :
    bell μ (bell μ 0 xs 1) (cap μ xs) (j+1) = bell μ 0 xs (j+1) := by
  rw [compensate μ g _ le_rfl, add_sub_cancel_right]

/- A block pays the first strictly positive observation. The state
   with no hit continues with v. The two terms have disjoint support. -/
def first (v b : ℝ) : List (Ω → ℝ) → ℝ
  | [] => v
  | X::xs =>
      ∫ w, {u | 0 < X u}.indicator (fun u => max v (X u + b)) w +
        {u | 0 < X u}ᶜ.indicator (fun _ => first v b xs) w ∂μ

def grouped : List (List (Ω → ℝ)) → ℕ → ℝ
  | [], _ => 0
  | _::_, 0 => 0
  | xs::Xss, j+1 => first μ (grouped Xss (j+1)) (grouped Xss j) xs

lemma skip {xs : List (Ω → ℝ)} (g : Good μ xs) (ys : List (Ω → ℝ)) (j : ℕ) :
    bell μ 0 ys j ≤ bell μ 0 (xs ++ ys) j := by
  induction xs with
  | nil => simp
  | cons X xs ih =>
    obtain ⟨h, hs⟩ := good_cons μ g
    exact (ih hs).trans (prepend μ h _ _ _)

lemma block {xs ys : List (Ω → ℝ)} (g : Good μ xs) (m : ∀ X ∈ xs, Measurable X)
    {v b : ℝ} {j : ℕ} (hv : v ≤ bell μ 0 ys (j+1)) (hb : b ≤ bell μ 0 ys j) :
    first μ v b xs ≤ bell μ 0 (xs ++ ys) (j+1) := by
  induction xs with
  | nil => exact hv
  | cons X xs ih =>
    obtain ⟨h, hs⟩ := good_cons μ g
    have hm := measurableSet_lt (measurable_const (a := (0:ℝ))) (m X (by simp))
    have rest := ih hs (fun Y hy => m Y (List.mem_cons_of_mem X hy))
    rw [first, List.cons_append, bell]
    apply integral_mono (((intMax μ h v b).indicator hm).add
      ((integrable_const (first μ v b xs)).indicator hm.compl)) (intMax μ h _ _)
    intro w
    simp only [Pi.add_apply]
    by_cases hx : 0 < X w
    · simp only [Set.indicator, Set.mem_compl_iff, Set.mem_ofPred_eq, hx, not_true_eq_false, if_true, if_false, add_zero]
      exact max_le_max (hv.trans (skip μ hs ys (j+1)))
        (add_le_add le_rfl (hb.trans (skip μ hs ys j)))
    · simp only [Set.indicator, Set.mem_compl_iff, Set.mem_ofPred_eq, hx, not_false_eq_true, if_true, if_false, zero_add]
      exact rest.trans (le_max_left _ _)

theorem first_positive (Xss : List (List (Ω → ℝ))) (g : Good μ Xss.flatten)
    (m : ∀ X ∈ Xss.flatten, Measurable X) (j : ℕ) :
    grouped μ Xss j ≤ bell μ 0 Xss.flatten j := by
  induction Xss generalizing j with
  | nil => cases j <;> simp [grouped, bell]
  | cons xs Xss ih =>
    cases j with
    | zero => simp [grouped]
    | succ j =>
      rw [grouped, List.flatten_cons]
      have gs : Good μ Xss.flatten := fun X hx => g X (by simp [hx])
      have ms : ∀ X ∈ Xss.flatten, Measurable X := fun X hx => m X (by simp [hx])
      exact block μ (fun X hx => g X (by simp [hx])) (fun X hx => m X (by simp [hx]))
        (ih gs ms (j+1)) (ih gs ms j)

#print axioms first_positive
#print axioms compensate
#print axioms initial
#print axioms prophet
end
end Terminal
