import Mathlib.GroupTheory.Perm.Cycle.Basic

open Equiv
namespace Connected
attribute [local simp] Perm.SameCycle.refl
variable {X Y : Type*}

def One (p : Perm X) := ∀ x y, p.SameCycle x y

-- A family of marked positions with one-cycle routing through them suffices
-- if every position lies on a path visiting a mark.
theorem through [Finite Y] (q : Perm X) (r : Perm Y) (e : Y → X)
    (cover : ∀ x, ∃ i, q.SameCycle (e i) x)
    (step : ∀ i, q.SameCycle (e i) (e (r i))) (hr : One r) : One q := by
  have along : ∀ (i : Y) (n : ℕ), q.SameCycle (e i) (e ((r ^ n) i)) := by
    intro i n
    induction n with
    | zero => exact .rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (step _)
  intro x y
  obtain ⟨i,hx⟩ := cover x
  obtain ⟨j,hy⟩ := cover y
  obtain ⟨n,hn⟩ := (hr i j).exists_nat_pow_eq
  have h := along i n
  rw [hn] at h
  exact hx.symm.trans (h.trans hy)

-- Apply a cycle on exactly one representative of each old orbit.
theorem join [Finite X] [Finite Y] (p P : Perm X) (r : Perm Y) (e : Y → X)
    (cover : ∀ x, ∃ i, p.SameCycle (e i) x)
    (sep : ∀ i j, p.SameCycle (e i) (e j) → i = j)
    (onReps : ∀ i, P (e i) = e (r i))
    (elsewhere : ∀ x, x ∉ Set.range e → P x = x)
    (hr : One r) : One (P * p) := by
  have reach (i : Y) (x : X) (h : p.SameCycle (e i) x) :
      (P * p).SameCycle (e i) x := by
    obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact .rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      by_cases hit : p ((p ^ n) (e i)) ∈ Set.range e
      · obtain ⟨j,hj⟩ := hit
        have eq : i = j := sep i j (by rw [hj]; simp)
        rw [← hj,eq]
      · have t := ih.apply_right
        rw [Perm.mul_apply, elsewhere _ hit] at t
        exact t
  apply through (P * p) r e _ _ hr
  · intro x
    obtain ⟨i,h⟩ := cover x
    exact ⟨i,reach i x h⟩
  · intro i
    have h := (reach i (p.symm (e i)) (by simp)).apply_right
    simpa only [Perm.mul_apply, Equiv.apply_symm_apply, onReps] using h

-- The two common-window stages are T then P. Outside the common window
-- the effective return is T*S. Include all actual positions via "through".
theorem local_return [Finite X] (q : Perm Y) (e : X → Y) (T S P : Perm X)
    (cover : ∀ y, ∃ x, q.SameCycle (e x) y)
    (step : ∀ x, q.SameCycle (e x) (e (T (S (P (T x))))))
    (inv : T⁻¹ = T) (cycle : One (S * P)) : One q := by
  apply through q (T * (S * P) * T⁻¹) e cover
  · rw [inv]
    exact step
  · intro x y
    rw [Perm.sameCycle_conj]
    exact cycle _ _

-- Insert any number of extra circles. On entrances the triples
-- (extra,left,right) replace each route right -> left by right -> extra -> left.
-- The premise "main" allows all unaffected paths and all these subdivisions.
theorem insertions [Finite X] (r : Perm X) (q : Perm (X ⊕ Y))
    (main : ∀ x, q (.inl x) = .inl (r x) ∨
      ∃ y, q (.inl x) = .inr y ∧ q (.inr y) = .inl (r x))
    (extra : ∀ y, ∃ x, q (.inr y) = .inl x)
    (hr : One r) : One q := by
  apply through q r Sum.inl _ _ hr
  · rintro (x|y)
    · exact ⟨x,.rfl⟩
    · obtain ⟨x,hx⟩ := extra y
      exact ⟨x,by rw [← hx]; simp⟩
  · intro x
    rcases main x with h|⟨y,hx,hy⟩
    · rw [← h]; simp
    · rw [← hy,← hx]; simp

-- The outer product of planes. Advance the second factor only upon
-- arrival at the designated first coordinate.
theorem carry [Finite X] [Finite Y] [DecidableEq X]
    (p : Perm X) (r : Perm Y) (u : X) (P : Perm (X × Y))
    (act : ∀ x y, P (x,y) = (x, if x = u then r y else y))
    (hp : One p) (hr : One r) :
    One (P * p.prodCongr (Equiv.refl Y)) := by
  apply join (p.prodCongr (Equiv.refl Y)) P r (fun y => (u,y)) _ _ _ _ hr
  · rintro ⟨x,y⟩
    obtain ⟨n,hn⟩ := (hp u x).exists_nat_pow_eq
    have lift : ∀ j : ℕ, ((p.prodCongr (Equiv.refl Y)) ^ j) (u,y) = ((p ^ j) u, y) := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ', Perm.mul_apply, ih, pow_succ' p]; rfl
    refine ⟨y, ?_⟩
    rw [← hn, ← lift]
    simp
  · intro i j h
    obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
    have keep : ∀ m : ℕ, (((p.prodCongr (Equiv.refl Y)) ^ m) (u,i)).2 = i := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ', Perm.mul_apply]; exact ih
    have e := keep n
    rw [hn] at e
    exact e.symm
  · intro i
    simp [act]
  · rintro ⟨x,y⟩ h
    have ne : x ≠ u := fun hx => h ⟨y,by rw [hx]⟩
    simp [act, ne]

#print axioms through
#print axioms join
#print axioms local_return
#print axioms insertions
#print axioms carry
end Connected
