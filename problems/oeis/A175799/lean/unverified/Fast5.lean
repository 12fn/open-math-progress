import Box4

namespace PiPrefix.Coeffs

def octagonal (l : List ℤ) : ℤ :=
  match l with
  | [u,v,w,x,y,z] =>
    let a := u-y
    let b := v-z
    (a^2 - w^2 + 2*b*x)^2 + (2*a*w - b^2 + x^2)^2
  | _ => 0

theorem octagonal_bound (l : List ℤ) :
    (octagonal l).natAbs ≤ (atInt (-1) (squareIter 2 l)).natAbs := by
  unfold octagonal
  split
  · rename_i u v w x y z
    have h : atInt (-1) (squareIter 2 [u,v,w,x,y,z]) =
      ((u-y)^2-w^2+2*(v-z)*x)^2 + (2*(u-y)*w-(v-z)^2+x^2)^2 := by
      simp [atInt, squareIter, graeffe, paritySplit, add, mul]; ring
    rw [h]
  · simp

def fast5 (l : List ℤ) := ((octagonal l).natAbs > 243) || allowedOrLarge 5 l

theorem fast5_sound (l : List ℤ) (h : fast5 l = true) : allowedOrLarge 5 l = true := by
  by_cases hp : passes 5 l = true
  · obtain ⟨hn,_⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (by exact hp :
        (List.range 7).all _ = true) 2 (by decide))
    have hle := (octagonal_bound l).trans (of_decide_eq_true hn)
    change (octagonal l).natAbs ≤ 243 at hle
    simpa [fast5, not_lt.mpr hle] using h
  · simp [allowedOrLarge, hp]

theorem boxCheck_mono (d : ℕ) (p q : List ℤ → Bool) (h : ∀ l, p l = true → q l = true)
    (k : ℕ) (tail : List ℤ) (hp : boxCheck d p k tail = true) : boxCheck d q k tail = true := by
  induction k generalizing tail with
  | zero => exact h _ hp
  | succ k ih =>
    apply List.all_eq_true.mpr
    intro a ha
    exact ih _ (List.all_eq_true.mp hp a ha)

end PiPrefix.Coeffs
