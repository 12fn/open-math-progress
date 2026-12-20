import Bounds
namespace Bishop
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem partition (q : Nat → Bool) :
    (side 0 |>.filter q).length + (side 1 |>.filter q).length = (grid.filter q).length := by
  have aux (xs : List Nat) :
      ((xs.filter fun i => i%2 == 0).filter q).length +
      ((xs.filter fun i => i%2 == 1).filter q).length = (xs.filter q).length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have : x%2=0 ∨ x%2=1 := by omega
      rcases this with h|h <;> cases e : q x <;> simp [h,e] at ih ⊢ <;> omega
  exact aux grid

theorem size (b : Board) (xs : List Nat) :
    pieces b xs + freq b xs 0 + freq b xs 1 + freq b xs 2 +
      freq b xs 3 + freq b xs 4 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : hits b x ≤ 4 := List.count_le_length (l := dirs.map
      (fun d => (grid.filter (ray x d)).any b))
    have : hits b x = 0 ∨ hits b x = 1 ∨ hits b x = 2 ∨ hits b x = 3 ∨ hits b x = 4 := by omega
    simp only [pieces, freq, ← List.countP_eq_length_filter] at *
    rcases this with e|e|e|e|e <;> cases d : b x <;>
      simp [e,d] at * <;> omega

theorem arithmetic (t k m l r w v f g z y : Nat)
    (area : k + m + 5*t = 49) (low : l + r = 2*t) (weight : w + v = 3*t)
    (four : f + g = t) (zero : z + y = t)
    (even : Bounds 0 k l w f z) (odd : Bounds 1 m r v g y) :
    19 ≤ k + m := by
  simp [Bounds] at even odd
  rcases even with ⟨el,e4,e5,e6,e7,e8,e9,e10,ee⟩
  rcases odd with ⟨ol,o4,o5,o6,o7,o8,o9,_,o10,oo⟩
  by_cases ht : 8 ≤ t
  · clear el ol e5 e6 e7 e8 e10 ee o5 o6 o7 o8 o10 oo
    omega
  by_cases ht' : t ≤ 6
  · clear el e4 e5 e6 e7 e8 e9 e10 ee ol o4 o5 o6 o7 o8 o9 o10 oo
    omega
  have h : t = 7 := by clear el e4 e5 e6 e7 e8 e9 e10 ee ol o4 o5 o6 o7 o8 o9 o10 oo; omega
  have : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by
    clear e4 e5 e6 e7 e8 e9 e10 ee o4 o5 o6 o7 o8 o9 o10 oo
    omega
  clear el ol
  rcases this with e|e|e|e|e|e|e
  · clear e5 e6 e7 e8 e9 e10 ee o4 o5 o6 o7 o8 o9 oo; omega
  · clear e4 e6 e7 e8 e9 e10 ee o4 o5 o6 o7 o8 o10 oo; omega
  · clear e4 e5 e7 e8 e9 e10 ee o4 o5 o6 o7 o9 o10 oo; omega
  · clear e4 e5 e6 e8 e9 e10 ee o4 o5 o6 o8 o9 o10 oo; omega
  · clear e4 e5 e6 e7 e9 e10 ee o4 o5 o7 o8 o9 o10 oo; omega
  · clear e4 e5 e6 e7 e8 e10 ee o4 o6 o7 o8 o9 o10 oo; omega
  · clear e4 e5 e6 e7 e8 e9 o5 o6 o7 o8 o9 o10; omega

theorem lower (b : Board) (bal : Balanced b) : 19 ≤ pieces b grid := by
  obtain ⟨t, _, h⟩ := bal
  have h0 : freq b grid 0 = t := h 0
  have h1 : freq b grid 1 = t := h 1
  have h2 : freq b grid 2 = t := h 2
  have h3 : freq b grid 3 = t := h 3
  have h4 : freq b grid 4 = t := h 4
  have hp : pieces b (side 0) + pieces b (side 1) = pieces b grid := partition b
  have tot (i : Nat) : freq b (side 0) i + freq b (side 1) i = freq b grid i :=
    partition (fun x => !b x && hits b x == i)
  have area := size b grid
  have length : grid.length = 49 := by decide
  have t0 := tot 0
  have t1 := tot 1
  have t3 := tot 3
  have t4 := tot 4
  rw [←hp]
  exact arithmetic t _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
    (by omega) (by omega) (bound 0 (by decide) b) (bound 1 (by decide) b)

theorem optimum :
    (∃ b : Board, Balanced b ∧ pieces b grid = 19) ∧
    (∀ b : Board, Balanced b → 19 ≤ pieces b grid) :=
  ⟨⟨exampleBoard,witness⟩, lower⟩

#print axioms optimum
end Bishop
