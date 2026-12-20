import Packing
namespace Bishop
set_option autoImplicit false
set_option maxHeartbeats 3000000

-- An ordinary count of the squares of interest.
def condition (e : Event) (b : Board) (x : Nat) :=
  match e with
  | .piece => b x
  | .low => !b x && (hits b x == 0 || hits b x == 1)
  | .high => !b x && (hits b x == 3 || hits b x == 4)
  | .four => !b x && hits b x == 4
  | .zero => !b x && hits b x == 0

-- A ray through a square of side p is contained in that side.
theorem sameSide (p x d y : Nat) (hx : x ∈ side p)
    (hy : y ∈ grid.filter (ray x d)) : y ∈ side p := by
  simp only [side,List.mem_filter,beq_iff_eq] at hx ⊢
  rw [List.mem_filter] at hy
  refine ⟨hy.1, ?_⟩
  have h := hy.2
  unfold ray at h
  split at h
  · simp at h; omega
  · split at h
    · simp at h; omega
    · split at h <;> simp at h <;> omega

theorem see (p x d j : Nat) (hx : x ∈ side p) (a : Nat → Nat) (b : Board)
    (ha : ∀ i ∈ side p, (a i).testBit j = b i) :
    (castRay a x d).testBit j = (grid.filter (ray x d)).any b := by
  have fold (ys : List Nat) (h : ∀ i ∈ ys, (a i).testBit j = b i) :
      (ys.foldr (fun y acc => a y ||| acc) 0).testBit j = ys.any b := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.foldr_cons,Nat.testBit_or,h y (by simp),ih (by intro i hi; exact h i (by simp [hi]))]
      rfl
  exact fold _ fun y hy => ha y (sameSide p x d y hx hy)

private theorem truth : ∀ (s a c d f : Bool),
  let n := [a,c,d,f].count true
  ((!s && !(a && c || d && f || (a || c) && (d || f))) =
    (!s && (n == 0 || n == 1))) ∧
  ((!s && (a && c && (d || f) || (a || c) && (d && f))) =
    (!s && (n == 3 || n == 4))) ∧
  ((!s && (a && c && d && f)) = (!s && n == 4)) ∧
  ((!s && !(a || c || d || f)) = (!s && n == 0)) := by decide +kernel

theorem event_bit (u p x j : Nat) (hu : u.testBit j = true) (hx : x ∈ side p)
    (a : Nat → Nat) (b : Board) (ha : ∀ i ∈ side p, (a i).testBit j = b i)
    (e : Event) : (event u e a x).testBit j = condition e b x := by
  have ht := truth (b x) ((grid.filter (ray x 0)).any b) ((grid.filter (ray x 1)).any b)
    ((grid.filter (ray x 2)).any b) ((grid.filter (ray x 3)).any b)
  cases e <;> simp only [event, condition, Nat.testBit_and, Nat.testBit_or,
    Nat.testBit_xor, hu, Bool.true_xor, ha x hx, fun d => see p x d j hx a b ha]
  · exact ht.1
  · exact ht.2.1
  · exact ht.2.2.1
  · exact ht.2.2.2

theorem combine_two (b : Board) (xs : List Nat) (m n : Nat) (h : m ≠ n) :
    xs.countP (fun x => !b x && (hits b x == m || hits b x == n)) =
    freq b xs m + freq b xs n := by
  simp only [freq, ← List.countP_eq_length_filter]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, ih, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    by_cases e : hits b x = m <;> by_cases f : hits b x = n <;> cases b x <;> simp only [e,f] <;> (try simp_all) <;> omega

theorem totals (u p j : Nat) (hu : u.testBit j = true) (a : Nat → Nat) (b : Board)
    (ha : ∀ i ∈ side p, (a i).testBit j = b i) (e : Event) :
    ((side p).map (event u e a)).countP (fun x => x.testBit j) =
      match e with
      | .piece => pieces b (side p)
      | .low => freq b (side p) 0 + freq b (side p) 1
      | .high => freq b (side p) 3 + freq b (side p) 4
      | .four => freq b (side p) 4
      | .zero => freq b (side p) 0 := by
  rw [List.countP_map]
  refine Eq.trans (b := (side p).countP (condition e b)) ?_ ?_
  · apply List.countP_congr
    intro i hi
    exact iff_of_eq (congrArg (· = true) (event_bit u p i j hu hi a b ha e))
  cases e
  · exact List.countP_eq_length_filter
  · exact combine_two b _ 0 1 (by decide)
  · exact combine_two b _ 3 4 (by decide)
  · exact List.countP_eq_length_filter
  · exact List.countP_eq_length_filter
end Bishop
