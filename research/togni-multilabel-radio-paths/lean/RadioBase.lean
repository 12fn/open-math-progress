/-
Radio k-labelings of paths (the m = 1 case of Togni's (m,k)-radio labelings, arXiv:2610.25863, Def. 1.1).
Kernel-checked lower bounds  λ_k(P_n) ≥ ⌈(k+1)²/2⌉ - 1  for all n ≥ ⌈(k+1)²/2⌉,  k = 3, 4, 5, 6.
This file: definitions and the soundness proof (core Lean only).
-/

namespace RadioPath

/-- `f` restricted to the vertices `0, …, n-1` of the path `P_n` is a radio `k`-labeling:
vertices `i < j` are at distance `j - i`, and `(f i - f j) + (f j - f i)` (truncated subtraction) is `|f i - f j|`. -/
def IsRadio (k n : Nat) (f : Nat → Nat) : Prop :=
  ∀ i j, i < j → j < n → k + 1 ≤ (f i - f j) + (f j - f i) + (j - i)

/-- compatibility of a new label `c` with the previous labels (most recent first), the head being at distance `d`. -/
def ok (k c : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | r :: rs, d => decide (k + 1 ≤ (c - r) + (r - c) + d) && ok k c rs (d + 1)

/-- exhaustive search: can `fuel` more vertices be labelled with labels `< S`, given the last (≤ k) labels? -/
def search (k S : Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | fuel + 1, recent => (List.range S).any (fun c => ok k c recent 1 && search k S fuel ((c :: recent).take k))

/-- `l` lists `f (t-1), f (t-2), …` (some initial part of the history before vertex `t`). -/
def Hist (f : Nat → Nat) (t : Nat) (l : List Nat) : Prop :=
  ∀ j x, l[j]? = some x → j < t ∧ x = f (t - 1 - j)

theorem ok_of {k n : Nat} {f : Nat → Nat} (hf : IsRadio k n f) {t : Nat} (ht : t < n) :
    ∀ (l : List Nat) (d : Nat), 1 ≤ d →
      (∀ j x, l[j]? = some x → d + j ≤ t ∧ x = f (t - d - j)) → ok k (f t) l d = true := by
  intro l
  induction l with
  | nil => intro d _ _; rfl
  | cons r rs ih =>
    intro d hd h
    have h0 := h 0 r (by simp)
    obtain ⟨h0a, h0b⟩ := h0
    have hr := hf (t - d) t (by omega) ht
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · subst h0b
      simp only [Nat.sub_zero]
      have : t - (t - d) = d := by omega
      omega
    · apply ih (d + 1) (by omega)
      intro j x hj
      have := h (j + 1) x (by simpa using hj)
      refine ⟨by omega, ?_⟩
      rw [this.2]
      congr 1
      omega

theorem search_of {k S n : Nat} {f : Nat → Nat} (hf : IsRadio k n f) (hS : ∀ i, i < n → f i < S) :
    ∀ (fuel t : Nat) (l : List Nat), t + fuel ≤ n → Hist f t l → search k S fuel l = true := by
  intro fuel
  induction fuel with
  | zero => intro t l _ _; rfl
  | succ fuel ih =>
    intro t l htn hl
    have ht : t < n := by omega
    simp only [search, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    refine ⟨f t, hS t ht, ?_, ?_⟩
    · apply ok_of hf ht l 1 (Nat.le_refl 1)
      intro j x hj
      have := hl j x hj
      exact ⟨by omega, this.2⟩
    · apply ih (t + 1) _ (by omega)
      intro j x hj
      have hj' : (f t :: l)[j]? = some x := by
        rw [List.getElem?_take] at hj
        split at hj
        · exact hj
        · cases hj
      cases j with
      | zero =>
        simp at hj'
        exact ⟨by omega, by simp [hj']⟩
      | succ j =>
        have := hl j x (by simpa using hj')
        refine ⟨by omega, ?_⟩
        rw [this.2]
        congr 1
        omega

/-- If the search fails for `N` vertices, no path on `n ≥ N` vertices has a radio `k`-labeling with labels `< S`. -/
theorem no_labeling {k S N : Nat} (h : search k S N [] = false) (n : Nat) (hn : N ≤ n) (f : Nat → Nat)
    (hS : ∀ i, i < n → f i < S) : ¬ IsRadio k n f := by
  intro hf
  have := search_of hf hS N 0 [] (by omega) (by intro j x hj; simp at hj)
  rw [h] at this
  cases this

/-- span form: labels within an interval `[a, a + s]`. -/
theorem no_labeling_span {k s N : Nat} (h : search k (s + 1) N [] = false) (n : Nat) (hn : N ≤ n) (f : Nat → Nat)
    (a : Nat) (hspan : ∀ i, i < n → a ≤ f i ∧ f i ≤ a + s) : ¬ IsRadio k n f := by
  intro hf
  apply no_labeling h n hn (fun i => f i - a) (fun i hi => by have := hspan i hi; omega)
  intro i j hij hj
  have h1 := hf i j hij hj
  have h2 := hspan i (by omega)
  have h3 := hspan j hj
  show k + 1 ≤ (f i - a - (f j - a)) + (f j - a - (f i - a)) + (j - i)
  omega

/-- splitting the search on the first label (keeps each kernel evaluation small). -/
theorem search_split {k S N : Nat} (hk : 1 ≤ k) (h : ∀ c, c < S → search k S N [c] = false) :
    search k S (N + 1) [] = false := by
  have : ∀ c, ([c] : List Nat).take k = [c] := by
    intro c
    cases k with
    | zero => omega
    | succ k => simp
  simp only [search, ok, Bool.true_and, this]
  rw [Bool.eq_false_iff]
  intro hh
  rw [List.any_eq_true] at hh
  obtain ⟨c, hc, hc2⟩ := hh
  rw [h c (List.mem_range.mp hc)] at hc2
  cases hc2

end RadioPath
