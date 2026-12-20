import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Bounds.Defs

/-! Exact super edge-magic deficiency of the four-dimensional cube. -/
namespace Q4

abbrev Point := Bool × Bool × Bool × Bool
abbrev Vertex (d : ℕ) := Point ⊕ Fin d
abbrev Edge := Fin 4 × Bool × Bool × Bool

theorem sizes (d : ℕ) :
    Fintype.card (Vertex d) = 16 + d ∧ Fintype.card Edge = 32 := by
  simp [Vertex, Point, Edge]

/-- Insert the varying bit in the chosen position, least significant first. -/
def tip (e : Edge) (bit : Bool) : Point :=
  let (i, a, b, c) := e
  match i with
  | 0 => (bit, a, b, c)
  | 1 => (a, bit, b, c)
  | 2 => (a, b, bit, c)
  | 3 => (a, b, c, bit)

def toggle (u : Point) (i : Fin 4) : Point :=
  let (a, b, c, d) := u
  match i with
  | 0 => (!a, b, c, d)
  | 1 => (a, !b, c, d)
  | 2 => (a, b, !c, d)
  | 3 => (a, b, c, !d)

def color (u : Point) : Bool :=
  let (a, b, c, d) := u
  a ^^ b ^^ c ^^ d

/-- Bijection onto the n successive numbers starting at lo. -/
def Numbers {α : Type} (f : α → ℕ) (lo n : ℕ) : Prop :=
  (∀ x, lo ≤ f x ∧ f x < lo + n) ∧
  (∀ x y, f x = f y → x = y) ∧
  (∀ j : Fin n, ∃ x, f x = lo + j.val)

/-- The two disjoint parts of the full labeling, with a common valence. -/
def Super (d : ℕ) : Prop :=
  ∃ (f : Vertex d → ℕ) (g : Edge → ℕ) (k : ℕ),
    Numbers f 1 (16 + d) ∧ Numbers g (17 + d) 32 ∧
    ∀ e, f (.inl (tip e false)) + f (.inl (tip e true)) + g e = k

def exampleLabel : Vertex 3 → ℕ
  | .inl (a, b, c, d) =>
    [1, 3, 6, 5, 12, 2, 14, 4, 15, 9, 16, 18, 13, 8, 19, 11].getD
      (a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat) 0
  | .inr i => [7, 10, 17].getD i.val 0

def exampleEdge (e : Edge) : ℕ :=
  55 - (exampleLabel (.inl (tip e false)) + exampleLabel (.inl (tip e true)))

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
theorem upper : Super 3 := by
  refine ⟨exampleLabel, exampleEdge, 55, ?_, ?_, ?_⟩
  · unfold Numbers
    simp only [Sum.forall, Sum.exists]
    decide +kernel
  · unfold Numbers
    decide +kernel
  · decide +kernel

theorem changes :
    ∀ u i, color (toggle u i) ≠ color u := by decide +kernel

theorem two_colors :
    ∀ a b c : Bool, b ≠ a → c ≠ a → c ≠ b → False := by decide +kernel

theorem along :
    ∀ (e : Edge) (b : Bool), toggle (tip e b) e.1 = tip e (!b) := by
  decide +kernel

/-- Every directed coordinate change is represented, with orientation b. -/
theorem complete :
    ∀ u i, ∃ (e : Edge) (b : Bool), tip e b = u ∧ tip e (!b) = toggle u i := by
  decide +kernel

/-- No edge occurs twice, even in opposite orientations. -/
theorem simple :
    ∀ (e e' : Edge) (b : Bool),
      tip e false = tip e' b → tip e true = tip e' (!b) → e = e' := by
  decide +kernel

theorem ends_ne (e : Edge) : tip e false ≠ tip e true := by
  have h := changes (tip e false) e.1
  rw [along] at h
  exact fun he => h (congrArg color he.symm)

def HasSum (f : Point → ℕ) (t : ℕ) : Prop :=
  ∃ e : Edge, f (tip e false) + f (tip e true) = t

theorem orient {f : Point → ℕ} (inj : Function.Injective f)
    {t : ℕ} (ht : HasSum f t) :
    ∃ x i, f x < f (toggle x i) ∧ f x + f (toggle x i) = t := by
  obtain ⟨e, he⟩ := ht
  have hne : f (tip e false) ≠ f (tip e true) := fun eq => ends_ne e (inj eq)
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨tip e false, e.1, ?_⟩
    rw [along]
    exact ⟨h, he⟩
  · refine ⟨tip e true, e.1, ?_⟩
    rw [along, Nat.add_comm]
    exact ⟨h, he⟩

/-- If 3,...,7 occur, label 1 needs five different neighbors. -/
theorem noWindow (f : Point → ℕ) (pos : ∀ u, 1 ≤ f u)
    (inj : Function.Injective f) (win : ∀ t, 3 ≤ t → t ≤ 7 → HasSum f t) :
    False := by
  obtain ⟨u, i, hlt, heq⟩ := orient inj (win 3 (by omega) (by omega))
  have hu : f u = 1 := by
    have := pos u
    omega
  -- Induct on the label required next to 1.
  have star : ∀ j : ℕ, 2 ≤ j → j ≤ 6 → ∃ r, f (toggle u r) = j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj hmax
      obtain ⟨x, r, hxy, hs⟩ := orient inj (win (j+1) (by omega) (by omega))
      have hx := pos x
      by_cases hx1 : f x = 1
      · have ex : x = u := inj (hx1.trans hu.symm)
        subst x
        exact ⟨r, by omega⟩
      · -- Both endpoints would already be neighbors of u.
        obtain ⟨a, ha⟩ := ih (f x) (by omega) (by omega) (by omega)
        obtain ⟨b, hb⟩ := ih (f (toggle x r)) (by omega) (by omega) (by omega)
        have ca := changes u a
        have cb := changes u b
        rw [inj ha] at ca
        rw [inj hb] at cb
        exact (two_colors _ _ _ ca cb (changes x r)).elim
  -- Five different neighbor labels would inject into four directions.
  have need (j : Fin 5) : ∃ r, f (toggle u r) = j.val + 2 :=
    star _ (by omega) (by omega)
  let dir (j : Fin 5) : Fin 4 := Classical.choose (need j)
  have spec (j : Fin 5) : f (toggle u (dir j)) = j.val + 2 :=
    Classical.choose_spec (need j)
  have one : Function.Injective dir := by
    intro a b eq
    have ha := spec a
    rw [eq, spec b] at ha
    exact Fin.ext (by omega)
  have contra := Fintype.card_le_of_injective dir one
  simp at contra

/-- Edge labels force 32 successive sums. Fit them inside [3,35] and
reflect the labels by x ↦ 19 − x if the first sum is 4. -/
theorem lower {d : ℕ} (h : Super d) : 3 ≤ d := by
  obtain ⟨f, g, k, hf, hg, magic⟩ := h
  by_contra small
  let F (u : Point) := f (.inl u)
  have bounds (u : Point) : 1 ≤ F u ∧ F u ≤ 18 := by
    have h := hf.1 (.inl u)
    unfold F
    omega
  have inj : Function.Injective F := by
    intro x y eq
    exact Sum.inl.inj (hf.2.1 (.inl x) (.inl y) eq)
  have ends (e : Edge) :
      3 ≤ F (tip e false) + F (tip e true) ∧
      F (tip e false) + F (tip e true) ≤ 35 := by
    have dif : F (tip e false) ≠ F (tip e true) := fun eq => ends_ne e (inj eq)
    have := bounds (tip e false)
    have := bounds (tip e true)
    omega
  have equation (j : Fin 32) :
      ∃ e, F (tip e false) + F (tip e true) + (17 + d + j.val) = k := by
    obtain ⟨e, he⟩ := hg.2.2 j
    refine ⟨e, ?_⟩
    rw [← he]
    exact magic e
  obtain ⟨a, ha⟩ := equation 31
  obtain ⟨b, hb⟩ := equation 0
  have ea := ends a
  have eb := ends b
  let s := k - (17 + d + 31)
  have hs : 3 ≤ s ∧ s ≤ 4 := by
    unfold s
    omega
  have block (t : ℕ) (lo : s ≤ t) (hi : t ≤ s + 31) : HasSum F t := by
    obtain ⟨e, he⟩ := equation ⟨s + 31 - t, by omega⟩
    refine ⟨e, ?_⟩
    dsimp [s] at *
    omega
  by_cases h3 : s = 3
  · exact noWindow F (fun u => (bounds u).1) inj
      (fun t _ _ => block t (by omega) (by omega))
  · let R (u : Point) := 19 - F u
    have pos (x : Point) : 1 ≤ R x := by
      have := bounds x
      unfold R
      omega
    have injR : Function.Injective R := by
      intro x y eq
      apply inj
      have := bounds x
      have := bounds y
      unfold R at eq
      omega
    apply noWindow R pos injR
    intro t ht ht'
    obtain ⟨e, he⟩ := block (38 - t) (by omega) (by omega)
    refine ⟨e, ?_⟩
    have := bounds (tip e false)
    have := bounds (tip e true)
    unfold R
    omega

/-- Ichishima–Oshima, Problem 5, n = 4. -/
theorem deficiency_eq_three : IsLeast {d : ℕ | Super d} 3 :=
  ⟨upper, fun _ hd => lower hd⟩

#print axioms sizes
#print axioms complete
#print axioms simple
#print axioms upper
#print axioms lower
#print axioms deficiency_eq_three
end Q4
