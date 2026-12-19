import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.ZMod.Defs
open scoped Fin.CommRing

set_option autoImplicit false
namespace Rainbow
abbrev Hue (k : ℕ) := Fin (k+1)
def wt (x : ℕ) : ℕ := if x = 0 then 0 else 1
def RainbowDom {V : Type} (k : ℕ) (G : V → V → Prop) (f : V → Hue k) :=
  ∀ x, (f x).val = 0 → ∀ c : Fin k, ∃ y, G x y ∧ (f y).val = c.val+1

def weight {V : Type} [Fintype V] {k : ℕ} (f : V → Hue k) := ∑ x, wt (f x).val

def Achieves {V : Type} [Fintype V] (k : ℕ) (G : V → V → Prop) (w : ℕ) :=
  ∃ f, RainbowDom k G f ∧ weight f = w

open Classical in
noncomputable def gamma {V : Type} [Fintype V] (k : ℕ) (G : V → V → Prop) :=
  if h : ∃ w, Achieves k G w then Nat.find h else 0

theorem gamma_eq {V : Type} [Fintype V] {k w : ℕ} {G : V → V → Prop}
    (h : Achieves k G w) (l : ∀ m, Achieves k G m → w ≤ m) : gamma k G = w := by
  classical
  have e : ∃ m, Achieves k G m := ⟨_, h⟩
  rw [gamma, dif_pos e]
  exact le_antisymm (Nat.find_min' e h) (l _ (Nat.find_spec e))

abbrev Vertex (n : ℕ) := Bool × Fin n
-- false = u, true = v
def jump (t : ℕ) (b : Bool) := if b then t else 1
def P (n t : ℕ) [NeZero n] (x y : Vertex n) : Prop :=
  (y.1 = !x.1 ∧ y.2 = x.2) ∨
  (y.1 = x.1 ∧ (y.2 = x.2 + (jump t x.1 : Fin n) ∨ y.2 = x.2 - (jump t x.1 : Fin n)))

abbrev D (k : ℕ) := Fin (k+3)
variable {k n t : ℕ}
def hue (a : D k) := if a.val < k then a.val+1 else 0
def charge (a : D k) := wt (hue a)
def cost (b d : D k) := charge b + charge d

-- A state before a vertex describes the preceding vertex. Codes 0..k-1
-- carry colours, 3..k+2 request colours, and 2 is satisfied when k = 2.
def Line (a b : D k) (z : ℕ) : Prop :=
  (3 ≤ a.val → hue b = a.val - 2) ∧
  (hue b = 0 → ∀ c : Fin k, (hue a ≠ c.val+1 ∧ z ≠ c.val+1 ↔ b.val = c.val+3))

def Cell (a b c d : D k) := Line a b (hue d) ∧ Line c d (hue b)
instance (a b : D k) (z : ℕ) : Decidable (Line a b z) := by unfold Line; infer_instance
instance (a b c d : D k) : Decidable (Cell a b c d) := by unfold Cell; infer_instance

def Covers (x y z w : Hue k) : Prop :=
  y.val = 0 → ∀ c : Fin k, x.val = c.val+1 ∨ z.val = c.val+1 ∨ w.val = c.val+1
instance (x y z w : Hue k) : Decidable (Covers x y z w) := by unfold Covers; infer_instance

def Fits (x y z w : Hue k) (b : D k) :=
  hue b = y.val ∧ (3 ≤ b.val → w.val = b.val - 2) ∧
  (y.val = 0 → ∀ c : Fin k, (x.val ≠ c.val+1 ∧ z.val ≠ c.val+1 ↔ b.val = c.val+3))
instance (x y z w : Hue k) (b : D k) : Decidable (Fits x y z w b) := by unfold Fits; infer_instance

set_option maxHeartbeats 2000000 in
theorem fits_exists (hk : k = 2 ∨ k = 3) :
    ∀ x y z w : Hue k, Covers x y z w → ∃ b, Fits x y z w b := by
  rcases hk with rfl|rfl <;> decide +kernel

theorem line_covers {a b c : D k} {z : ℕ} (h : Line a b z)
    (g : 3 ≤ b.val → hue c = b.val - 2) (e : hue b = 0) (i : Fin k) :
    hue a = i.val+1 ∨ z = i.val+1 ∨ hue c = i.val+1 := by
  have hx := h.2 e i
  by_cases f : 3 ≤ b.val
  · specialize g f; omega
  · omega

variable [NeZero n]
def Grid (k n t w : ℕ) [NeZero n] :=
  ∃ u v : Fin n → D k,
    (∀ i, Cell (u i) (u (i+1)) (v i) (v (i+(t : Fin n)))) ∧
    (∑ i, cost (u (i+1)) (v (i+(t : Fin n)))) = w

theorem model (hk : k = 2 ∨ k = 3) (w : ℕ) :
    Achieves k (P n t) w ↔ Grid k n t w := by
  have eqw (f : Vertex n → Hue k) :
      weight f = ∑ i, (wt (f (false,i)).val + wt (f (true,i)).val) := by
    rw [weight, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib, add_comm]
  let δ : Bool → Fin n := fun b => ↑(jump t b)
  constructor
  · rintro ⟨f,h,rfl⟩
    have hc (b : Bool) (i : Fin n) :
        Covers (f (b,i-δ b)) (f (b,i)) (f (!b,i)) (f (b,i+δ b)) := by
      intro e c
      obtain ⟨⟨a,j⟩,adj,q⟩ := h (b,i) e c
      change (a = !b ∧ j = i) ∨ (a = b ∧ (j = i+δ b ∨ j = i-δ b)) at adj
      rcases adj with ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ <;> tauto
    choose s hs using fun b i => fits_exists hk _ _ _ _ (hc b i)
    let a (b : Bool) (i : Fin n) := s b (i-δ b)
    have E (b : Bool) (i : Fin n) : a b (i+δ b) = s b i := by simp [a]
    have L (b : Bool) (i : Fin n) : Line (a b i) (s b i) (hue (s (!b) i)) := by
      unfold Line a
      rw [(hs b i).1, (hs (!b) i).1, (hs b _).1]
      have g := (hs b (i-δ b)).2.1
      rw [sub_add_cancel] at g
      exact ⟨g,(hs b i).2.2⟩
    have d0 : δ false = 1 := by simp [δ, jump]
    have d1 : δ true = ↑t := rfl
    refine ⟨a false, a true, ?_, ?_⟩
    · intro i
      rw [← d0, ← d1, E, E]
      exact ⟨L false i,L true i⟩
    · rw [eqw]
      apply Finset.sum_congr rfl
      intro i _
      rw [← d0, ← d1, E, E, cost, charge, charge, (hs false i).1, (hs true i).1]
  · rintro ⟨u,v,h,rfl⟩
    let a : Bool → Fin n → D k := fun b => if b then v else u
    let f : Vertex n → Hue k := fun ⟨b,i⟩ =>
      ⟨hue (a b (i+δ b)), by unfold hue; split <;> omega⟩
    have d0 : δ false = 1 := by simp [δ, jump]
    have d1 : δ true = ↑t := rfl
    have L (b : Bool) (i : Fin n) :
        Line (a b i) (a b (i+δ b)) (hue (a (!b) (i+δ (!b)))) := by
      cases b
      · simp only [Bool.not_false, d0,d1]; exact (h i).1
      · simp only [Bool.not_true, d0,d1]; exact (h i).2
    refine ⟨f, ?_, ?_⟩
    · rintro ⟨b,i⟩ e c
      rcases line_covers (L b i) (L b (i+δ b)).1 e c with g|g|g
      · refine ⟨(b,i-δ b), Or.inr ⟨rfl, Or.inr rfl⟩, ?_⟩
        change hue (a b (i-δ b+δ b)) = _
        rwa [sub_add_cancel]
      · exact ⟨(!b,i), Or.inl ⟨rfl,rfl⟩,g⟩
      · exact ⟨(b,i+δ b), Or.inr ⟨rfl,Or.inl rfl⟩,g⟩
    · rw [eqw]
      simp [f, a, d0, d1, cost, charge]
end Rainbow
