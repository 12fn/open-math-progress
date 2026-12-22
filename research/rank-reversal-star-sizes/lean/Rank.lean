import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
noncomputable section
open Classical
namespace Directed

abbrev Graph (V : Type) := V → V → Prop
variable {V : Type}

inductive Walk (E : Graph V) : V → V → ℕ → Prop where
  | nil (v) : Walk E v v 0
  | cons {u v w n} : E u v → Walk E v w n → Walk E u w (n+1)

def add (E : Graph V) (x y : V) : Graph V :=
  fun u v => E u v ∨ (u = x ∧ v = y)

def term (a : ℕ → ℝ) (E : Graph V) (u v : V) : ℝ :=
  if h : ∃ n, Walk E u v n then a (Nat.find h) else 0

def score [Fintype V] (a : ℕ → ℝ) (E : Graph V) (v : V) :=
  ∑ u, term a E u v

def Rank (a : ℕ → ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] (E : Graph V) (x y w : V),
    x ≠ y → ¬ E x y → w ≠ y →
    score a E w ≤ score a E y → score a (add E x y) w < score a (add E x y) y

theorem column (a : ℕ → ℝ) (E : Graph V) (v : V) (d : V → ℕ)
    (zero : ∀ u, d u = 0 ↔ u = v)
    (lower : ∀ u w, E u w → d u ≤ d w + 1)
    (step : ∀ u, d u ≠ 0 → ∃ w, E u w ∧ d u = d w + 1) (u : V) :
    term a E u v = a (d u) := by
  have ub : ∀ n b, d b = n → Walk E b v n := by
    intro n
    induction n with
    | zero => intro b h; rw [(zero b).mp h]; exact .nil _
    | succ n ih =>
      intro b h
      obtain ⟨w, e, eq⟩ := step b (by omega)
      exact .cons e (ih w (by omega))
  have lb : ∀ {b c n}, Walk E b c n → d b ≤ d c + n := by
    intro b c n h
    induction h with
    | nil => simp
    | cons e _ ih => have := lower _ _ e; omega
  have h : ∃ n, Walk E u v n := ⟨_, ub _ u rfl⟩
  rw [term, dif_pos h]
  have := lb (Nat.find_spec h)
  have := (zero v).mpr rfl
  have := Nat.find_min' h (ub _ u rfl)
  congr 1
  omega

abbrev Site (n N : ℕ) := Fin (n+3) ⊕ Fin N
abbrev Node (n N : ℕ) := Bool × Site n N
variable {n N : ℕ}
def level : Site n N → ℕ
  | .inl i => i.val
  | .inr _ => n+3

def hub (n N : ℕ) (b : Bool) : Node n N := (b, .inl 0)
def start (n N : ℕ) : Node n N := (true, .inl 2)

def tree (n N : ℕ) : Graph (Node n N) := fun u v =>
  (u.1 = v.1 ∧ level u.2 = level v.2 + 1) ∨
  (u.1 ≠ v.1 ∧ level u.2 = 0 ∧ level v.2 = 0)

def graph (n N : ℕ) (post : Bool) :=
  if post then add (tree n N) (start n N) (hub n N true) else tree n N

def dist (post side : Bool) (u : Node n N) :=
  (level u.2 - (if post = true ∧ u.1 = true ∧ 2 ≤ level u.2 then 1 else 0)) +
  (if u.1 = side then 0 else 1)

lemma level_zero (s : Site n N) : level s = 0 ↔ s = .inl 0 := by
  cases s with
  | inl i => simp only [level, Sum.inl.injEq, Fin.ext_iff,Fin.val_zero]
  | inr i => simp [level]

lemma distances (a : ℕ → ℝ) (p b : Bool) (u : Node n N) :
    term a (graph n N p) u (hub n N b) = a (dist p b u) := by
  apply column
  · rintro ⟨c,i⟩
    change (level i - (if p = true ∧ c = true ∧ 2 ≤ level i then 1 else 0)) +
      (if c = b then 0 else 1) = 0 ↔ _
    rw [hub, Prod.mk.injEq, ← level_zero]
    by_cases e : c = b <;> simp [e] ; split_ifs <;> omega
  · intro v w e
    have old : tree n N v w → dist p b v ≤ dist p b w + 1 := by
      rintro (⟨eq,h⟩|⟨_,h,g⟩)
      · unfold dist
        rw [eq]
        by_cases q : p = true ∧ w.1 = true
        · obtain ⟨r,s⟩ := q; simp only [r,s,true_and]; split_ifs <;> omega
        · simp only [← and_assoc, q, false_and, if_false]; omega
      · unfold dist
        rw [h,g]
        split_ifs <;> omega
    cases p
    · exact old e
    · change tree n N v w ∨ _ at e
      rcases e with e|⟨rfl,rfl⟩
      · exact old e
      · cases b <;> simp [dist, start, hub, level, Nat.mod_eq_of_lt (show 2 < n+3 by omega)]
  · rintro ⟨c,i⟩ h
    have sub : ∀ v w, tree n N v w → graph n N p v w := by
      intro v w e
      cases p
      · exact e
      · exact Or.inl e
    by_cases z : level i = 0
    · have ne : c ≠ b := by
        intro eq
        simp [dist, z, eq] at h
      refine ⟨hub n N b, sub _ _ (Or.inr ⟨ne,z,rfl⟩), ?_⟩
      simp [dist, z, ne, hub]; simp [level]
    by_cases special : p = true ∧ c = true ∧ level i = 2
    · obtain ⟨rfl,rfl,hi⟩ := special
      have hi' : i = Sum.inl 2 := by
        cases i with
        | inl j =>
          simp only [level] at hi
          simp [Fin.ext_iff,hi,Nat.mod_eq_of_lt (show 2 < n+3 by omega)]
        | inr j => simp [level] at hi
      subst i
      refine ⟨hub n N true, Or.inr ⟨rfl,rfl⟩, ?_⟩
      cases b <;> simp [dist,hub,level,Nat.mod_eq_of_lt (show 2 < n+3 by omega)]
    · have bound : level i ≤ n+3 := by cases i <;> simp [level]
      let j : Fin (n+3) := ⟨level i - 1, by omega⟩
      refine ⟨(c,.inl j),sub _ _ (Or.inl ⟨rfl,?_⟩),?_⟩
      · change level i = level i - 1 + 1
        omega
      · have hj : level (Sum.inl j : Site n N) = level i - 1 := rfl
        simp only [dist,hj]
        by_cases eq : p = true ∧ c = true
        · obtain ⟨r,s⟩ := eq; subst p; subst c; simp at special; simp only [true_and]; split_ifs <;> omega
        · simp only [← and_assoc, eq, false_and, if_false]; omega

def D (a : ℕ → ℝ) (i : ℕ) := a i - 2*a (i+1) + a (i+2)

def gapAt (a : ℕ → ℝ) (p : Bool) (i : Site n N) :=
  (a (dist p true (true,i)) - a (dist p false (true,i))) +
  (a (dist p true (false,i)) - a (dist p false (false,i)))

lemma gap (a : ℕ → ℝ) (n N : ℕ) (p : Bool) :
    score a (graph n N p) (hub n N true) - score a (graph n N p) (hub n N false) =
    ∑ i : Site n N, gapAt a p i := by
  simp only [score, distances, Finset.sum_sub_distrib, Fintype.sum_prod_type,
    Fintype.sum_bool, gapAt, Finset.sum_add_distrib]
  ring

lemma forced (a : ℕ → ℝ) (r : Rank a) (n N : ℕ) :
    0 < (∑ i : Fin (n+3), gapAt a true (Sum.inl i : Site n N)) + (N:ℝ)* D a (n+2) := by
  have tie : score a (tree n N) (hub n N false) ≤ score a (tree n N) (hub n N true) := by
    apply sub_nonneg.mp
    change 0 ≤ score a (graph n N false) _ - score a (graph n N false) _
    rw [gap]
    apply le_of_eq
    symm
    apply Finset.sum_eq_zero
    intro i _
    simp [gapAt,dist]
  have h := sub_pos.mpr (r (tree n N) (start n N) (hub n N true) (hub n N false)
    (by simp [start,hub,Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < n+3 by omega)])
    (by simp [tree,start,hub,level,Nat.mod_eq_of_lt (show 2 < n+3 by omega)])
    (by simp [hub]) tie)
  change 0 < score a (graph n N true) _ - score a (graph n N true) _ at h
  rw [gap,Fintype.sum_sum_type] at h
  have leaf (i : Fin N) : gapAt a true (Sum.inr i : Site n N) = D a (n+2) := by
    simp [gapAt,dist,level,D]
    ring
  simpa only [leaf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

theorem convexity (a : ℕ → ℝ) (r : Rank a) :
    0 < D a 1 ∧ ∀ i : ℕ, 1 ≤ i → 0 ≤ D a i := by
  have h := forced a r 0 0
  have first : 0 < D a 1 := by
    simp [Fin.sum_univ_succ,gapAt,dist,level] at h
    unfold D
    norm_num
    linarith
  refine ⟨first,?_⟩
  rintro (_|_|n) hi
  · omega
  · exact first.le
  · by_contra! neg
    let C := ∑ i : Fin (n+3), gapAt a true (Sum.inl i : Site n 0)
    obtain ⟨N,hN⟩ := exists_nat_gt (C / (- D a (n+2)))
    have lt := (div_lt_iff₀ (neg_pos.mpr neg)).mp hN
    have h' := forced a r n N
    have eq : (∑ i : Fin (n+3), gapAt a true (Sum.inl i : Site n N)) = C := rfl
    rw [eq] at h'
    linarith
#print axioms convexity
end Directed
