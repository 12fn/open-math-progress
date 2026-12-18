/-
Faithfulness of `Cup.dist`: the complete binary tree `T_h` as a Mathlib `SimpleGraph` on the paths of length
`≤ h` (edges: parent - child), and the theorem that `Cup.dist` is its graph distance.  Also: the graph is
connected and has `2^(h+1) - 1` vertices.
-/
import Cup.Defs

namespace Cup

/-- The vertex set of `T_h`. -/
abbrev TV (h : ℕ) := {p : V // p.length ≤ h}

/-- The complete binary tree `T_h`: `p` and `q` are adjacent iff one is a child of the other
(a child of `p` is `p ++ [b]`). -/
def treeGraph (h : ℕ) : SimpleGraph (TV h) where
  Adj p q := ∃ b : Bool, q.1 = p.1 ++ [b] ∨ p.1 = q.1 ++ [b]
  symm := ⟨by
    rintro p q ⟨b, hb⟩
    exact ⟨b, hb.symm⟩⟩
  loopless := ⟨by
    rintro p ⟨b, hb⟩
    rcases hb with hb | hb <;> simpa using congrArg List.length hb⟩

/-- Appending one bit to one argument changes `dist` by at most one. -/
theorem dist_snoc (p q : V) (b : Bool) :
    dist p (q ++ [b]) ≤ dist p q + 1 ∧ dist p q ≤ dist p (q ++ [b]) + 1 := by
  induction p generalizing q with
  | nil => simp; omega
  | cons a p ih =>
    cases q with
    | nil =>
      by_cases hab : a = b
      · subst hab; simp; omega
      · simp [dist, hab]
    | cons c q =>
      by_cases hac : a = c
      · subst hac; simpa using ih q
      · simp [dist, hac]; omega

theorem dist_adj_le {h : ℕ} {x z : TV h} (hadj : (treeGraph h).Adj x z) (y : V) :
    dist x.1 y ≤ dist z.1 y + 1 := by
  obtain ⟨b, hb | hb⟩ := hadj
  · rw [hb, dist_comm x.1 y, dist_comm _ y]; exact (dist_snoc y x.1 b).2
  · rw [hb, dist_comm z.1 y, dist_comm _ y]; exact (dist_snoc y z.1 b).1

/-- Every walk is at least as long as `Cup.dist`. -/
theorem dist_le_walk {h : ℕ} {x y : TV h} (w : (treeGraph h).Walk x y) : dist x.1 y.1 ≤ w.length := by
  induction w with
  | nil => simp [dist_self]
  | cons hadj w ih =>
    rw [SimpleGraph.Walk.length_cons]
    exact (dist_adj_le hadj _).trans (Nat.succ_le_succ ih)

/-- Walk down from a vertex to a descendant. -/
theorem walk_down {h : ℕ} (s : V) : ∀ (x y : TV h), y.1 = x.1 ++ s →
    ∃ w : (treeGraph h).Walk x y, w.length = s.length := by
  induction s with
  | nil =>
    intro x y hy
    have : y = x := Subtype.ext (by simpa using hy)
    subst this
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | cons a s ih =>
    intro x y hy
    have hz : (x.1 ++ [a]).length ≤ h := by
      have := y.2; rw [hy] at this; simp at this ⊢; omega
    obtain ⟨w, hw⟩ := ih ⟨x.1 ++ [a], hz⟩ y (by simp [hy])
    have hadj : (treeGraph h).Adj x ⟨x.1 ++ [a], hz⟩ := ⟨a, Or.inl rfl⟩
    exact ⟨SimpleGraph.Walk.cons hadj w, by simp [hw]⟩

theorem walk_via {h : ℕ} (r p q : V) (x y : TV h) (hx : x.1 = r ++ p) (hy : y.1 = r ++ q) :
    ∃ w : (treeGraph h).Walk x y, w.length = p.length + q.length := by
  have hr : r.length ≤ h := by
    have := x.2; rw [hx] at this; simp at this; omega
  obtain ⟨w1, h1⟩ := walk_down p ⟨r, hr⟩ x hx
  obtain ⟨w2, h2⟩ := walk_down q ⟨r, hr⟩ y hy
  exact ⟨w1.reverse.append w2, by simp [h1, h2]⟩

/-- There is a walk of length `Cup.dist`. -/
theorem walk_dist {h : ℕ} (p : V) : ∀ (q r : V) (x y : TV h), x.1 = r ++ p → y.1 = r ++ q →
    ∃ w : (treeGraph h).Walk x y, w.length = dist p q := by
  induction p with
  | nil =>
    intro q r x y hx hy
    simpa using walk_via r [] q x y hx hy
  | cons a p ih =>
    intro q r x y hx hy
    cases q with
    | nil => simpa using walk_via r (a :: p) [] x y hx hy
    | cons b q =>
      by_cases hab : a = b
      · subst hab
        simpa using ih q (r ++ [a]) x y (by simp [hx]) (by simp [hy])
      · obtain ⟨w, hw⟩ := walk_via r (a :: p) (b :: q) x y hx hy
        exact ⟨w, by simp [dist, hab, hw]⟩

theorem exists_walk {h : ℕ} (x y : TV h) : ∃ w : (treeGraph h).Walk x y, w.length = dist x.1 y.1 :=
  walk_dist x.1 y.1 [] x y rfl rfl

instance (h : ℕ) : Nonempty (TV h) := ⟨⟨[], Nat.zero_le _⟩⟩

/-- `T_h` is connected. -/
theorem treeGraph_connected (h : ℕ) : (treeGraph h).Connected :=
  { preconnected := fun x y => ⟨(exists_walk x y).choose⟩ }

/-- `Cup.dist` is the graph distance of the complete binary tree `T_h`. -/
theorem treeGraph_dist (h : ℕ) (p q : {p : V // p.length ≤ h}) : (treeGraph h).dist p q = dist p.1 q.1 := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := exists_walk p q
    rw [← hw]; exact SimpleGraph.dist_le w
  · obtain ⟨w, hw⟩ := ((treeGraph_connected h).preconnected p q).exists_walk_length_eq_dist
    rw [← hw]; exact dist_le_walk w

/-! ### The number of vertices -/

/-- A vertex of `T_(h+1)` is the root or a vertex of `T_h` below one of the two children of the root. -/
def tvEquiv (h : ℕ) : TV (h + 1) ≃ Unit ⊕ (Bool × TV h) where
  toFun p := match p with
    | ⟨[], _⟩ => Sum.inl ()
    | ⟨b :: q, hq⟩ => Sum.inr (b, ⟨q, by simpa using hq⟩)
  invFun s := match s with
    | Sum.inl _ => ⟨[], Nat.zero_le _⟩
    | Sum.inr (b, q) => ⟨b :: q.1, by simpa using q.2⟩
  left_inv := by rintro ⟨_ | ⟨b, q⟩, hq⟩ <;> rfl
  right_inv := by rintro (_ | ⟨b, q⟩) <;> rfl

def tvEquivZero : TV 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨[], le_rfl⟩
  left_inv := by
    rintro ⟨p, hp⟩
    have : p = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hp)
    subst this; rfl
  right_inv := by intro _; rfl

instance tvFinite : ∀ h : ℕ, Finite (TV h)
  | 0 => Finite.of_equiv _ tvEquivZero.symm
  | h + 1 => by
    have := tvFinite h
    exact Finite.of_equiv _ (tvEquiv h).symm

/-- `T_h` has `2^(h+1) - 1` vertices. -/
theorem card_TV (h : ℕ) : Nat.card {p : V // p.length ≤ h} = 2 ^ (h + 1) - 1 := by
  induction h with
  | zero => rw [Nat.card_congr tvEquivZero]; simp
  | succ h ih =>
    rw [Nat.card_congr (tvEquiv h), Nat.card_sum, Nat.card_prod, ih]
    have : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
    simp [pow_succ]; omega

end Cup

#print axioms Cup.treeGraph_dist
#print axioms Cup.treeGraph_connected
#print axioms Cup.card_TV
