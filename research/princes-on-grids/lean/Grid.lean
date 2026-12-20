import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Nat.Dist

open SimpleGraph

/-- Some vertices of the grid carry distinct positive labels at most its diameter.
Every vertex, including each labelled one, is at the prescribed distance from
at least one of the labelled vertices. -/
def Solvable (N n : ℕ) : Prop :=
  ∃ (S : Finset (Fin n × Fin N)) (L : Fin n × Fin N → ℕ),
    Set.InjOn L S ∧
    (∀ v ∈ S, 1 ≤ L v ∧ L v ≤ N + n - 2) ∧
    ∀ w, ∃ v ∈ S, (pathGraph n □ pathGraph N).dist v w = L v

namespace Princes

private lemma walk_bound {m : ℕ} {u v : Fin m} (p : (pathGraph m).Walk u v) :
    Nat.dist u.val v.val ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    rw [Walk.length_cons]
    rw [pathGraph_adj] at h
    have := Nat.dist.triangle_inequality a.val b.val c.val
    have hab : Nat.dist a.val b.val = 1 := by unfold Nat.dist; omega
    omega

private lemma path_upper {m : ℕ} (u v : Fin m) (h : u.val ≤ v.val) :
    (pathGraph m).dist u v ≤ v.val - u.val := by
  by_cases he : u = v
  · simp [he]
  let w : Fin m := ⟨u.val + 1, by omega⟩
  have hw : w.val = u.val + 1 := rfl
  have hadj : (pathGraph m).Adj u w := pathGraph_adj.mpr (.inl rfl)
  have step := hadj.reachable.dist_triangle_left v
  rw [dist_eq_one_iff_adj.mpr hadj] at step
  have := path_upper w v (by omega)
  omega
termination_by v.val - u.val
decreasing_by omega

lemma path_dist {m : ℕ} (u v : Fin m) :
    (pathGraph m).dist u v = Nat.dist u.val v.val := by
  apply le_antisymm
  · rcases le_total u.val v.val with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      exact path_upper u v h
    · rw [dist_comm, Nat.dist_eq_sub_of_le_right h]
      exact path_upper v u h
  · obtain ⟨p, hp⟩ := (pathGraph_preconnected m u v).exists_walk_length_eq_dist
    rw [← hp]
    exact walk_bound p

/-- The distance in the box product is the sum of the absolute coordinate differences. -/
theorem grid_dist {N n : ℕ} (v w : Fin n × Fin N) :
    (pathGraph n □ pathGraph N).dist v w =
      Nat.dist v.1.val w.1.val + Nat.dist v.2.val w.2.val := by
  rw [← path_dist, ← path_dist]
  unfold SimpleGraph.dist
  rw [edist_boxProd, ENat.toNat_add]
  · exact edist_ne_top_iff_reachable.mpr (pathGraph_preconnected _ _ _)
  · exact edist_ne_top_iff_reachable.mpr (pathGraph_preconnected _ _ _)

lemma cast_dist (a b : ℕ) : (Nat.dist a b : ℤ) = |(a : ℤ) - b| := by
  rw [abs_eq_max_neg]
  unfold Nat.dist
  omega

theorem grid_dist_abs {N n : ℕ} (v w : Fin n × Fin N) :
    ((pathGraph n □ pathGraph N).dist v w : ℤ) =
      |(v.1.val : ℤ) - w.1.val| + |(v.2.val : ℤ) - w.2.val| := by
  rw [grid_dist, Int.natCast_add, cast_dist, cast_dist]

/-- A relation of triples is a partial matching between labels and positions. -/
def Compatible (P : ℤ → ℤ → ℤ → Prop) : Prop :=
  ∀ {l a b l' a' b'}, P l a b → P l' a' b' → (l = l' ↔ a = a' ∧ b = b')

/-- Each cell has a witness with both position and label in range. -/
def Covers (N n : ℤ) (P : ℤ → ℤ → ℤ → Prop) : Prop :=
  ∀ r c : ℤ, 0 ≤ r → r < n → 0 ≤ c → c < N →
    ∃ l a b, P l a b ∧ 1 ≤ l ∧ l ≤ N + n - 2 ∧
      0 ≤ a ∧ a < n ∧ 0 ≤ b ∧ b < N ∧ |a - r| + |b - c| = l

/-- Restrict a possibly infinite pattern to legal placements on the finite grid. -/
lemma realize {N n : ℕ} {P : ℤ → ℤ → ℤ → Prop}
    (inj : Compatible P) (cov : Covers N n P) : Solvable N n := by
  classical
  let valid (v : Fin n × Fin N) (l : ℕ) :=
    P l v.1.val v.2.val ∧ 1 ≤ l ∧ l ≤ N + n - 2
  let S := Finset.univ.filter fun v => ∃ l, valid v l
  let L (v) := if h : ∃ l, valid v l then h.choose else 0
  have spec (v) (hv : v ∈ S) : valid v (L v) := by
    have h := (Finset.mem_filter.mp hv).2
    simp only [L, dif_pos h]
    exact h.choose_spec
  refine ⟨S, L, ?_, fun v hv => (spec v hv).2, ?_⟩
  · intro v hv w hw he
    obtain ⟨e₁, e₂⟩ := (inj (spec v hv).1 (spec w hw).1).mp (by rw [he])
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro w
    obtain ⟨l, a, b, hp, hl, hu, ha, ha', hb, hb', he⟩ :=
      cov w.1.val w.2.val (by omega) (by omega) (by omega) (by omega)
    let v : Fin n × Fin N := (⟨a.toNat, by omega⟩, ⟨b.toNat, by omega⟩)
    have va : (v.1.val : ℤ) = a := Int.toNat_of_nonneg ha
    have vb : (v.2.val : ℤ) = b := Int.toNat_of_nonneg hb
    have hv : v ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.toNat, ?_, by omega, by omega⟩
      rwa [va, vb, Int.toNat_of_nonneg (show 0 ≤ l by omega)]
    have eq := (inj (spec v hv).1 hp).mpr ⟨va, vb⟩
    refine ⟨v, hv, ?_⟩
    apply Int.ofNat_inj.mp
    rw [grid_dist_abs, va, vb, he, eq]

end Princes
