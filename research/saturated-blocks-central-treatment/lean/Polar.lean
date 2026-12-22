import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.Rev

noncomputable section
open Finset
namespace Centre
variable {k : ℕ}

def K (ρ : ℕ → ℝ) (i j : Fin k) := ρ (Nat.dist i j)
def Q (ρ : ℕ → ℝ) (z : Fin k → ℝ) :=
  ∑ i, ∑ j, K ρ i j * z i * z j

def mir (m : Fin k) (i : Fin k) : Fin k :=
  if i ≤ m then ⟨m.val - i.val, by omega⟩ else i

lemma mir2 (m i : Fin k) : mir m (mir m i) = i := by
  by_cases h : i ≤ m
  · have h' : mir m i ≤ m := by rw [mir, if_pos h]; exact Nat.sub_le ..
    rw [mir, if_pos h', mir, if_pos h]
    ext
    simp
    omega
  · simp [mir, h]

def sortAt (m : Fin k) (z : Fin k → ℝ) (i : Fin k) :=
  if i ≤ mir m i then min (z i) (z (mir m i)) else max (z i) (z (mir m i))

lemma sorted (m : Fin k) (z : Fin k → ℝ) (i : Fin k) (h : i ≤ mir m i) :
    sortAt m z i = min (z i) (z (mir m i)) ∧
    sortAt m z (mir m i) = max (z i) (z (mir m i)) := by
  refine ⟨if_pos h, ?_⟩
  rcases h.eq_or_lt with e|e
  · simp only [← e, sortAt, le_refl, if_true, min_self, max_self]
  · simp only [sortAt, mir2, if_neg (not_le_of_gt e), max_comm]

lemma orbit (m : Fin k) (g : Fin k → ℝ) :
    ∑ i, (g i + g (mir m i)) = 2 * ∑ i, g i := by
  have h : Function.Involutive (mir m) := mir2 m
  rw [sum_add_distrib, two_mul]
  exact congrArg ((∑ i, g i) + ·) (Equiv.sum_comp h.toPerm g)

lemma sort_sum (m : Fin k) (z : Fin k → ℝ) (g : ℝ → ℝ) :
    ∑ i, g (sortAt m z i) = ∑ i, g (z i) := by
  have aux (i : Fin k) (hi : i ≤ mir m i) :
      g (sortAt m z i) + g (sortAt m z (mir m i)) = g (z i) + g (z (mir m i)) := by
    rw [(sorted m z i hi).1, (sorted m z i hi).2]
    rcases le_total (z i) (z (mir m i)) with e|e
    · rw [min_eq_left e, max_eq_right e]
    · rw [min_eq_right e, max_eq_left e, add_comm]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [← orbit m (fun i => g (sortAt m z i)), ← orbit m (fun i => g (z i))]
  apply sum_congr rfl
  intro i _
  rcases le_total i (mir m i) with h|h
  · exact aux i h
  · have t := aux (mir m i) (by rwa [mir2])
    rw [mir2] at t
    exact (add_comm ..).trans (t.trans (add_comm ..))

lemma four (a b x y u v : ℝ) (h : b ≤ a) :
    a*x*u + b*x*v + (b*y*u + a*y*v) ≤
    a*min x y*min u v + b*min x y*max u v +
    (b*max x y*min u v + a*max x y*max u v) := by
  rcases le_total x y with hx|hx <;> rcases le_total u v with hu|hu
  · rw [min_eq_left hx, max_eq_right hx, min_eq_left hu, max_eq_right hu]
  · rw [min_eq_left hx, max_eq_right hx, min_eq_right hu, max_eq_left hu]
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx)) (sub_nonneg.mpr hu)]
  · rw [min_eq_right hx, max_eq_left hx, min_eq_left hu, max_eq_right hu]
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx)) (sub_nonneg.mpr hu)]
  · rw [min_eq_right hx, max_eq_left hx, min_eq_right hu, max_eq_left hu]
    exact le_of_eq (by ring)

lemma twoTerms (a b x y u : ℝ) (h : a ≤ b) (hu : 0 ≤ u) :
    a*x*u + b*y*u ≤ a*min x y*u + b*max x y*u := by
  rcases le_total x y with hx|hx
  · rw [min_eq_left hx, max_eq_right hx]
  · rw [min_eq_right hx, max_eq_left hx]
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx)) hu]

variable {ρ : ℕ → ℝ}

def tile (ρ : ℕ → ℝ) (m : Fin k) (z : Fin k → ℝ) (i j : Fin k) :=
  K ρ i j*z i*z j + K ρ i (mir m j)*z i*z (mir m j) +
  (K ρ (mir m i) j*z (mir m i)*z j + K ρ (mir m i) (mir m j)*z (mir m i)*z (mir m j))

lemma tile_comm (m : Fin k) (z : Fin k → ℝ) (i j : Fin k) :
    tile ρ m z i j = tile ρ m z j i := by
  have e (x y : Fin k) : K ρ x y = K ρ y x := by simp [K, Nat.dist, add_comm]
  unfold tile
  rw [e i j, e i (mir m j), e (mir m i) j, e (mir m i) (mir m j)]
  ring

lemma outer (hρ : Antitone ρ) (m : Fin k) (z : Fin k → ℝ)
    (hz : ∀ j, m < j → 0 ≤ z j) (i j : Fin k) (hi : i ≤ mir m i) (hj : m < j) :
    tile ρ m z i j ≤ tile ρ m (sortAt m z) i j := by
  have e : mir m j = j := if_neg (not_le_of_gt hj)
  have f : sortAt m z j = z j := by simp [sortAt, e]
  have d : K ρ i j ≤ K ρ (mir m i) j := by
    apply hρ
    unfold Nat.dist
    by_cases t : i ≤ m
    · rw [mir, if_pos t] at hi ⊢
      simp only [Fin.le_def] at hi
      simp only
      omega
    · rw [mir, if_neg t]
  unfold tile
  rw [e, f, (sorted m z i hi).1, (sorted m z i hi).2]
  linarith only [twoTerms _ _ (z i) (z (mir m i)) _ d (hz j hj)]

lemma compare_tile (hρ : Antitone ρ) (m : Fin k) (z : Fin k → ℝ)
    (hz : ∀ j, m < j → 0 ≤ z j) (i j : Fin k) (hi : i ≤ mir m i) (hj : j ≤ mir m j) :
    tile ρ m z i j ≤ tile ρ m (sortAt m z) i j := by
  by_cases ti : i ≤ m
  · by_cases tj : j ≤ m
    · have vi : (mir m i).val = m.val - i.val := by rw [mir, if_pos ti]
      have vj : (mir m j).val = m.val - j.val := by rw [mir, if_pos tj]
      have a : K ρ (mir m i) (mir m j) = K ρ i j := by
        unfold K; congr 1; unfold Nat.dist; omega
      have b : K ρ (mir m i) j = K ρ i (mir m j) := by
        unfold K; congr 1; unfold Nat.dist; omega
      have d : K ρ i (mir m j) ≤ K ρ i j := by
        apply hρ; unfold Nat.dist; omega
      unfold tile
      rw [a,b,(sorted m z i hi).1,(sorted m z i hi).2,
        (sorted m z j hj).1,(sorted m z j hj).2]
      exact four _ _ _ _ _ _ d
    · exact outer hρ m z hz i j hi (lt_of_not_ge tj)
  · rw [tile_comm, tile_comm _ (sortAt m z)]
    exact outer hρ m z hz j i hj (lt_of_not_ge ti)

lemma tileSum (m : Fin k) (z : Fin k → ℝ) :
    ∑ i, ∑ j, tile ρ m z i j = 2 * (2 * Q ρ z) := by
  let g := fun i j => K ρ i j*z i*z j
  have t (i : Fin k) : ∑ j, tile ρ m z i j =
      2 * ∑ j, g i j + 2 * ∑ j, g (mir m i) j := by
    rw [← orbit m (g i), ← orbit m (g (mir m i)), ← sum_add_distrib]; rfl
  simp_rw [t]
  exact orbit m (fun i => 2 * ∑ j, g i j) |>.trans (by rw [← mul_sum]; rfl)

lemma sortQ (hρ : Antitone ρ) (m : Fin k) (z : Fin k → ℝ)
    (hz : ∀ j, m < j → 0 ≤ z j) : Q ρ z ≤ Q ρ (sortAt m z) := by
  have e (w : Fin k → ℝ) (i j : Fin k) : tile ρ m w (mir m i) j = tile ρ m w i j := by
    unfold tile; rw [mir2, add_comm]
  have aux (i j : Fin k) (hj : j ≤ mir m j) :
      tile ρ m z i j ≤ tile ρ m (sortAt m z) i j := by
    rcases le_total i (mir m i) with h|h
    · exact compare_tile hρ m z hz i j h hj
    · rw [← e z i, ← e (sortAt m z) i]
      exact compare_tile hρ m z hz _ j (by rwa [mir2]) hj
  suffices ∑ i, ∑ j, tile ρ m z i j ≤ ∑ i, ∑ j, tile ρ m (sortAt m z) i j by
    rw [tileSum, tileSum] at this
    linarith
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rcases le_total j (mir m j) with h|h
  · exact aux i j h
  · rw [tile_comm, tile_comm _ (sortAt m z), ← e z j, ← e (sortAt m z) j,
        tile_comm, tile_comm _ (sortAt m z)]
    exact aux i _ (by rw [mir2]; exact h)

def Middle (c : Fin k) := k ≤ 2*c.val + 2 ∧ 2*c.val ≤ k

def Free (c : Fin k) (z : Fin k → ℝ) := (∑ i, (z i)^2) - (z c)^2

lemma leftMove (hρ : Antitone ρ) (s c : Fin k) (hc : Middle c) (hs : s ≤ c)
    (z : Fin k → ℝ) (hn : z c ≤ 0) (hp : ∀ i, i ≠ c → 0 ≤ z i) :
    ∃ w : Fin k → ℝ, (∑ i, w i) = ∑ i, z i ∧ w s = z c ∧
      Free s w = Free c z ∧ Q ρ z ≤ Q ρ w := by
  rcases hs.eq_or_lt with e|e
  · subst s; exact ⟨z, rfl, rfl, rfl, le_rfl⟩
  unfold Middle at hc
  let m : Fin k := ⟨s.val+c.val, by omega⟩
  have sm : s ≤ m := by show s.val ≤ s.val+c.val; omega
  have f : mir m s = c := by
    rw [mir, if_pos sm]; ext; simp [m]
  have a : sortAt m z s = z c := by
    rw [(sorted m z s (by rwa [f])).1, f, min_eq_right (hn.trans (hp s e.ne))]
  refine ⟨sortAt m z, sort_sum m z id, a, ?_, sortQ hρ m z ?_⟩
  · unfold Free; rw [sort_sum m z (fun x => x^2), a]
  · intro j hj; apply hp; change s.val+c.val < j.val at hj; omega

lemma revSum (g : Fin k → ℝ) : ∑ i : Fin k, g i.rev = ∑ i, g i :=
  Equiv.sum_comp Fin.revPerm g

lemma revQ (z : Fin k → ℝ) : Q ρ (fun i => z i.rev) = Q ρ z := by
  have e (i j : Fin k) : K ρ i j = K ρ i.rev j.rev := by
    unfold K; congr 1; simp only [Nat.dist, Fin.val_rev]; omega
  unfold Q
  conv_lhs =>
    enter [2, i, 2, j]
    rw [e i j]
  have a (i : Fin k) := revSum (fun j => K ρ i j * z i * z j)
  dsimp only
  simp_rw [a]
  exact revSum (fun i => ∑ j, K ρ i j * z i * z j)

lemma revFree (s : Fin k) (z : Fin k → ℝ) :
    Free s.rev (fun i => z i.rev) = Free s z := by
  unfold Free
  simp only [Fin.rev_rev, revSum (fun i => z i ^ 2)]

lemma move (hρ : Antitone ρ) (s c : Fin k) (hc : Middle c)
    (z : Fin k → ℝ) (hn : z c ≤ 0) (hp : ∀ i, i ≠ c → 0 ≤ z i) :
    ∃ w : Fin k → ℝ, (∑ i, w i) = ∑ i, z i ∧ w s = z c ∧
      Free s w = Free c z ∧ Q ρ z ≤ Q ρ w := by
  rcases le_total s c with e|e
  · exact leftMove hρ s c hc e z hn hp
  have h : Middle c.rev := by unfold Middle at *; rw [Fin.val_rev]; omega
  obtain ⟨w, hw, h1, h2, h3⟩ := leftMove hρ s.rev c.rev h
    (by simp only [Fin.le_def, Fin.val_rev]; omega) (fun i => z i.rev)
    (by simpa using hn) (fun i hi => hp _ (fun t => hi (by rw [← t, Fin.rev_rev])))
  rw [revFree] at h2
  rw [revQ] at h3
  rw [revSum] at hw
  refine ⟨fun i => w i.rev, (revSum w).trans hw, by simpa using h1, ?_, ?_⟩
  · simpa using (revFree s.rev w).trans h2
  · rwa [revQ]

end Centre
