import Axis

/-! The two physical equations with collinear sites. Equality of the two
moments forces equality of all squared distances by strict antitonicity. -/
open Finset Set
noncomputable section
namespace Sharp

variable {n : ℕ} (a m : Fin n → ℝ)

def L (x y : ℝ) (i : Fin n) : ℝ := (x-a i)^2 + y^2
def wt (x y : ℝ) (i : Fin n) : ℝ := m i / (Real.sqrt (L a x y i))^3

structure Root (x y : ℝ) : Prop where
  pos : ∀ i, 0 < L a x y i
  first : ∑ i, wt a m x y i * (x - a i) = x
  second : (∑ i, wt a m x y i) * y = y

def roots : Set (ℝ × ℝ) := {p | Root a m p.1 p.2}

structure Special (x y : ℝ) : Prop extends Root a m x y where
  normed : ∑ i, wt a m x y i = 1

variable {a m} {x y z t : ℝ}

lemma Root.special (h : Root a m x y) (hy : y ≠ 0) : Special a m x y :=
  ⟨h, mul_right_cancel₀ hy (h.second.trans (one_mul _).symm)⟩

lemma Special.center (h : Special a m x y) : ∑ i, wt a m x y i * a i = 0 := by
  have he := h.first
  simp_rw [mul_sub] at he
  rw [sum_sub_distrib, ← Finset.sum_mul, h.normed] at he
  linarith

lemma axis_iff : Root a m x 0 ↔ x ∈ axial a m := by
  unfold axial forceX
  simp only [mem_ofPred_eq, sub_eq_zero]
  have hpos : (∀ i, 0 < L a x 0 i) ↔ ∀ i, x ≠ a i := by
    simp [L, sq_pos_iff, sub_ne_zero]
  constructor
  · intro h
    exact ⟨hpos.mp h.pos, by simpa [wt, L, Real.sqrt_sq_eq_abs] using h.first.symm⟩
  · rintro ⟨h, e⟩
    exact ⟨hpos.mpr h, by simpa [wt, L, Real.sqrt_sq_eq_abs] using e.symm, by simp⟩

lemma Root.reflect (h : Root a m x y) : Root a m x (-y) := by
  have hw : wt a m x (-y) = wt a m x y := by ext; simp [wt, L]
  exact ⟨by simpa [L] using h.pos, by rw [hw, h.first], by rw [hw, mul_neg, h.second]⟩

lemma decreasing (hm : ∀ i, 0 < m i) (i : Fin n)
    (hx : 0 < L a x y i) (hz : L a x y i < L a z t i) :
    wt a m z t i < wt a m x y i := by
  have hp := Real.sqrt_pos_of_pos hx
  exact div_lt_div_of_pos_left (hm i) (pow_pos hp 3)
    (pow_lt_pow_left₀ (Real.sqrt_lt_sqrt hx.le hz) hp.le (by decide))

lemma equal_distances (hm : ∀ i, 0 < m i) (h : Special a m x y) (g : Special a m z t)
    (i : Fin n) : L a x y i = L a z t i := by
  let f (j : Fin n) := (wt a m x y j - wt a m z t j) * (L a z t j - L a x y j)
  have strict (j) (hj : L a x y j ≠ L a z t j) : 0 < f j := by
    rcases lt_or_gt_of_ne hj with e|e
    · exact mul_pos (sub_pos.mpr (decreasing hm j (h.pos j) e)) (sub_pos.mpr e)
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (decreasing hm j (g.pos j) e)) (sub_neg.mpr e)
  have hn (j) : 0 ≤ f j := by
    by_cases hj : L a x y j = L a z t j
    · simp [f, hj]
    exact (strict j hj).le
  let c := z^2+t^2-(x^2+y^2)
  have he (j) : f j = (wt a m x y j - wt a m z t j) * c -
      (wt a m x y j * a j - wt a m z t j * a j) * (2*(z-x)) := by
    dsimp [f, c, L]
    ring
  have he0 : ∑ j, f j = 0 := by
    simp_rw [he]
    rw [sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_sub_distrib,
      sum_sub_distrib, h.normed, g.normed, h.center, g.center]
    ring
  by_contra hne
  exact (strict i hne).not_ge ((single_le_sum (f := f) (fun j _ => hn j) (mem_univ i)).trans
    he0.le)

lemma special_unique (ha : StrictMono a) (hm : ∀ i, 0 < m i) (hn : 2 ≤ n)
    (h : Special a m x y) (g : Special a m z t) : x = z ∧ (y = t ∨ y = -t) := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij := ha (show i < j from Nat.zero_lt_one)
  have hi := equal_distances hm h g i
  have hj := equal_distances hm h g j
  unfold L at hi hj
  have h0 : (a j - a i) * (x-z) = 0 := by linear_combination (hi-hj)/2
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (sub_pos.mpr hij).ne')
  subst z
  exact ⟨rfl, sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)⟩

def onLine (a m : Fin n → ℝ) : Set (ℝ × ℝ) := (fun x => (x,(0:ℝ))) '' axial a m

lemma line_size (ha : StrictMono a) (hm : ∀ i, 0 < m i) :
    (onLine a m).encard = n + 1 := by
  have hi : Function.Injective (fun x : ℝ => (x,(0:ℝ))) :=
    fun _ _ e => congrArg Prod.fst e
  rw [onLine, hi.encard_image, axis_count ha hm]

lemma line_sub : onLine a m ⊆ roots a m := by
  rintro _ ⟨x, hx, rfl⟩
  exact axis_iff.mpr hx

lemma pair_count (ha : StrictMono a) (hm : ∀ i, 0 < m i) (hn : 2 ≤ n)
    (h : Root a m x y) (hy : y ≠ 0) :
    (roots a m).encard = n + 3 ∧ ∀ b : ℝ, ¬ Special a m b 0 := by
  have eq : roots a m = insert (x,y) (insert (x,-y) (onLine a m)) := by
    ext ⟨z,t⟩
    constructor
    · intro g
      change Root a m z t at g
      by_cases ht : t = 0
      · subst t
        exact Or.inr (Or.inr ⟨z, axis_iff.mp g, rfl⟩)
      obtain ⟨rfl, e|e⟩ := special_unique ha hm hn (g.special ht) (h.special hy)
      · exact Or.inl (by rw [e])
      · exact Or.inr (Or.inl (by rw [e]))
    · rintro (e|e|hg)
      · rw [e]; exact h
      · rw [e]; exact h.reflect
      · exact line_sub hg
  have out (z : ℝ) (hz : z ≠ 0) : (x,z) ∉ onLine a m := by
    rintro ⟨_, _, e⟩
    exact hz (congrArg Prod.snd e.symm)
  constructor
  · have hne : (x,y) ∉ insert (x,-y) (onLine a m) := by
      rintro (e|e)
      · have he : y = -y := congrArg Prod.snd e
        exact hy (by linarith)
      · exact out y hy e
    rw [eq, encard_insert_of_notMem hne, encard_insert_of_notMem (out _ (neg_ne_zero.mpr hy)),
      line_size ha hm]
    ring
  · intro b hb
    rcases (special_unique ha hm hn (h.special hy) hb).2 with e|e <;> simp_all

theorem line_count (ha : StrictMono a) (hm : ∀ i, 0 < m i) (hn : 2 ≤ n) :
    (roots a m).encard = n + 1 ∨
      ((roots a m).encard = n + 3 ∧ ∀ b : ℝ, ¬ Special a m b 0) := by
  by_cases h : ∃ x y, Root a m x y ∧ y ≠ 0
  · obtain ⟨x, y, g, hy⟩ := h
    exact Or.inr (pair_count ha hm hn g hy)
  · have eq : roots a m = onLine a m := by
      refine Subset.antisymm ?_ line_sub
      rintro ⟨x,y⟩ hg
      have he : y = 0 := by_contra fun hy => h ⟨x, y, hg, hy⟩
      subst y
      exact ⟨x, axis_iff.mp hg, rfl⟩
    exact Or.inl (eq ▸ line_size ha hm)

#print axioms special_unique
#print axioms line_count
end Sharp
