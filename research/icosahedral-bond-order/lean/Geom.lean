import Weight
set_option linter.unusedSectionVars false
open Finset

namespace Ico
abbrev V := EuclideanSpace ℝ (Fin 3)

noncomputable section
open Classical

lemma inner_eq (x y : V) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma ext3 {x y : V} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

/-- cross product -/
def crs (x y : V) : Fin 3 → ℝ :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

def nn (x y : V) : ℝ := (crs x y 0)^2 + (crs x y 1)^2 + (crs x y 2)^2

lemma nn_pos {r : ℝ} {x y : V} (hx : inner ℝ x x = r) (hy : inner ℝ y y = r)
    (h1 : x ≠ y) (h2 : x ≠ -y) : 0 < nn x y := by
  have hL : nn x y = (r - inner ℝ x y) * (r + inner ℝ x y) := by
    have : nn x y = inner ℝ x x * inner ℝ y y - (inner ℝ x y)^2 := by
      simp only [nn, crs, inner_eq]; simp; ring
    rw [this, hx, hy]; ring
  have a1 : 0 < r - inner ℝ x y := by
    have : 0 < inner ℝ (x - y) (x - y) := real_inner_self_pos.2 (sub_ne_zero.2 h1)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hx, hy, real_inner_comm y x] at this
    rw [real_inner_comm y x]
    linarith
  have a2 : 0 < r + inner ℝ x y := by
    have : 0 < inner ℝ (x + y) (x + y) :=
      real_inner_self_pos.2 (fun h => h2 (eq_neg_of_add_eq_zero_left h))
    rw [inner_add_left, inner_add_right, inner_add_right, hx, hy, real_inner_comm y x] at this
    rw [real_inner_comm y x]
    linarith
  rw [hL]; exact mul_pos a1 a2

/-- a vector orthogonal to `x`, `y` is a multiple of the cross product -/
lemma perp {x y w : V} (hp : 0 < nn x y) (h1 : inner ℝ w x = (0:ℝ)) (h2 : inner ℝ w y = (0:ℝ)) :
    ∃ s : ℝ, w 0 = s * crs x y 0 ∧ w 1 = s * crs x y 1 ∧ w 2 = s * crs x y 2 := by
  refine ⟨(w 0 * crs x y 0 + w 1 * crs x y 1 + w 2 * crs x y 2) / nn x y, ?_, ?_, ?_⟩ <;>
  rw [div_mul_eq_mul_div, eq_div_iff hp.ne'] <;>
  rw [inner_eq] at h1 h2 <;> simp only [nn, crs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  · linear_combination
      ((x 2 * y 0 - x 0 * y 2) * x 2 - (x 0 * y 1 - x 1 * y 0) * x 1) * h2
      - ((x 2 * y 0 - x 0 * y 2) * y 2 - (x 0 * y 1 - x 1 * y 0) * y 1) * h1
  · linear_combination
      ((x 0 * y 1 - x 1 * y 0) * x 0 - (x 1 * y 2 - x 2 * y 1) * x 2) * h2
      - ((x 0 * y 1 - x 1 * y 0) * y 0 - (x 1 * y 2 - x 2 * y 1) * y 2) * h1
  · linear_combination
      ((x 1 * y 2 - x 2 * y 1) * x 1 - (x 2 * y 0 - x 0 * y 2) * x 0) * h2
      - ((x 1 * y 2 - x 2 * y 1) * y 1 - (x 2 * y 0 - x 0 * y 2) * y 0) * h1

/-- at most two points of the sphere have the same inner product with `x` and `y` -/
lemma no_three {r c : ℝ} {x y : V} (hx : inner ℝ x x = r) (hy : inner ℝ y y = r)
    (h1 : x ≠ y) (h2 : x ≠ -y) {a b d : V}
    (ha : inner ℝ a a = r) (hb : inner ℝ b b = r) (hd : inner ℝ d d = r)
    (ax : inner ℝ x a = c) (bx : inner ℝ x b = c) (dx : inner ℝ x d = c)
    (ay : inner ℝ y a = c) (by' : inner ℝ y b = c) (dy : inner ℝ y d = c)
    (hab : a ≠ b) (had : a ≠ d) : b = d := by
  have hp := nn_pos hx hy h1 h2
  obtain ⟨s, s0, s1, s2⟩ := perp (w := a - b) hp
    (by rw [inner_sub_left, real_inner_comm x a, real_inner_comm x b, ax, bx, sub_self])
    (by rw [inner_sub_left, real_inner_comm y a, real_inner_comm y b, ay, by', sub_self])
  obtain ⟨t, t0, t1, t2⟩ := perp (w := a - d) hp
    (by rw [inner_sub_left, real_inner_comm x a, real_inner_comm x d, ax, dx, sub_self])
    (by rw [inner_sub_left, real_inner_comm y a, real_inner_comm y d, ay, dy, sub_self])
  simp only [PiLp.sub_apply] at s0 s1 s2 t0 t1 t2
  have hs0 : s ≠ 0 := by
    rintro rfl; exact hab (ext3 (by linarith) (by linarith) (by linarith))
  have ht0 : t ≠ 0 := by
    rintro rfl; exact had (ext3 (by linarith) (by linarith) (by linarith))
  rw [inner_eq] at ha hb hd
  have q1 : s * (2 * (a 0 * crs x y 0 + a 1 * crs x y 1 + a 2 * crs x y 2) - s * nn x y) = 0 := by
    have b0 : b 0 = a 0 - s * crs x y 0 := by linarith
    have b1 : b 1 = a 1 - s * crs x y 1 := by linarith
    have b2 : b 2 = a 2 - s * crs x y 2 := by linarith
    rw [b0, b1, b2] at hb
    simp only [nn]; linear_combination ha - hb
  have q2 : t * (2 * (a 0 * crs x y 0 + a 1 * crs x y 1 + a 2 * crs x y 2) - t * nn x y) = 0 := by
    have b0 : d 0 = a 0 - t * crs x y 0 := by linarith
    have b1 : d 1 = a 1 - t * crs x y 1 := by linarith
    have b2 : d 2 = a 2 - t * crs x y 2 := by linarith
    rw [b0, b1, b2] at hd
    simp only [nn]; linear_combination ha - hd
  have r1 := (mul_eq_zero.1 q1).resolve_left hs0
  have r2 := (mul_eq_zero.1 q2).resolve_left ht0
  have hst : s = t := by
    have : (s - t) * nn x y = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hp.ne'
  subst hst
  exact ext3 (by linarith) (by linarith) (by linarith)

/-- two points of the sphere orthogonal to `x` and `y` are equal or opposite -/
lemma perp_two {r : ℝ} {x y : V} (hx : inner ℝ x x = r) (hy : inner ℝ y y = r)
    (h1 : x ≠ y) (h2 : x ≠ -y) {a b : V} (ha : inner ℝ a a = r) (hb : inner ℝ b b = r)
    (ax : inner ℝ x a = (0:ℝ)) (bx : inner ℝ x b = (0:ℝ))
    (ay : inner ℝ y a = (0:ℝ)) (by' : inner ℝ y b = (0:ℝ)) : a = b ∨ a = -b := by
  have hp := nn_pos hx hy h1 h2
  obtain ⟨s, s0, s1, s2⟩ := perp (w := a) hp (by rw [real_inner_comm, ax])
    (by rw [real_inner_comm, ay])
  obtain ⟨t, t0, t1, t2⟩ := perp (w := b) hp (by rw [real_inner_comm, bx])
    (by rw [real_inner_comm, by'])
  rw [inner_eq] at ha hb
  have : (s - t) * (s + t) * nn x y = 0 := by
    rw [s0, s1, s2] at ha; rw [t0, t1, t2] at hb
    simp only [nn]; linear_combination ha - hb
  rcases mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hp.ne') with h | h
  · left
    have : s = t := by linarith
    subst this
    exact ext3 (by linarith) (by linarith) (by linarith)
  · right
    have : s = -t := by linarith
    subst this
    refine ext3 ?_ ?_ ?_ <;> simp only [PiLp.neg_apply] <;> linarith

/-- number of ordered pairs with inner product `c` -/
abbrev Adj (c : ℝ) : V → V → Prop := fun x y => inner ℝ x y = c

lemma Adj_symm (c : ℝ) (x y : V) : Adj c x y → Adj c y x := fun h => by
  unfold Adj at *; rw [real_inner_comm]; exact h

/-- caps on ordered counts, for a cap function of the number of points -/
def cap (k : ℕ) : ℕ := if k ≤ 10 then 50 else if k = 11 then 54 else 60

section
variable {r : ℝ} (X : Finset V) (hr : 0 < r) (hX : ∀ x ∈ X, inner ℝ x x = r) (hk : #X ≤ 12)
include hr hX

/-- oblique inner products: neither `0` nor `±r` -/
lemma oblique_cap (hk : #X ≤ 12) {c : ℝ} (hc : c ≠ 0) (hcr : c ≠ r) :
    adjS (Adj c) X ≤ cap #X := by
  -- modify adjacency to be irreflexive everywhere
  let A : V → V → Prop := fun x y => inner ℝ x y = c ∧ x ≠ y
  have hAe : adjS (Adj c) X = adjS A X := by
    refine sum_congr rfl fun x hx => ?_
    congr 1
    refine filter_congr fun y hy => ?_
    simp only [A, Adj]
    refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    rintro rfl
    exact hcr (by rw [← h, hX x hx])
  rw [hAe]
  have hs : ∀ x y, A x y → A y x := fun x y h => ⟨by rw [real_inner_comm]; exact h.1, h.2.symm⟩
  have hi : ∀ x, ¬ A x x := fun x h => h.2 rfl
  have hcod : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → codeg A X x y ≤ 2 := by
    intro x hx y hy hne
    by_cases hneg : x = -y
    · have : codeg A X x y = 0 := by
        rw [codeg, card_eq_zero, filter_eq_empty_iff]
        rintro z _ ⟨h1, h2⟩
        have e1 := h1.1; have e2 := h2.1
        rw [hneg, inner_neg_left, e2] at e1
        exact hc (by linarith)
      omega
    · by_contra hcon
      obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := two_lt_card.1 (not_le.1 hcon)
      simp only [mem_filter] at ha hb hd
      exact hbd (no_three (hX x hx) (hX y hy) hne hneg (hX a ha.1) (hX b hb.1) (hX d hd.1)
        ha.2.1.1 hb.2.1.1 hd.2.1.1 ha.2.2.1 hb.2.2.1 hd.2.2.1 hab had)
  unfold cap
  split_ifs with h1 h2
  · exact obl_le_ten A X hs hi hcod h1
  · exact obl_eleven A X hs hi hcod h2
  · exact obl_twelve A X hs hi hcod (by omega)

omit hr hX in
lemma exists_half (X : Finset V) (h0 : ∀ x ∈ X, x ≠ 0) :
    ∃ Y ⊆ X, (∀ y ∈ Y, -y ∉ Y) ∧ ∀ x ∈ X, x ∈ Y ∨ -x ∈ Y := by
  induction X using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | insert a X ha ih =>
    obtain ⟨Y, h1, h2, h3⟩ := ih fun x hx => h0 x (mem_insert_of_mem hx)
    by_cases h : -a ∈ Y
    · refine ⟨Y, h1.trans (subset_insert _ _), h2, fun x hx => ?_⟩
      rcases mem_insert.1 hx with rfl | hx
      · right; exact h
      · exact h3 x hx
    · refine ⟨insert a Y, insert_subset_insert _ h1, ?_, ?_⟩
      · intro y hy hny
        have hane : a ≠ 0 := h0 a (mem_insert_self _ _)
        rcases mem_insert.1 hy with rfl | hy
        · rcases mem_insert.1 hny with e | e
          · refine hane ?_
            ext i
            have := congrArg (fun v : V => v i) e
            simp only [PiLp.neg_apply, PiLp.zero_apply] at this ⊢
            linarith
          · exact h e
        · rcases mem_insert.1 hny with e | e
          · exact h (by rw [← e, neg_neg]; exact hy)
          · exact h2 y hy e
      · intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · left; exact mem_insert_self _ _
        · rcases h3 x hx with e | e
          · left; exact mem_insert_of_mem e
          · right; exact mem_insert_of_mem e

omit hr hX in
lemma sum_half (X Y : Finset V) (hYX : Y ⊆ X) (h2 : ∀ y ∈ Y, -y ∉ Y)
    (h3 : ∀ x ∈ X, x ∈ Y ∨ -x ∈ Y) (g : V → ℕ) (hg : ∀ x, g (-x) = g x) :
    ∑ x ∈ X, g x = ∑ y ∈ Y, (if -y ∈ X then 2 else 1) * g y := by
  have e : ∑ x ∈ X \ Y, g x = ∑ y ∈ Y with -y ∈ X, g y := by
    refine sum_bij' (fun x _ => -x) (fun y _ => -y) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_sdiff] at hx
      rw [mem_filter, neg_neg]
      exact ⟨(h3 x hx.1).resolve_left hx.2, hx.1⟩
    · intro y hy
      rw [mem_filter] at hy
      exact mem_sdiff.2 ⟨hy.2, h2 y hy.1⟩
    · intro x _; exact neg_neg x
    · intro x _; exact neg_neg x
    · intro x _; exact (hg x).symm
  rw [← sum_sdiff hYX, e, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

lemma right_cap (hk : #X ≤ 12) : adjS (Adj 0) X ≤ cap #X := by
  obtain ⟨Y, h1, h2, h3⟩ := exists_half X (by
    rintro x hx rfl; have := hX 0 hx; simp at this; exact hr.ne this)
  let w : V → ℕ := fun y => if -y ∈ X then 2 else 1
  have hcard : ∑ y ∈ Y, w y = #X := by
    have := sum_half X Y h1 h2 h3 (fun _ => 1) (fun _ => rfl)
    simp only [sum_const, smul_eq_mul, mul_one] at this
    exact this.symm
  have hadj : adjS (Adj 0) X = wsum (fun x y => inner ℝ x y = (0:ℝ) ∧ x ≠ y) Y w := by
    have hin : ∀ x, #{y ∈ X | Adj 0 x y} = ∑ y ∈ Y, w y * if Adj 0 x y then 1 else 0 := by
      intro x
      rw [card_filter]
      exact sum_half X Y h1 h2 h3 _ fun z => by simp [Adj, inner_neg_right]
    rw [adjS, sum_half X Y h1 h2 h3 _ fun z => by simp [Adj, inner_neg_left], wsum]
    refine sum_congr rfl fun x hx => ?_
    rw [hin, mul_sum]
    refine sum_congr rfl fun y hy => ?_
    have hne : inner ℝ x y = (0:ℝ) → x ≠ y := by
      rintro h rfl; rw [hX x (h1 hx)] at h; exact hr.ne' h
    by_cases a : inner ℝ x y = (0:ℝ)
    · simp [Adj, a, hne a, w]
    · simp [Adj, a]
  rw [hadj]
  have hs : ∀ x y : V, (inner ℝ x y = (0:ℝ) ∧ x ≠ y) → (inner ℝ y x = (0:ℝ) ∧ y ≠ x) :=
    fun x y h => ⟨by rw [real_inner_comm]; exact h.1, h.2.symm⟩
  have hi : ∀ x : V, ¬ (inner ℝ x x = (0:ℝ) ∧ x ≠ x) := fun x h => h.2 rfl
  have hYr : ∀ y ∈ Y, inner ℝ y y = r := fun y hy => hX y (h1 hy)
  have hnn : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ -y := fun x hx y hy e => h2 y hy (e ▸ hx)
  have hc : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y →
      codeg (fun x y => inner ℝ x y = (0:ℝ) ∧ x ≠ y) Y x y ≤ 1 := by
    intro x hx y hy hne
    refine card_le_one.2 fun a ha b hb => ?_
    simp only [mem_filter] at ha hb
    exact (perp_two (hYr x hx) (hYr y hy) hne (hnn x hx y hy) (hYr a ha.1) (hYr b hb.1)
      ha.2.1.1 hb.2.1.1 ha.2.2.1 hb.2.2.1).resolve_right (hnn a ha.1 b hb.1)
  have hK : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, ∀ d ∈ Y,
      ¬ ((inner ℝ a b = (0:ℝ) ∧ a ≠ b) ∧ (inner ℝ a c = (0:ℝ) ∧ a ≠ c) ∧
        (inner ℝ a d = (0:ℝ) ∧ a ≠ d) ∧ (inner ℝ b c = (0:ℝ) ∧ b ≠ c) ∧
        (inner ℝ b d = (0:ℝ) ∧ b ≠ d) ∧ (inner ℝ c d = (0:ℝ) ∧ c ≠ d)) := by
    rintro a ha b hb c hc d hd ⟨ab, ac, ad, bc, bd, cd⟩
    exact ((perp_two (hYr a ha) (hYr b hb) ab.2 (hnn a ha b hb) (hYr c hc) (hYr d hd)
      ac.1 ad.1 bc.1 bd.1).resolve_right (hnn c hc d hd)) |> cd.2
  have hw : ∀ x ∈ Y, w x ≤ 2 := fun x _ => by simp only [w]; split_ifs <;> omega
  obtain ⟨c1, c2, c3⟩ := right_caps _ Y hs hi hc hK w hw
  rw [hcard] at c1 c2 c3
  unfold cap
  split_ifs with p q
  · exact c1 p
  · exact c2 q
  · have := c3 (by omega); omega

lemma all_cap (hk : #X ≤ 12) {c : ℝ} (hcr : c ≠ r) : adjS (Adj c) X ≤ cap #X := by
  by_cases h : c = 0
  · subst h; exact right_cap X hr hX hk
  · exact oblique_cap X hr hX hk h hcr
end
end
end Ico
