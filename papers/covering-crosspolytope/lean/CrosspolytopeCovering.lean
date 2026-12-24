import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Covering the crosspolytope by 2d+3 or 2d+4 smaller copies

`K^d = {x : |x_1| + ... + |x_d| ≤ 1}`; `γ_m(K^d)` is the infimum of all `lam > 0` such that `K^d`
is covered by at most `m` translates of `lam K^d`. This file proves two conjectures of A. Joós
(*Covering the crosspolytope with crosspolytopes*, arXiv 2305.00569; Contrib. Discrete Math. 20 (2)
(2025), Conjectures 2 and 3).

## Final statements

* `crossPolytopeCoveringConjectureTwoMulAddThree`:
  `∀ d ≥ 6, coveringFunctional (unitCrossPolytope d) (2 * d + 3) = (d - 1) / d`
* `crossPolytopeCoveringConjectureTwoMulAddFour`:
  `∀ d ≥ 5, coveringFunctional (unitCrossPolytope d) (2 * d + 4) = (2 * d - 3) / (2 * d - 1)`

The proofs give more: the first equation for all `d ≥ 2`
(`coveringFunctional_two_mul_add_three`), the second for all `d ≥ 3`
(`coveringFunctional_two_mul_add_four`).

## Correspondence with the statements of Google DeepMind (google-deepmind/formal-papers and formal-papers-2023)

Their propositions are `Convex.CrossPolytopeCoveringConjectureTwoMulAddThree` and
`Convex.CrossPolytopeCoveringConjectureTwoMulAddFour`. The definitions `homotheticTranslate`,
`IsHomotheticCover`, `coveringFunctional`, `unitCrossPolytope` and the two propositions below have
the same names and the same bodies; only the namespace differs (`CrossCover`, not `Convex`), and
`l1Norm` lives here in `CrossCover` and is stated for `EuclideanSpace ℝ (Fin d)` only.

## Outline

1. (`colorable_G`, `colorable_H`) A cover with a smaller ratio gives a proper colouring of a graph:
   `G_d` with 3 colours, or `H_d` with 4 colours.
2. (`upper_three`, `upper_four`) Explicit covers.
3. (`not_colorable_G`) `G_d` is not 3-colourable (`d ≥ 2`): lifting to the integers.
4. (`not_colorable_H`) `H_d` is not 4-colourable (`d ≥ 3`): a parity argument on the faces of
   dimension at most 3 of the cube.
A text for readers is the paper.
-/

open Function Set
open scoped Pointwise

namespace CrossCover

/-! ### Definitions, as in the DeepMind files -/

section Definitions
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The homothetic translate `u +ᵥ (lam • K)`. (`Convex.homotheticTranslate`) -/
def homotheticTranslate (K : Set E) (lam : ℝ) (u : E) : Set E := u +ᵥ (lam • K)

/-- `X` is a cover of `K` by at most `m` translates of `lam • K`, `lam > 0`.
(`Convex.IsHomotheticCover`) -/
def IsHomotheticCover (K : Set E) (m : ℕ) (lam : ℝ) (X : Finset E) : Prop :=
  0 < lam ∧ X.card ≤ m ∧ K ⊆ ⋃ u ∈ X, homotheticTranslate K lam u

/-- The homothetic covering functional `γ_m(K)`. (`Convex.coveringFunctional`) -/
noncomputable def coveringFunctional (K : Set E) (m : ℕ) : ℝ :=
  sInf {lam : ℝ | ∃ X : Finset E, IsHomotheticCover K m lam X}

/-- The 1-norm. (`EuclideanSpace.l1Norm`, whose defining file is not among the four copies; its
lemma `l1Norm_def` is used there as `l1Norm x = ∑ i, |x i|`.) -/
def l1Norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i, |x i|

/-- The unit crosspolytope `K^d`. (`Convex.unitCrossPolytope`) -/
def unitCrossPolytope (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | l1Norm x ≤ 1}

end Definitions

/-! ### The two statements (word for word as in the DeepMind files) -/

/-- **Joós's `(2d + 3)` conjecture.** (`Convex.CrossPolytopeCoveringConjectureTwoMulAddThree`) -/
def CrossPolytopeCoveringConjectureTwoMulAddThree : Prop :=
  ∀ d : ℕ, 6 ≤ d → coveringFunctional (unitCrossPolytope d) (2 * d + 3) = ((d : ℝ) - 1) / d

/-- **Joós's `(2d + 4)` conjecture.** (`Convex.CrossPolytopeCoveringConjectureTwoMulAddFour`) -/
def CrossPolytopeCoveringConjectureTwoMulAddFour : Prop :=
  ∀ d : ℕ, 5 ≤ d →
    coveringFunctional (unitCrossPolytope d) (2 * d + 4) = (2 * (d : ℝ) - 3) / (2 * (d : ℝ) - 1)

/-! ### The two graphs -/

/-- the places where two sign vectors differ -/
def diff {d : ℕ} (x y : Fin d → Bool) : Finset (Fin d) := Finset.univ.filter fun i => x i ≠ y i

/-- `G_d`: sign vectors, adjacent if they differ in at least `d - 1` places. -/
def graphG (d : ℕ) : SimpleGraph (Fin d → Bool) where
  Adj x y := x ≠ y ∧ d ≤ (diff x y).card + 1
  symm := ⟨fun x y h => ⟨h.1.symm, by simpa only [diff, ne_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `H_d`: pairs (sign vector, place), adjacent if the sign vectors differ in at least `d - 1`
places, or if they differ exactly in the places other than the two (different) labels. -/
def graphH (d : ℕ) : SimpleGraph ((Fin d → Bool) × Fin d) where
  Adj v w := v ≠ w ∧ (d ≤ (diff v.1 w.1).card + 1 ∨
    (v.2 ≠ w.2 ∧ ∀ i, v.1 i ≠ w.1 i ↔ i ≠ v.2 ∧ i ≠ w.2))
  symm := ⟨fun v w h => ⟨h.1.symm, h.2.imp (fun h => by simpa only [diff, ne_comm] using h)
    fun h => ⟨h.1.symm, fun i => by rw [ne_comm, h.2 i, and_comm]⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-! ### The 1-norm and translates of the crosspolytope -/

section Geometry
variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- the vector `t • e_i` -/
noncomputable def ax (i : Fin d) (t : ℝ) : E d := EuclideanSpace.single i t

/-- the sign as a real number -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

theorem l1_nonneg (x : E d) : 0 ≤ l1Norm x := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem l1_neg_sub (x y : E d) : l1Norm (x - y) = l1Norm (y - x) :=
  Finset.sum_congr rfl fun i _ => by simp only [PiLp.sub_apply]; exact abs_sub_comm _ _

theorem l1_triangle (x y z : E d) : l1Norm (x - z) ≤ l1Norm (x - y) + l1Norm (y - z) := by
  unfold l1Norm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [PiLp.sub_apply]
  exact abs_sub_le _ _ _

theorem l1_smul (t : ℝ) (x : E d) : l1Norm (t • x) = |t| * l1Norm x := by
  unfold l1Norm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [abs_mul]

theorem mem_translate {lam : ℝ} (h : 0 < lam) {u y : E d} :
    y ∈ homotheticTranslate (unitCrossPolytope d) lam u ↔ l1Norm (y - u) ≤ lam := by
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx : l1Norm x ≤ 1 := hx
    simp only [vadd_eq_add, add_sub_cancel_left, l1_smul, abs_of_pos h]
    nlinarith
  · intro hy
    refine ⟨y - u, ⟨lam⁻¹ • (y - u), ?_, ?_⟩, by simp⟩
    · change l1Norm _ ≤ 1
      rw [l1_smul, abs_of_pos (inv_pos.2 h), inv_mul_le_iff₀ h, mul_one]
      exact hy
    · exact smul_inv_smul₀ h.ne' _

theorem l1_sub_ax (x : E d) (i : Fin d) (t : ℝ) :
    l1Norm (x - ax i t) = l1Norm x - |x i| + |x i - t| := by
  unfold l1Norm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (a := i) _ (fun i => |x i|) (Finset.mem_univ i),
    Finset.sum_congr rfl (g := fun j => |x j|) fun j hj => by
      simp [ax, Finset.ne_of_mem_erase hj]]
  simp [ax]
  ring

theorem l1_ax (i : Fin d) (t : ℝ) : l1Norm (ax i t) = |t| := by
  unfold l1Norm
  rw [Finset.sum_eq_single i (fun j _ h => by simp [ax, h]) (by simp)]
  simp [ax]

/-- distance of two different vertices -/
theorem l1_vertices {v w : Fin d × Bool} (h : v ≠ w) :
    l1Norm (ax v.1 (sgn v.2) - ax w.1 (sgn w.2)) = 2 := by
  obtain ⟨i, a⟩ := v
  obtain ⟨j, b⟩ := w
  rw [l1_sub_ax, l1_ax, abs_sgn]
  by_cases hij : j = i
  · subst hij
    have hab : a ≠ b := fun e => h (by rw [e])
    cases a <;> cases b <;> simp_all [ax, sgn] <;> norm_num
  · have : (ax i (sgn a) : E d) j = 0 := by simp [ax, hij]
    rw [this, zero_sub, abs_neg, abs_sgn]; norm_num

/-! ### Stage 1: from covers to colourings -/

/-- If `2d + m` translates of `lam K^d`, `lam < 1`, cover `K^d`, and `pts` is a family of points
of `K^d` at distance `> 2 lam` from all vertices, then this family has a colouring with `m`
colours in which points of one colour have distance at most `2 lam`. -/
theorem exists_colouring {m : ℕ} {lam : ℝ} (hlam : lam < 1) {X : Finset (E d)}
    (hX : IsHomotheticCover (unitCrossPolytope d) (2 * d + m) lam X) {ι : Type*} (pts : ι → E d)
    (hK : ∀ i, l1Norm (pts i) ≤ 1)
    (hv : ∀ i (v : Fin d × Bool), 2 * lam < l1Norm (pts i - ax v.1 (sgn v.2))) :
    ∃ col : ι → Fin m, ∀ a b, col a = col b → l1Norm (pts a - pts b) ≤ 2 * lam := by
  classical
  obtain ⟨h0, hcard, hcov⟩ := hX
  have hc : ∀ y : E d, l1Norm y ≤ 1 → ∃ u ∈ X, l1Norm (y - u) ≤ lam := by
    intro y hy
    obtain ⟨u, hu, h⟩ := Set.mem_iUnion₂.1 (hcov hy)
    exact ⟨u, hu, (mem_translate h0).1 h⟩
  have two : ∀ {y z u : E d}, l1Norm (y - u) ≤ lam → l1Norm (z - u) ≤ lam →
      l1Norm (y - z) ≤ 2 * lam := by
    intro y z u h1 h2
    have := l1_triangle y u z
    rw [l1_neg_sub u z] at this
    linarith
  choose V hVX hV using fun v : Fin d × Bool =>
    hc (ax v.1 (sgn v.2)) (by rw [l1_ax, abs_sgn])
  have hVinj : Function.Injective V := by
    intro v w h
    by_contra hne
    have := two (hV v) (by rw [h]; exact hV w)
    rw [l1_vertices hne] at this
    linarith
  choose U hUX hU using fun i => hc (pts i) (hK i)
  let W := Finset.univ.image V
  have hW : W.card = 2 * d := by
    rw [Finset.card_image_of_injective _ hVinj]; simp [mul_comm]
  have hWX : W ⊆ X := Finset.image_subset_iff.2 fun v _ => hVX v
  have hUW : ∀ i, U i ∈ X \ W := by
    intro i
    refine Finset.mem_sdiff.2 ⟨hUX i, fun h => ?_⟩
    obtain ⟨v, -, hv'⟩ := Finset.mem_image.1 h
    have := two (hU i) (by rw [← hv']; exact hV v)
    linarith [hv i v]
  have hle : (X \ W).card ≤ m := by
    rw [Finset.card_sdiff_of_subset hWX, hW]; omega
  refine ⟨fun i => Fin.castLE hle ((X \ W).equivFin ⟨U i, hUW i⟩), fun a b h => ?_⟩
  have h1 := (X \ W).equivFin.injective (Fin.castLE_injective hle h)
  have h2 : U a = U b := congrArg Subtype.val h1
  exact two (hU a) (by rw [h2]; exact hU b)

/-- the centre of the facet with sign vector `x` -/
noncomputable def ptA (x : Fin d → Bool) : E d := WithLp.toLp 2 fun i => sgn (x i) / d

/-- the point `(2 x - x_j e_j) / (2 d - 1)` -/
noncomputable def ptB (v : (Fin d → Bool) × Fin d) : E d :=
  WithLp.toLp 2 fun i => sgn (v.1 i) * (if i = v.2 then 1 else 2) / (2 * d - 1)

/-- **Reduction for `2d + 3` copies.** -/
theorem colorable_G (hd : 2 ≤ d) {lam : ℝ} (hlam : lam < ((d : ℝ) - 1) / d) {X : Finset (E d)}
    (hX : IsHomotheticCover (unitCrossPolytope d) (2 * d + 3) lam X) : (graphG d).Colorable 3 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have d0 : (0 : ℝ) < d := by linarith
  have hlam' : lam * d < d - 1 := (lt_div_iff₀ d0).1 hlam
  have hcoord : ∀ (x : Fin d → Bool) i, |ptA x i| = 1 / d := fun x i => by
    simp [ptA, abs_div, abs_sgn]
  have hnorm : ∀ x : Fin d → Bool, l1Norm (ptA x) = 1 := fun x => by
    simp only [l1Norm, hcoord]; simp [d0.ne']
  obtain ⟨col, hcol⟩ := exists_colouring (by nlinarith) hX ptA (fun x => (hnorm x).le) (by
    rintro x ⟨i, b⟩
    rw [l1_sub_ax, hnorm, hcoord]
    have h1 : 1 - 1 / (d : ℝ) ≤ |ptA x i - sgn b| := by
      have := abs_sub_abs_le_abs_sub (sgn b) (ptA x i)
      rw [abs_sgn, hcoord, abs_sub_comm] at this
      exact this
    have h2 : lam < 1 - 1 / d := by rwa [sub_div, div_self d0.ne'] at hlam
    simp only at *
    linarith)
  refine ⟨SimpleGraph.Coloring.mk col fun {x y} hxy heq => ?_⟩
  have h1 := hcol x y heq
  have h2 : ((diff x y).card : ℝ) * (2 / d) ≤ l1Norm (ptA x - ptA y) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun i hi => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (diff x y))
        fun i _ _ => abs_nonneg _)
    have hi : x i ≠ y i := by simpa [diff] using hi
    have e : (ptA x - ptA y) i = (sgn (x i) - sgn (y i)) / d := by
      simp [ptA, sub_div]
    rw [e, abs_div, abs_of_pos d0]
    refine div_le_div_of_nonneg_right ?_ d0.le
    revert hi
    cases x i <;> cases y i <;> norm_num [sgn]
  have h3 : (d : ℝ) ≤ (diff x y).card + 1 := by exact_mod_cast hxy.2
  have h4 : ((d : ℝ) - 1) * (2 / d) ≤ 2 * lam :=
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans (h2.trans h1)
  rw [mul_div_assoc', div_le_iff₀ d0] at h4
  linarith

theorem abs_sgn_sub (a b : Bool) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (a ≠ b → |sgn a * s - sgn b * t| = s + t) ∧ (a = b → |sgn a * s - sgn b * t| = |s - t|) := by
  constructor
  · intro h
    cases a <;> cases b <;> simp only [sgn, if_true, Bool.false_eq_true, if_false, one_mul,
      neg_mul] <;> first | exact absurd rfl h | skip
    · rw [abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith)]; ring
  · rintro rfl
    rw [← mul_sub, abs_mul, abs_sgn, one_mul]

/-- **Reduction for `2d + 4` copies.** -/
theorem colorable_H (hd : 2 ≤ d) {lam : ℝ} (hlam : lam < (2 * (d : ℝ) - 3) / (2 * (d : ℝ) - 1))
    {X : Finset (E d)} (hX : IsHomotheticCover (unitCrossPolytope d) (2 * d + 4) lam X) :
    (graphH d).Colorable 4 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have N0 : (0 : ℝ) < 2 * d - 1 := by linarith
  have hlam' : lam * (2 * d - 1) < 2 * d - 3 := (lt_div_iff₀ N0).1 hlam
  have hcoord : ∀ (v : (Fin d → Bool) × Fin d) i,
      |ptB v i| = (if i = v.2 then 1 else 2) / (2 * d - 1) := fun v i => by
    simp only [ptB, abs_div, abs_mul, abs_sgn, one_mul, abs_of_pos N0]
    split_ifs <;> norm_num
  have hsum1 : ∀ j : Fin d, ∑ i : Fin d, (if i = j then (1 : ℝ) else 0) = 1 := by simp
  have hsumc : ∀ t : ℝ, ∑ _i : Fin d, t = d * t := by simp
  have hnorm : ∀ v : (Fin d → Bool) × Fin d, l1Norm (ptB v) = 1 := fun v => by
    simp only [l1Norm, hcoord]
    rw [← Finset.sum_div, div_eq_one_iff_eq N0.ne',
      Finset.sum_congr rfl (g := fun i => 2 - (if i = v.2 then (1 : ℝ) else 0))
        fun i _ => by split_ifs <;> norm_num,
      Finset.sum_sub_distrib, hsum1, hsumc]
    ring
  obtain ⟨col, hcol⟩ := exists_colouring (by nlinarith) hX ptB (fun x => (hnorm x).le) (by
    rintro x ⟨i, b⟩
    rw [l1_sub_ax, hnorm]
    have h1 := abs_sub_abs_le_abs_sub (sgn b) (ptB x i)
    rw [abs_sgn, abs_sub_comm] at h1
    have h2 : |ptB x i| ≤ 2 / (2 * d - 1) := by
      rw [hcoord]
      refine div_le_div_of_nonneg_right ?_ N0.le
      split_ifs <;> norm_num
    have h3 : lam < 1 - 2 / (2 * d - 1) := by
      refine hlam.trans_eq ?_
      field_simp
      ring
    simp only at *
    linarith)
  refine ⟨SimpleGraph.Coloring.mk col fun {v w} hvw heq => ?_⟩
  have h1 := hcol v w heq
  -- the distance times `2 d - 1`
  have h2 : l1Norm (ptB v - ptB w) * (2 * d - 1) = ∑ i, |sgn (v.1 i) * (if i = v.2 then 1 else 2) -
      sgn (w.1 i) * (if i = w.2 then 1 else 2)| := by
    unfold l1Norm
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (ptB v - ptB w) i = (sgn (v.1 i) * (if i = v.2 then 1 else 2) -
      sgn (w.1 i) * (if i = w.2 then 1 else 2)) / (2 * d - 1) := by
      simp only [ptB, PiLp.sub_apply]; rw [sub_div]
    rw [e, abs_div, abs_of_pos N0, div_mul_cancel₀ _ N0.ne']
  have h3 : 4 * (d : ℝ) - 6 ≤ l1Norm (ptB v - ptB w) * (2 * d - 1) := by
    rw [h2]
    have pos : ∀ (i j : Fin d), (0 : ℝ) ≤ if i = j then 1 else 2 := fun i j => by
      split_ifs <;> norm_num
    rcases hvw.2 with h | ⟨hne, h⟩
    · have hc : (d : ℝ) ≤ (diff v.1 w.1).card + 1 := by exact_mod_cast h
      have hs : ∑ i, (4 * (if v.1 i ≠ w.1 i then (1 : ℝ) else 0) - (if i = v.2 then 1 else 0) -
          (if i = w.2 then 1 else 0)) = 4 * (diff v.1 w.1).card - 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum1, hsum1, ← Finset.mul_sum,
          Finset.sum_boole, diff]
        ring
      refine le_trans (by linarith) (hs.symm.le.trans (Finset.sum_le_sum fun i _ => ?_))
      by_cases hi : v.1 i = w.1 i
      · refine le_trans ?_ (abs_nonneg _)
        simp only [hi, ne_eq, not_true_eq_false, if_false]
        split_ifs <;> norm_num
      · rw [(abs_sgn_sub _ _ (pos _ _) (pos _ _)).1 hi]
        simp only [ne_eq, hi, not_false_eq_true, if_true]
        split_ifs <;> norm_num
    · have hs : ∑ i, (4 - 3 * (if i = v.2 then (1 : ℝ) else 0) - 3 * (if i = w.2 then 1 else 0)) =
          4 * d - 6 := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hsum1, hsum1, hsumc]
        ring
      refine hs.symm.le.trans (Finset.sum_le_sum fun i _ => ?_)
      by_cases hi : v.1 i = w.1 i
      · rw [(abs_sgn_sub _ _ (pos _ _) (pos _ _)).2 hi]
        have h' : i = v.2 ∨ i = w.2 := by
          by_contra hc
          exact (h i).2 (not_or.1 hc) hi
        rcases h' with rfl | rfl
        · simp only [if_true, if_neg hne]; norm_num
        · simp only [if_true, if_neg hne.symm]; norm_num
      · rw [(abs_sgn_sub _ _ (pos _ _) (pos _ _)).1 hi]
        obtain ⟨a, b⟩ := (h i).1 hi
        simp only [if_neg a, if_neg b]; norm_num
  nlinarith

/-! ### Stage 2: the upper bounds -/

theorem exists_sgn (t : ℝ) : ∃ b, ∀ s, |t - sgn b * s| = |(|t| - s)| := by
  rcases le_total 0 t with h | h
  · exact ⟨true, fun s => by simp [sgn, abs_of_nonneg h]⟩
  · refine ⟨false, fun s => ?_⟩
    rw [abs_of_nonpos h, ← abs_neg]
    congr 1; simp [sgn]; ring

theorem coveringFunctional_le {m : ℕ} {lam : ℝ} (h0 : 0 < lam) (X : Finset (E d))
    (hX : X.card ≤ m) (h : ∀ x : E d, l1Norm x ≤ 1 → ∃ u ∈ X, l1Norm (x - u) ≤ lam) :
    coveringFunctional (unitCrossPolytope d) m ≤ lam := by
  refine csInf_le ⟨0, fun _ ⟨_, hY⟩ => hY.1.le⟩ ⟨X, h0, hX, fun x hx => ?_⟩
  obtain ⟨u, hu, hxu⟩ := h x hx
  exact Set.mem_iUnion₂.2 ⟨u, hu, (mem_translate h0).2 hxu⟩

theorem exists_max (hd : 0 < d) (x : E d) : ∃ i, ∀ j, |x j| ≤ |x i| := by
  obtain ⟨i, -, h⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d)) (fun i => |x i|)
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  exact ⟨i, fun j => h j (Finset.mem_univ j)⟩

/-- one large coordinate `i` and one special coordinate `j` bound the norm -/
theorem l1_le (x : E d) {i : Fin d} (h : ∀ j, |x j| ≤ |x i|) (j : Fin d) :
    l1Norm x ≤ |x j| + ((d : ℝ) - 1) * |x i| := by
  have hd : 1 ≤ d := j.pos
  unfold l1Norm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  refine add_le_add le_rfl ((Finset.sum_le_card_nsmul _ _ _ fun k _ => h k).trans_eq ?_)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]

theorem card_axes (f : Bool → ℝ) [DecidableEq (E d)] :
    ((Finset.univ : Finset (Fin d × Bool)).image fun v => (ax v.1 (f v.2) : E d)).card ≤ 2 * d :=
  Finset.card_image_le.trans (by simp [mul_comm])

/-- `γ_{2d+3}(K^d) ≤ (d-1)/d`, from the `2d` translates by `± e_i / d`. -/
theorem upper_three (hd : 2 ≤ d) :
    coveringFunctional (unitCrossPolytope d) (2 * d + 3) ≤ ((d : ℝ) - 1) / d := by
  classical
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have d0 : (0 : ℝ) < d := by linarith
  refine coveringFunctional_le (div_pos (by linarith) d0) _
    ((card_axes fun b => sgn b * (1 / d)).trans (by omega)) fun x hx => ?_
  obtain ⟨i, hi⟩ := exists_max (by omega) x
  obtain ⟨b, hb⟩ := exists_sgn (x i)
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (i, b)), ?_⟩
  simp only [l1_sub_ax, hb]
  have e : ((d : ℝ) - 1) / d = 1 - 1 / d := by rw [sub_div, div_self d0.ne']
  have hr : (d : ℝ) * (1 / d) = 1 := mul_one_div_cancel d0.ne'
  rw [e]
  generalize 1 / (d : ℝ) = r at *
  have hn := l1_le x hi i
  rcases le_total r |x i| with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]; linarith
  · rw [abs_of_nonpos (sub_nonpos.2 h)]
    nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ d - 2)]

/-- `γ_{2d+4}(K^d) ≤ (2d-3)/(2d-1)` for `d ≥ 3`: translates by `± 2 e_i / (2d-1)` and by
`(± e_1 ± e_2) / (2d-1)`. -/
theorem upper_four (hd : 3 ≤ d) :
    coveringFunctional (unitCrossPolytope d) (2 * d + 4) ≤
      (2 * (d : ℝ) - 3) / (2 * (d : ℝ) - 1) := by
  classical
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have N0 : (0 : ℝ) < 2 * d - 1 := by linarith
  let i₁ : Fin d := ⟨0, by omega⟩
  let i₂ : Fin d := ⟨1, by omega⟩
  have h12 : i₂ ≠ i₁ := by simp [i₁, i₂]
  let A : Finset (E d) := Finset.univ.image fun v : Fin d × Bool =>
    ax v.1 (sgn v.2 * (2 * (1 / (2 * d - 1))))
  let B : Finset (E d) := Finset.univ.image fun v : Bool × Bool =>
    ax i₁ (sgn v.1 * (1 / (2 * d - 1))) + ax i₂ (sgn v.2 * (1 / (2 * d - 1)))
  have hB : B.card ≤ 4 := Finset.card_image_le.trans (by simp)
  have hA : A.card ≤ 2 * d := card_axes fun b => sgn b * (2 * (1 / (2 * d - 1)))
  refine coveringFunctional_le (div_pos (by linarith) N0) (A ∪ B)
    ((Finset.card_union_le _ _).trans (by omega)) fun x hx => ?_
  have e : (2 * (d : ℝ) - 3) / (2 * d - 1) = 1 - 2 * (1 / (2 * d - 1)) := by
    field_simp; ring
  have hr : (2 * (d : ℝ) - 1) * (1 / (2 * d - 1)) = 1 := mul_one_div_cancel N0.ne'
  have r0 : 0 < 1 / (2 * (d : ℝ) - 1) := by positivity
  obtain ⟨i, hi⟩ := exists_max (by omega) x
  obtain ⟨b, hb⟩ := exists_sgn (x i)
  have goA : l1Norm x - |x i| + |(|x i| - 2 * (1 / (2 * (d : ℝ) - 1)))| ≤
      1 - 2 * (1 / (2 * (d : ℝ) - 1)) →
      ∃ u ∈ A ∪ B, l1Norm (x - u) ≤ (2 * (d : ℝ) - 3) / (2 * d - 1) := fun h =>
    ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, b))), by
      simp only [l1_sub_ax, hb]; rw [e]; exact h⟩
  have small : ∀ j, |x j| < 1 / (2 * (d : ℝ) - 1) → |x i| < 2 * (1 / (2 * (d : ℝ) - 1)) →
      ∃ u ∈ A ∪ B, l1Norm (x - u) ≤ (2 * (d : ℝ) - 3) / (2 * d - 1) := by
    intro j hj h
    apply goA
    have hn := l1_le x hi j
    generalize 1 / (2 * (d : ℝ) - 1) = r at *
    rw [abs_of_nonpos (sub_nonpos.2 h.le)]
    nlinarith [mul_le_mul_of_nonneg_left h.le (by linarith : (0 : ℝ) ≤ d - 3)]
  rcases le_or_gt (2 * (1 / (2 * (d : ℝ) - 1))) |x i| with h | h
  · apply goA
    rw [abs_of_nonneg (sub_nonneg.2 h)]; linarith
  · rcases lt_or_ge |x i₁| (1 / (2 * (d : ℝ) - 1)) with h1 | h1
    · exact small _ h1 h
    rcases lt_or_ge |x i₂| (1 / (2 * (d : ℝ) - 1)) with h2 | h2
    · exact small _ h2 h
    obtain ⟨b₁, hb₁⟩ := exists_sgn (x i₁)
    obtain ⟨b₂, hb₂⟩ := exists_sgn (x i₂)
    refine ⟨_, Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (b₁, b₂))), ?_⟩
    have e2 : ∀ t, (x - ax i₁ t : E d) i₂ = x i₂ := fun t => by simp [ax, h12]
    simp only [← sub_sub, l1_sub_ax, e2, hb₁, hb₂]
    rw [e, abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 h2)]
    linarith

theorem le_coveringFunctional {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (h : ∀ lam (X : Finset (E d)), IsHomotheticCover (unitCrossPolytope d) m lam X → t ≤ lam) :
    t ≤ coveringFunctional (unitCrossPolytope d) m := by
  refine le_csInf ⟨1, {0}, one_pos, by simpa using hm, fun x hx => ?_⟩ fun lam ⟨X, hX⟩ => h lam X hX
  refine Set.mem_iUnion₂.2 ⟨0, by simp, (mem_translate one_pos).2 ?_⟩
  rw [sub_zero]; exact hx

end Geometry

/-! ### The cube `{1,-1}^d` (`true` = `+`, `false` = `-`) and its faces -/

/-- the opposite corner -/
def cflip {d : ℕ} (p : Fin d → Bool) : Fin d → Bool := fun i => !p i

theorem cflip_cflip {d : ℕ} (p : Fin d → Bool) : cflip (cflip p) = p := by
  funext i; simp [cflip]

theorem cflip_update {d : ℕ} (p : Fin d → Bool) (i : Fin d) (x : Bool) :
    cflip (update p i x) = update (cflip p) i (!x) := by
  funext m; by_cases h : m = i
  · subst h; simp [cflip]
  · simp [cflip, h]

/-! ### Integer potentials on the cube -/

theorem cube_const {α : Type*} {d : ℕ} (Ψ : (Fin d → Bool) → α)
    (h : ∀ u i, Ψ (update u i true) = Ψ (update u i false)) (p q : Fin d → Bool) : Ψ p = Ψ q := by
  have step : ∀ u i x, Ψ (update u i x) = Ψ u := by
    intro u i x
    have h2 : ∀ x, Ψ (update u i x) = Ψ (update u i false) := by
      intro x; cases x
      · rfl
      · exact h u i
    rw [h2 x, ← h2 (u i), update_eq_self]
  have : ∀ s : Finset (Fin d), Ψ (fun i => if i ∈ s then q i else p i) = Ψ p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [← ih, ← step (fun m => if m ∈ s then q m else p m) i (q i)]
      congr 1; funext m
      by_cases hm : m = i
      · subst hm; simp
      · simp [hm]
  simpa using (this Finset.univ).symm

/-- A function on the edges of the cube with zero sum around every square has a potential. -/
theorem cube_potential {d : ℕ} (δ : (Fin d → Bool) → Fin d → ℤ)
    (hδ : ∀ u i x, δ (update u i x) i = δ u i)
    (h : ∀ u i j, i ≠ j → δ (update u j false) i + δ (update u i true) j =
      δ (update u i false) j + δ (update u j true) i) :
    ∃ Φ : (Fin d → Bool) → ℤ, ∀ u i, u i = false → Φ (update u i true) - Φ u = δ u i := by
  induction d with
  | zero => exact ⟨fun _ => 0, fun _ i => i.elim0⟩
  | succ d ih =>
    obtain ⟨Φ, hΦ⟩ := ih (fun u i => δ (Fin.cons false u) i.succ)
      (fun u i x => by simpa only [Fin.cons_update] using hδ (Fin.cons false u) i.succ x)
      fun u i j hij => by
      simpa only [Fin.cons_update] using
        h (Fin.cons false u) i.succ j.succ (fun e => hij (Fin.succ_injective _ e))
    refine ⟨fun u => Φ (Fin.tail u) + if u 0 then δ u 0 else 0, fun u i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · intro hu
      simp [Fin.tail_update_zero, hu, hδ]
    · intro hu
      have h0 := hΦ (Fin.tail u) i hu
      have e : (Fin.cons false (Fin.tail u) : Fin (d + 1) → Bool) = update u 0 false := by
        funext m; refine Fin.cases ?_ (fun m => ?_) m <;> simp [Fin.tail]
      rw [e] at h0
      have h1 := h u i.succ 0 (Fin.succ_ne_zero i)
      have e2 : update u i.succ false = u := by rw [← hu, update_eq_self]
      rw [e2] at h1
      simp only [Fin.tail_update_succ, update_of_ne (Fin.succ_ne_zero i).symm]
      cases hu0 : u 0
      · have e3 : update u 0 false = u := by rw [← hu0, update_eq_self]
        rw [e3] at h0
        simp only [Bool.false_eq_true, if_false]
        linarith
      · have e3 : update u 0 true = u := by rw [← hu0, update_eq_self]
        rw [e3] at h1
        simp only [if_true]
        linarith

/-! ### Part 1: `G_d` has no proper 3-colouring -/

/-- place of the pair `(a,b)`, `a ≠ b`, in the 6-cycle 01, 02, 12, 10, 20, 21 -/
def place (a b : Fin 3) : ℤ :=
  if a = 0 then (if b = 1 then 0 else 1) else
  if a = 1 then (if b = 2 then 2 else 3) else (if b = 0 then 4 else 5)

/-- the step in `{-1,0,1}` from the pair `(a,b)` to the pair `(a',b')` -/
def stp (a b a' b' : Fin 3) : ℤ := (place a' b' - place a b + 1) % 6 - 1

theorem stp_swap : ∀ a b a' b', a ≠ b → a' ≠ b' → stp b a b' a' = stp a b a' b' := by
  decide +kernel

theorem stp_antisymm : ∀ a b a' b', a ≠ b → a' ≠ b' → a ≠ b' → a' ≠ b →
    stp a' b' a b = - stp a b a' b' := by decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1024 in
/-- the steps around a square add up to 0 (corners 00, 10, 01, 11) -/
theorem stp_square : ∀ f00 g00, f00 ≠ g00 → ∀ f10, f10 ≠ g00 → ∀ g10, f10 ≠ g10 → f00 ≠ g10 →
    ∀ f01, f01 ≠ g00 → ∀ g01, f01 ≠ g01 → f00 ≠ g01 →
    ∀ f11, f11 ≠ g10 → f11 ≠ g01 → ∀ g11, f11 ≠ g11 → f10 ≠ g11 → f01 ≠ g11 →
    stp f00 g00 f10 g10 + stp f10 g10 f11 g11 = stp f00 g00 f01 g01 + stp f01 g01 f11 g11 := by
  decide +kernel

theorem stp_mod (a b a' b' : Fin 3) :
    ((stp a b a' b' : ℤ) : ZMod 6) = (place a' b' : ZMod 6) - (place a b : ZMod 6) := by
  have : ((stp a b a' b' + 1 : ℤ) : ZMod 6) = ((place a' b' - place a b + 1 : ℤ) : ZMod 6) := by
    rw [stp, sub_add_cancel]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 6).2 (by push_cast; omega)
  push_cast at this
  linear_combination this

theorem place_swap : ∀ a b, a ≠ b → ((place b a : ℤ) : ZMod 6) = (place a b : ZMod 6) + 3 := by
  decide +kernel

/-- **Theorem.** There is no colouring of the corners of the cube with three colours with
`c p ≠ c (-q)` whenever `p` and `q` are equal or neighbours. -/
theorem no_three_colouring {d : ℕ} {c : (Fin d → Bool) → Fin 3}
    (hc : ∀ p q, (∃ i, ∀ n, n ≠ i → p n = q n) → c p ≠ c (cflip q)) (hd : 0 < d) : False := by
  let g : (Fin d → Bool) → Fin 3 := fun p => c (cflip p)
  have hg : ∀ p, g (cflip p) = c p := fun p => by simp [g, cflip_cflip]
  have ne : ∀ u i x y, c (update u i x) ≠ g (update u i y) := fun u i x y =>
    hc _ _ ⟨i, fun n hn => by simp [hn]⟩
  have ne0 : ∀ p, c p ≠ g p := fun p => hc _ _ ⟨⟨0, hd⟩, fun _ _ => rfl⟩
  let δ : (Fin d → Bool) → Fin d → ℤ := fun u i =>
    stp (c (update u i false)) (g (update u i false)) (c (update u i true)) (g (update u i true))
  obtain ⟨Φ, hΦ⟩ := cube_potential δ (fun u i x => by simp [δ]) (by
    intro u i j hij
    have ec : ∀ x y : Bool, update (update u j y) i x = update (update u i x) j y :=
      fun x y => update_comm hij.symm _ _ _
    simp only [δ, ec]
    have n1 : ∀ x y y', c (update (update u i x) j y) ≠ g (update (update u i x) j y') :=
      fun x y y' => ne _ _ _ _
    have n2 : ∀ x x' y, c (update (update u i x) j y) ≠ g (update (update u i x') j y) :=
      fun x x' y => by rw [← ec, ← ec]; exact ne _ _ _ _
    exact stp_square _ _ (n1 _ _ _) _ (n2 _ _ _) _ (n1 _ _ _) (n2 _ _ _) _ (n1 _ _ _) _
      (n1 _ _ _) (n1 _ _ _) _ (n1 _ _ _) (n2 _ _ _) _ (n1 _ _ _) (n1 _ _ _) (n2 _ _ _))
  have hΦ' : ∀ u i, Φ (update u i true) - Φ (update u i false) = δ u i := by
    intro u i
    have := hΦ (update u i false) i (by simp)
    simpa [δ] using this
  -- the difference between opposite corners is constant, hence 0
  have hS : ∀ p, Φ (cflip p) - Φ p = 0 := by
    intro p
    have h := cube_const (fun p => Φ (cflip p) - Φ p) (fun u i => by
      have h1 := hΦ' u i
      have h2 := hΦ' (cflip u) i
      have e : δ (cflip u) i = - δ u i := by
        have e1 : ∀ x, update (cflip u) i x = cflip (update u i (!x)) := fun x => by
          rw [cflip_update, Bool.not_not]
        have e2 : ∀ p, c (cflip p) = g p := fun _ => rfl
        simp only [δ, e1, hg, e2, Bool.not_true, Bool.not_false]
        rw [stp_swap _ _ _ _ (ne0 _) (ne0 _),
          stp_antisymm _ _ _ _ (ne0 _) (ne0 _) (ne _ _ _ _) (ne _ _ _ _)]
      simp only [cflip_update, Bool.not_true, Bool.not_false]
      linarith) p (cflip p)
    simp only [cflip_cflip] at h
    linarith
  -- but it is 3 modulo 6
  have hP := cube_const (fun p => (Φ p : ZMod 6) - (place (c p) (g p) : ZMod 6)) (fun u i => by
    have h1 := congrArg (Int.cast : ℤ → ZMod 6) (hΦ' u i)
    simp only [δ, stp_mod] at h1
    push_cast at h1
    linear_combination h1) (fun _ => true) (cflip fun _ => true)
  have h0 := congrArg (Int.cast : ℤ → ZMod 6) (hS fun _ => true)
  have h3 := place_swap _ _ (ne0 fun _ => true)
  have e2 : g (cflip fun _ => true) = c (fun _ => true) := hg _
  have e3 : c (cflip fun _ => true) = g (fun _ => true) := rfl
  simp only [e2, e3, h3] at hP
  push_cast at h0
  have : (3 : ZMod 6) = 0 := by linear_combination hP + h0
  exact absurd this (by decide)

/-! ### The first conjecture -/

/-- `χ(G_d) ≥ 4` for `d ≥ 2`. -/
theorem not_colorable_G {d : ℕ} (hd : 2 ≤ d) : ¬ (graphG d).Colorable 3 := by
  rintro ⟨C⟩
  refine no_three_colouring (c := fun p => C p) (fun p q ⟨i, hi⟩ => ?_) (by omega)
  have hsub : Finset.univ.erase i ⊆ diff p (cflip q) := fun n hn => by
    have := hi n (Finset.ne_of_mem_erase hn)
    simp [diff, cflip, this]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
  refine C.valid ⟨fun e => ?_, by omega⟩
  have h0 : diff p (cflip q) = ∅ := by rw [← e]; simp [diff]
  rw [h0, Finset.card_empty] at hcard
  omega

/-- `γ_{2d+3}(K^d) = (d-1)/d` for every `d ≥ 2`. -/
theorem coveringFunctional_two_mul_add_three {d : ℕ} (hd : 2 ≤ d) :
    coveringFunctional (unitCrossPolytope d) (2 * d + 3) = ((d : ℝ) - 1) / d :=
  le_antisymm (upper_three hd) <| le_coveringFunctional (by omega) fun _ _ hX =>
    not_lt.1 fun h => not_colorable_G hd (colorable_G hd h hX)

/-- **Joós's conjecture for `2d + 3` copies is true.** -/
theorem crossPolytopeCoveringConjectureTwoMulAddThree :
    CrossPolytopeCoveringConjectureTwoMulAddThree :=
  fun _ hd => coveringFunctional_two_mul_add_three (by omega)



abbrev Word (d : ℕ) := Fin d → Option Bool
def stars {d : ℕ} (w : Word d) : Finset (Fin d) := Finset.univ.filter fun i => w i = none
def flipWord {d : ℕ} (w : Word d) : Word d := fun i => (w i).map not
def bd {d : ℕ} (F : Word d → ZMod 2) (w : Word d) : ZMod 2 :=
  ∑ i ∈ stars w, (F (update w i (some false)) + F (update w i (some true)))
def alt : ℕ → Bool
  | 0 => true
  | k + 1 => !alt k
def H : (k d : ℕ) → (Word d → ZMod 2) → ZMod 2
  | 0, 0, F => F Fin.elim0
  | _ + 1, 0, _ => 0
  | 0, d + 1, F => H 0 d fun w => F (Fin.cons (some (alt 0)) w)
  | k + 1, d + 1, F => H (k + 1) d (fun w => F (Fin.cons (some (alt (k + 1))) w)) +
      H k d fun w => F (Fin.cons none w)

theorem stars_cons_some {d : ℕ} (b : Bool) (w : Word d) :
    stars (Fin.cons (some b) w : Word (d + 1)) = (stars w).map (Fin.succEmb d) := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [stars]

theorem stars_cons_none {d : ℕ} (w : Word d) :
    stars (Fin.cons none w : Word (d + 1)) = insert 0 ((stars w).map (Fin.succEmb d)) := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [stars]

theorem card_stars_cons_some {d : ℕ} (b : Bool) (w : Word d) :
    (stars (Fin.cons (some b) w : Word (d + 1))).card = (stars w).card := by
  rw [stars_cons_some, Finset.card_map]

theorem card_stars_cons_none {d : ℕ} (w : Word d) :
    (stars (Fin.cons none w : Word (d + 1))).card = (stars w).card + 1 := by
  rw [stars_cons_none, Finset.card_insert_of_notMem (by simp), Finset.card_map]

theorem bd_cons_some {d : ℕ} (F : Word (d + 1) → ZMod 2) (b : Bool) (w : Word d) :
    bd F (Fin.cons (some b) w) = bd (fun v => F (Fin.cons (some b) v)) w := by
  unfold bd
  rw [stars_cons_some, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.coe_succEmb, Fin.cons_update]

theorem bd_cons_none {d : ℕ} (F : Word (d + 1) → ZMod 2) (w : Word d) :
    bd F (Fin.cons none w) = bd (fun v => F (Fin.cons none v)) w +
      (F (Fin.cons (some false) w) + F (Fin.cons (some true) w)) := by
  unfold bd
  rw [stars_cons_none, Finset.sum_insert (by simp), Finset.sum_map, add_comm,
    Fin.update_cons_zero, Fin.update_cons_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.coe_succEmb, Fin.cons_update]

theorem flipWord_cons {d : ℕ} (o : Option Bool) (w : Word d) :
    flipWord (Fin.cons o w : Word (d + 1)) = Fin.cons (o.map not) (flipWord w) := by
  funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [flipWord]

theorem H_add (k d : ℕ) (F G : Word d → ZMod 2) :
    H k d (fun w => F w + G w) = H k d F + H k d G := by
  induction d generalizing k with
  | zero => cases k <;> simp [H]
  | succ d ih =>
    cases k with
    | zero => simp only [H]; exact ih 0 _ _
    | succ k => simp only [H]; rw [ih, ih]; ring

theorem H_congr {k d : ℕ} {F G : Word d → ZMod 2}
    (h : ∀ w, (stars w).card = k → F w = G w) : H k d F = H k d G := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero => simp only [H]; exact h _ (by simp [stars])
    | succ k => rfl
  | succ d ih =>
    cases k with
    | zero => simp only [H]; exact ih fun w hw => h _ (by rw [card_stars_cons_some, hw])
    | succ k =>
      simp only [H]
      rw [ih fun w hw => h _ (by rw [card_stars_cons_some, hw]),
        ih fun w hw => h _ (by rw [card_stars_cons_none, hw])]

theorem H_const (d : ℕ) (c : ZMod 2) : H 0 d (fun _ => c) = c := by
  induction d with
  | zero => rfl
  | succ d ih => simpa only [H] using ih

theorem H_zero_bd (d : ℕ) (F : Word d → ZMod 2) : H 0 d (bd F) = 0 := by
  rw [H_congr (G := fun _ => 0), H_const]
  intro w hw
  rw [bd, Finset.card_eq_zero.mp hw, Finset.sum_empty]

theorem H_bd (k d : ℕ) (F : Word d → ZMod 2) :
    H (k + 1) d (bd F) = H k d F + H k d fun w => F (flipWord w) := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero =>
      have : (flipWord (Fin.elim0 : Word 0)) = Fin.elim0 := Subsingleton.elim _ _
      simp only [H, this]; exact (CharTwo.add_self_eq_zero _).symm
    | succ k => simp [H]
  | succ d ih =>
    have two : ∀ x : ZMod 2, x + x = 0 := CharTwo.add_self_eq_zero
    have key : ∀ k, H k d (fun w => F (Fin.cons (some false) w)) +
        H k d (fun w => F (Fin.cons (some true) w)) =
        H k d (fun w => F (Fin.cons (some (alt (k + 1))) w)) +
        H k d (fun w => F (Fin.cons (some (alt k)) w)) := by
      intro k
      simp only [alt]
      cases alt k <;> simp [add_comm]
    cases k with
    | zero =>
      have e := key 0
      simp only [H, bd_cons_some, bd_cons_none, H_add, H_zero_bd, flipWord_cons, Option.map]
      rw [ih, e]
      simp only [alt]
      linear_combination two (H 0 d fun w => F (Fin.cons (some !true) w))
    | succ k =>
      have e := key (k + 1)
      simp only [H, bd_cons_some, bd_cons_none, H_add, flipWord_cons, Option.map]
      rw [ih, ih, e]
      simp only [alt, Bool.not_not]
      linear_combination two (H (k + 1) d fun w => F (Fin.cons (some (alt k)) w))

theorem no_cochains {d : ℕ} (n : ℕ) (a : ℕ → Word d → ZMod 2)
    (h0 : ∀ w, (stars w).card = 0 → a 0 w + a 0 (flipWord w) = 1)
    (hs : ∀ i < n, ∀ w, (stars w).card = i + 1 →
      a (i + 1) w + a (i + 1) (flipWord w) = bd (a i) w)
    (ht : ∀ w, (stars w).card = n + 1 → bd (a n) w = 0) : False := by
  have key : ∀ i ≤ n, H i d (a i) + H i d (fun w => a i (flipWord w)) = 1 := by
    intro i hi
    induction i with
    | zero => rw [← H_add, H_congr h0, H_const]
    | succ i ih => rw [← H_add, H_congr (hs i (by omega)), H_bd]; exact ih (by omega)
  have h1 := key n le_rfl
  rw [← H_bd, H_congr (G := fun _ => 0 + 0) (by simpa using ht), H_add,
    CharTwo.add_self_eq_zero] at h1
  exact absurd h1 (by decide)



theorem two_z (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x

/-- `[a < b]` mod 2 -/
def lt2 (a b : Fin 4) : ZMod 2 := if a < b then 1 else 0

/-- `[g lies strictly between a and b]` mod 2 -/
def U1 (a b g : Fin 4) : ZMod 2 := if (a < g ∧ g < b) ∨ (b < g ∧ g < a) then 1 else 0

theorem lt2_antisymm : ∀ a b, a ≠ b → lt2 a b + lt2 b a = 1 := by decide

theorem U1_eq : ∀ a b g, a ≠ g → b ≠ g → U1 a b g = lt2 a g + lt2 b g := by decide

theorem U1_antipode : ∀ a b g h, a ≠ g → a ≠ h → b ≠ g → b ≠ h →
    U1 a b g + U1 h g b = lt2 a g + lt2 b h := by decide +kernel

/-- colour pair of families is "red" -/
def Red {ι : Type*} (f g : ι → Fin 4) : Prop :=
  (∀ i, f i ≠ 0) ∨ (∀ i, f i ≠ 2) ∨ (∀ i, g i ≠ 1) ∨ (∀ i, g i ≠ 3)

theorem Red.comp {ι κ : Type*} {f g : ι → Fin 4} (h : Red f g) (r : κ → ι) :
    Red (fun k => f (r k)) (fun k => g (r k)) :=
  h.imp (fun h i => h (r i)) (Or.imp (fun h i => h (r i)) (Or.imp (fun h i => h (r i))
    (fun h i => h (r i))))

/-- red or blue -/
def RB {ι : Type*} (f g : ι → Fin 4) : Prop := Red f g ∨ Red g f

theorem RB.comp {ι κ : Type*} {f g : ι → Fin 4} (h : RB f g) (r : κ → ι) :
    RB (fun k => f (r k)) (fun k => g (r k)) := h.imp (·.comp r) (·.comp r)

theorem not_RB {ι : Type*} {f g : ι → Fin 4} (h : ¬ RB f g) (b : Fin 4) :
    (∃ i, f i = b) ∧ ∃ i, g i = b := by
  simp only [RB, Red, not_or, not_forall, not_not] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := h
  fin_cases b
  · exact ⟨h1, h5⟩
  · exact ⟨h7, h3⟩
  · exact ⟨h2, h6⟩
  · exact ⟨h8, h4⟩

theorem not_RB_of_surj {ι : Type*} {f g : ι → Fin 4} (hf : ∀ b, ∃ i, f i = b)
    (hg : ∀ b, ∃ i, g i = b) : ¬ RB f g := by
  simp only [RB, Red, not_or, not_forall, not_not]
  exact ⟨⟨hf 0, hf 2, hg 1, hg 3⟩, hg 0, hg 2, hf 1, hf 3⟩

abbrev Sq := Bool × Bool
abbrev Cu := Bool × Bool × Bool

/-- sum of `U1` over the four edges of a square -/
def sq (f g : Sq → Fin 4) : ZMod 2 :=
  U1 (f (false, false)) (f (true, false)) (g (false, false)) +
  U1 (f (false, true)) (f (true, true)) (g (false, true)) +
  U1 (f (false, false)) (f (false, true)) (g (false, false)) +
  U1 (f (true, false)) (f (true, true)) (g (true, false))

/-- `f p ≠ g q` unless `p`, `q` are opposite corners -/
def NSq (f g : Sq → Fin 4) : Prop := ∀ p q : Sq, p.1 = q.1 ∨ p.2 = q.2 → f p ≠ g q

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1024 in
theorem sq_check : ∀ f10 g00, f10 ≠ g00 → ∀ f01, f01 ≠ g00 → ∀ g01, f01 ≠ g01 → ∀ f11, f11 ≠ g01 →
    ∀ g10, f11 ≠ g10 → f10 ≠ g10 → ∀ f00, f00 ≠ g00 → f00 ≠ g01 → f00 ≠ g10 →
    ((f10 ≠ 0 ∧ f01 ≠ 0 ∧ f11 ≠ 0 ∧ f00 ≠ 0) ∨ (f10 ≠ 2 ∧ f01 ≠ 2 ∧ f11 ≠ 2 ∧ f00 ≠ 2) ∨
      (g00 ≠ 1 ∧ g01 ≠ 1 ∧ g10 ≠ 1) ∨ (g00 ≠ 3 ∧ g01 ≠ 3 ∧ g10 ≠ 3)) →
    ((g00 ≠ 0 ∧ g01 ≠ 0 ∧ g10 ≠ 0) ∨ (g00 ≠ 2 ∧ g01 ≠ 2 ∧ g10 ≠ 2) ∨
      (f10 ≠ 1 ∧ f01 ≠ 1 ∧ f11 ≠ 1 ∧ f00 ≠ 1) ∨ (f10 ≠ 3 ∧ f01 ≠ 3 ∧ f11 ≠ 3 ∧ f00 ≠ 3)) →
    lt2 f10 g00 + lt2 f01 g00 + lt2 f01 g01 + lt2 f11 g01 + lt2 f11 g10 + lt2 f10 g10 = 0 := by
  decide +kernel

/-- E3 -/
theorem sq_eq_zero {f g : Sq → Fin 4} (hn : NSq f g) (hr : Red f g) (hb : Red g f) :
    sq f g = 0 := by
  have h := sq_check (f (true, false)) (g (false, false)) (hn _ _ (by simp))
    (f (false, true)) (hn _ _ (by simp)) (g (false, true)) (hn _ _ (by simp))
    (f (true, true)) (hn _ _ (by simp)) (g (true, false)) (hn _ _ (by simp)) (hn _ _ (by simp))
    (f (false, false)) (hn _ _ (by simp)) (hn _ _ (by simp)) (hn _ _ (by simp))
    (hr.imp (fun h => ⟨h _, h _, h _, h _⟩) (Or.imp (fun h => ⟨h _, h _, h _, h _⟩)
      (Or.imp (fun h => ⟨h _, h _, h _⟩) (fun h => ⟨h _, h _, h _⟩))))
    (hb.imp (fun h => ⟨h _, h _, h _⟩) (Or.imp (fun h => ⟨h _, h _, h _⟩)
      (Or.imp (fun h => ⟨h _, h _, h _, h _⟩) (fun h => ⟨h _, h _, h _, h _⟩))))
  rw [sq, U1_eq _ _ _ (hn _ _ (by simp)) (hn _ _ (by simp)),
    U1_eq _ _ _ (hn _ _ (by simp)) (hn _ _ (by simp)),
    U1_eq _ _ _ (hn _ _ (by simp)) (hn _ _ (by simp)),
    U1_eq _ _ _ (hn _ _ (by simp)) (hn _ _ (by simp))]
  linear_combination h + two_z (lt2 (f (false, false)) (g (false, false)))

open Classical in
/-- the 2-cochain on a square -/
noncomputable def U2 (f g : Sq → Fin 4) : ZMod 2 := if Red f g then 0 else sq f g

def rv (p : Sq) : Sq := (!p.1, !p.2)

theorem sq_antipode {f g : Sq → Fin 4} (hn : NSq f g) :
    sq (fun p => g (rv p)) (fun p => f (rv p)) = sq f g := by
  have h : ∀ p q : Sq, p.1 = q.1 ∨ p.2 = q.2 → f p ≠ g q := hn
  have e1 := U1_antipode (f (false, false)) (f (true, false)) (g (false, false)) (g (true, false))
    (h _ _ (by simp)) (h _ _ (by simp)) (h _ _ (by simp)) (h _ _ (by simp))
  have e2 := U1_antipode (f (false, true)) (f (true, true)) (g (false, true)) (g (true, true))
    (h _ _ (by simp)) (h _ _ (by simp)) (h _ _ (by simp)) (h _ _ (by simp))
  have e3 := U1_antipode (f (false, false)) (f (false, true)) (g (false, false)) (g (false, true))
    (h _ _ (by simp)) (h _ _ (by simp)) (h _ _ (by simp)) (h _ _ (by simp))
  have e4 := U1_antipode (f (true, false)) (f (true, true)) (g (true, false)) (g (true, true))
    (h _ _ (by simp)) (h _ _ (by simp)) (h _ _ (by simp)) (h _ _ (by simp))
  simp only [sq, rv, Bool.not_false, Bool.not_true]
  linear_combination e1 + e2 + e3 + e4 - two_z (U1 (f (false, false)) (f (true, false)) (g (false, false)))
    - two_z (U1 (f (false, true)) (f (true, true)) (g (false, true)))
    - two_z (U1 (f (false, false)) (f (false, true)) (g (false, false)))
    - two_z (U1 (f (true, false)) (f (true, true)) (g (true, false)))
    + two_z (lt2 (f (false, false)) (g (false, false)))
    + two_z (lt2 (f (true, false)) (g (true, false)))
    + two_z (lt2 (f (false, true)) (g (false, true)))
    + two_z (lt2 (f (true, true)) (g (true, true)))

/-- E4(a) -/
theorem U2_antipode {f g : Sq → Fin 4} (hn : NSq f g) (h : RB f g) :
    U2 f g + U2 (fun p => g (rv p)) (fun p => f (rv p)) = sq f g := by
  have hrv : ∀ p, rv (rv p) = p := fun p => by simp [rv]
  have hiff : Red (fun p => g (rv p)) (fun p => f (rv p)) ↔ Red g f :=
    ⟨fun h => by simpa only [hrv] using h.comp rv, fun h => h.comp rv⟩
  unfold U2
  rw [sq_antipode hn]
  by_cases h1 : Red f g <;> by_cases h2 : Red g f
  · rw [if_pos h1, if_pos (hiff.2 h2), sq_eq_zero hn h1 h2, add_zero]
  · rw [if_pos h1, if_neg (mt hiff.1 h2), zero_add]
  · rw [if_neg h1, if_pos (hiff.2 h2), add_zero]
  · exact absurd h (not_or.2 ⟨h1, h2⟩)

/-- sum over the six faces of a 3-cube -/
def six (φ : (Sq → Fin 4) → (Sq → Fin 4) → ZMod 2) (F G : Cu → Fin 4) : ZMod 2 :=
  (φ (fun p => F (false, p.1, p.2)) (fun p => G (false, p.1, p.2)) +
    φ (fun p => F (true, p.1, p.2)) (fun p => G (true, p.1, p.2))) +
  (φ (fun p => F (p.1, false, p.2)) (fun p => G (p.1, false, p.2)) +
    φ (fun p => F (p.1, true, p.2)) (fun p => G (p.1, true, p.2))) +
  (φ (fun p => F (p.1, p.2, false)) (fun p => G (p.1, p.2, false)) +
    φ (fun p => F (p.1, p.2, true)) (fun p => G (p.1, p.2, true)))

/-- equal or neighbours -/
def NCu (F G : Cu → Fin 4) : Prop := ∀ p q : Cu,
  (p.1 = q.1 ∧ p.2.1 = q.2.1) ∨ (p.1 = q.1 ∧ p.2.2 = q.2.2) ∨ (p.2.1 = q.2.1 ∧ p.2.2 = q.2.2) →
    F p ≠ G q

theorem six_sq (F G : Cu → Fin 4) : six sq F G = 0 := by
  simp only [six, sq]
  generalize U1 (F (false, false, false)) (F (true, false, false)) _ = a1
  generalize U1 (F (false, false, true)) (F (true, false, true)) _ = a2
  generalize U1 (F (false, true, false)) (F (true, true, false)) _ = a3
  generalize U1 (F (false, true, true)) (F (true, true, true)) _ = a4
  generalize U1 (F (false, false, false)) (F (false, true, false)) _ = a5
  generalize U1 (F (false, false, true)) (F (false, true, true)) _ = a6
  generalize U1 (F (true, false, false)) (F (true, true, false)) _ = a7
  generalize U1 (F (true, false, true)) (F (true, true, true)) _ = a8
  generalize U1 (F (false, false, false)) (F (false, false, true)) _ = a9
  generalize U1 (F (false, true, false)) (F (false, true, true)) _ = b1
  generalize U1 (F (true, false, false)) (F (true, false, true)) _ = b2
  generalize U1 (F (true, true, false)) (F (true, true, true)) _ = b3
  linear_combination two_z a1 + two_z a2 + two_z a3 + two_z a4 + two_z a5 + two_z a6 + two_z a7 +
    two_z a8 + two_z a9 + two_z b1 + two_z b2 + two_z b3

theorem U2_of_blue {f g : Sq → Fin 4} (hn : NSq f g) (hb : Red g f) : U2 f g = sq f g := by
  unfold U2
  split_ifs with h
  · exact (sq_eq_zero hn h hb).symm
  · rfl

/-- E4(b), first case: a cube that is red or blue as a whole -/
theorem six_U2 {F G : Cu → Fin 4} (hn : NCu F G) (h : RB F G) : six U2 F G = 0 := by
  rcases h with h | h
  · simp only [six, U2, if_pos (h.comp fun p : Sq => ((false, p.1, p.2) : Cu)),
      if_pos (h.comp fun p : Sq => ((true, p.1, p.2) : Cu)),
      if_pos (h.comp fun p : Sq => ((p.1, false, p.2) : Cu)),
      if_pos (h.comp fun p : Sq => ((p.1, true, p.2) : Cu)),
      if_pos (h.comp fun p : Sq => ((p.1, p.2, false) : Cu)),
      if_pos (h.comp fun p : Sq => ((p.1, p.2, true) : Cu)), add_zero]
  · rw [← six_sq F G]
    unfold six
    rw [U2_of_blue _ (h.comp fun p : Sq => ((false, p.1, p.2) : Cu)),
      U2_of_blue _ (h.comp fun p : Sq => ((true, p.1, p.2) : Cu)),
      U2_of_blue _ (h.comp fun p : Sq => ((p.1, false, p.2) : Cu)),
      U2_of_blue _ (h.comp fun p : Sq => ((p.1, true, p.2) : Cu)),
      U2_of_blue _ (h.comp fun p : Sq => ((p.1, p.2, false) : Cu)),
      U2_of_blue _ (h.comp fun p : Sq => ((p.1, p.2, true) : Cu))] <;>
    · intro p q hpq
      apply hn
      rcases hpq with h | h <;> simp [h]

theorem beq : ∀ {a b c : Bool}, a ≠ c → b ≠ c → a = b := by decide

/-- second case: a prism `square × {two labels}` is red or blue if its bottom is. -/
theorem prism_RB {F G : Cu → Fin 4}
    (hn : ∀ p q : Cu, p.1 = q.1 ∨ p.2.1 = q.2.1 → F p ≠ G q)
    (h : RB (fun p : Sq => F (p.1, p.2, false)) (fun p : Sq => G (p.1, p.2, false))) : RB F G := by
  by_contra hc
  have hs := not_RB hc
  -- the corner of colour `b` is determined
  have key : ∀ F G : Cu → Fin 4, (∀ p q : Cu, p.1 = q.1 ∨ p.2.1 = q.2.1 → F p ≠ G q) →
      (∀ b, ∃ i, F i = b) → (∀ b, ∃ i, G i = b) → ∀ b, ∃ p : Sq, F (p.1, p.2, false) = b := by
    intro F G hn hF hG
    choose s hs using hF
    choose t ht using hG
    have hu : ∀ p : Cu, ((s (F p)).1, (s (F p)).2.1) = (p.1, p.2.1) := by
      intro p
      have h1 := mt (hn p (t (F p))) (not_not.2 (ht _).symm)
      have h2 := mt (hn (s (F p)) (t (F p))) (not_not.2 ((hs _).trans (ht _).symm))
      push Not at h1 h2
      exact Prod.ext (beq h2.1 h1.1) (beq h2.2 h1.2)
    let κ : Fin 4 → Sq := fun b => ((s b).1, (s b).2.1)
    have hsurj : Surjective κ := fun r => ⟨F (r.1, r.2, false), hu (r.1, r.2, false)⟩
    have hinj : Injective κ :=
      ((Fintype.bijective_iff_surjective_and_card κ).2 ⟨hsurj, by simp⟩).1
    intro b
    exact ⟨κ b, hinj (hu ((κ b).1, (κ b).2, false))⟩
  exact not_RB_of_surj (key F G hn (fun b => (hs b).1) fun b => (hs b).2)
    (key G F (fun p q hpq => (hn q p (hpq.imp Eq.symm Eq.symm)).symm)
      (fun b => (hs b).2) fun b => (hs b).1) h

/-- E4(b), second case: comparison of two labels on a 3-face -/
theorem six_U2_compare {F G : Cu × Bool → Fin 4}
    (hn : ∀ p q : Cu, (p.1 = q.1 ∧ p.2.1 = q.2.1) ∨ (p.1 = q.1 ∧ p.2.2 = q.2.2) ∨
      (p.2.1 = q.2.1 ∧ p.2.2 = q.2.2) → ∀ s t, F (p, s) ≠ G (q, t))
    (h : ∀ r : Sq → Cu, (∃ e, r = fun p => (e, p.1, p.2)) ∨ (∃ e, r = fun p => (p.1, e, p.2)) ∨
      (∃ e, r = fun p => (p.1, p.2, e)) →
      RB (fun p => F (r p, false)) (fun p => G (r p, false))) :
    six U2 (fun p => F (p, false)) (fun p => G (p, false)) =
      six U2 (fun p => F (p, true)) (fun p => G (p, true)) := by
  have key : ∀ r : Sq → Cu, ((∃ e, r = fun p => (e, p.1, p.2)) ∨ (∃ e, r = fun p => (p.1, e, p.2)) ∨
      (∃ e, r = fun p => (p.1, p.2, e))) →
      six U2 (fun p : Cu => F (r (p.1, p.2.1), p.2.2)) (fun p : Cu => G (r (p.1, p.2.1), p.2.2)) =
        0 := by
    intro r hr
    have hn' : ∀ p q : Cu, p.1 = q.1 ∨ p.2.1 = q.2.1 →
        F (r (p.1, p.2.1), p.2.2) ≠ G (r (q.1, q.2.1), q.2.2) := by
      intro p q hpq
      apply hn
      rcases hr with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩ <;>
        rcases hpq with h | h <;> simp [h]
    refine six_U2 (fun p q hpq => hn' p q ?_) (prism_RB hn' (h r hr))
    tauto
  have k1 := key _ (Or.inl ⟨false, rfl⟩)
  have k2 := key _ (Or.inl ⟨true, rfl⟩)
  have k3 := key _ (Or.inr (Or.inl ⟨false, rfl⟩))
  have k4 := key _ (Or.inr (Or.inl ⟨true, rfl⟩))
  have k5 := key _ (Or.inr (Or.inr ⟨false, rfl⟩))
  have k6 := key _ (Or.inr (Or.inr ⟨true, rfl⟩))
  simp only [six] at *
  linear_combination k1 + k2 + k3 + k4 + k5 + k6 -
    two_z (U2 (fun p => F ((p.1, false, false), p.2)) (fun p => G ((p.1, false, false), p.2))) -
    two_z (U2 (fun p => F ((false, p.1, false), p.2)) (fun p => G ((false, p.1, false), p.2))) -
    two_z (U2 (fun p => F ((false, false, p.1), p.2)) (fun p => G ((false, false, p.1), p.2))) -
    two_z (U2 (fun p => F ((p.1, false, true), p.2)) (fun p => G ((p.1, false, true), p.2))) -
    two_z (U2 (fun p => F ((false, p.1, true), p.2)) (fun p => G ((false, p.1, true), p.2))) -
    two_z (U2 (fun p => F ((false, true, p.1), p.2)) (fun p => G ((false, true, p.1), p.2))) -
    two_z (U2 (fun p => F ((p.1, true, false), p.2)) (fun p => G ((p.1, true, false), p.2))) -
    two_z (U2 (fun p => F ((true, p.1, false), p.2)) (fun p => G ((true, p.1, false), p.2))) -
    two_z (U2 (fun p => F ((true, false, p.1), p.2)) (fun p => G ((true, false, p.1), p.2))) -
    two_z (U2 (fun p => F ((p.1, true, true), p.2)) (fun p => G ((p.1, true, true), p.2))) -
    two_z (U2 (fun p => F ((true, p.1, true), p.2)) (fun p => G ((true, p.1, true), p.2))) -
    two_z (U2 (fun p => F ((true, true, p.1), p.2)) (fun p => G ((true, true, p.1), p.2))) -
    two_z (U2 (fun p => F ((false, p.1, p.2), true)) (fun p => G ((false, p.1, p.2), true))) -
    two_z (U2 (fun p => F ((p.1, false, p.2), true)) (fun p => G ((p.1, false, p.2), true))) -
    two_z (U2 (fun p => F ((p.1, p.2, false), true)) (fun p => G ((p.1, p.2, false), true))) -
    two_z (U2 (fun p => F ((true, p.1, p.2), true)) (fun p => G ((true, p.1, p.2), true))) -
    two_z (U2 (fun p => F ((p.1, true, p.2), true)) (fun p => G ((p.1, true, p.2), true))) -
    two_z (U2 (fun p => F ((p.1, p.2, true), true)) (fun p => G ((p.1, p.2, true), true)))
/-! ### E2 -/

/-- a corner of a 3-face with one of the three free labels -/
abbrev Pt := Cu × Fin 3

def nearP (v w : Pt) : Prop :=
  (v.1.1 = w.1.1 ∧ v.1.2.1 = w.1.2.1) ∨ (v.1.1 = w.1.1 ∧ v.1.2.2 = w.1.2.2) ∨
  (v.1.2.1 = w.1.2.1 ∧ v.1.2.2 = w.1.2.2) ∨
  (v.1.1 = w.1.1 ∧ ((v.2 = 1 ∧ w.2 = 2) ∨ (v.2 = 2 ∧ w.2 = 1))) ∨
  (v.1.2.1 = w.1.2.1 ∧ ((v.2 = 0 ∧ w.2 = 2) ∨ (v.2 = 2 ∧ w.2 = 0))) ∨
  (v.1.2.2 = w.1.2.2 ∧ ((v.2 = 0 ∧ w.2 = 1) ∨ (v.2 = 1 ∧ w.2 = 0)))

instance (v w : Pt) : Decidable (nearP v w) := by unfold nearP; infer_instance

def code (v : Pt) : ℕ := 12 * v.1.1.toNat + 6 * v.1.2.1.toNat + 3 * v.1.2.2.toNat + v.2.val

/-- the relation `nearP` as a 24 by 24 bit matrix -/
def nearBits : ℕ :=
  0xffae40ffce08ff8f10fd73c0fe71c1fc79c2ebf039f3f238e3f43c5ff00f9ff0471ff0a7e40ffae08ffcf10ff83c0fd71c1fe79c2fc7039ebf238f3f43ce3f00f5ff0479ff0a71ff

def nN (i j : ℕ) : ℕ := (nearBits >>> (24 * i + j)) &&& 1

/-- For `F (0,l) = b = G r` (not near): a partition of the remaining vertices of the bipartite
graph "near" into at most 11 cliques (edges or points). Digit `24 * side + code v` in base 16 is
the number of the clique of `v`; 11 means that `v` is excluded by `(0,l)` or by `r`. -/
def cliqueTable : List (List ℕ) :=
  [[0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0x2540b7b31bbb86abbbbbbbbbbbbb483b6520bbbbbbbbb179,
   0x4521b7b06bbb8a3bbbbbbbbbbbb35862b041bbbbbbbbbb79,
   0x4510b7b23bbba68bbbbbbbbbbbb87b126540bbbbbbbbb3b9,
   0,
   0,
   0,
   0x1305b4b8abbb762bbbbbbbbbbbb837bbbbbb6b2051bbbb49,
   0x416b5ba3bbb872bbbbbbbbbbbbb48bbbbbb72b160bbb359,
   0,
   0x7041bab65bbb382bbbbbbbbbbbbbbb718bbbb32bbb6405b9,
   0,
   0x702ab5b63bbb481bbbbbbbbbbbbbbb7b8bbb41bbbb620359,
   0x12a0b8b73bbb645bbbbbbbbbbbbbbbbbb380bbbb517b2469,
   0xa16b5b83bbb724bbbbbbbbbbbbbbbbbbb35bbb46081b279,
   0xa026b5b81bbb734bbbbbbbbbbbbbbbbbb1b5bbb46b820379],
  [0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0x57106b324bbbb8abbbbbbbbbbbbb312b8750bbbbbbbbb496,
   0x61427b308bbbba5bbbbbbbbbbbb53184b062bbbbbbbbbb97,
   0,
   0,
   0,
   0,
   0x13065b47abbbb82bbbbbbbbbbbb743bbbbbb8b2061bbbb95,
   0x2176b3a5bbbb84bbbbbbbbbbbbb32bbbbbb84b170bbb596,
   0x10258ba73bbbb46bbbbbbbbbbbb7b8bbbbbb640251bbb39b,
   0,
   0x7021ab384bbbb56bbbbbbbbbbbbbbbb18bbb657bbb32049b,
   0x801a4b253bbbb67bbbbbbbbbbbbbbb5b6bbb78bbbb210394,
   0x1a85b472bbbb36bbbbbbbbbbbbbbbbbb287bbbb604b1395,
   0xa185b364bbbb27bbbbbbbbbbbbbbbbbbb46bbb78031b295,
   0xa0285b461bbbb37bbbbbbbbbbbbbbbbbb1b6bbb78b420395],
  [0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0,
   0x36504721bbbb8babbbbbbbbbbbbb281b5630bbbbbbbbb974,
   0,
   0x15402683bbbbab7bbbbbbbbbbbb76b384510bbbbbbbbb9b2,
   0,
   0,
   0,
   0,
   0x316452abbbb7b8bbbbbbbbbbbbb27bbbbbb83b160bbb954,
   0x102584a7bbbb3b6bbbbbbbbbbbb7b8bbbbbb630251bbb94b,
   0x80416a57bbbb3b2bbbbbbbbbbbbbbb817bbbb32bbb5409b6,
   0x7031a548bbbb2b6bbbbbbbbbbbbbbbb18bbb627bbb43095b,
   0x802a4637bbbb5b1bbbbbbbbbbbbbbb8b7bbb51bbbb320964,
   0x1a63825bbbb7b4bbbbbbbbbbbbbbbbbb865bbbb402b1973,
   0xa163824bbbb7b5bbbbbbbbbbbbbbbbbbb84bbb56021b973,
   0xa0163824bbbb7b5bbbbbbbbbbbbbbbbbb8b4bbb56b210973]]

def cN (l r i : ℕ) : ℕ := (((cliqueTable.getD l []).getD r 0) >>> (4 * i)) &&& 15

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
theorem cN_check : ∀ l < 3, ∀ r < 24, nN l r = 1 ∨
    ((∀ v < 24, cN l r v < 11 ∨ nN v r = 1) ∧
    (∀ v < 24, cN l r (24 + v) < 11 ∨ nN l v = 1) ∧
    (∀ v < 24, ∀ w < 24, cN l r v ≠ cN l r w ∨ v = w ∨ cN l r v = 11) ∧
    (∀ v < 24, ∀ w < 24, cN l r (24 + v) ≠ cN l r (24 + w) ∨ v = w ∨ cN l r (24 + v) = 11) ∧
    (∀ v < 24, ∀ w < 24, cN l r v ≠ cN l r (24 + w) ∨ nN v w = 1 ∨ cN l r v = 11)) := by
  decide +kernel

theorem code_lt : ∀ v : Pt, code v < 24 := by decide +kernel
theorem code_inj : ∀ v w : Pt, code v = code w → v = w := by decide +kernel
theorem nearP_iff : ∀ v w : Pt, nearP v w ↔ nN (code v) (code w) = 1 := by decide +kernel
theorem code_zero : ∀ l : Fin 3, code ((false, false, false), l) = l.val := by decide

/-- the clique of `v` (`true` = second side) -/
def cls (l : Fin 3) (r : Pt) (v : Bool × Pt) : ℕ :=
  cN l.val (code r) (if v.1 then 24 + code v.2 else code v.2)

theorem cls_check (l : Fin 3) (r : Pt) (h : ¬ nearP ((false, false, false), l) r) :
    (∀ v : Pt, cls l r (false, v) < 11 ∨ nearP v r) ∧
    (∀ v : Pt, cls l r (true, v) < 11 ∨ nearP ((false, false, false), l) v) ∧
    (∀ v w : Pt, cls l r (false, v) = cls l r (false, w) → v = w ∨ cls l r (false, v) = 11) ∧
    (∀ v w : Pt, cls l r (true, v) = cls l r (true, w) → v = w ∨ cls l r (true, v) = 11) ∧
    (∀ v w : Pt, cls l r (false, v) = cls l r (true, w) →
      nearP v w ∨ cls l r (false, v) = 11) := by
  simp only [nearP_iff, code_zero] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    (cN_check l.val l.isLt (code r) (code_lt r)).resolve_left h
  refine ⟨fun v => h1 _ (code_lt v), fun v => h2 _ (code_lt v), fun v w e => ?_, fun v w e => ?_,
    fun v w e => ?_⟩
  · exact ((h3 _ (code_lt v) _ (code_lt w)).resolve_left (not_not.2 e)).imp_left (code_inj _ _)
  · exact ((h4 _ (code_lt v) _ (code_lt w)).resolve_left (not_not.2 e)).imp_left (code_inj _ _)
  · exact (h5 _ (code_lt v) _ (code_lt w)).resolve_left (not_not.2 e)

/-- translation of the cube by the corner `a` -/
def tr (a : Cu) (v : Pt) : Pt := ((v.1.1 ^^ a.1, v.1.2.1 ^^ a.2.1, v.1.2.2 ^^ a.2.2), v.2)

theorem tr_tr (a : Cu) (v : Pt) : tr a (tr a v) = v := by simp [tr]

theorem tr_self (v : Pt) : tr v.1 v = ((false, false, false), v.2) := by simp [tr]

theorem nearP_tr (a : Cu) (v w : Pt) : nearP (tr a v) (tr a w) ↔ nearP v w := by
  simp [nearP, tr]

theorem cls_injOn {F G : Pt → Fin 4} (hn : ∀ v w, nearP v w → F v ≠ G w) {b : Fin 4} {s r : Pt}
    (hs : F s = b) (hr : G r = b) :
    (Finset.univ.filter fun v : Bool × Pt => (if v.1 then G v.2 else F v.2) = b).card ≤ 11 := by
  have hsr : ¬ nearP ((false, false, false), s.2) (tr s.1 r) := by
    rw [← tr_self, nearP_tr]; exact fun h => hn _ _ h (hs.trans hr.symm)
  obtain ⟨h1, h2, h3, h4, h5⟩ := cls_check _ _ hsr
  have g1 : ∀ v, F v = b → cls s.2 (tr s.1 r) (false, tr s.1 v) < 11 := fun v hv =>
    (h1 _).resolve_right fun h => hn _ _ ((nearP_tr _ _ _).1 h) (hv.trans hr.symm)
  have g2 : ∀ v, G v = b → cls s.2 (tr s.1 r) (true, tr s.1 v) < 11 := fun v hv =>
    (h2 _).resolve_right fun h => hn _ _
      ((nearP_tr s.1 _ _).1 (by rwa [tr_self])) (hs.trans hv.symm)
  have inj : ∀ v w, tr s.1 v = tr s.1 w → v = w := fun v w h => by
    rw [← tr_tr s.1 v, h, tr_tr]
  have cross : ∀ v w, F v = b → G w = b →
      cls s.2 (tr s.1 r) (false, tr s.1 v) ≠ cls s.2 (tr s.1 r) (true, tr s.1 w) := fun v w hv hw h =>
    (h5 _ _ h).elim (fun h => hn _ _ ((nearP_tr _ _ _).1 h) (hv.trans hw.symm))
      (fun h => absurd (g1 v hv) (by omega))
  refine (Finset.card_le_card_of_injOn (t := Finset.range 11)
    (fun v => cls s.2 (tr s.1 r) (v.1, tr s.1 v.2)) ?_ ?_).trans (by simp)
  · rintro ⟨_ | _, v⟩ hv <;> simp at hv ⊢
    · exact g1 v hv
    · exact g2 v hv
  · rintro ⟨_ | _, v⟩ hv ⟨_ | _, w⟩ hw h <;> simp at hv hw h ⊢
    · exact inj _ _ ((h3 _ _ h).resolve_right (by have := g1 v hv; omega))
    · exact cross v w hv hw h
    · exact cross w v hw hv h.symm
    · exact inj _ _ ((h4 _ _ h).resolve_right (by have := g2 v hv; omega))

/-- E2: on a 3-face with its three free labels the colour pair is red or blue. -/
theorem RB_of_near {F G : Pt → Fin 4} (hn : ∀ v w, nearP v w → F v ≠ G w) : RB F G := by
  by_contra hc
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Bool × Pt)))
    (t := (Finset.univ : Finset (Fin 4))) (f := fun v => if v.1 then G v.2 else F v.2)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have h2 : ∑ b : Fin 4, (Finset.univ.filter fun v : Bool × Pt =>
      (if v.1 then G v.2 else F v.2) = b).card ≤ ∑ _b : Fin 4, 11 :=
    Finset.sum_le_sum fun b _ => by
      obtain ⟨⟨s, hs⟩, r, hr⟩ := not_RB hc b
      exact cls_injOn hn hs hr
  rw [← h] at h2
  exact absurd h2 (by decide)


def P2 {d : ℕ} (u : Fin d → Bool) (i j : Fin d) (x : Sq) : Fin d → Bool :=
  update (update u i x.1) j x.2

def P3 {d : ℕ} (u : Fin d → Bool) (i j k : Fin d) (x : Cu) : Fin d → Bool :=
  update (update (update u i x.1) j x.2.1) k x.2.2

theorem P3_agree {d : ℕ} (u : Fin d → Bool) {i j k m : Fin d} {x y : Cu}
    (h1 : m = i → x.1 = y.1) (h2 : m = j → x.2.1 = y.2.1) (h3 : m = k → x.2.2 = y.2.2) :
    P3 u i j k x m = P3 u i j k y m := by
  simp only [P3, update_apply]; split_ifs <;> tauto

theorem P2_agree {d : ℕ} (u : Fin d → Bool) {i j m : Fin d} {x y : Sq}
    (h1 : m = i → x.1 = y.1) (h2 : m = j → x.2 = y.2) :
    P2 u i j x m = P2 u i j y m := by
  simp only [P2, update_apply]; split_ifs <;> tauto

/-- `(p,l)` and `(q,m)` are near: `p`, `q` differ in at most one place, or only in places
from `{l,m}`. -/
def Near {d : ℕ} (p : Fin d → Bool) (l : Fin d) (q : Fin d → Bool) (m : Fin d) : Prop :=
  (∃ i, ∀ n, n ≠ i → p n = q n) ∨ ∀ n, n ≠ l → n ≠ m → p n = q n

/-- the position of a word: free places are filled with `false` -/
def posn {d : ℕ} (w : Word d) : Fin d → Bool := fun i => (w i).getD false

theorem posn_update {d : ℕ} (w : Word d) (i : Fin d) (x : Bool) :
    posn (update w i (some x)) = update (posn w) i x := by
  funext m; by_cases h : m = i
  · subst h; simp [posn]
  · simp [posn, h]

theorem stars_update {d : ℕ} (w : Word d) (i : Fin d) (x : Bool) :
    stars (update w i (some x)) = (stars w).erase i := by
  ext m; by_cases h : m = i
  · subst h; simp [stars]
  · simp [stars, h]

theorem stars_flipWord {d : ℕ} (w : Word d) : stars (flipWord w) = stars w := by
  ext m; simp [stars, flipWord]

theorem posn_flipWord {d : ℕ} (w : Word d) (m : Fin d) (h : m ∉ stars w) :
    posn (flipWord w) m = cflip (posn w) m := by
  simp only [stars, Finset.mem_filter, Finset.mem_univ, true_and] at h
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h
  simp [posn, flipWord, cflip, hb]

section FourColours
variable {d : ℕ} {c : (Fin d → Bool) → Fin d → Fin 4}

theorem RB3 (hc : ∀ p q l m, Near p l q m → c p l ≠ c (cflip q) m) (u : Fin d → Bool)
    {i j k : Fin d} :
    RB (fun v : Pt => c (P3 u i j k v.1) (![i, j, k] v.2))
      (fun v : Pt => c (cflip (P3 u i j k v.1)) (![i, j, k] v.2)) := by
  refine RB_of_near fun v w h => hc _ _ _ _ ?_
  rcases h with h | h | h | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩
  · exact Or.inl ⟨k, fun n hn => P3_agree u (fun _ => h.1) (fun _ => h.2) (fun e => absurd e hn)⟩
  · exact Or.inl ⟨j, fun n hn => P3_agree u (fun _ => h.1) (fun e => absurd e hn) (fun _ => h.2)⟩
  · exact Or.inl ⟨i, fun n hn => P3_agree u (fun e => absurd e hn) (fun _ => h.1) (fun _ => h.2)⟩
  all_goals
    rw [h'.1, h'.2]
    refine Or.inr fun n h1 h2 => P3_agree u (fun e => ?_) (fun e => ?_) (fun e => ?_) <;>
      first | exact h | exact absurd e h1 | exact absurd e h2

theorem RB2 (hd : 3 ≤ d) (hc : ∀ p q l m, Near p l q m → c p l ≠ c (cflip q) m)
    (u : Fin d → Bool) {i j : Fin d} (hij : i ≠ j) (l : Fin d) :
    RB (fun p : Sq => c (P2 u i j p) l) (fun p : Sq => c (cflip (P2 u i j p)) l) := by
  obtain ⟨m, hm, t, ht⟩ : ∃ m, (m ≠ i ∧ m ≠ j) ∧ ∃ t : Fin 3, ![i, j, m] t = l := by
    by_cases hli : l = i
    · obtain ⟨m, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := {i, j}) (t := (Finset.univ : Finset (Fin d)))
        (by rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin]; omega)
      simp at hm
      exact ⟨m, hm, 0, hli.symm⟩
    · by_cases hlj : l = j
      · obtain ⟨m, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := {i, j}) (t := (Finset.univ : Finset (Fin d)))
          (by rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin]; omega)
        simp at hm
        exact ⟨m, hm, 1, hlj.symm⟩
      · exact ⟨l, ⟨hli, hlj⟩, 2, rfl⟩
  have h := (RB3 hc u (i := i) (j := j) (k := m)).comp fun p : Sq => ((p.1, p.2, u m), t)
  have e : ∀ p : Sq, P3 u i j m (p.1, p.2, u m) = P2 u i j p := by
    intro p
    have : update (update u i p.1) j p.2 m = u m := by simp [hm.1, hm.2]
    simp only [P3, P2]
    rw [← this, update_eq_self]
  simpa only [e, ht] using h

/-- E4(b) on the cube -/
theorem six_zero (hd : 3 ≤ d) (hc : ∀ p q l m, Near p l q m → c p l ≠ c (cflip q) m)
    (u : Fin d → Bool) {i j k : Fin d} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (l : Fin d) :
    six U2 (fun p => c (P3 u i j k p) l) (fun p => c (cflip (P3 u i j k p)) l) = 0 := by
  have hn : ∀ p q : Cu, (p.1 = q.1 ∧ p.2.1 = q.2.1) ∨ (p.1 = q.1 ∧ p.2.2 = q.2.2) ∨
      (p.2.1 = q.2.1 ∧ p.2.2 = q.2.2) → ∀ s t, c (P3 u i j k p) s ≠ c (cflip (P3 u i j k q)) t := by
    intro p q h s t
    refine hc _ _ _ _ (Or.inl ?_)
    rcases h with h | h | h
    · exact ⟨k, fun n hn => P3_agree u (fun _ => h.1) (fun _ => h.2) (fun e => absurd e hn)⟩
    · exact ⟨j, fun n hn => P3_agree u (fun _ => h.1) (fun e => absurd e hn) (fun _ => h.2)⟩
    · exact ⟨i, fun n hn => P3_agree u (fun e => absurd e hn) (fun _ => h.1) (fun _ => h.2)⟩
  have first : ∀ t : Fin 3, six U2 (fun p => c (P3 u i j k p) (![i, j, k] t))
      (fun p => c (cflip (P3 u i j k p)) (![i, j, k] t)) = 0 := fun t =>
    six_U2 (fun p q h => hn p q h _ _) ((RB3 hc u).comp fun p : Cu => (p, t))
  have hcmp := six_U2_compare (F := fun x => c (P3 u i j k x.1) (if x.2 then i else l))
    (G := fun x => c (cflip (P3 u i j k x.1)) (if x.2 then i else l))
    (fun p q h s t => hn p q h _ _) (by
      rintro r (⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩)
      · exact RB2 hd hc (update u i e) hjk l
      · have h := RB2 hd hc (update u j e) hik l
        have e1 : ∀ p : Sq, P2 (update u j e) i k p = P3 u i j k (p.1, e, p.2) := fun p => by
          simp only [P2, P3]; rw [update_comm hij]
        simpa only [e1, Bool.false_eq_true, if_false] using h
      · have h := RB2 hd hc (update u k e) hij l
        have e1 : ∀ p : Sq, P2 (update u k e) i j p = P3 u i j k (p.1, p.2, e) := fun p => by
          simp only [P2, P3]; rw [update_comm hik.symm, update_comm hjk.symm]
        simpa only [e1, Bool.false_eq_true, if_false] using h)
  exact hcmp.trans (first 0)

/-- the 0-, 1- and 2-cochains `u0`, `u1`, `u2` for the label `l` -/
noncomputable def coch (c : (Fin d → Bool) → Fin d → Fin 4) (l : Fin d) :
    ℕ → Word d → ZMod 2
  | 0, w => lt2 (c (posn w) l) (c (cflip (posn w)) l)
  | 1, w => ∑ i ∈ stars w, U1 (c (update (posn w) i false) l) (c (update (posn w) i true) l)
      (c (cflip (update (posn w) i false)) l)
  | _ + 2, w => ∑ i ∈ stars w, ∑ j ∈ stars w, if i < j then
      U2 (fun p => c (P2 (posn w) i j p) l) (fun p => c (cflip (P2 (posn w) i j p)) l) else 0

theorem coch2 (l : Fin d) (w : Word d) {i j : Fin d} (hij : i < j) (hw : stars w = {i, j}) :
    coch c l 2 w =
      U2 (fun p => c (P2 (posn w) i j p) l) (fun p => c (cflip (P2 (posn w) i j p)) l) := by
  simp only [coch, hw, Finset.sum_pair hij.ne, lt_irrefl, if_false, if_pos hij,
    if_neg hij.le.not_gt, add_zero, zero_add]

/-- **Theorem.** There is no colouring of the pairs (corner, label) with four colours with
`c (p,l) ≠ c (-q,m)` whenever `(p,l)` and `(q,m)` are near. -/
theorem no_four_colouring (hd : 3 ≤ d)
    (hc : ∀ p q l m, Near p l q m → c p l ≠ c (cflip q) m) : False := by
  have l : Fin d := ⟨0, by omega⟩
  refine no_cochains 2 (coch c l) ?_ ?_ ?_
  · intro w hw
    have hw := Finset.card_eq_zero.1 hw
    have e : posn (flipWord w) = cflip (posn w) := by
      funext m; exact posn_flipWord w m (by simp [hw])
    simp only [coch, e, cflip_cflip]
    exact lt2_antisymm _ _ (hc _ _ _ _ (Or.inr fun _ _ _ => rfl))
  · intro n hn w hw
    interval_cases n
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hw
      have e : ∀ x, update (posn (flipWord w)) i x = update (cflip (posn w)) i x := by
        intro x; funext m; by_cases h : m = i
        · subst h; simp
        · simpa [h] using posn_flipWord w m (by simpa [hi] using h)
      have near : ∀ x y, c (update (posn w) i x) l ≠ c (cflip (update (posn w) i y)) l :=
        fun x y => hc _ _ _ _ (Or.inl ⟨i, fun n hn => by simp [hn]⟩)
      simp only [coch, bd, stars_flipWord, hi, Finset.sum_singleton, posn_update, e]
      have h1 : update (cflip (posn w)) i false = cflip (update (posn w) i true) := by
        rw [cflip_update]; rfl
      have h2 : update (cflip (posn w)) i true = cflip (update (posn w) i false) := by
        rw [cflip_update]; rfl
      rw [h1, h2, cflip_cflip]
      exact U1_antipode _ _ _ _ (near _ _) (near _ _) (near _ _) (near _ _)
    · obtain ⟨i, j, hij, hs⟩ : ∃ i j, i < j ∧ stars w = {i, j} := by
        obtain ⟨i, j, hij, hs⟩ := Finset.card_eq_two.1 hw
        rcases lt_or_gt_of_ne hij with h | h
        · exact ⟨i, j, h, hs⟩
        · exact ⟨j, i, h, by rw [hs, Finset.pair_comm]⟩
      have e : ∀ p, P2 (posn (flipWord w)) i j p = cflip (P2 (posn w) i j (rv p)) := by
        intro p
        simp only [P2, cflip_update, rv, Bool.not_not]
        funext m
        by_cases h : m = j
        · subst h; simp
        · by_cases h' : m = i
          · subst h'; simp [h]
          · simpa [h, h'] using posn_flipWord w m (by simp [hs, h, h'])
      have hsq : NSq (fun p => c (P2 (posn w) i j p) l)
          (fun p => c (cflip (P2 (posn w) i j p)) l) := by
        rintro p q (h | h)
        · exact hc _ _ _ _ (Or.inl ⟨j, fun n hn =>
            P2_agree _ (fun _ => h) (fun e => absurd e hn)⟩)
        · exact hc _ _ _ _ (Or.inl ⟨i, fun n hn =>
            P2_agree _ (fun e => absurd e hn) (fun _ => h)⟩)
      have key := U2_antipode hsq (RB2 hd hc (posn w) hij.ne l)
      rw [coch2 l w hij hs, coch2 l (flipWord w) hij (by rw [stars_flipWord, hs])]
      simp only [e, cflip_cflip]
      refine key.trans ?_
      have ei : ({i, j} : Finset (Fin d)).erase i = {j} := by
        ext m; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · tauto
        · rintro rfl; exact ⟨hij.ne', Or.inr rfl⟩
      have ej : ({i, j} : Finset (Fin d)).erase j = {i} := by
        ext m; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · tauto
        · rintro rfl; exact ⟨hij.ne, Or.inl rfl⟩
      simp only [bd, hs, Finset.sum_pair hij.ne, coch, stars_update, ei, ej,
        Finset.sum_singleton, posn_update, sq, P2]
      have ec : ∀ x y : Bool, update (update (posn w) j y) i x = update (update (posn w) i x) j y :=
        fun x y => update_comm hij.ne' _ _ _
      simp only [ec]
      ring
  · intro w hw
    obtain ⟨i, j, k, hij, hjk, hs⟩ : ∃ i j k, i < j ∧ j < k ∧ stars w = {i, j, k} := by
      let e := (stars w).orderEmbOfFin hw
      refine ⟨e 0, e 1, e 2, e.strictMono (by decide), e.strictMono (by decide), ?_⟩
      have := Finset.image_orderEmbOfFin_univ (stars w) hw
      rw [← this]
      ext m
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨t, rfl⟩
        fin_cases t
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    have hik := hij.trans hjk
    have ei : ({i, j, k} : Finset (Fin d)).erase i = {j, k} := by
      ext m; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · tauto
      · rintro (rfl | rfl)
        · exact ⟨hij.ne', by tauto⟩
        · exact ⟨hik.ne', by tauto⟩
    have ej : ({i, j, k} : Finset (Fin d)).erase j = {i, k} := by
      ext m; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · tauto
      · rintro (rfl | rfl)
        · exact ⟨hij.ne, by tauto⟩
        · exact ⟨hjk.ne', by tauto⟩
    have ek : ({i, j, k} : Finset (Fin d)).erase k = {i, j} := by
      ext m; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · tauto
      · rintro (rfl | rfl)
        · exact ⟨hik.ne, by tauto⟩
        · exact ⟨hjk.ne, by tauto⟩
    have h := six_zero hd hc (posn w) hij.ne hik.ne hjk.ne l
    have e1 : ∀ x (p : Sq), P3 (posn w) i j k (x, p.1, p.2) = P2 (update (posn w) i x) j k p :=
      fun x p => rfl
    have e2 : ∀ x (p : Sq), P3 (posn w) i j k (p.1, x, p.2) = P2 (update (posn w) j x) i k p :=
      fun x p => by simp only [P2, P3]; rw [update_comm hij.ne]
    have e3 : ∀ x (p : Sq), P3 (posn w) i j k (p.1, p.2, x) = P2 (update (posn w) k x) i j p :=
      fun x p => by simp only [P2, P3]; rw [update_comm hik.ne', update_comm hjk.ne']
    simp only [six, e1, e2, e3] at h
    rw [bd, hs, Finset.sum_insert (by simp [hij.ne, hik.ne]), Finset.sum_pair hjk.ne,
      coch2 l _ hjk (by rw [stars_update, hs, ei]), coch2 l _ hjk (by rw [stars_update, hs, ei]),
      coch2 l _ hik (by rw [stars_update, hs, ej]), coch2 l _ hik (by rw [stars_update, hs, ej]),
      coch2 l _ hij (by rw [stars_update, hs, ek]), coch2 l _ hij (by rw [stars_update, hs, ek])]
    simp only [posn_update]
    linear_combination h
end FourColours

/-! ### The second conjecture -/

/-- `χ(H_d) ≥ 5` for `d ≥ 3`. -/
theorem not_colorable_H {d : ℕ} (hd : 3 ≤ d) : ¬ (graphH d).Colorable 4 := by
  rintro ⟨C⟩
  refine no_four_colouring (c := fun p l => C (p, l)) hd fun p q l m h => C.valid ?_
  have far : (∃ i, ∀ n, n ≠ i → p n = q n) → (graphH d).Adj (p, l) (cflip q, m) := by
    rintro ⟨i, hi⟩
    have hsub : Finset.univ.erase i ⊆ diff p (cflip q) := fun n hn => by
      have := hi n (Finset.ne_of_mem_erase hn)
      simp [diff, cflip, this]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
    refine ⟨fun e => ?_, Or.inl (by simp only; omega)⟩
    have h0 : diff p (cflip q) = ∅ := by
      have e1 : p = cflip q := congrArg Prod.fst e
      rw [← e1]; simp [diff]
    rw [h0, Finset.card_empty] at hcard
    omega
  rcases h with h | h
  · exact far h
  by_cases hlm : l = m
  · exact far ⟨l, fun n hn => h n hn (hlm ▸ hn)⟩
  by_cases hl : p l = q l
  · exact far ⟨m, fun n hn => by
      by_cases hnl : n = l
      · rw [hnl, hl]
      · exact h n hnl hn⟩
  by_cases hm : p m = q m
  · exact far ⟨l, fun n hn => by
      by_cases hnm : n = m
      · rw [hnm, hm]
      · exact h n hn hnm⟩
  refine ⟨fun e => hlm (congrArg Prod.snd e), Or.inr ⟨hlm, fun n => ?_⟩⟩
  constructor
  · intro hn
    refine ⟨?_, ?_⟩ <;> rintro rfl
    · exact hn (by simpa [cflip] using Bool.eq_not_of_ne hl)
    · exact hn (by simpa [cflip] using Bool.eq_not_of_ne hm)
  · rintro ⟨h1, h2⟩
    simp [cflip, h n h1 h2]

/-- `γ_{2d+4}(K^d) = (2d-3)/(2d-1)` for every `d ≥ 3`. -/
theorem coveringFunctional_two_mul_add_four {d : ℕ} (hd : 3 ≤ d) :
    coveringFunctional (unitCrossPolytope d) (2 * d + 4) =
      (2 * (d : ℝ) - 3) / (2 * (d : ℝ) - 1) :=
  le_antisymm (upper_four hd) <| le_coveringFunctional (by omega) fun _ _ hX =>
    not_lt.1 fun h => not_colorable_H hd (colorable_H (by omega) h hX)

/-- **Joós's conjecture for `2d + 4` copies is true.** -/
theorem crossPolytopeCoveringConjectureTwoMulAddFour :
    CrossPolytopeCoveringConjectureTwoMulAddFour :=
  fun _ hd => coveringFunctional_two_mul_add_four (by omega)

end CrossCover

#print axioms CrossCover.colorable_G
#print axioms CrossCover.colorable_H
#print axioms CrossCover.not_colorable_G
#print axioms CrossCover.not_colorable_H
#print axioms CrossCover.coveringFunctional_two_mul_add_three
#print axioms CrossCover.coveringFunctional_two_mul_add_four
#print axioms CrossCover.crossPolytopeCoveringConjectureTwoMulAddThree
#print axioms CrossCover.crossPolytopeCoveringConjectureTwoMulAddFour
