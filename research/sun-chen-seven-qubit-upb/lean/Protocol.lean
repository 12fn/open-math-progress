import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/- An explicit one-way measurement in Gram coordinates and its realization
   by a complex-linear isometry on the input support. -/
namespace UPB
noncomputable section
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Outcomes (ι : Type) := ι ⊕ (ι × ι)
def off (G : ι → ι → ℝ) (i j : ι) := if i = j then 0 else G i j
def slack (G : ι → ι → ℝ) (i : ι) := G i i - ∑ j, |off G i j|

def L (x : ℝ) := Real.sqrt (|x| / 2)
def R (x : ℝ) := if 0 ≤ x then L x else -L x

lemma left_sq (x : ℝ) : L x * L x = |x| / 2 := by
  rw [← sq, L, Real.sq_sqrt (by positivity)]
lemma right_sq (x : ℝ) : R x * R x = |x| / 2 := by
  unfold R
  split <;> simp [left_sq]
lemma cross (x : ℝ) : L x * R x = x / 2 := by
  unfold R
  split
  · rename_i h; rw [left_sq, abs_of_nonneg h]
  · rename_i h; rw [mul_neg, left_sq, abs_of_neg (not_le.mp h)]; ring

def amp (G : ι → ι → ℝ) (i : ι) : Outcomes ι → ℝ
  | .inl a => if i = a then Real.sqrt (slack G a) else 0
  | .inr (a,b) => (if i = a then L (off G a b) else 0) +
      (if i = b then R (off G a b) else 0)

lemma gram_sum (G : ι → ι → ℝ) (symm : ∀ i j, G i j = G j i)
    (pos : ∀ i, 0 < slack G i) (i j : ι) :
    ∑ ω, amp G i ω * amp G j ω = G i j := by
  have sy (a b : ι) : off G a b = off G b a := by
    by_cases h : a = b
    · subst b; rfl
    · simp [off, h, Ne.symm h, symm a b]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [amp, add_mul, mul_add, Finset.sum_add_distrib]
  by_cases h : i = j
  · subst j
    simp [ite_mul, mul_ite, Finset.sum_ite_irrel, left_sq, right_sq,
      show off G i i = 0 by simp [off], show L 0 = 0 by simp [L],
      Real.mul_self_sqrt (pos i).le, ← Finset.sum_div]
    simp_rw [show ∀ x, off G x i = off G i x from fun x => sy x i]
    unfold slack
    ring
  · simp [ite_mul, mul_ite, Finset.sum_ite_irrel, h, cross]
    rw [mul_comm (R _), cross, sy j i, off, if_neg h]
    ring

lemma compatible (G B : ι → ι → ℝ)
    (zeros : ∀ i j, i ≠ j → G i j = 0 ∨ B i j = 0)
    (ω : Outcomes ι) (i j : ι) (h : i ≠ j)
    (hi : amp G i ω ≠ 0) (hj : amp G j ω ≠ 0)
    (bs : ∀ a b, B a b = B b a) : B i j = 0 := by
  rcases ω with a | ⟨a,b⟩
  · simp [amp] at hi hj
    exact (h (hi.1.trans hj.1.symm)).elim
  · have either (k : ι) (hk : amp G k (.inr (a,b)) ≠ 0) : k = a ∨ k = b := by
      by_contra! hn
      simp [amp, hn] at hk
    have hn : off G a b ≠ 0 := by
      intro e
      simp [amp, e, L, R] at hi
    have hab : a ≠ b := by intro e; simp [off, e] at hn
    have bz := (zeros a b hab).resolve_left (by simpa [off, hab] using hn)
    rcases either i hi with rfl | rfl <;> rcases either j hj with rfl | rfl <;>
      first | contradiction | exact bz | exact (bs _ _).trans bz

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]

abbrev lin (x : ι → E) := Fintype.linearCombination ℂ x

omit [DecidableEq ι] in
lemma realize (x : ι → E) (y : ι → F)
    (same : ∀ i j, ⟪y i, y j⟫_ℂ = ⟪x i, x j⟫_ℂ) :
    ∃ V : (lin x).range →ₗᵢ[ℂ] F,
      ∀ c, V ((lin x).rangeRestrict c) = lin y c := by
  have eq (a b : ι → ℂ) : ⟪lin y a, lin y b⟫_ℂ =
      ⟪(lin x).rangeRestrict a, (lin x).rangeRestrict b⟫_ℂ := by
    rw [Submodule.coe_inner]
    change _ = ⟪lin x a, lin x b⟫_ℂ
    simp only [lin, Fintype.linearCombination_apply, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, same]
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective _
    (LinearMap.range_rangeRestrict (lin x))
  have inv (a : (lin x).range) : (lin x).rangeRestrict (s a) = a :=
    DFunLike.congr_fun hs a
  have iso : ∀ a b, ⟪((lin y).comp s) a, ((lin y).comp s) b⟫_ℂ = ⟪a,b⟫_ℂ := by
    intro a b
    simp only [LinearMap.comp_apply, eq, inv]
  refine ⟨LinearMap.isometryOfInner _ iso, fun c => ?_⟩
  change lin y (s ((lin x).rangeRestrict c)) = lin y c
  apply sub_eq_zero.mp
  rw [← map_sub, ← inner_self_eq_zero (𝕜 := ℂ), eq, map_sub, inv, sub_self, inner_zero_left]

def state (G : ι → ι → ℝ) (i : ι) : EuclideanSpace ℂ (Outcomes ι) :=
  WithLp.toLp 2 fun ω => (amp G i ω : ℂ)

/-- The local span isometrically maps to a register indexed by outcomes.
Every pair reaching the same outcome is orthogonal at the receiver. -/
def OneWay (G B : ι → ι → ℝ) : Prop :=
  ∃ y : ι → EuclideanSpace ℂ (Outcomes ι),
    (∀ i j, ⟪y i, y j⟫_ℂ = (G i j : ℂ)) ∧
    (∀ ω i j, i ≠ j → y i ω ≠ 0 → y j ω ≠ 0 → B i j = 0) ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (x : ι → H), (∀ i j, ⟪x i, x j⟫_ℂ = (G i j : ℂ)) →
      ∃ V : (lin x).range →ₗᵢ[ℂ] EuclideanSpace ℂ (Outcomes ι),
        ∀ c, V ((lin x).rangeRestrict c) = lin y c

theorem protocol (G B : ι → ι → ℝ)
    (symm : ∀ i j, G i j = G j i) (bs : ∀ i j, B i j = B j i)
    (pos : ∀ i, 0 < slack G i)
    (zeros : ∀ i j, i ≠ j → G i j = 0 ∨ B i j = 0) : OneWay G B := by
  have eq (i j : ι) : ⟪state G i, state G j⟫_ℂ = (G i j : ℂ) := by
    rw [PiLp.inner_apply, ← gram_sum G symm pos i j, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro ω _
    change ⟪(amp G i ω : ℂ), (amp G j ω : ℂ)⟫_ℂ = _
    simp [RCLike.inner_apply, mul_comm]
  refine ⟨state G, eq, ?_, ?_⟩
  · intro ω i j h hi hj
    apply compatible G B zeros ω i j h _ _ bs
    · exact fun hh => hi (by simp [state, hh])
    · exact fun hh => hj (by simp [state, hh])
  · intro H _ _ x hx
    exact realize x _ fun i j => (eq i j).trans (hx i j).symm
end
end UPB
#print axioms UPB.protocol
