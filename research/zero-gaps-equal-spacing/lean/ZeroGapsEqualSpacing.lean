import Mathlib

/-!
# Equal spacing gives the smallest gap between the zeros of f' - kf

Let `f` have `n` real zeros with all gaps at least `d > 0`, and let `g` have the zeros `0, d, ..., (n-1)d`. The theorem `main`:
for every real `k` and any two zeros `b < b'` of `f' - kf` there are two zeros `c < c'` of `g' - kg` with `c' - c ≤ b' - b`,
and even `c' - c < b' - b` unless the zeros of `f` are equally spaced.

To read the statement one needs only `poly` (near the end) and notions of Mathlib. Plan of the proof:

* One zero of `f` lies between `b` and `b'`. Put it at 0, take `d = 1`, `b = -x`, `b' = y`, and describe every other zero `a` by
  `w = 1/a`, so that `w = 0` is a zero at infinity. Then `F w (-b)` is the sum of all `1/(b - a)`.
* `exists_min`: there is a closest pair, by compactness. `relax`: inequalities for `F` are enough.
* `expand`, `key_ineq`, `move_down`: a closest pair can be improved by moving a single zero, also when the first derivative is 0.
* `low_struct`, `consecutive`: so at a closest pair the zeros are consecutive integers.
-/
open Finset Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace ZeroGaps
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum of `1/(b - a)` over the zero `a = 0` and the zeros `a = 1/w i`, at `b = -X`. A value `w i = 0` is a zero at infinity. -/
noncomputable def F (w : ι → ℝ) (X : ℝ) : ℝ := -1 / X - ∑ j, w j / (1 + X * w j)

/-- All gaps are at least 1. -/
def Good (w : ι → ℝ) : Prop := (∀ i, |w i| ≤ 1) ∧ ∀ i j, i ≠ j → |w i * w j| ≤ |w i - w j|

/-- `-x` and `y` lie next to the zero `0`, on both sides, and `f'/f` has the value `k` at both. -/
def Exact (k : ℝ) (w : ι → ℝ) (x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ (∀ i, 0 < 1 + x * w i) ∧ (∀ i, 0 < 1 - y * w i) ∧ F w x = k ∧ F w (-y) = k

lemma F_neg (w : ι → ℝ) (X : ℝ) : F (-w) (-X) = - F w X := by
  unfold F
  have : ∀ j, (-w) j / (1 + -X * (-w) j) = - (w j / (1 + X * w j)) := by
    intro j; simp only [Pi.neg_apply]; rw [show 1 + -X * -w j = 1 + X * w j by ring, neg_div]
  simp only [this, sum_neg_distrib]; rw [div_neg]; ring

lemma Good.neg {w : ι → ℝ} (h : Good w) : Good (-w) := by
  refine ⟨fun i => by simpa using h.1 i, fun i j hij => ?_⟩
  have := h.2 i j hij
  simp only [Pi.neg_apply]; rw [show -w i * -w j = w i * w j by ring, show -w i - -w j = -(w i - w j) by ring, abs_neg]; exact this

lemma Exact.neg {k : ℝ} {w : ι → ℝ} {x y : ℝ} (h : Exact k w x y) : Exact (-k) (-w) y x := by
  obtain ⟨hx, hy, h1, h2, h3, h4⟩ := h
  refine ⟨hy, hx, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · have := h2 i; simp only [Pi.neg_apply]; linarith
  · have := h1 i; simp only [Pi.neg_apply]; linarith
  · have := F_neg w (-y); rw [neg_neg] at this; rw [this, h4]
  · rw [F_neg, h3]

/-! ### From inequalities to equalities -/

lemma pos_of_le {x x' t : ℝ} (hx' : 0 < x') (h : x' ≤ x) (ht : 0 < 1 + x * t) : 0 < 1 + x' * t := by
  rcases le_or_gt 0 t with h0 | h0
  · positivity
  · nlinarith

/-- For small `x` the value `F w x` is very negative. -/
lemma F_small {w : ι → ℝ} (hw : ∀ i, |w i| ≤ 1) {k x : ℝ} (hx : 0 < x)
    (h : x < 1 / (2 * Fintype.card ι + |k| + 2)) : F w x < k := by
  have hc : (0:ℝ) ≤ Fintype.card ι := by positivity
  have hk := abs_nonneg k
  have hx2 : x < 1 / 2 := lt_of_lt_of_le h (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have h1 : (2 * Fintype.card ι + |k| + 2) < 1 / x := by
    rw [lt_div_iff₀ hx]; rw [lt_div_iff₀ (by positivity)] at h; linarith
  have h2 : ∀ j, -2 ≤ w j / (1 + x * w j) := by
    intro j
    have := abs_le.1 (hw j)
    have hp : 1 / 2 < 1 + x * w j := by nlinarith
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have h3 : ∑ _j : ι, (-2:ℝ) ≤ ∑ j, w j / (1 + x * w j) := sum_le_sum fun j _ => h2 j
  simp only [sum_const, card_univ, nsmul_eq_mul] at h3
  unfold F
  have := neg_abs_le k
  rw [neg_div]; linarith

lemma F_contOn (w : ι → ℝ) (s : Set ℝ) (h0 : ∀ x ∈ s, x ≠ 0) (h1 : ∀ x ∈ s, ∀ i, 1 + x * w i ≠ 0) :
    ContinuousOn (F w) s := by
  unfold F
  refine ContinuousOn.sub (continuousOn_const.div continuousOn_id h0) ?_
  refine continuousOn_finsetSum _ fun j _ => ?_
  exact continuousOn_const.div (by fun_prop) fun x hx => h1 x hx j

lemma lower {w : ι → ℝ} (hw : ∀ i, |w i| ≤ 1) {k x : ℝ} (hx : 0 < x) (h1 : ∀ i, 0 < 1 + x * w i)
    (h : k ≤ F w x) : ∃ x', 0 < x' ∧ x' ≤ x ∧ F w x' = k ∧ (k < F w x → x' < x) := by
  set e : ℝ := 1 / (2 * Fintype.card ι + |k| + 2) with he
  have hc : (0:ℝ) ≤ Fintype.card ι := by positivity
  have hk := abs_nonneg k
  have hepos : 0 < e := by positivity
  set z := min (e / 2) x with hz
  have hz0 : 0 < z := lt_min (by positivity) hx
  have hzx : z ≤ x := min_le_right _ _
  have hz1 : F w z < k := F_small hw hz0 (lt_of_le_of_lt (min_le_left _ _) (by rw [← he]; linarith))
  have hcont : ContinuousOn (F w) (Set.Icc z x) := by
    refine F_contOn w _ (fun t ht => (lt_of_lt_of_le hz0 ht.1).ne') fun t ht i => ?_
    exact (pos_of_le (lt_of_lt_of_le hz0 ht.1) ht.2 (h1 i)).ne'
  obtain ⟨x', hx', hF⟩ := intermediate_value_Icc hzx hcont ⟨hz1.le, h⟩
  refine ⟨x', lt_of_lt_of_le hz0 hx'.1, hx'.2, hF, fun hlt => lt_of_le_of_ne hx'.2 ?_⟩
  rintro rfl; linarith

/-- If `f'/f` is at least `k` at `-x` and at most `k` at `y`, then two zeros of `f' - kf` are not farther apart. -/
lemma relax {w : ι → ℝ} (hw : Good w) {k x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h1 : ∀ i, 0 < 1 + x * w i) (h2 : ∀ i, 0 < 1 - y * w i) (hU : k ≤ F w x) (hV : F w (-y) ≤ k) :
    ∃ x' y', Exact k w x' y' ∧ x' + y' ≤ x + y ∧ (k < F w x → x' + y' < x + y) := by
  obtain ⟨x', a1, a2, a3, a4⟩ := lower hw.1 hx h1 hU
  have hV' : -k ≤ F (-w) y := by have := F_neg w (-y); rw [neg_neg] at this; rw [this]; linarith
  obtain ⟨y', b1, b2, b3, -⟩ := lower hw.neg.1 hy (fun i => by have := h2 i; simp only [Pi.neg_apply]; linarith) hV'
  have b4 : F w (-y') = k := by have := F_neg w (-y'); rw [neg_neg, b3] at this; linarith
  refine ⟨x', y', ⟨a1, b1, fun i => pos_of_le a1 a2 (h1 i), fun i => ?_, a3, b4⟩, by linarith, fun h => by linarith [a4 h]⟩
  have := pos_of_le (t := - w i) b1 b2 (by have := h2 i; linarith); linarith

/-! ### A closest pair exists -/

lemma apriori {w : ι → ℝ} (hw : ∀ i, |w i| ≤ 1) {k x r : ℝ} (hx : 0 < x) (hr : 1 ≤ r) (hxr : x ≤ r)
    (h1 : ∀ i, 0 < 1 + x * w i) (h : F w x = k) (i : ι) :
    1 / (2 * r * (|k| + Fintype.card ι + 2)) ≤ 1 + x * w i := by
  have hc : (0:ℝ) ≤ Fintype.card ι := by positivity
  have hk := abs_nonneg k
  set M := |k| + Fintype.card ι + 2 with hM
  have hM2 : 2 ≤ M := by linarith
  by_contra hlt; push Not at hlt
  set e := 1 + x * w i with he
  have hepos : 0 < e := h1 i
  have hsmall : 1 / (2 * r * M) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have he2 : e < 1 / 4 := by linarith
  have hwi := abs_le.1 (hw i)
  have hx2 : 1 / 2 < x := by nlinarith
  have hwneg : w i ≤ -(1 / (2 * r)) := by
    have : 1 / (2 * r) ≤ - w i := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have t1 : M < - (w i / e) := by
    rw [← neg_div, lt_div_iff₀ hepos]
    have : M * e < M * (1 / (2 * r * M)) := mul_lt_mul_of_pos_left hlt (by linarith)
    have e1 : M * (1 / (2 * r * M)) = 1 / (2 * r) := by field_simp
    linarith
  have t2 : ∀ j ∈ univ.erase i, w j / (1 + x * w j) ≤ 1 := by
    intro j _
    rw [div_le_one (h1 j)]
    have := abs_le.1 (hw j)
    rcases le_or_gt 0 (w j) with h0 | h0
    · nlinarith
    · linarith [h1 j]
  have t3 := sum_le_sum t2
  simp only [sum_const, nsmul_eq_mul, mul_one] at t3
  have t4 : ((univ.erase i).card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ _
  have t5 : ∑ j, w j / (1 + x * w j) = ∑ j ∈ univ.erase i, w j / (1 + x * w j) + w i / e :=
    (sum_erase_add _ _ (mem_univ i)).symm
  have t6 : 1 / x < 2 := by rw [div_lt_iff₀ hx]; linarith
  unfold F at h; rw [neg_div] at h
  linarith [le_abs_self k]

lemma apriori' {w : ι → ℝ} (hw : ∀ i, |w i| ≤ 1) {k x : ℝ} (hx : 0 < x) (h : F w x = k) :
    1 / (2 * Fintype.card ι + |k| + 2) ≤ x := by
  by_contra hlt; push Not at hlt
  exact absurd (F_small hw hx hlt) (by rw [h]; exact lt_irrefl _)

lemma exists_min {w₀ : ι → ℝ} (hw₀ : Good w₀) {k x₀ y₀ : ℝ} (h₀ : Exact k w₀ x₀ y₀) :
    ∃ (w : ι → ℝ) (x y : ℝ), Good w ∧ Exact k w x y ∧ ∀ (w' : ι → ℝ) (x' y' : ℝ), Good w' → Exact k w' x' y' → x + y ≤ x' + y' := by
  set r := max 1 (x₀ + y₀) with hr
  set e := 1 / (2 * r * (|k| + Fintype.card ι + 2)) with he
  set e' : ℝ := 1 / (2 * Fintype.card ι + |k| + 2) with he'
  have hr1 : 1 ≤ r := le_max_left _ _
  have hc : (0:ℝ) ≤ Fintype.card ι := by positivity
  have hk := abs_nonneg k
  have hepos : 0 < e := by positivity
  have hepos' : 0 < e' := by positivity
  let B : Set ((ι → ℝ) × ℝ × ℝ) := {p | Good p.1 ∧ e' ≤ p.2.1 ∧ e' ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ r ∧
    ∀ i, e ≤ 1 + p.2.1 * p.1 i ∧ e ≤ 1 - p.2.2 * p.1 i}
  have key : ∀ (w : ι → ℝ) (x y : ℝ), Good w → Exact k w x y → x + y ≤ r → (w, x, y) ∈ B := by
    intro w x y hw hE hxy
    obtain ⟨hx, hy, h1, h2, h3, h4⟩ := hE
    have h5 : F (-w) y = -k := by have := F_neg w (-y); rw [neg_neg, h4] at this; exact this
    refine ⟨hw, apriori' hw.1 hx h3, ?_, hxy, fun i => ⟨apriori hw.1 hx hr1 (by linarith) h1 h3 i, ?_⟩⟩
    · have := apriori' hw.neg.1 hy h5; rwa [abs_neg] at this
    · have := apriori hw.neg.1 hy hr1 (by linarith) (fun i => by have := h2 i; simp only [Pi.neg_apply]; linarith) h5 i
      rw [abs_neg] at this; simp only [Pi.neg_apply] at this
      simp only; linarith
  have hBc : IsClosed B := by
    have c1 : IsClosed {p : (ι → ℝ) × ℝ × ℝ | Good p.1} := by
      unfold Good
      simp only [Set.ofPred_and, Set.ofPred_forall]
      refine IsClosed.inter (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)) ?_
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    have : B = {p | Good p.1} ∩ ({p | e' ≤ p.2.1} ∩ ({p | e' ≤ p.2.2} ∩ ({p | p.2.1 + p.2.2 ≤ r} ∩
        ⋂ i, ({p | e ≤ 1 + p.2.1 * p.1 i} ∩ {p | e ≤ 1 - p.2.2 * p.1 i})))) := by
      ext p; simp [B, Set.mem_iInter]
    rw [this]
    refine c1.inter ((isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_iInter fun i => ?_))))
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  have hBcomp : IsCompact B := by
    refine IsCompact.of_isClosed_subset ((isCompact_univ_pi fun _ : ι => isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod
      ((isCompact_Icc (a := (0:ℝ)) (b := r)).prod (isCompact_Icc (a := (0:ℝ)) (b := r)))) hBc ?_
    rintro ⟨w, x, y⟩ ⟨h1, h2, h3, h4, -⟩
    simp only at h1 h2 h3 h4
    refine ⟨fun i _ => abs_le.1 (h1.1 i), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only <;> linarith
  have hcont : ContinuousOn (fun p : (ι → ℝ) × ℝ × ℝ => (F p.1 p.2.1, F p.1 (-p.2.2))) B := by
    unfold F
    refine ContinuousOn.prodMk ?_ ?_
    · refine ContinuousOn.sub (continuousOn_const.div (by fun_prop) fun p hp => (lt_of_lt_of_le hepos' hp.2.1).ne') ?_
      refine continuousOn_finsetSum _ fun j _ => ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_
      exact (lt_of_lt_of_le hepos (hp.2.2.2.2 j).1).ne'
    · refine ContinuousOn.sub (continuousOn_const.div (by fun_prop) fun p hp => ?_) ?_
      · exact neg_ne_zero.2 (lt_of_lt_of_le hepos' hp.2.2.1).ne'
      · refine continuousOn_finsetSum _ fun j _ => ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_
        have := lt_of_lt_of_le hepos (hp.2.2.2.2 j).2
        rw [show 1 + -p.2.2 * p.1 j = 1 - p.2.2 * p.1 j by ring]; exact this.ne'
  have hK : IsCompact (B ∩ (fun p : (ι → ℝ) × ℝ × ℝ => (F p.1 p.2.1, F p.1 (-p.2.2))) ⁻¹' {(k, k)}) :=
    hBcomp.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hBc isClosed_singleton) Set.inter_subset_left
  have mem : ∀ (w : ι → ℝ) (x y : ℝ), Good w → Exact k w x y → x + y ≤ r →
      (w, x, y) ∈ B ∩ (fun p : (ι → ℝ) × ℝ × ℝ => (F p.1 p.2.1, F p.1 (-p.2.2))) ⁻¹' {(k, k)} := by
    intro w x y hw hE hxy
    exact ⟨key w x y hw hE hxy, by simp [hE.2.2.2.2.1, hE.2.2.2.2.2]⟩
  obtain ⟨⟨w, x, y⟩, ⟨hB, hF⟩, hmin⟩ := hK.exists_isMinOn ⟨_, mem w₀ x₀ y₀ hw₀ h₀ (le_max_right _ _)⟩
    (f := fun p => p.2.1 + p.2.2) (by fun_prop)
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hF
  have hE : Exact k w x y := ⟨lt_of_lt_of_le hepos' hB.2.1, lt_of_lt_of_le hepos' hB.2.2.1,
    fun i => lt_of_lt_of_le hepos (hB.2.2.2.2 i).1, fun i => lt_of_lt_of_le hepos (hB.2.2.2.2 i).2, hF.1, hF.2⟩
  refine ⟨w, x, y, hB.1, hE, fun w' x' y' hw' hE' => ?_⟩
  rcases le_or_gt (x' + y') r with h | h
  · exact hmin (mem w' x' y' hw' hE' h)
  · exact le_trans hB.2.2.2.1 h.le

/-! ### Moving one zero -/

/-- The key inequality: the second-order terms at a critical zero. -/
lemma key_ineq {x y ω S T S' T' c : ℝ} (hx : 0 < x) (hy : 0 < y) (hD : 0 < 1 + x * ω) (hD' : 0 < 1 - y * ω)
    (hS : 1 / x ^ 2 ≤ S) (hS' : 1 / y ^ 2 ≤ S') (hT : -(S / x) ≤ T) (hT' : T' < S' / y)
    (h1 : c * (S + ω ^ 2 / (1 + x * ω) ^ 2) = 1 / (1 + x * ω) ^ 2)
    (h2 : c * (S' + ω ^ 2 / (1 - y * ω) ^ 2) = 1 / (1 - y * ω) ^ 2) :
    (c ^ 2 * T' + c * ω / (1 - y * ω) ^ 2 + (1 - c * ω ^ 2) * (c * ω - y) / (1 - y * ω) ^ 3) / (S' + ω ^ 2 / (1 - y * ω) ^ 2)
      < (c ^ 2 * T + c * ω / (1 + x * ω) ^ 2 + (1 - c * ω ^ 2) * (c * ω + x) / (1 + x * ω) ^ 3) / (S + ω ^ 2 / (1 + x * ω) ^ 2) := by
  have hdd : (1 + x * ω) - (1 - y * ω) = (x + y) * ω := by ring
  have hdx : (1 - y * ω) * x + (1 + x * ω) * y = x + y := by ring
  generalize hDe : 1 + x * ω = D at *
  generalize hDe' : 1 - y * ω = D' at *
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have hS0' : 0 < S' := lt_of_lt_of_le (by positivity) hS'
  have hA : 0 < S + ω ^ 2 / D ^ 2 := by positivity
  have hA' : 0 < S' + ω ^ 2 / D' ^ 2 := by positivity
  have hc : 0 < c := by
    have : 0 < c * (S + ω ^ 2 / D ^ 2) := by rw [h1]; positivity
    exact (pos_iff_pos_of_mul_pos this).2 hA
  set g := 1 - c * ω ^ 2 with hg
  have g1 : c * S * D ^ 2 = g := by field_simp at h1; rw [hg]; linarith
  have g2 : c * S' * D' ^ 2 = g := by field_simp at h2; rw [hg]; linarith
  have hgpos : 0 < g := by rw [← g1]; positivity
  have i1 : 1 / (S + ω ^ 2 / D ^ 2) = c * D ^ 2 := by
    rw [div_eq_iff hA.ne']; have := h1; field_simp at this ⊢; linarith
  have i2 : 1 / (S' + ω ^ 2 / D' ^ 2) = c * D' ^ 2 := by
    rw [div_eq_iff hA'.ne']; have := h2; field_simp at this ⊢; linarith
  rw [div_eq_mul_one_div _ (S' + _), div_eq_mul_one_div _ (S + _), i1, i2]
  -- the number h = S D / D'
  set h := S * D / D' with hh
  have hhpos : 0 < h := by positivity
  have hsq : h ^ 2 = S * S' := by
    have : S * D ^ 2 = S' * D' ^ 2 := by
      have : c * (S * D ^ 2) = c * (S' * D' ^ 2) := by linarith
      exact mul_left_cancel₀ hc.ne' this
    rw [hh, div_pow, div_eq_iff (by positivity)]
    calc (S * D) ^ 2 = S * (S * D ^ 2) := by ring
      _ = _ := by rw [this]; ring
  have hh1 : 1 / (x * y) ≤ h := by
    refine le_of_sq_le_sq ?_ hhpos.le
    rw [hsq]
    calc (1 / (x * y)) ^ 2 = 1 / x ^ 2 * (1 / y ^ 2) := by field_simp
      _ ≤ S * S' := mul_le_mul hS hS' (by positivity) hS0.le
  have m1 : -(1 / x) ≤ T / S := by rw [le_div_iff₀ hS0]; calc _ = -(S / x) := by ring
                                                              _ ≤ T := hT
  have m2 : T' / S' < 1 / y := by rw [div_lt_iff₀ hS0']; calc _ < S' / y := hT'
                                                              _ = _ := by ring
  have m3 : T' / S' - T / S < (x + y) * h := by
    calc _ < 1 / y + 1 / x := by linarith
      _ = (x + y) * (1 / (x * y)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hh1 (by positivity)
  have e3 : g / (D * D') = c * h := by rw [← g1, hh]; field_simp
  have e4 : (c * ω + x) / D - (c * ω - y) / D' = (x + y) * g / (D * D') := by
    rw [div_sub_div _ _ hD.ne' hD'.ne']; congr 1; rw [hg]
    calc _ = (D' * x + D * y) - c * ω * (D - D') := by ring
      _ = _ := by rw [hdd, hdx]; ring
  have e1 : (c ^ 2 * T + c * ω / D ^ 2 + g * (c * ω + x) / D ^ 3) * (c * D ^ 2)
      = c * (c * ω) + c * g * (c * (T / S) + (c * ω + x) / D) := by
    have : c ^ 2 * T * D ^ 2 = g * (c * (T / S)) := by rw [← g1]; field_simp
    calc _ = c * (c ^ 2 * T * D ^ 2) + c * (c * ω) * (D ^ 2 / D ^ 2) + c * g * ((c * ω + x) * (D ^ 2 / D ^ 3)) := by ring
      _ = _ := by rw [this, div_self (by positivity), show D ^ 2 / D ^ 3 = 1 / D by field_simp]; ring
  have e2 : (c ^ 2 * T' + c * ω / D' ^ 2 + g * (c * ω - y) / D' ^ 3) * (c * D' ^ 2)
      = c * (c * ω) + c * g * (c * (T' / S') + (c * ω - y) / D') := by
    have : c ^ 2 * T' * D' ^ 2 = g * (c * (T' / S')) := by rw [← g2]; field_simp
    calc _ = c * (c ^ 2 * T' * D' ^ 2) + c * (c * ω) * (D' ^ 2 / D' ^ 2) + c * g * ((c * ω - y) * (D' ^ 2 / D' ^ 3)) := by ring
      _ = _ := by rw [this, div_self (by positivity), show D' ^ 2 / D' ^ 3 = 1 / D' by field_simp]; ring
  rw [e1, e2]
  have : c * (T' / S') + (c * ω - y) / D' < c * (T / S) + (c * ω + x) / D := by
    have a1 : (x + y) * g / (D * D') = c * ((x + y) * h) := by rw [mul_div_assoc, e3]; ring
    have a2 := mul_lt_mul_of_pos_left m3 hc
    rw [mul_sub] at a2; linarith
  have := mul_lt_mul_of_pos_left this (mul_pos hc hgpos)
  linarith

/-- Sums over the zeros other than `i`. -/
noncomputable def S₀ (w : ι → ℝ) (i : ι) (X : ℝ) : ℝ := 1 / X ^ 2 + ∑ j ∈ univ.erase i, (w j / (1 + X * w j)) ^ 2
noncomputable def T₀ (w : ι → ℝ) (i : ι) (X : ℝ) : ℝ := -1 / X ^ 3 - ∑ j ∈ univ.erase i, (w j / (1 + X * w j)) ^ 3

lemma term (t A τ : ℝ) (hA : A ≠ 0) (h : 1 - τ * (t / A) ≠ 0) :
    t / (A - τ * t) = t / A + τ * (t / A) ^ 2 + τ ^ 2 * ((t / A) ^ 3 / (1 - τ * (t / A))) := by
  obtain ⟨p, rfl⟩ : ∃ p, t = p * A := ⟨t / A, by field_simp⟩
  rw [mul_div_cancel_right₀ _ hA] at *
  rw [show A - τ * (p * A) = (1 - τ * p) * A by ring, mul_div_mul_right _ _ hA]
  generalize hq : 1 - τ * p = q at *
  have : τ * p = 1 - q := by linarith
  field_simp
  linear_combination p * (1 + τ * p) * hq

/-- Taylor expansion to second order when the zero `i` moves by `ε` and the point by `ε (c + d ε)`. -/
lemma expand (w : ι → ℝ) (i : ι) (X c d : ℝ) (hX : X ≠ 0) (hD : ∀ j, 1 + X * w j ≠ 0) :
    ∃ R : ℝ → ℝ, ContinuousAt R 0 ∧
      R 0 = c ^ 2 * T₀ w i X + c * w i / (1 + X * w i) ^ 2 + (1 - c * w i ^ 2) * (c * w i + X) / (1 + X * w i) ^ 3
        - d * (S₀ w i X + w i ^ 2 / (1 + X * w i) ^ 2) ∧
      ∀ᶠ ε in 𝓝 (0:ℝ), F (Function.update w i (w i - ε)) (X - ε * (c + d * ε)) = F w X
        + ε * (1 / (1 + X * w i) ^ 2 - c * (S₀ w i X + w i ^ 2 / (1 + X * w i) ^ 2)) + ε ^ 2 * R ε := by
  have hDi := hD i
  set D := 1 + X * w i with hDdef
  set u := w i with hu
  refine ⟨fun ε => (c + d * ε) ^ 2 * (-((1 / X) ^ 3 / (1 - ε * (c + d * ε) * (1 / X)))
      - ∑ j ∈ univ.erase i, (w j / (1 + X * w j)) ^ 3 / (1 - ε * (c + d * ε) * (w j / (1 + X * w j))))
      + ((c + d * ε) * u / (D * (1 + (X - ε * (c + d * ε)) * (u - ε)))
        + (1 - (c + d * ε) * u ^ 2) * ((c + d * ε) * u + X - (c + d * ε) * ε) / (D ^ 2 * (1 + (X - ε * (c + d * ε)) * (u - ε))))
      - d * (S₀ w i X + u ^ 2 / D ^ 2), ?_, ?_, ?_⟩
  · have hD0 : 1 + (X - 0 * (c + d * 0)) * (u - 0) ≠ 0 := by simpa using hDi
    refine ContinuousAt.sub (ContinuousAt.add (ContinuousAt.mul (by fun_prop) (ContinuousAt.sub ?_ ?_)) (ContinuousAt.add ?_ ?_)) (by fun_prop)
    · exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)).neg
    · refine tendsto_finsetSum _ fun j _ => ?_
      exact ContinuousAt.div (f := fun _ => (w j / (1 + X * w j)) ^ 3)
        (g := fun ε => 1 - ε * (c + d * ε) * (w j / (1 + X * w j))) (by fun_prop) (by fun_prop) (by simp)
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero hDi hD0)
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero (pow_ne_zero 2 hDi) hD0)
  · simp only [mul_zero, add_zero, zero_mul, sub_zero, div_one]
    rw [← hDdef]; unfold T₀
    congr 1
    have : X ^ 3 ≠ 0 := pow_ne_zero 3 hX
    field_simp
    ring
  · have e1 : ∀ᶠ ε in 𝓝 (0:ℝ), 1 - ε * (c + d * ε) * (1 / X) ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by simp)
    have e2 : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ j, 1 - ε * (c + d * ε) * (w j / (1 + X * w j)) ≠ 0 :=
      eventually_all.2 fun j => ContinuousAt.eventually_ne (by fun_prop) (by simp)
    have e3 : ∀ᶠ ε in 𝓝 (0:ℝ), 1 + (X - ε * (c + d * ε)) * (u - ε) ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by simpa using hDi)
    filter_upwards [e1, e2, e3] with ε h1 h2 h3
    unfold F
    rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ (fun j => w j / (1 + X * w j)) (mem_univ i)]
    simp only [Function.update_self]
    have s1 : ∑ j ∈ univ.erase i, Function.update w i (u - ε) j / (1 + (X - ε * (c + d * ε)) * Function.update w i (u - ε) j)
        = ∑ j ∈ univ.erase i, w j / (1 + X * w j) + ε * (c + d * ε) * ∑ j ∈ univ.erase i, (w j / (1 + X * w j)) ^ 2
          + (ε * (c + d * ε)) ^ 2 * ∑ j ∈ univ.erase i, (w j / (1 + X * w j)) ^ 3 / (1 - ε * (c + d * ε) * (w j / (1 + X * w j))) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (ne_of_mem_erase hj), ← term (w j) (1 + X * w j) (ε * (c + d * ε)) (hD j) (h2 j)]
      congr 1; ring
    have s2 : -1 / (X - ε * (c + d * ε)) = -(1 / X + ε * (c + d * ε) * (1 / X) ^ 2
        + (ε * (c + d * ε)) ^ 2 * ((1 / X) ^ 3 / (1 - ε * (c + d * ε) * (1 / X)))) := by
      rw [← term 1 X (ε * (c + d * ε)) hX h1, mul_one, neg_div]
    have s3 : (u - ε) / (1 + (X - ε * (c + d * ε)) * (u - ε)) = u / D - ε * ((1 - (c + d * ε) * u ^ 2) / D ^ 2)
        - ε ^ 2 * ((c + d * ε) * u / (D * (1 + (X - ε * (c + d * ε)) * (u - ε)))
        + (1 - (c + d * ε) * u ^ 2) * ((c + d * ε) * u + X - (c + d * ε) * ε) / (D ^ 2 * (1 + (X - ε * (c + d * ε)) * (u - ε)))) := by
      set E := 1 + (X - ε * (c + d * ε)) * (u - ε) with hE
      have hEe : E = D - ε * ((c + d * ε) * u + X - (c + d * ε) * ε) := by rw [hE, hDdef]; ring
      have hXu : X * u = D - 1 := by rw [hDdef]; ring
      field_simp
      rw [hEe]
      linear_combination (-(D * ε)) * hXu
    rw [s1, s2, s3]
    unfold S₀
    rw [← hu, ← hDdef]
    generalize ∑ j ∈ univ.erase i, (w j / (1 + X * w j)) ^ 2 = A2
    generalize ∑ j ∈ univ.erase i, (w j / (1 + X * w j)) = A1
    generalize ∑ j ∈ univ.erase i, (w j / (1 + X * w j)) ^ 3 / (1 - ε * (c + d * ε) * (w j / (1 + X * w j))) = A3
    ring

/-- The sum of the squares `1/(b - a)^2`. -/
noncomputable def Q (w : ι → ℝ) (X : ℝ) : ℝ := 1 / X ^ 2 + ∑ j, (w j / (1 + X * w j)) ^ 2

lemma Q_eq (w : ι → ℝ) (i : ι) (X : ℝ) : S₀ w i X + w i ^ 2 / (1 + X * w i) ^ 2 = Q w X := by
  unfold S₀ Q; rw [← sum_erase_add univ _ (mem_univ i), div_pow]; ring

lemma Q_neg (w : ι → ℝ) (X : ℝ) : Q (-w) (-X) = Q w X := by
  unfold Q; congr 1
  · rw [neg_sq]
  · refine sum_congr rfl fun j _ => ?_
    simp only [Pi.neg_apply]; rw [show 1 + -X * -w j = 1 + X * w j by ring, neg_div, neg_sq]

lemma evlt {f : ℝ → ℝ} {a : ℝ} (h : a < f 0) (hf : ContinuousAt f 0) : ∀ᶠ ε in 𝓝 (0:ℝ), a < f ε :=
  Tendsto.eventually_const_lt h hf

lemma ev_pos {α : ℝ} {R : ℝ → ℝ} (hR : ContinuousAt R 0) (h : 0 < α ∨ (α = 0 ∧ 0 < R 0)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε * α + ε ^ 2 * R ε := by
  rcases h with h | ⟨h0, h⟩
  · have : ∀ᶠ ε in 𝓝 (0:ℝ), 0 < α + ε * R ε :=
      evlt (f := fun ε => α + ε * R ε) (by simpa using h) (by fun_prop)
    filter_upwards [this.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε h1 h2
    have := mul_pos (Set.mem_Ioi.1 h2) h1; linarith
  · have : ∀ᶠ ε in 𝓝 (0:ℝ), 0 < R ε := evlt h hR
    filter_upwards [this.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε h1 h2
    have := mul_pos (pow_pos (Set.mem_Ioi.1 h2) 2) h1; rw [h0]; linarith

/-- The zero `i` is low: `r` does not increase to first order when `w i` decreases. -/
def Low (w : ι → ℝ) (x y : ℝ) (i : ι) : Prop := (1 + x * w i) ^ 2 * Q w x ≤ (1 - y * w i) ^ 2 * Q w (-y)

lemma S₀_ge (w : ι → ℝ) (i : ι) (X : ℝ) : 1 / X ^ 2 ≤ S₀ w i X := by
  unfold S₀; have : 0 ≤ ∑ j ∈ univ.erase i, (w j / (1 + X * w j)) ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  linarith

lemma T₀_ge {w : ι → ℝ} (i : ι) {x : ℝ} (hx : 0 < x) (h1 : ∀ i, 0 < 1 + x * w i) : -(S₀ w i x / x) ≤ T₀ w i x := by
  unfold S₀ T₀
  have : ∑ j ∈ univ.erase i, (w j / (1 + x * w j)) ^ 3 ≤ (∑ j ∈ univ.erase i, (w j / (1 + x * w j)) ^ 2) / x := by
    rw [sum_div]; refine sum_le_sum fun j _ => ?_
    have : w j / (1 + x * w j) ≤ 1 / x := by rw [div_le_div_iff₀ (h1 j) hx]; linarith
    calc (w j / (1 + x * w j)) ^ 3 = (w j / (1 + x * w j)) ^ 2 * (w j / (1 + x * w j)) := by ring
      _ ≤ (w j / (1 + x * w j)) ^ 2 * (1 / x) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = _ := by ring
  have e : 1 / x ^ 2 / x = 1 / x ^ 3 := by field_simp
  rw [add_div, e, neg_div]; linarith

lemma T₀_lt {w : ι → ℝ} (i : ι) {y : ℝ} (hy : 0 < y) (h2 : ∀ i, 0 < 1 - y * w i) (hex : ∃ j, j ≠ i ∧ w j ≠ 0) :
    T₀ w i (-y) < S₀ w i (-y) / y := by
  unfold S₀ T₀
  have hp : ∀ j, 0 < 1 + -y * w j := fun j => by have := h2 j; linarith
  have : ∑ j ∈ univ.erase i, -(w j / (1 + -y * w j)) ^ 3 < ∑ j ∈ univ.erase i, (w j / (1 + -y * w j)) ^ 2 / y := by
    have lt : ∀ j, -(w j / (1 + -y * w j)) < 1 / y := by
      intro j; rw [← neg_div, div_lt_div_iff₀ (hp j) hy]; linarith
    have e : ∀ j, (w j / (1 + -y * w j)) ^ 2 / y - -(w j / (1 + -y * w j)) ^ 3
        = (w j / (1 + -y * w j)) ^ 2 * (1 / y - -(w j / (1 + -y * w j))) := fun j => by ring
    refine sum_lt_sum (fun j _ => ?_) ?_
    · have := mul_nonneg (sq_nonneg (w j / (1 + -y * w j))) (sub_nonneg.2 (lt j).le)
      rw [← e] at this; linarith
    · obtain ⟨j, hj, hj0⟩ := hex
      refine ⟨j, mem_erase.2 ⟨hj, mem_univ _⟩, ?_⟩
      have := mul_pos (pow_pos (abs_pos.2 (div_ne_zero hj0 (hp j).ne')) 2) (sub_pos.2 (lt j))
      rw [sq_abs, ← e] at this; linarith
  rw [sum_neg_distrib, ← sum_div] at this
  have e : 1 / (-y) ^ 2 / y = -1 / (-y) ^ 3 := by rw [neg_pow y 3]; field_simp
  rw [add_div, e]; linarith

/-- At a critical zero there is another zero that is not at infinity. -/
lemma other_zero {k : ℝ} {w : ι → ℝ} {x y : ℝ} (hE : Exact k w x y) (i : ι)
    (hcr : (1 + x * w i) ^ 2 * Q w x = (1 - y * w i) ^ 2 * Q w (-y)) : ∃ j, j ≠ i ∧ w j ≠ 0 := by
  by_contra hno; push Not at hno
  obtain ⟨hx, hy, h1, h2, h3, h4⟩ := hE
  have hD := h1 i; have hD' := h2 i
  have z1 : ∀ X, ∑ j ∈ univ.erase i, w j / (1 + X * w j) = 0 := fun X =>
    sum_eq_zero fun j hj => by rw [hno j (ne_of_mem_erase hj), zero_div]
  have z2 : ∀ X, S₀ w i X = 1 / X ^ 2 := fun X => by
    unfold S₀; rw [sum_eq_zero, add_zero]
    intro j hj; rw [hno j (ne_of_mem_erase hj), zero_div]; ring
  rw [← Q_eq w i, ← Q_eq w i, z2, z2, show 1 + -y * w i = 1 - y * w i by ring] at hcr
  have h5 : F w x = F w (-y) := by rw [h3, h4]
  unfold F at h5
  rw [← sum_erase_add univ _ (mem_univ i), ← sum_erase_add univ (fun j => w j / (1 + -y * w j)) (mem_univ i), z1, z1,
    show 1 + -y * w i = 1 - y * w i by ring] at h5
  generalize w i = ω at *
  have a1 : (y * (1 + x * ω)) ^ 2 = (x * (1 - y * ω)) ^ 2 := by
    rw [mul_add, mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 hD.ne'), mul_div_cancel₀ _ (pow_ne_zero 2 hD'.ne'), neg_sq] at hcr
    have := add_right_cancel hcr
    field_simp at this; linarith
  have a2 : y * (1 + x * ω) = x * (1 - y * ω) := by
    rwa [sq_eq_sq₀ (by positivity) (by positivity)] at a1
  have a3 : (1 + x * ω) * (1 - y * ω) = x * y * ω ^ 2 := by
    have hr : x + y ≠ 0 := by positivity
    have e1 : (x + y) / (x * y) = (x + y) * ω ^ 2 / ((1 + x * ω) * (1 - y * ω)) := by
      have l1 : (x + y) / (x * y) = 1 / x + 1 / y := by field_simp; ring
      have l2 : (x + y) * ω ^ 2 / ((1 + x * ω) * (1 - y * ω)) = ω / (1 - y * ω) - ω / (1 + x * ω) := by
        rw [div_sub_div _ _ hD'.ne' hD.ne', mul_comm (1 + x * ω) (1 - y * ω)]; congr 1; ring
      rw [l1, l2]; rw [neg_div, neg_div, div_neg] at h5; linarith
    rw [div_eq_div_iff (by positivity) (by positivity)] at e1
    have := mul_left_cancel₀ hr (show (x + y) * ((1 + x * ω) * (1 - y * ω)) = (x + y) * (x * y * ω ^ 2) by linarith)
    exact this
  nlinarith [mul_pos hx hy]

/-- A low zero whose `w i` can be decreased is impossible at a closest pair. -/
lemma move_down {k : ℝ} {w : ι → ℝ} {x y : ℝ} (hE : Exact k w x y) (i : ι) (hL : Low w x y i)
    (hfeas : ∀ᶠ ε in 𝓝[>] (0:ℝ), Good (Function.update w i (w i - ε))) :
    ∃ (w' : ι → ℝ) (x' y' : ℝ), Good w' ∧ Exact k w' x' y' ∧ x' + y' < x + y := by
  obtain ⟨hx, hy, h1, h2, h3, h4⟩ := id hE
  have hD := h1 i; have hD' := h2 i
  have h2' : ∀ j, 1 + -y * w j ≠ 0 := fun j => by have := h2 j; rw [show 1 + -y * w j = 1 - y * w j by ring]; exact this.ne'
  have hS : 0 < Q w x := by
    rw [← Q_eq w i]; have := S₀_ge w i x; have : 0 < 1 / x ^ 2 := by positivity
    have : 0 ≤ w i ^ 2 / (1 + x * w i) ^ 2 := by positivity
    linarith
  have hS' : 0 < Q w (-y) := by
    rw [← Q_eq w i]; have := S₀_ge w i (-y); have : 0 < 1 / (-y) ^ 2 := by rw [neg_sq]; positivity
    have : 0 ≤ w i ^ 2 / (1 + -y * w i) ^ 2 := by positivity
    linarith
  -- choice of the speed c and the acceleration d
  have main : ∃ c d : ℝ, (∀ᶠ ε in 𝓝[>] (0:ℝ), k < F (Function.update w i (w i - ε)) (x - ε * (c + d * ε))) ∧
      (∀ᶠ ε in 𝓝[>] (0:ℝ), F (Function.update w i (w i - ε)) (-y - ε * (c + d * ε)) < k) := by
    have fin : ∀ c d : ℝ, (∃ B B' : ℝ,
        B = c ^ 2 * T₀ w i x + c * w i / (1 + x * w i) ^ 2 + (1 - c * w i ^ 2) * (c * w i + x) / (1 + x * w i) ^ 3 ∧
        B' = c ^ 2 * T₀ w i (-y) + c * w i / (1 + -y * w i) ^ 2 + (1 - c * w i ^ 2) * (c * w i + -y) / (1 + -y * w i) ^ 3 ∧
        (0 < 1 / (1 + x * w i) ^ 2 - c * Q w x ∨ (1 / (1 + x * w i) ^ 2 - c * Q w x = 0 ∧ 0 < B - d * Q w x)) ∧
        (0 < -(1 / (1 + -y * w i) ^ 2 - c * Q w (-y)) ∨
          (-(1 / (1 + -y * w i) ^ 2 - c * Q w (-y)) = 0 ∧ 0 < -(B' - d * Q w (-y))))) →
        (∀ᶠ ε in 𝓝[>] (0:ℝ), k < F (Function.update w i (w i - ε)) (x - ε * (c + d * ε))) ∧
        (∀ᶠ ε in 𝓝[>] (0:ℝ), F (Function.update w i (w i - ε)) (-y - ε * (c + d * ε)) < k) := by
      rintro c d ⟨B, B', rfl, rfl, hB, hB'⟩
      obtain ⟨R, r1, r2, r3⟩ := expand w i x c d hx.ne' fun j => (h1 j).ne'
      obtain ⟨R', r1', r2', r3'⟩ := expand w i (-y) c d (neg_ne_zero.2 hy.ne') h2'
      rw [Q_eq] at r2 r2'
      simp only [Q_eq] at r3 r3'
      rw [← r2] at hB; rw [← r2'] at hB'
      constructor
      · filter_upwards [ev_pos r1 hB, r3.filter_mono nhdsWithin_le_nhds] with ε a1 a2
        rw [a2, h3]; linarith
      · filter_upwards [ev_pos (R := fun ε => -R' ε) r1'.neg hB', r3'.filter_mono nhdsWithin_le_nhds] with ε a1 a2
        rw [a2, h4]; linarith
    have hyD : 1 + -y * w i = 1 - y * w i := by ring
    unfold Low at hL
    rcases hL.lt_or_eq with hlt | heq
    · -- strict case
      have hlt' : 1 / (1 - y * w i) ^ 2 / Q w (-y) < 1 / (1 + x * w i) ^ 2 / Q w x := by
        rw [div_div, div_div]; exact one_div_lt_one_div_of_lt (by positivity) hlt
      obtain ⟨c, c1, c2⟩ := exists_between hlt'
      refine ⟨c, 0, fin c 0 ⟨_, _, rfl, rfl, Or.inl ?_, Or.inl ?_⟩⟩
      · rw [lt_div_iff₀ hS] at c2; linarith
      · rw [div_lt_iff₀ hS'] at c1; rw [hyD]; linarith
    · -- critical case
      set c := 1 / (1 + x * w i) ^ 2 / Q w x with hc
      have c1 : c * Q w x = 1 / (1 + x * w i) ^ 2 := by rw [hc]; field_simp
      have c2 : c * Q w (-y) = 1 / (1 - y * w i) ^ 2 := by
        rw [hc, div_div, heq]; field_simp
      have hT := T₀_ge i hx h1
      have hT' := T₀_lt i hy h2 (other_zero hE i heq)
      have hs := S₀_ge w i x
      have hs' := S₀_ge w i (-y); rw [neg_sq] at hs'
      have key := key_ineq (c := c) hx hy hD hD' hs hs' hT hT' (by rw [Q_eq, c1])
        (by rw [← hyD, Q_eq, c2, hyD])
      rw [Q_eq, ← hyD, Q_eq] at key
      obtain ⟨d, d1, d2⟩ := exists_between key
      refine ⟨c, d, fin c d ⟨_, _, rfl, rfl, Or.inr ⟨by linarith, ?_⟩, Or.inr ⟨by rw [hyD]; linarith, ?_⟩⟩⟩
      · rw [lt_div_iff₀ hS] at d2; linarith
      · rw [div_lt_iff₀ hS'] at d1
        rw [← sub_eq_add_neg (c * w i) y]; linarith
  obtain ⟨c, d, m1, m2⟩ := main
  have p1 : ∀ᶠ ε in 𝓝 (0:ℝ), 0 < x - ε * (c + d * ε) :=
    evlt (f := fun ε => x - ε * (c + d * ε)) (by simpa using hx) (by fun_prop)
  have p2 : ∀ᶠ ε in 𝓝 (0:ℝ), 0 < y + ε * (c + d * ε) :=
    evlt (f := fun ε => y + ε * (c + d * ε)) (by simpa using hy) (by fun_prop)
  have cu : ∀ j, ContinuousAt (fun ε : ℝ => Function.update w i (w i - ε) j) 0 := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne hj]; fun_prop
  have u0 : ∀ j, Function.update w i (w i - 0) j = w j := by intro j; simp
  have p3 : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ j, 0 < 1 + (x - ε * (c + d * ε)) * Function.update w i (w i - ε) j :=
    eventually_all.2 fun j => evlt
      (f := fun ε => 1 + (x - ε * (c + d * ε)) * Function.update w i (w i - ε) j)
      (by rw [u0]; simpa using h1 j) (continuousAt_const.add (ContinuousAt.mul (by fun_prop) (cu j)))
  have p4 : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ j, 0 < 1 - (y + ε * (c + d * ε)) * Function.update w i (w i - ε) j :=
    eventually_all.2 fun j => evlt
      (f := fun ε => 1 - (y + ε * (c + d * ε)) * Function.update w i (w i - ε) j)
      (by rw [u0]; simpa using h2 j) (continuousAt_const.sub (ContinuousAt.mul (by fun_prop) (cu j)))
  obtain ⟨ε, q1, q2, q3, q4, q5, q6, q7⟩ := (m1.and (m2.and (hfeas.and ((p1.filter_mono nhdsWithin_le_nhds).and
    ((p2.filter_mono nhdsWithin_le_nhds).and ((p3.filter_mono nhdsWithin_le_nhds).and
      (p4.filter_mono nhdsWithin_le_nhds))))))).exists
  obtain ⟨x', y', g1, g2, g3⟩ := relax q3 q4 q5 q6 q7 q1.le
    (by rw [show -(y + ε * (c + d * ε)) = -y - ε * (c + d * ε) by ring]; exact q2.le)
  exact ⟨_, x', y', q3, g1, by linarith [g3 q1]⟩

/-! ### At a closest pair all gaps are 1 -/

/-- `w i` can be decreased a little unless `a i = -1` or the next zero towards the centre is at distance exactly 1. -/
lemma feasible {w : ι → ℝ} (hw : Good w) (i : ι) (h1 : w i ≠ -1) (h2 : ∀ j, w j < w i → w i - w j ≠ w i * w j) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Good (Function.update w i (w i - ε)) := by
  have hi := abs_le.1 (hw.1 i)
  have hlt : -1 < w i := lt_of_le_of_ne hi.1 (Ne.symm h1)
  have e1 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < w i + 1 :=
    (Iio_mem_nhds (by linarith : (0:ℝ) < w i + 1) |> fun h => mem_nhdsWithin_of_mem_nhds h)
  have e2 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ j, j ≠ i → |(w i - ε) * w j| ≤ |w i - ε - w j| := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = i
    · exact Eventually.of_forall fun ε h => absurd hj h
    have hg := hw.2 i j (Ne.symm hj)
    have hjb := abs_le.1 (hw.1 j)
    rcases le_or_gt (w i) (w j) with hle | hgt
    · filter_upwards [self_mem_nhdsWithin] with ε hε _
      have hε : 0 < ε := hε
      rw [abs_of_nonpos (by linarith : w i - w j ≤ 0)] at hg
      rw [abs_of_nonpos (by linarith : w i - ε - w j ≤ 0)]
      have := abs_le.1 hg
      rw [abs_le]; constructor <;> nlinarith
    · have hs : |w i * w j| < |w i - w j| ∨ w i * w j = - (w i - w j) := by
        rcases hg.lt_or_eq with h | h
        · exact Or.inl h
        · right
          rcases abs_eq_abs.1 h with h | h
          · exact absurd h.symm (h2 j hgt)
          · exact h
      rcases hs with hs | hs
      · have : ∀ᶠ ε in 𝓝 (0:ℝ), 0 < |w i - ε - w j| - |(w i - ε) * w j| :=
          evlt (f := fun ε => |w i - ε - w j| - |(w i - ε) * w j|) (by simpa using hs) (by fun_prop)
        filter_upwards [this.filter_mono nhdsWithin_le_nhds] with ε h _
        linarith
      · exfalso
        -- w i (1 + w j) = w j is impossible for w j < w i
        rcases le_or_gt 0 (w i) with h | h
        · nlinarith [mul_nonneg h (by linarith [hjb.1] : 0 ≤ 1 + w j)]
        · nlinarith [mul_pos_of_neg_of_neg h (lt_trans hgt h)]
  filter_upwards [e1, e2, self_mem_nhdsWithin] with ε a1 a2 a3
  have a3 : 0 < ε := a3
  constructor
  · intro j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, abs_le]; constructor <;> linarith
    · rw [Function.update_of_ne hj]; exact hw.1 j
  · intro a b hab
    rcases eq_or_ne a i with rfl | ha
    · rw [Function.update_self, Function.update_of_ne hab.symm]; exact a2 b hab.symm
    · rcases eq_or_ne b i with rfl | hb
      · rw [Function.update_self, Function.update_of_ne ha, mul_comm, abs_sub_comm]; exact a2 a ha
      · rw [Function.update_of_ne ha, Function.update_of_ne hb]; exact hw.2 a b hab

/-- `(w, x, y)` is a closest pair. -/
def IsMin (k : ℝ) (w : ι → ℝ) (x y : ℝ) : Prop :=
  Good w ∧ Exact k w x y ∧ ∀ (w' : ι → ℝ) (x' y' : ℝ), Good w' → Exact k w' x' y' → x + y ≤ x' + y'

lemma IsMin.neg {k : ℝ} {w : ι → ℝ} {x y : ℝ} (h : IsMin k w x y) : IsMin (-k) (-w) y x := by
  refine ⟨h.1.neg, h.2.1.neg, fun w' x' y' hw' hE' => ?_⟩
  have := h.2.2 (-w') y' x' hw'.neg (by have := hE'.neg; rwa [neg_neg] at this)
  linarith

lemma low_struct {k : ℝ} {w : ι → ℝ} {x y : ℝ} (h : IsMin k w x y) :
    ∀ i, Low w x y i → ∃ m : ℕ, w i = -1 / (m + 1) ∧ (m = 0 ∨ ∃ j, w j = -1 / m) := by
  classical
  by_contra hno; push Not at hno
  obtain ⟨hG, hE, hmin⟩ := h
  obtain ⟨hx, hy, h1, h2, -, -⟩ := id hE
  let P : ι → Prop := fun i => Low w x y i ∧ ¬ ∃ m : ℕ, w i = -1 / (m + 1) ∧ (m = 0 ∨ ∃ j, w j = -1 / m)
  obtain ⟨i₀, hi₀⟩ : ∃ i, P i := by
    obtain ⟨i, hi, hb⟩ := hno
    refine ⟨i, hi, ?_⟩
    rintro ⟨m, a, b⟩
    obtain ⟨b1, b2⟩ := hb m a
    rcases b with b | ⟨j, b⟩
    · exact b1 b
    · exact b2 j b
  obtain ⟨i, hi, himin⟩ := exists_min_image (univ.filter P) w ⟨i₀, by simp [hi₀]⟩
  obtain ⟨hiL, hib⟩ := (mem_filter.1 hi).2
  have hblock : w i = -1 ∨ ∃ j, w j < w i ∧ w i - w j = w i * w j := by
    by_contra hc; push Not at hc
    obtain ⟨w', x', y', g1, g2, g3⟩ := move_down hE i hiL (feasible hG i hc.1 hc.2)
    linarith [hmin w' x' y' g1 g2]
  rcases hblock with hb | ⟨j, hj1, hj2⟩
  · exact hib ⟨0, by rw [hb]; norm_num, Or.inl rfl⟩
  · have hjL : Low w x y j := by
      unfold Low at hiL ⊢
      have q1 : 0 ≤ Q w x := by unfold Q; positivity
      have q2 : 0 ≤ Q w (-y) := by unfold Q; positivity
      refine le_trans (mul_le_mul_of_nonneg_right ?_ q1) (le_trans hiL (mul_le_mul_of_nonneg_right ?_ q2))
      · exact pow_le_pow_left₀ (h1 j).le (by nlinarith) 2
      · exact pow_le_pow_left₀ (h2 i).le (by nlinarith) 2
    have hjP : ¬ P j := fun hP => by
      have := himin j (by simp [hP]); linarith
    have : ∃ m : ℕ, w j = -1 / (m + 1) ∧ (m = 0 ∨ ∃ j', w j' = -1 / m) := by
      by_contra hc; exact hjP ⟨hjL, hc⟩
    obtain ⟨m, hm, -⟩ := this
    refine hib ⟨m + 1, ?_, Or.inr ⟨j, by rw [hm]; push_cast; ring⟩⟩
    rw [hm] at hj2
    have hp : (0:ℝ) < m + 1 := by positivity
    have : w i * (m + 2) = -1 := by field_simp at hj2; linarith
    push_cast; rw [eq_div_iff (by positivity)]; linarith

/-- All zeros are at integers, and the integers have no hole. -/
lemma struct {k : ℝ} {w : ι → ℝ} {x y : ℝ} (h : IsMin k w x y) (i : ι) :
    ∃ z : ℤ, z ≠ 0 ∧ w i = 1 / z ∧ (0 < z → z = 1 ∨ ∃ j, w j = 1 / ((z - 1 : ℤ) : ℝ)) ∧
      (z < 0 → z = -1 ∨ ∃ j, w j = 1 / ((z + 1 : ℤ) : ℝ)) := by
  rcases le_total ((1 + x * w i) ^ 2 * Q w x) ((1 - y * w i) ^ 2 * Q w (-y)) with hL | hL
  · obtain ⟨m, hm, hm'⟩ := low_struct h i hL
    refine ⟨-(m + 1 : ℤ), by omega, ?_, fun h => by omega, fun _ => ?_⟩
    · rw [hm]; push_cast; rw [div_neg, neg_div]
    · rcases hm' with h0 | ⟨j, hj⟩
      · left; omega
      · right; refine ⟨j, ?_⟩; rw [hj]; push_cast
        rw [show -((m:ℝ) + 1) + 1 = -m by ring, div_neg, neg_div]
  · have hL' : Low (-w) y x i := by
      unfold Low; rw [Q_neg w x]
      have := Q_neg w (-y); rw [neg_neg] at this; rw [this]
      simp only [Pi.neg_apply]
      rw [show 1 + y * -w i = 1 - y * w i by ring, show 1 - x * -w i = 1 + x * w i by ring]; exact hL
    obtain ⟨m, hm, hm'⟩ := low_struct h.neg i hL'
    simp only [Pi.neg_apply] at hm hm'
    refine ⟨(m + 1 : ℤ), by omega, ?_, fun _ => ?_, fun h => by omega⟩
    · push_cast; rw [neg_div] at hm; linarith
    · rcases hm' with h0 | ⟨j, hj⟩
      · left; omega
      · right; refine ⟨j, ?_⟩; push_cast
        rw [show (m:ℝ) + 1 - 1 = m by ring]; rw [neg_div] at hj; linarith

/-- At a closest pair the zeros, together with the zero 0, are `N + 1` consecutive integers. -/
lemma consecutive {k : ℝ} {w : ι → ℝ} {x y : ℝ} (h : IsMin k w x y) :
    ∃ (z : ι → ℤ) (p : ℤ), (∀ i, z i ≠ 0 ∧ w i = 1 / z i) ∧ Function.Injective z ∧
      insert 0 (univ.image z) = (Finset.range (Fintype.card ι + 1)).image (fun t : ℕ => p + (t:ℤ)) := by
  choose z hz0 hzw hzp hzn using struct h
  have hinj : Function.Injective z := by
    intro i j hij
    by_contra hne
    have := h.1.2 i j hne
    have e : w i = w j := by rw [hzw, hzw, hij]
    rw [e, sub_self, abs_zero] at this
    have := abs_nonpos_iff.1 this
    have h0 : w j ≠ 0 := by rw [hzw]; exact one_div_ne_zero (by exact_mod_cast hz0 j)
    exact h0 (by simpa using this)
  have back : ∀ j (t : ℤ), w j = 1 / (t:ℝ) → z j = t := by
    intro j t ht
    rw [hzw, one_div, one_div, inv_inj] at ht; exact_mod_cast ht
  set A : Finset ℤ := insert 0 (univ.image z) with hA
  have h0A : (0:ℤ) ∈ A := mem_insert_self _ _
  have hne : A.Nonempty := ⟨0, h0A⟩
  have cardA : A.card = Fintype.card ι + 1 := by
    rw [hA, card_insert_of_notMem, card_image_of_injective _ hinj, card_univ]
    simp only [mem_image, mem_univ, true_and, not_exists]; exact fun i => hz0 i
  have down : ∀ t : ℤ, 0 < t → t ∈ A → t - 1 ∈ A := by
    intro t ht hmem
    rcases mem_insert.1 hmem with h | h
    · omega
    · obtain ⟨i, -, rfl⟩ := mem_image.1 h
      rcases hzp i ht with h | ⟨j, hj⟩
      · rw [h]; exact h0A
      · rw [← back j _ hj]; exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  have up : ∀ t : ℤ, t < 0 → t ∈ A → t + 1 ∈ A := by
    intro t ht hmem
    rcases mem_insert.1 hmem with h | h
    · omega
    · obtain ⟨i, -, rfl⟩ := mem_image.1 h
      rcases hzn i ht with h | ⟨j, hj⟩
      · rw [h]; exact h0A
      · rw [← back j _ hj]; exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  have down' : ∀ (s : ℕ) (t : ℤ), t ∈ A → (s:ℤ) ≤ t → t - s ∈ A := by
    intro s; induction s with
    | zero => intro t ht _; simpa using ht
    | succ s ih =>
      intro t ht hs; push_cast at hs ⊢
      have := down (t - s) (by omega) (ih t ht (by omega))
      rwa [show t - (s + 1 : ℤ) = t - s - 1 by ring]
  have up' : ∀ (s : ℕ) (t : ℤ), t ∈ A → t + s ≤ 0 → t + s ∈ A := by
    intro s; induction s with
    | zero => intro t ht _; simpa using ht
    | succ s ih =>
      intro t ht hs; push_cast at hs ⊢
      have := up (t + s) (by omega) (ih t ht (by omega))
      rwa [show t + (s + 1 : ℤ) = t + s + 1 by ring]
  set lo := A.min' hne
  set hi := A.max' hne
  have hlo : lo ≤ 0 := A.min'_le 0 h0A
  have hhi : 0 ≤ hi := A.le_max' 0 h0A
  have hIcc : A = Finset.Icc lo hi := by
    ext t; rw [mem_Icc]
    refine ⟨fun ht => ⟨A.min'_le t ht, A.le_max' t ht⟩, fun ⟨a, b⟩ => ?_⟩
    rcases le_total t 0 with h | h
    · have := up' (t - lo).toNat lo (A.min'_mem hne) (by omega)
      rwa [show lo + ((t - lo).toNat : ℤ) = t by omega] at this
    · have := down' (hi - t).toNat hi (A.max'_mem hne) (by omega)
      rwa [show hi - ((hi - t).toNat : ℤ) = t by omega] at this
  have hcard : hi - lo = Fintype.card ι := by
    have := cardA; rw [hIcc, Int.card_Icc] at this; omega
  refine ⟨z, lo, fun i => ⟨hz0 i, hzw i⟩, hinj, ?_⟩
  rw [← hA, hIcc]; ext t; simp only [mem_Icc, mem_image, Finset.mem_range]
  constructor
  · rintro ⟨a, b⟩; exact ⟨(t - lo).toNat, by omega, by omega⟩
  · rintro ⟨s, a, rfl⟩; omega

/-- The value of `F` at a closest pair is a sum over consecutive integers. -/
lemma F_consecutive {w : ι → ℝ} (z : ι → ℤ) (p : ℤ) (hz : ∀ i, z i ≠ 0 ∧ w i = 1 / z i) (hinj : Function.Injective z)
    (hA : insert 0 (univ.image z) = (Finset.range (Fintype.card ι + 1)).image (fun t : ℕ => p + (t:ℤ)))
    (X : ℝ) (hX : ∀ i, 1 + X * w i ≠ 0) :
    F w X = ∑ t ∈ Finset.range (Fintype.card ι + 1), 1 / ((-X - p) - t) := by
  have h1 : ∑ t ∈ Finset.range (Fintype.card ι + 1), 1 / ((-X - p) - (t:ℝ))
      = ∑ a ∈ (Finset.range (Fintype.card ι + 1)).image (fun t : ℕ => p + (t:ℤ)), 1 / (-X - (a:ℝ)) := by
    rw [sum_image (by intro a _ b _ h; simpa using h)]
    refine sum_congr rfl fun t _ => ?_
    push_cast; congr 1; ring
  rw [h1, ← hA, sum_insert (by simp only [mem_image, mem_univ, true_and, not_exists]; exact fun i => (hz i).1),
    sum_image (by intro a _ b _ h; exact hinj h)]
  unfold F
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · push_cast; rw [sub_zero, div_neg, neg_div]
  · refine sum_congr rfl fun i _ => ?_
    have hz0 : (z i : ℝ) ≠ 0 := by exact_mod_cast (hz i).1
    have := hX i
    rw [(hz i).2] at this ⊢
    have h2 : 1 + X * (1 / (z i:ℝ)) = (X + z i) / z i := by field_simp; ring
    rw [h2] at this ⊢
    have h3 : X + z i ≠ 0 := fun h => this (by rw [h, zero_div])
    have h4 : -X - (z i:ℝ) ≠ 0 := by intro h; apply h3; linarith
    rw [show -X - (z i:ℝ) = -(X + z i) by ring, div_neg]; field_simp

/-! ### Back to polynomials -/

open Polynomial in
/-- The monic polynomial with the zeros `a i`. -/
noncomputable def poly {n : ℕ} (a : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (a i))

/-- The zeros of `f' - kf` are the solutions of `∑ 1/(b - a i) = k`. -/
lemma root_iff {n : ℕ} {a : Fin n → ℝ} (ha : Function.Injective a) (k b : ℝ) :
    (Polynomial.derivative (poly a) - Polynomial.C k * poly a).eval b = 0 ↔ (∀ i, b ≠ a i) ∧ ∑ i, 1 / (b - a i) = k := by
  have hder : (Polynomial.derivative (poly a)).eval b = ∑ i, ∏ j ∈ univ.erase i, (b - a j) := by
    unfold poly; rw [Polynomial.derivative_prod_finset]
    simp [Polynomial.eval_finsetSum, Polynomial.eval_prod]
  have hev : (poly a).eval b = ∏ i, (b - a i) := by unfold poly; simp [Polynomial.eval_prod]
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hder, hev]
  by_cases hb : ∀ i, b ≠ a i
  · have hne : ∀ i, b - a i ≠ 0 := fun i => sub_ne_zero.2 (hb i)
    have hP : ∏ i, (b - a i) ≠ 0 := prod_ne_zero_iff.2 fun i _ => hne i
    have : ∑ i, ∏ j ∈ univ.erase i, (b - a j) = (∑ i, 1 / (b - a i)) * ∏ i, (b - a i) := by
      rw [sum_mul]; refine sum_congr rfl fun i _ => ?_
      rw [← mul_prod_erase univ (fun j => b - a j) (mem_univ i), ← mul_assoc, one_div, inv_mul_cancel₀ (hne i), one_mul]
    rw [this, ← sub_mul, mul_eq_zero, or_iff_left hP, sub_eq_zero]
    exact ⟨fun h => ⟨hb, h⟩, fun h => h.2⟩
  · refine ⟨fun h => absurd ?_ hb, fun h => absurd h.1 hb⟩
    push Not at hb
    obtain ⟨i, rfl⟩ := hb
    exfalso
    rw [prod_eq_zero (mem_univ i) (sub_self _), mul_zero, sub_zero, sum_eq_single i] at h
    · rw [prod_eq_zero_iff] at h
      obtain ⟨j, hj, h⟩ := h
      exact (ne_of_mem_erase hj) (ha (sub_eq_zero.1 h)).symm
    · intro j _ hj; exact prod_eq_zero (mem_erase.2 ⟨hj.symm, mem_univ i⟩) (sub_self _)
    · intro h; exact absurd (mem_univ i) h

/-- Two zeros next to a common zero `0`: consecutive integers do at least as well, and strictly better if the zeros are not consecutive integers. -/
lemma compare {w : ι → ℝ} (hw : Good w) {k x y : ℝ} (hE : Exact k w x y) :
    ∃ c c' : ℝ, c < c' ∧ c' - c ≤ x + y ∧
      (∀ t ∈ Finset.range (Fintype.card ι + 1), c - t ≠ 0 ∧ c' - t ≠ 0) ∧
      ∑ t ∈ Finset.range (Fintype.card ι + 1), 1 / (c - t) = k ∧
      ∑ t ∈ Finset.range (Fintype.card ι + 1), 1 / (c' - t) = k ∧
      (c' - c < x + y ∨ ∃ (z : ι → ℤ) (p : ℤ), (∀ i, z i ≠ 0 ∧ w i = 1 / z i) ∧ Function.Injective z ∧
        insert 0 (univ.image z) = (Finset.range (Fintype.card ι + 1)).image (fun t : ℕ => p + (t:ℤ))) := by
  obtain ⟨v, x', y', g1, g2, g3⟩ := exists_min hw hE
  obtain ⟨z, p, h1, h2, h3⟩ := consecutive (show IsMin k v x' y' from ⟨g1, g2, g3⟩)
  obtain ⟨hx, hy, e1, e2, e3, e4⟩ := g2
  have e2' : ∀ i, 1 + -y' * v i ≠ 0 := fun i => by have := e2 i; rw [show 1 + -y' * v i = 1 - y' * v i by ring]; exact this.ne'
  have nz : ∀ X : ℝ, X ≠ 0 → (∀ i, 1 + X * v i ≠ 0) → ∀ t ∈ Finset.range (Fintype.card ι + 1), (-X - p) - (t:ℝ) ≠ 0 := by
    intro X hX hXv t ht h0
    have : p + (t:ℤ) ∈ insert 0 (univ.image z) := by rw [h3]; exact mem_image_of_mem _ ht
    rcases mem_insert.1 this with h | h
    · have : (p:ℝ) + t = 0 := by exact_mod_cast h
      apply hX; linarith
    · obtain ⟨i, -, hi⟩ := mem_image.1 h
      have hi' : (z i : ℝ) = p + t := by exact_mod_cast hi
      have hz0 : (z i : ℝ) ≠ 0 := by exact_mod_cast (h1 i).1
      apply hXv i; rw [(h1 i).2]; field_simp; linarith
  refine ⟨-x' - p, -(-y') - p, by linarith, by linarith [g3 w x y hw hE],
    fun t ht => ⟨nz x' hx.ne' (fun i => (e1 i).ne') t ht, nz (-y') (neg_ne_zero.2 hy.ne') e2' t ht⟩, ?_, ?_, ?_⟩
  · rw [← F_consecutive z p h1 h2 h3 x' fun i => (e1 i).ne', e3]
  · rw [← F_consecutive z p h1 h2 h3 (-y') e2', e4]
  · rcases (g3 w x y hw hE).lt_or_eq with h | h
    · left; linarith
    · right; exact consecutive (show IsMin k w x y from ⟨hw, hE, fun w' a b c d => by rw [← h]; exact g3 w' a b c d⟩)

/-- If `f'/f` is negative infinite at the zero `u` from the left, there is a point before it with value at most `k`. -/
lemma before {n : ℕ} (a : Fin n → ℝ) (k : ℝ) {i l : Fin n} (hil : a i < a l) (hno : ∀ j, a j ≤ a i ∨ a l ≤ a j) :
    ∃ c, a i < c ∧ c < a l ∧ ∑ j, 1 / (c - a j) ≤ k := by
  set M := 2 / (a l - a i) with hM
  have hgap : 0 < a l - a i := sub_pos.2 hil
  have hMpos : 0 < M := by positivity
  set e := min ((a l - a i) / 2) (1 / (n * M + |k|)) with he
  have hk := abs_nonneg k
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0)
  have hepos : 0 < e := lt_min (by positivity) (by positivity)
  have he1 : e ≤ (a l - a i) / 2 := min_le_left _ _
  have he2 : n * M + |k| ≤ 1 / e := by
    rw [le_div_iff₀ hepos]
    have := min_le_right ((a l - a i) / 2) (1 / (n * M + |k|)); rw [← he, le_div_iff₀ (by positivity)] at this; linarith
  refine ⟨a l - e, by linarith, by linarith, ?_⟩
  have hb : ∀ j ∈ univ.erase l, 1 / (a l - e - a j) ≤ M := by
    intro j _
    rcases hno j with h | h
    · rw [hM, div_le_div_iff₀ (by linarith) hgap]; linarith
    · exact le_trans (one_div_nonpos.2 (by linarith)) hMpos.le
  have := sum_le_sum hb
  rw [sum_const, nsmul_eq_mul] at this
  have hc : ((univ.erase l).card : ℝ) ≤ n := by exact_mod_cast le_trans (card_le_univ _) (by simp)
  rw [← sum_erase_add univ _ (mem_univ l), show a l - e - a l = -e by ring, div_neg]
  have := mul_le_mul_of_nonneg_right hc hMpos.le
  linarith [neg_abs_le k]

/-- **Equal spacing gives the smallest gap.** Let `f` have the real zeros `a 0 < a 1 < ⋯`, all neighbours at distance
at least `d > 0`, and let `g` have the zeros `0, d, 2d, …` (equally many). For every real `k` and any two zeros `b < b'` of `f' - kf`
there are two zeros `c < c'` of `g' - kg` with `c' - c ≤ b' - b`. The inequality is strict unless the zeros of `f` are equally spaced. -/
theorem main {n : ℕ} (a : Fin n → ℝ) (d : ℝ) (hd : 0 < d) (hgap : ∀ i j, i < j → a i + d ≤ a j) (k b b' : ℝ) (hbb : b < b')
    (hb : (Polynomial.derivative (poly a) - Polynomial.C k * poly a).eval b = 0)
    (hb' : (Polynomial.derivative (poly a) - Polynomial.C k * poly a).eval b' = 0) :
    ∃ c c' : ℝ, c < c' ∧
      (Polynomial.derivative (poly fun i : Fin n => (i:ℝ) * d) - Polynomial.C k * poly fun i : Fin n => (i:ℝ) * d).eval c = 0 ∧
      (Polynomial.derivative (poly fun i : Fin n => (i:ℝ) * d) - Polynomial.C k * poly fun i : Fin n => (i:ℝ) * d).eval c' = 0 ∧
      c' - c ≤ b' - b ∧ (c' - c < b' - b ∨ ∃ s, ∀ i : Fin n, a i = s + i * d) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨b, b', hbb, by simpa [poly] using hb, by simpa [poly] using hb', le_rfl, Or.inr ⟨0, fun i => i.elim0⟩⟩
  have hmono : StrictMono a := fun i j h => by have := hgap i j h; linarith
  have hsep : ∀ i j, i ≠ j → d ≤ |a i - a j| := by
    intro i j h
    rcases lt_or_gt_of_ne h with h | h
    · have := hgap i j h; rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    · have := hgap j i h; exact le_trans (by linarith) (le_abs_self _)
  obtain ⟨hne, hs⟩ := (root_iff hmono.injective k b).1 hb
  obtain ⟨hne', hs'⟩ := (root_iff hmono.injective k b').1 hb'
  -- a zero between b and b'
  obtain ⟨m, hm1, hm2⟩ : ∃ i, b < a i ∧ a i < b' := by
    by_contra hno; push Not at hno
    have hlt : ∀ i ∈ (univ : Finset (Fin n)), 1 / (b' - a i) < 1 / (b - a i) := by
      intro i _
      rcases lt_or_gt_of_ne (hne i) with h | h
      · have := lt_of_le_of_ne (hno i h) (hne' i)
        exact one_div_lt_one_div_of_neg_of_lt (by linarith) (by linarith)
      · exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
    have := sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, mem_univ _⟩ hlt; linarith
  -- the first zero after b
  obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image (univ.filter fun i => b < a i) a ⟨m, by simp [hm1]⟩
  replace hi₀ : b < a i₀ := (mem_filter.1 hi₀).2
  replace hmin : ∀ j, b < a j → a i₀ ≤ a j := fun j hj => hmin j (by simp [hj])
  have hi₀b' : a i₀ < b' := lt_of_le_of_lt (hmin m hm1) hm2
  have hleft : ∀ j, j ≠ i₀ → a j < b ∨ a i₀ < a j := by
    intro j hj
    rcases lt_or_gt_of_ne (hne j) with h | h
    · exact Or.inr (lt_of_le_of_ne (hmin j h) fun h => hj (hmono.injective h.symm))
    · exact Or.inl h
  -- a point c₀ in (a i₀, b'] before the next zero
  obtain ⟨c₀, q1, q2, q3, q4, q5⟩ : ∃ c₀, a i₀ < c₀ ∧ c₀ ≤ b' ∧ (∀ j, a i₀ < a j → c₀ < a j) ∧ ∑ j, 1 / (c₀ - a j) ≤ k ∧
      (c₀ < b' ∨ ∑ j, 1 / (c₀ - a j) = k) := by
    by_cases hex : ∃ j, a i₀ < a j ∧ a j < b'
    · obtain ⟨j₁, hj₁, hj₁'⟩ := hex
      obtain ⟨l, hl, hlmin⟩ := exists_min_image (univ.filter fun i => a i₀ < a i) a ⟨j₁, by simp [hj₁]⟩
      replace hl : a i₀ < a l := (mem_filter.1 hl).2
      replace hlmin : ∀ j, a i₀ < a j → a l ≤ a j := fun j hj => hlmin j (by simp [hj])
      obtain ⟨c, c1, c2, c3⟩ := before a k hl fun j => (le_or_gt (a j) (a i₀)).imp id (hlmin j)
      have := hlmin j₁ hj₁
      exact ⟨c, c1, by linarith, fun j hj => lt_of_lt_of_le c2 (hlmin j hj), c3, Or.inl (by linarith)⟩
    · push Not at hex
      exact ⟨b', hi₀b', le_rfl, fun j hj => lt_of_le_of_ne (hex j hj) (hne' j), hs'.le, Or.inr hs'⟩
  -- normalise: centre a i₀, unit d
  let w : {j : Fin n // j ≠ i₀} → ℝ := fun j => d / (a j - a i₀)
  have hsub : ∀ j : {j : Fin n // j ≠ i₀}, a j - a i₀ ≠ 0 := fun j => sub_ne_zero.2 fun h => j.2 (hmono.injective h)
  have hGood : Good w := by
    refine ⟨fun j => ?_, fun i j hij => ?_⟩
    · simp only [w]; rw [abs_div, abs_of_pos hd, div_le_one (abs_pos.2 (hsub j))]; exact hsep _ _ j.2
    · simp only [w]
      have hA := hsub i; have hB := hsub j
      have h := hsep i j fun h => hij (Subtype.ext h)
      rw [show d / (a i - a i₀) * (d / (a j - a i₀)) = d * d / ((a i - a i₀) * (a j - a i₀)) by field_simp,
        show d / (a i - a i₀) - d / (a j - a i₀) = d * (a j - a i) / ((a i - a i₀) * (a j - a i₀)) by field_simp; ring,
        abs_div, abs_div]
      refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_mul, abs_mul, abs_of_pos hd, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left h hd.le
  have hval : ∀ (c : ℝ) (j : {j : Fin n // j ≠ i₀}), 1 + (a i₀ - c) / d * w j = (a j - c) / (a j - a i₀) := by
    intro c j; have := hsub j; simp only [w]; field_simp; ring
  have hF : ∀ c, c ≠ a i₀ → (∀ j, c ≠ a j) → F w ((a i₀ - c) / d) = d * ∑ j, 1 / (c - a j) := by
    intro c hc hcj
    have h0 : a i₀ - c ≠ 0 := sub_ne_zero.2 hc.symm
    have h0' : c - a i₀ ≠ 0 := sub_ne_zero.2 hc
    unfold F
    rw [← add_sum_erase univ _ (mem_univ i₀), mul_add, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · rw [show a i₀ - c = -(c - a i₀) by ring]; field_simp
    · rw [← sum_subtype (univ.erase i₀) (p := fun j => j ≠ i₀) (by simp) (f := fun j => -(d / (a j - a i₀) / (1 + (a i₀ - c) / d * (d / (a j - a i₀)))))]
      refine sum_congr rfl fun j hj => ?_
      have hj' := ne_of_mem_erase hj
      have := hval c ⟨j, hj'⟩; simp only [w] at this
      rw [this]
      have h1 := hsub ⟨j, hj'⟩; simp only at h1
      have h2 : a j - c ≠ 0 := sub_ne_zero.2 (hcj j).symm
      rw [show c - a j = -(a j - c) by ring]; field_simp
  have hq3 : ∀ j, c₀ ≠ a j := by
    intro j h
    rcases eq_or_ne j i₀ with rfl | hj
    · linarith
    · rcases hleft j hj with h' | h'
      · linarith
      · have := q3 j h'; linarith
  have hx : 0 < (a i₀ - b) / d := div_pos (by linarith) hd
  have hy : 0 < (c₀ - a i₀) / d := div_pos (by linarith) hd
  have hneg : -((c₀ - a i₀) / d) = (a i₀ - c₀) / d := by ring
  have hx1 : ∀ j, 0 < 1 + (a i₀ - b) / d * w j := by
    intro j; rw [hval]
    rcases hleft j j.2 with h | h
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
  have hy1 : ∀ j, 0 < 1 - (c₀ - a i₀) / d * w j := by
    intro j
    rw [show 1 - (c₀ - a i₀) / d * w j = 1 + (a i₀ - c₀) / d * w j by ring, hval]
    rcases hleft j j.2 with h | h
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · have := q3 j h; exact div_pos (by linarith) (by linarith)
  have hU : F w ((a i₀ - b) / d) = d * k := by rw [hF b (hne i₀) hne, hs]
  have hV : F w (-((c₀ - a i₀) / d)) = d * ∑ j, 1 / (c₀ - a j) := by rw [hneg, hF c₀ (hq3 i₀) hq3]
  have hcard : Fintype.card {j : Fin n // j ≠ i₀} + 1 = n := by
    have := Fintype.card_subtype_compl (fun j : Fin n => j = i₀)
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact i₀.elim0)
    simp only [Fintype.card_fin, Fintype.card_unique] at this
    rw [show Fintype.card {j : Fin n // j ≠ i₀} = n - 1 from by convert this]; omega
  have hinjd : Function.Injective fun i : Fin n => (i:ℝ) * d := by
    intro i j h
    have := mul_right_cancel₀ hd.ne' h
    exact Fin.ext (by exact_mod_cast this)
  -- translate the result back
  have finish : ∀ c : ℝ, (∀ t ∈ Finset.range n, c - t ≠ 0) → ∑ t ∈ Finset.range n, 1 / (c - t) = d * k →
      (Polynomial.derivative (poly fun i : Fin n => (i:ℝ) * d) - Polynomial.C k * poly fun i : Fin n => (i:ℝ) * d).eval (c * d) = 0 := by
    intro c h1 h2
    refine (root_iff hinjd k (c * d)).2 ⟨fun i h => ?_, ?_⟩
    · exact h1 i (Finset.mem_range.2 i.2) (sub_eq_zero.2 (mul_right_cancel₀ hd.ne' h))
    · rw [← Fin.sum_univ_eq_sum_range (fun t => 1 / (c - (t:ℝ)))] at h2
      have : ∑ i : Fin n, 1 / (c * d - i * d) = (∑ i : Fin n, 1 / (c - (i:ℝ))) / d := by
        rw [sum_div]; refine sum_congr rfl fun i _ => ?_
        rw [← sub_mul, div_div]
      rw [this, h2]; field_simp
  have hsum : (a i₀ - b) / d + (c₀ - a i₀) / d = (c₀ - b) / d := by ring
  by_cases hcase : c₀ = b'
  · -- b' is the next zero
    have hE : Exact (d * k) w ((a i₀ - b) / d) ((c₀ - a i₀) / d) :=
      ⟨hx, hy, hx1, hy1, hU, by rw [hV, hcase, hs']⟩
    obtain ⟨c, c', r1, r2, r3, r4, r5, r6⟩ := compare hGood hE
    rw [hcard] at r3 r4 r5
    rw [hsum, hcase] at r2 r6
    refine ⟨c * d, c' * d, mul_lt_mul_of_pos_right r1 hd, finish c (fun t ht => (r3 t ht).1) r4,
      finish c' (fun t ht => (r3 t ht).2) r5, ?_, ?_⟩
    · rw [le_div_iff₀ hd] at r2; linarith
    · rcases r6 with r6 | ⟨z, p, z1, z2, z3⟩
      · left; rw [lt_div_iff₀ hd] at r6; linarith
      · right
        rw [hcard] at z3
        let Z : Fin n → ℤ := fun j => if h : j = i₀ then 0 else z ⟨j, h⟩
        have hZ : ∀ j, a j = a i₀ + Z j * d := by
          intro j
          by_cases h : j = i₀
          · simp [Z, h]
          · have h1 := (z1 ⟨j, h⟩)
            have h2 := hsub ⟨j, h⟩
            have h3 : (z ⟨j, h⟩ : ℝ) ≠ 0 := by exact_mod_cast h1.1
            have h4 := h1.2; simp only [w] at h4 h2
            rw [div_eq_div_iff h2 h3] at h4
            simp only [Z, h, dite_false]; linarith
        have hZm : StrictMono Z := by
          intro i j hij
          have := hmono hij; rw [hZ i, hZ j] at this
          have : (Z i : ℝ) < Z j := lt_of_mul_lt_mul_right (by linarith) hd.le
          exact_mod_cast this
        have hZr : Set.range Z = Set.range fun i : Fin n => p + ((i:ℕ):ℤ) := by
          ext t
          have e1 : t ∈ Set.range Z ↔ t ∈ insert 0 (univ.image z) := by
            rw [mem_insert, mem_image]
            constructor
            · rintro ⟨j, rfl⟩
              by_cases h : j = i₀
              · left; simp [Z, h]
              · right; exact ⟨⟨j, h⟩, mem_univ _, by simp [Z, h]⟩
            · rintro (rfl | ⟨⟨j, h⟩, -, rfl⟩)
              · exact ⟨i₀, by simp [Z]⟩
              · exact ⟨j, by simp [Z, h]⟩
          rw [e1, z3, mem_image]
          constructor
          · rintro ⟨s, hs, rfl⟩; exact ⟨⟨s, Finset.mem_range.1 hs⟩, rfl⟩
          · rintro ⟨i, rfl⟩; exact ⟨i, Finset.mem_range.2 i.2, rfl⟩
        have hZe := (StrictMono.range_inj hZm (fun i j hij => by simpa using hij)).1 hZr
        refine ⟨a i₀ + p * d, fun i => ?_⟩
        rw [hZ i, congrFun hZe i]; push_cast; ring
  · -- b' is not the next zero
    have hlt : c₀ < b' := lt_of_le_of_ne q2 hcase
    obtain ⟨x', y', s1, s2, -⟩ := relax hGood hx hy hx1 hy1 hU.ge (by rw [hV]; exact mul_le_mul_of_nonneg_left q4 hd.le)
    obtain ⟨c, c', r1, r2, r3, r4, r5, -⟩ := compare hGood s1
    rw [hcard] at r3 r4 r5
    rw [hsum] at s2
    have h7 : c' - c ≤ (c₀ - b) / d := le_trans r2 s2
    rw [le_div_iff₀ hd] at h7
    exact ⟨c * d, c' * d, mul_lt_mul_of_pos_right r1 hd, finish c (fun t ht => (r3 t ht).1) r4,
      finish c' (fun t ht => (r3 t ht).2) r5, by linarith, Or.inl (by linarith)⟩
end ZeroGaps

#print axioms ZeroGaps.main
