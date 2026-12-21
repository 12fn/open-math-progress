import Mathlib

/-! One axial root per gap, including both exterior gaps. We use a signed
polynomial on a closed interval so that IVT never evaluates a singular term. -/
open Finset
noncomputable section
namespace Sharp
variable {n : ℕ} (a m : Fin n → ℝ)

def Gap (k : Fin (n+1)) (x : ℝ) : Prop :=
  ∀ i : Fin n, if i.val < k.val then a i < x else x < a i

def massSign (k : Fin (n+1)) (i : Fin n) := if i.val < k.val then m i else -m i

def cleared (k : Fin (n+1)) (x : ℝ) : ℝ :=
  x * (∏ i, (x-a i)^2) -
    ∑ i, massSign m k i * ∏ j ∈ univ.erase i, (x-a j)^2

def forceX (x : ℝ) : ℝ :=
  x - ∑ i, (m i / |x-a i|^3) * (x-a i)

def axial : Set ℝ := {x | (∀ i, x ≠ a i) ∧ forceX a m x = 0}

variable {a m} {x z : ℝ} {k l : Fin (n+1)}

lemma Gap.ne (h : Gap a k x) (i : Fin n) : x ≠ a i := by
  specialize h i
  split at h
  · exact h.ne'
  · exact h.ne

lemma Gap.disjoint_lt (h : Gap a k x) (g : Gap a l x) (hlt : k < l) : False := by
  let i : Fin n := ⟨k.val, by omega⟩
  have H := h i
  have G := g i
  rw [if_neg (show ¬ i.val < k.val from lt_irrefl _)] at H
  rw [if_pos (show i.val < l.val from hlt)] at G
  exact (lt_asymm H G)

lemma Gap.unique (h : Gap a k x) (g : Gap a l x) : k = l :=
  le_antisymm (not_lt.mp fun hlt => g.disjoint_lt h hlt)
    (not_lt.mp fun hlt => h.disjoint_lt g hlt)

lemma in_gap (ha : StrictMono a) (hx : ∀ i, x ≠ a i) : ∃ k, Gap a k x := by
  let s := univ.filter fun i => a i < x
  have hs : s.card ≤ n := by simpa using s.card_le_univ
  refine ⟨⟨s.card, by omega⟩, fun i => ?_⟩
  dsimp only
  split
  next h =>
    by_contra! hi
    have sub : s ⊆ Iio i := fun j hj => mem_Iio.mpr
      (ha.lt_iff_lt.mp ((mem_filter.mp hj).2.trans_le hi))
    have := card_le_card sub
    rw [Fin.card_Iio] at this
    omega
  next h =>
    rcases lt_or_gt_of_ne (hx i) with hi | hi
    · exact hi
    have sub : Iio i ⊂ s := by
      refine ⟨fun j hj => mem_filter.mpr ⟨mem_univ _, (ha (mem_Iio.mp hj)).trans hi⟩,
        fun H => ?_⟩
      exact (lt_irrefl i) (mem_Iio.mp (H (mem_filter.mpr ⟨mem_univ _, hi⟩)))
    have := card_lt_card sub
    rw [Fin.card_Iio] at this
    omega

lemma signed_sum (hx : Gap a k x) :
    forceX a m x = x - ∑ i, massSign m k i / (x-a i)^2 := by
  unfold forceX
  congr 1
  apply sum_congr rfl
  intro i _
  have h := hx i
  unfold massSign
  split at h <;> rename_i hi
  · rw [if_pos hi, abs_of_pos (sub_pos.mpr h)]
    have hne := sub_ne_zero.mpr h.ne'
    field_simp
  · rw [if_neg hi, abs_of_neg (sub_neg.mpr h)]
    have hne := sub_ne_zero.mpr h.ne
    field_simp

lemma increasing (hm : ∀ i, 0 < m i) (hx : Gap a k x) (hz : Gap a k z) (h : x < z) :
    forceX a m x < forceX a m z := by
  rw [signed_sum hx, signed_sum hz]
  refine (sub_lt_sub_right h _).trans_le (sub_le_sub_left ?_ _)
  apply sum_le_sum
  intro i _
  have H := hx i
  have G := hz i
  unfold massSign
  by_cases hi : i.val < k.val
  · rw [if_pos hi] at H G ⊢
    exact div_le_div_of_nonneg_left (hm i).le (sq_pos_of_pos (by linarith))
      (by nlinarith)
  · rw [if_neg hi] at H G ⊢
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (hm i).le (sq_pos_of_ne_zero (by linarith))
      (by nlinarith)

lemma clear_eq (m : Fin n → ℝ) (hx : ∀ i, x ≠ a i) (k : Fin (n+1)) :
    cleared a m k x = (x - ∑ i, massSign m k i / (x-a i)^2) * ∏ i, (x-a i)^2 := by
  unfold cleared
  rw [sub_mul, sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← prod_erase_mul univ (fun j => (x-a j)^2) (mem_univ i)]
  have h := sub_ne_zero.mpr (hx i)
  field_simp

lemma at_site (ha : StrictMono a) (m : Fin n → ℝ) (k : Fin (n+1)) (i : Fin n) :
    ∃ D : ℝ, 0 < D ∧ cleared a m k (a i) = -massSign m k i * D := by
  refine ⟨∏ j ∈ univ.erase i, (a i-a j)^2, prod_pos fun j hj =>
    sq_pos_of_ne_zero (sub_ne_zero.mpr (ha.injective.ne (mem_erase.mp hj).1.symm)), ?_⟩
  unfold cleared
  rw [prod_eq_zero (mem_univ i) (by simp), sum_eq_single_of_mem i (mem_univ i)]
  · ring
  · intro j _ hj
    rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj, mem_univ i⟩) (by simp), mul_zero]

lemma far_sign (a : Fin n → ℝ) (hm : ∀ i, 0 < m i) (k : Fin (n+1)) :
    ∃ R : ℝ, 0 < R ∧ (∀ i, |a i| < R) ∧
      cleared a m k (-R) < 0 ∧ 0 < cleared a m k R := by
  let M := ∑ i, m i
  let A := ∑ i, |a i|
  let R := 1 + A + M
  have hM : 0 ≤ M := sum_nonneg fun i _ => (hm i).le
  have hA : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
  have hr : M < R := by dsimp [R]; linarith
  have hi (i) : |a i| + 1 ≤ R := by
    have hi : |a i| ≤ A := single_le_sum
      (f := fun j => |a j|) (fun _ _ => abs_nonneg _) (mem_univ i)
    dsimp [R]
    linarith
  have est (z : ℝ) (hz : |z| = R) :
      ∃ D : ℝ, 0 < D ∧ ∃ v : ℝ, |v| ≤ M ∧ cleared a m k z = (z-v)*D := by
    have hz' (i) : 1 ≤ |z-a i| := by linarith [hi i, abs_sub_abs_le_abs_sub z (a i)]
    have hne (i) : z ≠ a i := by
      have H := hz' i
      intro h
      norm_num [h] at H
    refine ⟨_, prod_pos (s := univ) (f := fun i => (z-a i)^2)
      (fun i _ => sq_pos_of_ne_zero (sub_ne_zero.mpr (hne i))), _, ?_, clear_eq m hne k⟩
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_div, abs_of_nonneg (sq_nonneg (z-a i))]
    have hid : |massSign m k i| = m i := by
      unfold massSign
      split <;> simp [abs_of_pos (hm i)]
    rw [hid]
    apply div_le_self (hm i).le
    nlinarith [hz' i, sq_abs (z-a i)]
  have hR := hM.trans_lt hr
  obtain ⟨D, hD, v, hv, e⟩ := est (-R) (by simp [abs_of_pos hR])
  obtain ⟨E, hE, u, hu, f⟩ := est R (abs_of_pos hR)
  refine ⟨R, hR, fun i => by linarith [hi i], ?_, ?_⟩
  · rw [e]
    exact mul_neg_of_neg_of_pos (by linarith [(abs_le.mp hv).1]) hD
  · rw [f]
    exact mul_pos (by linarith [(abs_le.mp hu).2]) hE

lemma gap_root (ha : StrictMono a) (hm : ∀ i, 0 < m i) (k : Fin (n+1)) :
    ∃ x, Gap a k x ∧ forceX a m x = 0 := by
  obtain ⟨R, hR, hs, hl, hr⟩ := far_sign a hm k
  have left : ∃ L, cleared a m k L < 0 ∧ L < R ∧
      (∀ i, i.val < k.val → a i ≤ L) ∧ (∀ i, k.val ≤ i.val → L < a i) := by
    by_cases h : k.val = 0
    · exact ⟨-R, hl, by linarith, fun i hi => by omega, fun i _ => (abs_lt.mp (hs i)).1⟩
    let i : Fin n := ⟨k.val-1, by omega⟩
    have hi : i.val + 1 = k.val := by dsimp [i]; omega
    obtain ⟨D, hD, e⟩ := at_site ha m k i
    rw [massSign, if_pos (show i.val < k.val by omega)] at e
    refine ⟨a i, e.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos (hm i)) hD),
      (abs_lt.mp (hs i)).2, fun j hj => ha.monotone ?_, fun j hj => ha ?_⟩ <;> omega
  obtain ⟨L, hL, hLR, hlo, hhi⟩ := left
  have right : ∃ U, 0 < cleared a m k U ∧ L < U ∧
      (∀ i, k.val ≤ i.val → U ≤ a i) := by
    by_cases h : k.val = n
    · exact ⟨R, hr, hLR, fun i hi => by omega⟩
    let i : Fin n := ⟨k.val, by omega⟩
    obtain ⟨D, hD, e⟩ := at_site ha m k i
    rw [massSign, if_neg (show ¬ i.val < k.val from lt_irrefl _), neg_neg] at e
    exact ⟨a i, e.symm ▸ mul_pos (hm i) hD, hhi i le_rfl,
      fun j hj => ha.monotone (show i ≤ j from hj)⟩
  obtain ⟨U, hU, hLU, hu⟩ := right
  have hc : Continuous (cleared a m k) := by unfold cleared; fun_prop
  obtain ⟨x, ⟨hLx, hxU⟩, he⟩ := intermediate_value_Ioo hLU.le hc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (cleared a m k L) (cleared a m k U) from ⟨hL, hU⟩)
  have hx : Gap a k x := by
    intro i
    split
    next h => exact (hlo i h).trans_lt hLx
    next h => exact hxU.trans_le (hu i (not_lt.mp h))
  rw [clear_eq m hx.ne, ← signed_sum hx] at he
  exact ⟨x, hx, (mul_eq_zero.mp he).resolve_right (prod_ne_zero_iff.mpr
    fun i _ => pow_ne_zero _ (sub_ne_zero.mpr (hx.ne i)))⟩

theorem axis_count (ha : StrictMono a) (hm : ∀ i, 0 < m i) :
    (axial a m).encard = n + 1 := by
  choose r hr h0 using gap_root ha hm
  have hinj : Function.Injective r := by
    intro i j e
    exact (hr i).unique (e.symm ▸ hr j)
  have eq : axial a m = Set.range r := by
    ext x
    constructor
    · rintro ⟨hx, hz⟩
      obtain ⟨k, hk⟩ := in_gap ha hx
      refine ⟨k, ?_⟩
      rcases lt_trichotomy (r k) x with h|h|h
      · have := increasing hm (hr k) hk h
        linarith [h0 k]
      · exact h
      · have := increasing hm hk (hr k) h
        linarith [h0 k]
    · rintro ⟨k, rfl⟩
      exact ⟨(hr k).ne, h0 k⟩
  rw [eq, ← Set.image_univ, hinj.encard_image, Set.encard_univ]
  simp [ENat.card_eq_coe_fintype_card]

#print axioms axis_count
end Sharp
