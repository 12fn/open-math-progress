import Turns
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

noncomputable def backIndex : ℕ → ℕ
  | 0 => 0
  | i+1 => if joint (i+1) = joint i then backIndex i else i

noncomputable def priorPrime (i : ℕ) := joint (backIndex i)

lemma back_lt (hi : 0 < i) : backIndex i < i := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [backIndex]
    split
    · by_cases h0 : i = 0
      · subst i; rw [backIndex]; omega
      have := ih (by omega)
      omega
    omega

lemma back_range (hi : 2 ≤ i) (hh : joint i ≠ joint 2) :
    2 ≤ backIndex i ∧ priorPrime i ≠ joint i ∧
      ∀ k, backIndex i < k → k ≤ i → joint k = joint i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have hi' : 2 ≤ i := by
      by_contra! h
      exact hh (congrArg joint (by omega))
    unfold priorPrime
    rw [backIndex]
    split
    · rename_i h
      obtain ⟨hi2,hb,hk⟩ := ih hi' (fun he => hh (h.trans he))
      refine ⟨hi2,?_,?_⟩
      · exact fun he => hb (he.trans h)
      intro k hk1 hk2
      rcases hk2.eq_or_lt with rfl|hl
      · rfl
      exact (hk k hk1 (by omega)).trans h.symm
    rename_i h
    exact ⟨hi',Ne.symm h,fun k hk1 hk2 => congrArg joint (by omega)⟩

lemma back_pair (hi : 2 ≤ i) (hh : joint i ≠ joint 2) :
    Shared (priorPrime i) (backIndex i) ∧ Shared (joint i) (backIndex i+1) ∧
      priorPrime i ≠ joint i ∧ backIndex i < i := by
  obtain ⟨h2,hne,hk⟩ := back_range hi hh
  have hlt := back_lt (by omega : 0 < i)
  have hs := joint_spec (by omega : 2 ≤ backIndex i+1)
  rw [hk _ (by omega) (by omega)] at hs
  exact ⟨joint_spec h2,hs,hne,hlt⟩

lemma back_separates (hi : 2 ≤ i) (hh : joint i ≠ joint 2)
    (hj : j < i) (hne : joint j ≠ joint (j+1)) : j ≤ backIndex i := by
  have hk := (back_range hi hh).2.2
  by_contra! h
  exact hne ((hk j h (by omega)).trans (hk (j+1) (by omega) hj).symm)

lemma back_injective (hi : 2 ≤ i) (hh : joint i ≠ joint 2)
    (hj : 2 ≤ j) (hj' : joint j ≠ joint 2)
    (h1 : joint i ≠ joint (i+1)) (h2 : joint j ≠ joint (j+1))
    (he : backIndex i = backIndex j) : i = j := by
  have hi' := back_lt (by omega : 0 < i)
  have hj'' := back_lt (by omega : 0 < j)
  rcases lt_trichotomy i j with h|h|h
  · have := back_separates hj hj' h h1; omega
  · exact h
  have := back_separates hi hh h h2; omega

noncomputable def level (l i : ℕ) : ℕ :=
  min (joint i^l) (max (joint i) (priorPrime i))

noncomputable def rise (l i : ℕ) : ℝ :=
  max (height (level l (i+1)) - height (level l i)) 0
noncomputable def decline (l i : ℕ) : ℝ :=
  max (height (level l i) - height (level l (i+1))) 0

lemma rise_nonneg (l i : ℕ) : 0 ≤ rise l i := le_max_right _ _
lemma decline_nonneg (l i : ℕ) : 0 ≤ decline l i := le_max_right _ _

lemma joint_le_level (hl : 2 ≤ l) (i : ℕ) : joint i ≤ level l i :=
  le_min (Nat.le_self_pow (by omega) _) (le_max_left _ _)

lemma level_gt (hl : 2 ≤ l) (hi : 2 ≤ i) : 1 < level l i :=
  (joint_spec hi).2.1.one_lt.trans_le (joint_le_level hl i)

lemma level_upper (l i : ℕ) : level l i ≤ joint i ^ l := min_le_left _ _

lemma level_step (h : joint i = joint (i+1)) : level l i = level l (i+1) := by
  unfold level priorPrime
  rw [backIndex,if_pos h.symm,h]


structure RunRise (l i : ℕ) : Prop where
  index : 2 ≤ i
  late : joint i ≠ joint 2
  up : joint i < joint (i+1)
  top : priorPrime i < joint (i+1)
  upper : a (i+1) ≤ joint i^l
  amount : rise l i = height (joint (i+1)) - height (max (joint i) (priorPrime i))

lemma rise_at (hr : Regime l B) (hi : 2 ≤ i) (hb : B ≤ joint i)
    (hh : joint i ≠ joint 2) (hg : 0 < rise l i) : RunRise l i := by
  have hl := hr.1
  have hs := joint_spec hi
  have hs' := joint_spec (by omega : 2 ≤ i+1)
  have hx := (a_odd_and_ge_35 hs'.1).2
  have hy := (hr.2.2.1 _ hb).2 _ hi _ hs.2.1 hs.2.2.1 le_rfl
  have hv := (Nat.le_of_dvd (by omega : 0 < a (i+1)) hs'.2.2.1).trans hy
  have hpos := (lt_max_iff.mp hg).resolve_right (lt_irrefl _)
  have hlt : level l i < level l (i+1) := by
    by_contra! hle
    exact (sub_pos.mp hpos).not_ge (height_mono (level_gt hl hs'.1) hle)
  have hne : joint i ≠ joint (i+1) := fun he => hlt.ne (level_step he)
  have hle : level l (i+1) ≤ max (joint (i+1)) (joint i) := by
    unfold level priorPrime
    rw [backIndex,if_neg (Ne.symm hne)]
    exact min_le_right _ _
  have hu := joint_le_level hl i
  have htop := (lt_max_iff.mp (hlt.trans_le hle)).resolve_right hu.not_gt
  have hev : level l (i+1) = joint (i+1) := by
    rw [max_eq_left (hu.trans htop.le)] at hle
    exact le_antisymm hle (joint_le_level hl _)
  have ham := (min_lt_iff.mp htop).resolve_left hv.not_gt
  have heu : level l i = max (joint i) (priorPrime i) := min_eq_right (ham.le.trans hv)
  exact ⟨hi,hh,hu.trans_lt htop,(max_lt_iff.mp ham).2,hy,by
    unfold rise; rw [max_eq_left hpos.le,hev,heu]⟩

lemma RunRise.products (h : RunRise l i) :
    joint i * joint (i+1) ∣ a (i+1) ∧ priorPrime i * joint i ∣ a (backIndex i+1) := by
  have hs := joint_spec h.index
  have hs' := joint_spec (Nat.le_succ_of_le h.index)
  obtain ⟨hq,hp,hne,_⟩ := back_pair h.index h.late
  exact ⟨((Nat.coprime_primes hs.2.1 hs'.2.1).mpr h.up.ne).mul_dvd_of_dvd_of_dvd
    hs.2.2.2 hs'.2.2.1,
    ((Nat.coprime_primes hq.2.1 hp.2.1).mpr hne).mul_dvd_of_dvd_of_dvd
    hq.2.2.2 hp.2.2.1⟩

lemma RunRise.cap (hl : 2 ≤ l) (h : RunRise l i) : rise l i ≤ Real.log l := by
  have hs := joint_spec h.index
  have hs' := joint_spec (show 2 ≤ i+1 from Nat.le_succ_of_le h.index)
  have hx := (a_odd_and_ge_35 hs'.1).2
  have hle := height_mono hs'.2.1.one_lt
    ((Nat.le_of_dvd (by omega : 0 < a (i+1)) hs'.2.2.1).trans h.upper)
  rw [height_power hs.2.1.one_lt (by omega)] at hle
  have := height_mono hs.2.1.one_lt (le_max_left (joint i) (priorPrime i))
  rw [h.amount]
  linarith


lemma level_change (i : ℕ) :
    height (level l (i+1)) - height (level l i) = rise l i - decline l i := by
  unfold rise decline
  rcases le_total (height (level l (i+1))) (height (level l i)) with h|h
  · rw [max_eq_right (by linarith : height (level l (i+1)) - height (level l i) ≤ 0),
      max_eq_left (by linarith : 0 ≤ height (level l i) - height (level l (i+1)))]
    ring
  rw [max_eq_left (by linarith : 0 ≤ height (level l (i+1)) - height (level l i)),
    max_eq_right (by linarith : height (level l i) - height (level l (i+1)) ≤ 0),sub_zero]


lemma level_telescope (l N : ℕ) :
    height (level l N) - height (level l 0) =
    ∑ i ∈ Finset.range N, rise l i - ∑ i ∈ Finset.range N, decline l i := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← level_change]
  exact (Finset.sum_range_sub (fun i => height (level l i)) N).symm

