import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

open Finset

/-!
Quantitative submodularity of the logarithm of a positive signed packing sum.
The recurrence is equation (4) of proof.md. The theorem works on any finite
ground set, allows repeated supports, and includes the weight of every piece
meeting the two exclusive sides in the log gap.
-/
namespace Packing

variable {α β : Type} [DecidableEq α]

def cost (P : Finset β) (u : β → Finset α) (a : β → ℝ) (S : Finset α) :=
  ∑ p ∈ P, if u p ⊆ S then a p else 0

structure Law (V : Finset α) (P : Finset β) (u : β → Finset α) (a : β → ℝ)
    (Z : Finset α → ℝ) : Prop where
  pos : ∀ S ⊆ V, 0 < Z S
  nonneg : ∀ p ∈ P, 0 ≤ a p
  step : ∀ (i : α) (S : Finset α), i ∈ V → S ⊆ V → i ∉ S →
    1 - Z (insert i S) / Z S =
      ∑ p ∈ P, if i ∈ u p ∧ u p ⊆ insert i S then a p * (Z (S \ u p) / Z S) else 0

variable {V : Finset α} {P : Finset β} {u : β → Finset α}
  {a : β → ℝ} {Z : Finset α → ℝ}

private lemma cost_step (P : Finset β) (u : β → Finset α) (a : β → ℝ)
    {i : α} {S : Finset α} (hi : i ∉ S) :
    cost P u a (insert i S) - cost P u a S =
      ∑ p ∈ P, if i ∈ u p ∧ u p ⊆ insert i S then a p else 0 := by
  unfold cost
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  by_cases h : u p ⊆ S
  · have h' : u p ⊆ insert i S := h.trans (subset_insert _ _)
    have hn : i ∉ u p := fun h0 => hi (h h0)
    simp [h, h', hn]
  · by_cases h' : u p ⊆ insert i S
    · have hm : i ∈ u p := by
        by_contra h0
        apply h
        intro j hj
        rcases mem_insert.mp (h' hj) with rfl | hj'
        · exact (h0 hj).elim
        · exact hj'
      simp [h, h', hm]
    · simp [h, h']

private lemma log_drop {r s : ℝ} (hr : 0 < r) (hle : r ≤ s) (hs : s ≤ 1) :
    Real.log r - Real.log s ≤ r - s := by
  have h : 0 < s := hr.trans_le hle
  rw [← Real.log_div hr.ne' h.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hr h)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ h]
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hs)]

lemma Law.antitone (L : Law V P u a Z) {S T : Finset α} (h : S ⊆ T) (ht : T ⊆ V) :
    Z T ≤ Z S := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases e : S = T
    · rw [e]
    obtain ⟨i, hi, hn⟩ := (ssubset_iff_of_subset h).mp (ssubset_of_subset_of_ne h e)
    have hd : T.erase i ⊆ V := (erase_subset _ _).trans ht
    have hst : S ⊆ T.erase i :=
      subset_erase.mpr ⟨h, hn⟩
    apply le_trans _ (ih _ (erase_ssubset hi) hst hd)
    have k := L.step i (T.erase i) (ht hi) hd (notMem_erase _ _)
    rw [insert_erase hi] at k
    apply (div_le_one (L.pos _ hd)).mp
    apply sub_nonneg.mp
    rw [k]
    apply sum_nonneg
    intro p hp
    split
    · exact mul_nonneg (L.nonneg p hp) (div_pos
        (L.pos _ (sdiff_subset.trans hd)) (L.pos _ hd)).le
    · exact le_rfl

private lemma cost_super (L : Law V P u a Z) (S T : Finset α) :
    cost P u a S + cost P u a T ≤ cost P u a (S ∪ T) + cost P u a (S ∩ T) := by
  unfold cost
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have h := L.nonneg p hp
  have h₁ : u p ⊆ S ∩ T ↔ u p ⊆ S ∧ u p ⊆ T := subset_inter_iff
  by_cases ha : u p ⊆ S
  · have hu : u p ⊆ S ∪ T := ha.trans subset_union_left
    simp [h₁, ha, hu]
  · by_cases hb : u p ⊆ T
    · have hu : u p ⊆ S ∪ T := hb.trans subset_union_right
      simp [h₁, ha, hb, hu]
    · simp only [h₁, ha, hb, false_and, if_false, add_zero]
      split <;> simp [h]

noncomputable def adjusted (P : Finset β) (u : β → Finset α) (a : β → ℝ)
    (Z : Finset α → ℝ) (S : Finset α) := Real.log (Z S) + cost P u a S

private def Good (P : Finset β) (u : β → Finset α) (a : β → ℝ)
    (Z : Finset α → ℝ) (W : Finset α) : Prop :=
  ∀ S ⊆ W, ∀ T ⊆ W, adjusted P u a Z (S ∪ T) + adjusted P u a Z (S ∩ T) ≤
    adjusted P u a Z S + adjusted P u a Z T

private lemma drop_cmp (L : Law V P u a Z) {W : Finset α} (hw : W ⊆ V)
    (ih : Good P u a Z W) {S T : Finset α} (hst : S ⊆ T) (ht : T ⊆ W)
    {i : α} (hi : i ∉ T) {U : Finset α} (hu : U ⊆ insert i S) :
    Z (S \ U) / Z S ≤ Z (T \ U) / Z T := by
  have hs := hst.trans ht
  have k := ih S hs (T \ U) (sdiff_subset.trans ht)
  have l := cost_super L S (T \ U)
  have h₁ : S ∪ (T \ U) = T := by
    ext j
    simp only [mem_union, mem_sdiff]
    constructor
    · exact fun h => h.elim (fun h' => hst h') And.left
    · intro hj
      by_cases hj' : j ∈ U
      · left
        rcases mem_insert.mp (hu hj') with rfl | h
        · exact (hi hj).elim
        · exact h
      · exact Or.inr ⟨hj, hj'⟩
  have h₂ : S ∩ (T \ U) = S \ U := by
    ext j
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hst h.1, h.2⟩⟩
  rw [h₁, h₂] at k l
  have ps := L.pos _ (hs.trans hw)
  have pt := L.pos _ (ht.trans hw)
  have psu := L.pos (S \ U) (sdiff_subset.trans (hs.trans hw))
  have ptu := L.pos (T \ U) (sdiff_subset.trans (ht.trans hw))
  rw [div_le_div_iff₀ ps pt, ← Real.log_le_log_iff (mul_pos psu pt) (mul_pos ptu ps),
    Real.log_mul psu.ne' pt.ne', Real.log_mul ptu.ne' ps.ne']
  unfold adjusted at k
  linarith

private lemma local_step (L : Law V P u a Z) {W : Finset α} (hw : W ⊆ V)
    (ih : Good P u a Z W) {S T : Finset α} (hst : S ⊆ T) (ht : T ⊆ W)
    {i : α} (hi : i ∉ T) (hiv : i ∈ V) :
    adjusted P u a Z (insert i T) - adjusted P u a Z T ≤
    adjusted P u a Z (insert i S) - adjusted P u a Z S := by
  have hs := (hst.trans ht).trans hw
  have ht' := ht.trans hw
  have hi' : i ∉ S := fun h => hi (hst h)
  have hcost : cost P u a (insert i S) - cost P u a S ≤
      cost P u a (insert i T) - cost P u a T := by
    rw [cost_step _ _ _ hi', cost_step _ _ _ hi]
    apply sum_le_sum
    intro p hp
    by_cases h : i ∈ u p ∧ u p ⊆ insert i S
    · have k : i ∈ u p ∧ u p ⊆ insert i T := ⟨h.1, h.2.trans (insert_subset_insert i hst)⟩
      rw [if_pos h, if_pos k]
    · rw [if_neg h]
      split
      · exact L.nonneg _ hp
      · exact le_rfl
  have hd : (1 - Z (insert i S) / Z S) - (cost P u a (insert i S) - cost P u a S) ≤
      (1 - Z (insert i T) / Z T) - (cost P u a (insert i T) - cost P u a T) := by
    rw [cost_step _ _ _ hi', cost_step _ _ _ hi, L.step _ _ hiv hs hi',
      L.step _ _ hiv ht' hi, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro p hp
    by_cases h : i ∈ u p ∧ u p ⊆ insert i S
    · have k : i ∈ u p ∧ u p ⊆ insert i T := ⟨h.1, h.2.trans (insert_subset_insert i hst)⟩
      rw [if_pos h, if_pos h, if_pos k, if_pos k]
      exact sub_le_sub (mul_le_mul_of_nonneg_left
        (drop_cmp L hw ih hst ht hi h.2) (L.nonneg _ hp)) le_rfl
    · rw [if_neg h, if_neg h, sub_zero]
      split
      · apply sub_nonneg.mpr
        exact le_mul_of_one_le_right (L.nonneg p hp)
          ((one_le_div (L.pos _ ht')).mpr (L.antitone sdiff_subset ht'))
      · simp
  have ps := L.pos S hs
  have pt := L.pos T ht'
  have pit := L.pos (insert i T) (insert_subset hiv ht')
  have pis := L.pos (insert i S) (insert_subset hiv hs)
  have hl : Z (insert i T) / Z T ≤ Z (insert i S) / Z S := by linarith
  have h1 : Z (insert i S) / Z S ≤ 1 :=
    (div_le_one ps).mpr (L.antitone (subset_insert i S) (insert_subset hiv hs))
  have hlog := log_drop (div_pos pit pt) hl h1
  rw [Real.log_div pit.ne' pt.ne', Real.log_div pis.ne' ps.ne'] at hlog
  unfold adjusted
  linarith

theorem Law.submod (L : Law V P u a Z) (A B : Finset α) (ha : A ⊆ V) (hb : B ⊆ V) :
    adjusted P u a Z (A ∪ B) + adjusted P u a Z (A ∩ B) ≤
    adjusted P u a Z A + adjusted P u a Z B := by
  suffices h : ∀ W ⊆ V, Good P u a Z W from h _ (Subset.refl V) A ha B hb
  clear ha hb A B
  intro W
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    intro hw S hs T ht
    by_cases h : S ⊆ T
    · rw [union_eq_right.mpr h, inter_eq_left.mpr h, add_comm]
    obtain ⟨i, his, hit⟩ : ∃ i ∈ S, i ∉ T := by
      by_contra! h'
      exact h fun j hj => h' j hj
    have hiw := hs his
    have hd := (erase_subset i W).trans hw
    have h₀ := ih _ (erase_ssubset hiw) hd
    have h₁ : S.erase i ⊆ W.erase i := erase_subset_erase i hs
    have h₂ : T ⊆ W.erase i := subset_erase.mpr ⟨ht, hit⟩
    have h₃ := h₀ _ h₁ _ h₂
    have h₄ : i ∉ S.erase i ∪ T := by simp [hit]
    have h₆ : S.erase i ∩ T = S ∩ T := by
      ext j
      simp only [mem_inter, mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h =>
        ⟨⟨fun he => hit (he ▸ h.2),h.1⟩,h.2⟩⟩
    have h₇ : insert i (S.erase i ∪ T) = S ∪ T := by rw [← insert_union, insert_erase his]
    rw [h₆] at h₃
    have h₈ := local_step L hd h₀ (subset_union_left (s₁ := S.erase i) (s₂ := T))
        (union_subset h₁ h₂) h₄ (hw hiw)
    rw [h₇, insert_erase his] at h₈
    linarith

theorem Law.crossing (L : Law V P u a Z) (A B : Finset α) (ha : A ⊆ V) (hb : B ⊆ V) :
    (∑ p ∈ P, if u p ⊆ A ∪ B ∧ ¬u p ⊆ A ∧ ¬u p ⊆ B then a p else 0) ≤
    Real.log (Z A) + Real.log (Z B) - Real.log (Z (A ∪ B)) - Real.log (Z (A ∩ B)) := by
  have h := L.submod A B ha hb
  unfold adjusted at h
  have e : (∑ p ∈ P, if u p ⊆ A ∪ B ∧ ¬u p ⊆ A ∧ ¬u p ⊆ B then a p else 0) =
      cost P u a (A ∪ B) + cost P u a (A ∩ B) - (cost P u a A + cost P u a B) := by
    unfold cost
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    have h₁ : u p ⊆ A ∩ B ↔ u p ⊆ A ∧ u p ⊆ B := subset_inter_iff
    by_cases h₂ : u p ⊆ A
    · have h₃ : u p ⊆ A ∪ B := h₂.trans subset_union_left
      simp [h₁, h₂, h₃]
    · by_cases h₃ : u p ⊆ B
      · have h₄ : u p ⊆ A ∪ B := h₃.trans subset_union_right
        simp [h₁, h₂, h₃, h₄]
      · simp [h₁, h₂, h₃]
  rw [e]
  linarith

section Explicit
variable [DecidableEq β]

/-- All collections of pieces on S with disjoint supports. -/
def packs (P : Finset β) (u : β → Finset α) (S : Finset α) : Finset (Finset β) :=
  P.powerset.filter (fun C =>
    (∀ p ∈ C, u p ⊆ S) ∧ (∀ p ∈ C, ∀ r ∈ C, p ≠ r → Disjoint (u p) (u r)))

private lemma mem_packs {S : Finset α} {C : Finset β} :
    C ∈ packs P u S ↔ C ⊆ P ∧ (∀ p ∈ C, u p ⊆ S) ∧
      (∀ p ∈ C, ∀ r ∈ C, p ≠ r → Disjoint (u p) (u r)) := by
  simp only [packs, mem_filter, mem_powerset]

def partition (P : Finset β) (u : β → Finset α) (a : β → ℝ) (S : Finset α) :=
  ∑ C ∈ packs P u S, ∏ p ∈ C, -a p

private lemma grow {i : α} {S : Finset α} {p : β} {C : Finset β}
    (hi : i ∉ S) (hp : p ∈ P) (hu : i ∈ u p) (ht : u p ⊆ insert i S)
    (hc : C ∈ packs P u (S \ u p)) :
    insert p C ∈ packs P u (insert i S) ∧ insert p C ∉ packs P u S := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_packs.mp hc
  constructor
  · apply mem_packs.mpr
    refine ⟨insert_subset hp h₁, ?_, ?_⟩
    · intro r hr
      rcases mem_insert.mp hr with rfl | h
      · exact ht
      · exact ((h₂ r h).trans sdiff_subset).trans (subset_insert _ _)
    · intro r hr s hs hne
      rcases mem_insert.mp hr with rfl | h
      · have hsc := (mem_insert.mp hs).resolve_left (Ne.symm hne)
        exact (subset_sdiff.mp (h₂ s hsc)).2.symm
      · rcases mem_insert.mp hs with rfl | h'
        · exact (subset_sdiff.mp (h₂ r h)).2
        · exact h₃ r h s h' hne
  · exact fun h => hi ((mem_packs.mp h).2.1 p (mem_insert_self _ _) hu)

private lemma absent {i : α} {S : Finset α} {p : β} {C : Finset β}
    (hu : i ∈ u p) (hc : C ∈ packs P u (S \ u p)) : p ∉ C := by
  intro h
  exact (mem_sdiff.mp ((mem_packs.mp hc).2.1 p h hu)).2 hu

private lemma separate {i : α} {S : Finset α} {C : Finset β}
    (hc : C ∈ packs P u (insert i S)) (hn : C ∉ packs P u S) :
    ∃ p ∈ C, i ∈ u p ∧ C.erase p ∈ packs P u (S \ u p) := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_packs.mp hc
  have hex : ∃ p ∈ C, i ∈ u p := by
    by_contra! h
    apply hn
    refine mem_packs.mpr ⟨h₁, ?_, h₃⟩
    intro p hp j hj
    rcases mem_insert.mp (h₂ p hp hj) with rfl | hj'
    · exact (h p hp hj).elim
    · exact hj'
  obtain ⟨p,hp,hu⟩ := hex
  refine ⟨p,hp,hu,mem_packs.mpr ⟨(erase_subset _ _).trans h₁, ?_, ?_⟩⟩
  · intro r hr j hj
    obtain ⟨hne,h⟩ := mem_erase.mp hr
    have hnp := disjoint_left.mp (h₃ r h p hp hne) hj
    refine mem_sdiff.mpr ⟨?_,hnp⟩
    rcases mem_insert.mp (h₂ r h hj) with rfl | hj'
    · exact (hnp hu).elim
    · exact hj'
  · exact fun r hr s hs => h₃ r (mem_of_mem_erase hr) s (mem_of_mem_erase hs)

lemma recurrence (P : Finset β) (u : β → Finset α) (a : β → ℝ)
    {i : α} {S : Finset α} (hi : i ∉ S) :
    partition P u a (insert i S) = partition P u a S +
      ∑ p ∈ P with i ∈ u p ∧ u p ⊆ insert i S, -a p * partition P u a (S \ u p) := by
  let R := P.filter (fun p => i ∈ u p ∧ u p ⊆ insert i S)
  let D := R.sigma (fun p => packs P u (S \ u p))
  let E := (packs P u (insert i S)).filter (fun C => C ∉ packs P u S)
  have bij : (∑ z ∈ D, -a z.1 * ∏ p ∈ z.2, -a p) = ∑ C ∈ E, ∏ p ∈ C, -a p := by
    apply sum_bij (fun z _ => insert z.1 z.2)
    · intro z hz
      obtain ⟨hr,hc⟩ := mem_sigma.mp hz
      obtain ⟨hp, hu, ht⟩ := mem_filter.mp hr
      exact mem_filter.mpr (grow hi hp hu ht hc)
    · rintro ⟨p,C⟩ h ⟨r,B⟩ h' he
      change insert p C = insert r B at he
      obtain ⟨hp,hc⟩ := mem_sigma.mp h
      obtain ⟨hr,hb⟩ := mem_sigma.mp h'
      have hu : i ∈ u p := (mem_filter.mp hp).2.1
      have hpr : p = r := by
        have hm : p ∈ insert r B := he ▸ mem_insert_self p C
        exact (mem_insert.mp hm).resolve_right fun h0 =>
          hi (mem_sdiff.mp ((mem_packs.mp hb).2.1 p h0 hu)).1
      subst r
      have he' := congrArg (fun T => Finset.erase T p) he
      rw [erase_insert (absent hu hc), erase_insert (absent hu hb)] at he'
      change C = B at he'
      rw [he']
    · intro C hC
      obtain ⟨h,hn⟩ := mem_filter.mp hC
      obtain ⟨p,hp,hu,hc⟩ := separate h hn
      have hpm := mem_packs.mp h
      exact ⟨⟨p, C.erase p⟩, mem_sigma.mpr
        ⟨mem_filter.mpr ⟨hpm.1 hp, hu, hpm.2.1 p hp⟩,hc⟩, insert_erase hp⟩
    · intro z hz
      obtain ⟨hp,hc⟩ := mem_sigma.mp hz
      rw [prod_insert (absent (mem_filter.mp hp).2.1 hc)]
  have filt : (packs P u (insert i S)).filter (fun C => C ∈ packs P u S) =
      packs P u S := by
    ext C
    rw [mem_filter, and_iff_right_iff_imp]
    intro h
    obtain ⟨h₁,h₂,h₃⟩ := mem_packs.mp h
    exact mem_packs.mpr ⟨h₁,fun p hp => (h₂ p hp).trans (subset_insert i S),h₃⟩
  unfold D at bij
  rw [sum_sigma] at bij
  unfold partition
  rw [← sum_filter_add_sum_filter_not _ (fun C => C ∈ packs P u S), filt]
  apply congrArg (_ + ·)
  rw [← bij]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]

lemma law_of_positive (ha : ∀ p ∈ P, 0 ≤ a p)
    (hz : ∀ S ⊆ V, 0 < partition P u a S) : Law V P u a (partition P u a) := by
  refine ⟨hz,ha,?_⟩
  intro i S _ hs hi
  rw [recurrence _ _ _ hi, add_div, div_self (hz S hs).ne', sub_add_cancel_left,
      div_eq_mul_inv, Finset.sum_mul, ← sum_neg_distrib, sum_filter]
  apply sum_congr rfl
  intro p _
  split
  · rw [neg_mul, neg_mul, neg_neg, mul_assoc, div_eq_mul_inv]
  · exact rfl

/-- The bound on the log gap applied directly to the signed packing sum. -/
theorem packing_gap (ha : ∀ p ∈ P, 0 ≤ a p)
    (hz : ∀ S ⊆ V, 0 < partition P u a S)
    (I J : Finset α) (hi : I ⊆ V) (hj : J ⊆ V) :
    (∑ p ∈ P, if u p ⊆ I ∪ J ∧ ¬u p ⊆ I ∧ ¬u p ⊆ J then a p else 0) ≤
    Real.log (partition P u a I) + Real.log (partition P u a J)
      - Real.log (partition P u a (I ∪ J)) - Real.log (partition P u a (I ∩ J)) :=
  (law_of_positive ha hz).crossing I J hi hj

end Explicit

#print axioms packing_gap
end Packing
