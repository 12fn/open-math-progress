import BranchCost
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}
variable {f g : ℕ → ℕ} {t₁ t₂ : ℕ → ℕ} {marks : ℕ → ℕ → ℕ}
variable {I : Finset (ℕ × ℕ)} {Z₁ : ℕ × ℕ → ℕ → ℕ} {P₁ : ℕ → ℕ → ℕ}
variable {E T₁ : Finset ℕ} {a₁ a₂ a₃ a₄ : ℕ}
variable {P₂ Q₂ X₂ Y₂ : ℕ → ℕ}
variable {w : ℕ → ℝ}

lemma RootPayment.fiber (hk : 3 ≤ k)
    (hh : ∀ p ∈ S, p.Prime ∧ ((p ∣ a k ∧ a k < p^2) ∨ joint k = p)) :
    S.card ≤ 2 := by
  have hm := (a_odd_and_ge_35 (by omega : 2 ≤ k)).2
  have he := Finset.card_filter_add_card_filter_not (s := S) (fun p => joint k = p)
  have h1 : (S.filter fun p => joint k = p).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    exact (Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2
  have h2 : (S.filter fun p => ¬joint k = p).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq,hn'⟩ := Finset.mem_filter.mp hq
    obtain ⟨hd,hx⟩ := (hh _ hp).2.resolve_right hn
    obtain ⟨hd',hx'⟩ := (hh _ hq).2.resolve_right hn'
    exact unique_great_prime (hh _ hp).1 (hh _ hq).1 hd hd' (by omega) hx hx'
  omega

lemma sum_payments (h : ∀ p ∈ S, RootPayment l K N p)
    (hw : ∀ p ∈ S, w p ≤ K*lg l) :
    ∑ p ∈ S, w p ≤ ∑ k ∈ Finset.range N, loss k := by
  choose! f hf using fun p hp => (h p hp).2
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range N) (g := f)
    (fun p hp => Finset.mem_range.mpr (hf p hp).1) w]
  apply Finset.sum_le_sum
  intro k _
  let T := S.filter (fun p => f p = k)
  change ∑ p ∈ T, w p ≤ loss k
  rcases T.eq_empty_or_nonempty with ht|ht
  · rw [ht,Finset.sum_empty]; exact loss_nonneg _
  obtain ⟨p,hp⟩ := ht
  obtain ⟨hp',he⟩ := Finset.mem_filter.mp hp
  have hh := hf _ hp'
  rw [he] at hh
  have hc : T.card ≤ 2 := by
    refine RootPayment.fiber hh.2.1 (fun q hq => ?_)
    obtain ⟨hq,heq⟩ := Finset.mem_filter.mp hq
    exact ⟨(h _ hq).1,heq ▸ (hf _ hq).2.2.2⟩
  have hs := Finset.sum_le_sum (s := T) (fun q hq => hw q (Finset.mem_filter.mp hq).1)
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  have hlg : 0 ≤ lg l := Real.log_natCast_nonneg _
  refine hs.trans (le_trans ?_ hh.2.2.1)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (T.card:ℝ) ≤ 2)
    (mul_nonneg (by positivity) hlg)
#print axioms sum_payments

lemma sum_roots (h : ∀ p ∈ S, p ≤ M ∨ RootPayment l K N p)
    (hw : ∀ p ∈ S, w p ≤ K*lg l) :
    ∑ p ∈ S, w p ≤ (M+1:ℕ)*(K*lg l) + ∑ k ∈ Finset.range N, loss k := by
  have hlg : 0 ≤ lg l := Real.log_natCast_nonneg _
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ M)]
  refine add_le_add ?_ (sum_payments (fun p hp =>
    (h _ (Finset.mem_filter.mp hp).1).resolve_left (Finset.mem_filter.mp hp).2)
    (fun p hp => hw _ (Finset.mem_filter.mp hp).1))
  have h1 := Finset.sum_le_sum (s := S.filter (fun p => p ≤ M))
    (fun p hp => hw p (Finset.mem_filter.mp hp).1)
  rw [Finset.sum_const,nsmul_eq_mul] at h1
  have h2 : S.filter (fun p => p ≤ M) ⊆ Finset.range (M+1) :=
    fun p hp => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) hlg))
  exact_mod_cast (Finset.card_le_card h2).trans_eq (Finset.card_range _)

lemma gains_for_joint (hp : p.Prime) (hpY : p ≤ Y)
    (hs : ∀ i ∈ S, 3 ≤ i ∧ joint i = p ∧ 0 < gain i ∧ a (i+1) ≤ Y) :
    ∑ i ∈ S, gain i ≤ height Y - height p := by
  induction S using Finset.strongInductionOn generalizing Y with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hn
    · rw [he,Finset.sum_empty]
      exact sub_nonneg.mpr (height_mono hp.one_lt hpY)
    let j := S.max' hn
    have hj : j ∈ S := S.max'_mem _
    obtain ⟨hj',hjg,hgain,hjY⟩ := hs j hj
    have hd : p ∣ a j := hjg ▸ (joint_spec (by omega : 2 ≤ j)).2.2.1
    have ha := (a_odd_and_ge_35 (by omega : 2 ≤ j)).2
    have ha' := (a_odd_and_ge_35 (by omega : 2 ≤ j+1)).2
    have hsum := ih (S.erase j) (Finset.erase_ssubset hj)
      (Nat.le_of_dvd (by omega) hd) (by
        intro i hi
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hi
        have hij := lt_of_le_of_ne (show i ≤ j from S.le_max' i hm) hne
        obtain ⟨hi3,he,hg,_⟩ := hs i hm
        have hdi : p ∣ a i := he ▸ (joint_spec (by omega : 2 ≤ i)).2.2.1
        exact ⟨hi3,he,hg,later_ge (by omega) hij hp hdi hd⟩)
    rw [← Finset.sum_erase_add _ _ hj,(gain_spec hj' hgain).2.2]
    have h1 := height_mono (by omega : 1 < a (j+1)) hjY
    have h2 := height_mono (by omega : 1 < a j) (adjusted_bounds hj').1
    linarith

lemma sum_joint_image (hr : Regime l B)
    (hs : ∀ i ∈ S, 3 ≤ i ∧ B ≤ joint i ∧ 0 < gain i) :
    ∑ i ∈ S, gain i ≤ ∑ _p ∈ S.image joint, lg l := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image joint) (g := joint)
    (fun i hi => Finset.mem_image_of_mem joint hi) gain]
  apply Finset.sum_le_sum
  rintro p hp
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hj',hb,_⟩ := hs _ hj
  have hh := (joint_spec (by omega : 2 ≤ j)).2.1
  have hsum := gains_for_joint hh (hr.2.2.1 _ hb).1
    (S := S.filter fun i => joint i = joint j) (by
      intro i hi
      obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi3,_,hg⟩ := hs _ hi
      have hd : joint j ∣ a i := he ▸ (joint_spec (by omega : 2 ≤ i)).2.2.1
      exact ⟨hi3,he,hg,(hr.2.2.1 _ hb).2 _ (by omega) _ hh hd le_rfl⟩)
  rw [height_power hh.one_lt (by have := hr.1; omega)] at hsum
  unfold lg
  linarith

#print axioms sum_joint_image
