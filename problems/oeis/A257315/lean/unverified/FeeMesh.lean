import Due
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

lemma PaidDrop.low (h : PaidDrop H R l (2*l^3) m k)
    (hl : 2 ≤ l) (hb : H ≤ (l:ℝ)^2*R) : CapDown R k := by
  obtain ⟨V,hv,_,hu,hw,hc⟩ := h.log
  push_cast at hc
  refine ⟨h.index,hv.trans_le hw,?_⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*l^3 by positivity)
  linarith [mul_le_mul_of_nonneg_left (hu.trans hb) (show (0:ℝ) ≤ 2*l by positivity)]

lemma PaidDrop.mid (h : PaidDrop H R l (2*l+1) m k) (hl : 2 ≤ l) (hh : 0 < H) :
    ∃ j < divisions (l^2) (2*l), H ≤ 2*(l:ℝ)^2*tick H (l^2) (2*l) j ∧
      CapDown (tick H (l^2) (2*l) j) k := by
  obtain ⟨V,hv,hs,hu,hw,hc⟩ := h.log
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hv' : 0 < V := pos_of_mul_pos_right (hh.trans hs) (sq_nonneg _)
  let J := ((2*l:ℝ)/(2*l+1))*V
  have he : ((2*l+1):ℝ)*J = 2*l*V := by
    unfold J
    field_simp
  push_cast at hc
  have hJ : lg (capped (k+1)) ≤ J := le_of_mul_le_mul_left
    (hc.trans_eq he.symm) (by positivity)
  have hj : V ≤ 2*J := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*l+1 by positivity)
    linarith [mul_le_mul_of_nonneg_right hl' hv'.le]
  have hl2 : 2 ≤ l^2 := by nlinarith
  obtain ⟨j,hj',ha,hb⟩ := tick_between (n := 2*l) (J := J) hl2 hh hu
    (by push_cast; linarith) (by push_cast; exact he.le) (by linarith)
  refine ⟨j,hj',?_,h.index,hb.trans_le hw,hJ.trans ha⟩
  linarith [mul_le_mul_of_nonneg_left (show V ≤ 2*tick H (l^2) (2*l) j by linarith)
    (sq_nonneg (l:ℝ))]

noncomputable def topMesh (hnp : ¬Perm) (H : ℝ) (l : ℕ) : Finset ℕ :=
  ((Finset.range (divisions (l^2) (2*l))).filter fun j =>
    H ≤ 2*(l:ℝ)^2*tick H (l^2) (2*l) j).biUnion fun j =>
      (cap_finite hnp (tick H (l^2) (2*l) j)).toFinset

lemma SiteFamily.mesh (h : SiteFamily l M H R S) (hnp : ¬Perm) (hl : 2 ≤ l) :
    (topMesh hnp H l).card ≤ divisions (l^2) (2*l)*capCount H := by
  unfold topMesh
  apply Finset.card_biUnion_le.trans
  refine (Finset.sum_le_card_nsmul _ _ (capCount H) ?_).trans ?_
  · intro j hj
    obtain ⟨hj',hj''⟩ := Finset.mem_filter.mp hj
    exact (Set.ncard_eq_toFinset_card _ (cap_finite hnp _)).symm.le.trans
      (h.record _ (tick_le h.hi (by nlinarith) (Finset.mem_range.mp hj')) hj'')
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))

#print axioms SiteFamily.mesh
#print axioms PaidDrop.mid

noncomputable def dueSize (e i : ℕ) := (dues e (a i) (a (i+1))).card

lemma SiteFamily.tally (h : SiteFamily l M H R S) (hr : Regime l B)
    (hm : B ≤ M) (hm' : a 3 ≤ M) (he : e ≤ 2*l^3)
    (T : Finset ℕ) (ht : ∀ m k, PaidDrop H R l e m k → k ∈ T) :
    ∑ i ∈ S, dueSize e i ≤ T.card := by
  let F := fun i => dues e (a i) (a (i+1))
  have hs : (S.biUnion F) ⊆ T.image a := by
    intro m hmem
    obtain ⟨i,hi,hmi⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨k,hk⟩ := (h.site i hi).payment hr hm hm' he (mem_dues.mp hmi)
    exact Finset.mem_image.mpr ⟨k,ht m k hk,hk.val⟩
  have hcard := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [Finset.card_biUnion (h.sep.dues e)] at hcard
  exact hcard

lemma SiteFamily.low_sum (h : SiteFamily l M H R S) (hnp : ¬Perm) (hr : Regime l B)
    (hm : B ≤ M) (hm' : a 3 ≤ M) :
    ∑ i ∈ S, dueSize (2*l^3) i ≤ capCount R := by
  refine (h.tally hr hm hm' le_rfl (cap_finite hnp R).toFinset ?_).trans_eq
    (Set.ncard_eq_toFinset_card _ (cap_finite hnp _)).symm
  intro m k hk
  exact (cap_finite hnp R).mem_toFinset.mpr (hk.low hr.1 h.interval)

lemma SiteFamily.mid_sum (h : SiteFamily l M H R S) (hnp : ¬Perm) (hr : Regime l B)
    (hm : B ≤ M) (hm' : a 3 ≤ M) :
    ∑ i ∈ S, dueSize (2*l+1) i ≤ divisions (l^2) (2*l)*capCount H := by
  have hl := hr.1
  have he : 2*l+1 ≤ 2*l^3 := by nlinarith [show l^2 ≥ 4 by nlinarith]
  refine (h.tally hr hm hm' he (topMesh hnp H l) ?_).trans (h.mesh hnp hl)
  intro m k hk
  obtain ⟨j,hj,hj',hd⟩ := hk.mid hl h.hi
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hj'⟩,
    (cap_finite hnp _).mem_toFinset.mpr hd⟩

#print axioms SiteFamily.low_sum
#print axioms SiteFamily.mid_sum

lemma both_small (h : K + 2*d < 2*S.card) (hh : 0 < C)
    (hs : ∑ i ∈ S, f i ≤ d) (ht : ∑ i ∈ S, g i ≤ C*K) :
    ∃ i ∈ S, f i = 0 ∧ g i < 2*C := by
  by_contra! hn
  have he : ∑ _i ∈ S, 2*C ≤ ∑ i ∈ S, (2*C*f i + g i) := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases hf : f i = 0
    · exact (hn i hi hf).trans (Nat.le_add_left _ _)
    exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hf)).trans (Nat.le_add_right _ _)
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at he
  have hu := Nat.mul_le_mul_left (2*C) hs
  linarith [Nat.mul_lt_mul_of_pos_left h hh]

lemma SiteFamily.selected (h : SiteFamily l M H R S) (hnp : ¬Perm) (hr : Regime l B)
    (hm : B ≤ M) (hm' : a 3 ≤ M) :
    ∃ i ∈ S, dueSize (2*l^3) i = 0 ∧ dueSize (2*l+1) i < 2*divisions (l^2) (2*l) := by
  have hl := hr.1
  exact both_small h.many (divisions_pos (by nlinarith : 2 ≤ l^2) _)
    (h.low_sum hnp hr hm hm') (h.mid_sum hnp hr hm hm')

#print axioms SiteFamily.selected
