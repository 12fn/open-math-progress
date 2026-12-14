import SoftScale
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n D R H m : ℕ}


theorem size_kinds_all (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hh : 1 ≤ H) (hr : D ≤ 2^H) (hb : (bases b n).card ≤ 3) :
    (sizes b n).card ≤ (H*2)^3+3 := by
  let V := singled b n (fun _ => D)
  have h₁ : ((regularTimes b n D).image g).card ≤ (H*2)^3 := size_kinds hd hh hr hb
  have h₂ : (V.image g).card ≤ 3 := card_image_le.trans ((singled_card hs).trans hb)
  have ht : sizes b n ⊆ (regularTimes b n D).image g ∪ V.image g := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    by_cases hv : i ∈ V
    · exact mem_union_right _ (mem_image_of_mem _ hv)
    exact mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hi,hv⟩))
  exact (card_le_card ht).trans ((card_union_le _ _).trans (Nat.add_le_add h₁ h₂))

theorem Cycle.tail_three (h : Cycle b n) (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hh : 1 ≤ H) (hr : D ≤ 2^H) (hb : (bases b n).card ≤ 3) (hu : 11*B b ≤ D) (R : ℕ) :
    kept (aboveSize b n (D*R)) b n ≤
      ((H*2)^3+3)*(3*D) + 3*(H+1)*(D*R) := by
  rw [kept_complement]
  let E := events b n \ aboveSize b n (D*R)
  let F := aboveSize b n (D*2)
  have hm : F.card ≤ 3*(H+1) := by
    simpa only [pow_one] using h.fewer_nonfirst hs hd hh hr
      (show (bases b n).card ≤ 1+2 by omega) (by rw [pow_one];omega)
  have hn : (E ∩ F).card ≤ 3*(H+1) := (card_le_card inter_subset_right).trans hm
  have hl : ∑ i ∈ E ∩ F, g i ≤ 3*(H+1)*(D*R) := by
    apply le_trans (b:=∑ _i ∈ E ∩ F, D*R)
    · apply sum_le_sum
      intro i hi
      obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_inter.mp hi).1
      exact le_of_not_gt fun hh => hf (mem_filter.mpr ⟨he,hh⟩)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hn
  have ha : E \ F ⊆ events b n := sdiff_subset.trans sdiff_subset
  have hv := small_size_span (U:=3*D-D) hs ha (by
    intro i hi
    have hh : g i ≤ D*2 :=
      le_of_not_gt fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨ha hi,h⟩)
    omega)
  have hg := (card_le_card (image_mono (f:=g) ha)).trans (size_kinds_all hs hd hh hr hb)
  change ∑ i ∈ E, g i ≤ _
  rw [←sum_inter_add_sum_sdiff E F g,add_comm]
  exact Nat.add_le_add (hv.trans (Nat.mul_le_mul hg (by omega))) hl


def trioWidth (m : ℕ) := 10*(17+m)
def trioRoot (m : ℕ) := 2^(17+m)

theorem trio_cubic (m : ℕ) :
    31 + 3*((trioWidth m * 2)^3+3) ≤ 1024*trioRoot m := by
  unfold trioWidth trioRoot
  induction m with
  | zero => decide
  | succ m ih =>
    rw [←add_assoc,pow_succ 2 (17+m)]
    linarith only [ih,Nat.zero_le m,Nat.zero_le (m^2),Nat.zero_le (m^3)]

theorem trio_expense (hd : 1 ≤ D) (ht : T b n ≤ D)
    (hh : kept (aboveSize b n (D*trioRoot m)) b n ≤
      ((trioWidth m*2)^3+3)*(3*D) + 3*(trioWidth m+1)*(D*trioRoot m)) :
    expense (aboveSize b n (D*trioRoot m)) b n ≤ 2^11*((m+1)*D)*trioRoot m := by
  have hm : 3*(trioWidth m+1) ≤ 1024*(m+1) := by unfold trioWidth;omega
  unfold expense
  unfold T at ht
  linarith only [hd,ht,hh,Nat.mul_le_mul_right D (trio_cubic m),
    Nat.mul_le_mul_right (D*trioRoot m) hm, Nat.zero_le (m*D*trioRoot m)]

theorem Cycle.three_drift (h : Cycle b n) (hb : (bases b n).card ≤ 3)
    (hd : 1 ≤ D) (hu : 11*B b ≤ D) (ht : T b n ≤ D) (hr : D ≤ (trioRoot m)^10) :
    X b < 2^42*((m+1)*D)*trioRoot m := by
  have hs : spans b n (fun _ => D) := by
    intro _ _ i hi j hj _ _
    have := (mem_events.mp hi).1
    have := (mem_events.mp hj).1
    unfold T at ht
    dsimp only;omega
  have hv := h.tail_three hs hd (show 1 ≤ trioWidth m by unfold trioWidth;omega)
    (by unfold trioWidth;rw [mul_comm, pow_mul];exact hr) hb hu (trioRoot m)
  have hc : (aboveSize b n (D*trioRoot m)).card ≤ 33 := by
    simpa only [pow_one] using h.fewer_nonfirst hs hd (by decide : 1 ≤ 10) hr
      (show (bases b n).card ≤ 1+2 by omega)
      (by rw [pow_one];exact hu.trans (Nat.le_mul_of_pos_right _ (by unfold trioRoot;positivity)))
  have hh := Nat.sqrt_le_sqrt hc
  rw [show Nat.sqrt 33=5 by decide +kernel] at hh
  apply (h.precise_drop _).trans_le
  calc
    _ ≤ 2^31*(2^11*((m+1)*D)*trioRoot m) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (trio_expense hd ht hv)
    _ = _ := by ring

end ZeroSpacing
