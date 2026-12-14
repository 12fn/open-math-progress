import GridBuild
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def nonOne (i : ℕ) : Prop := g i % 3 ≠ 1
def paysThird (i : ℕ) : Prop := 3 ∣ C i ∧ nonOne i ∧ g i ≠ 3

instance (i : ℕ) : Decidable (nonOne i) := by unfold nonOne;infer_instance
instance (i : ℕ) : Decidable (paysThird i) := by unfold paysThird;infer_instance

theorem nonOne_large {i : ℕ} (hi : nonOne i) : 1 < g i := by
  have := g_positive i
  unfold nonOne at hi;omega

theorem nonOne_nine {i : ℕ} (hi : nonOne i) (he : g i ≠ 3) : 9 ≤ g i := by
  have hc := size_clean i
  have := g_positive i
  have ht : ¬2 ∣ g i := fun hd => absurd (hc.of_dvd_left hd) (by decide)
  have hu : ¬5 ∣ g i := fun hd => absurd (hc.of_dvd_left hd) (by decide)
  unfold nonOne at hi;omega

namespace Cycle
variable {b n i : ℕ} (h : Cycle b n)
include h

theorem residue_step (hl : b < i) (hr : i < n) :
    (if nonOne i then 1 else 0) + C (i+1) % 3 ≤ C i % 3 +
      2*(if g i=3 then 1 else 0) + 3*(if paysThird i then 1 else 0) := by
  have hh := h.shift_single hl hr
  have ht := g_positive i
  have hu : 3 ∣ g i → 3 ∣ C i :=
    fun hi => hi.trans (jump_coords.mp (dvd_refl (g i))).2
  split_ifs <;> unfold paysThird nonOne at * <;> omega


theorem third_cost (hl : b < i) (hr : i ≤ n) (hp : paysThird i) :
    3 * gapTime b n i ≤ g i := by
  have hw := h.gap_window hl hr 3 (by decide) hp.1
  have := nonOne_nine hp.2.1 hp.2.2
  omega

theorem interval_residues {t : ℕ} (hl : b < i) (hit : i ≤ t) (ht : t ≤ n) :
    ((Ico i t).filter nonOne).card + C t % 3 ≤ C i % 3 +
      2*((Ico i t).filter fun j => g j=3).card + 3*((Ico i t).filter paysThird).card := by
  induction t,hit using Nat.le_induction with
  | base => simp
  | succ t hit' ih =>
    specialize ih (by omega)
    have he := h.residue_step (by omega : b < t) (by omega)
    have hi' (p : ℕ → Prop) [DecidablePred p] :
        ((Ico i (t+1)).filter p).card = ((Ico i t).filter p).card + (if p t then 1 else 0) := by
      rw [Nat.Ico_succ_right_eq_insert_Ico hit',filter_insert]
      split <;> simp
    rw [hi',hi',hi']
    omega

theorem residue_run {t : ℕ} (hl : b < i) (hit : i ≤ t) (ht : t ≤ n)
    (hw : ∀ j ∈ Ico i t, 1 < g j → 3 < gapTime b n j) :
    ((Ico i t).filter nonOne).card + C t % 3 ≤ C i % 3 := by
  have hn (j) (hj : j ∈ Ico i t) (he : 1 < g j) (hc : 3 ∣ C j) : False := by
    obtain ⟨hx,hy⟩ := mem_Ico.mp hj
    have hg := h.gap_window (by omega : b < j) (by omega) 3 (by decide) hc
    have := hw j hj he
    omega
  have ha : ((Ico i t).filter fun j => g j=3) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hh
    obtain ⟨hj,hg⟩ := mem_filter.mp hh
    exact hn j hj (by omega) (hg ▸ (jump_coords.mp (dvd_refl (g j))).2)
  have hb : ((Ico i t).filter paysThird) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hh
    obtain ⟨hj,hg⟩ := mem_filter.mp hh
    exact hn j hj (nonOne_large hg.2.1) hg.1
  simpa only [ha,hb,card_empty,mul_zero,add_zero] using h.interval_residues hl hit ht


theorem third_pow (hr : RatioFour b n) :
    3^((Ico (b+1) n).filter paysThird).card ≤ X b ^ 4 := by
  have he : (Ico (b+1) n).filter paysThird = (events b n).filter paysThird := by
    ext j
    simp only [mem_filter,mem_events,mem_Ico]
    exact ⟨fun ⟨hh,hp⟩ => ⟨⟨hh,nonOne_large hp.2.1⟩,hp⟩,fun hh => ⟨hh.1.1,hh.2⟩⟩
  rw [he]
  simpa only [one_pow,mul_one] using h.filtered_ratio hr paysThird (A:=3) (D:=1)
    (fun j hj hp => by
      obtain ⟨⟨hl,hu⟩,_⟩ := mem_events.mp hj
      rw [one_mul]
      exact h.third_cost hl hu.le hp)

theorem third_card (hr : RatioFour b n) :
    ((Ico (b+1) n).filter nonOne).card ≤
      2*((Ico (b+1) n).filter fun j => g j=3).card + 3*Nat.log 3 (X b ^ 4) + 2 := by
  have hh := (Nat.le_log_iff_pow_le (by decide : 1 < 3)
    (by have : 0 < X b := by unfold X;omega
        positivity)).mpr (h.third_pow hr)
  have := h.interval_residues (Nat.lt_succ_self _) h.lt le_rfl
  omega

end Cycle
end ZeroSpacing

