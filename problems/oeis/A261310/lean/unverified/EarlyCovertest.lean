import CutMin
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

namespace Cycle
variable (h : Cycle b n)
include h

theorem inside_cover (hj : j ≤ n) (hb : b < j) (he : CutCover b j E (B b)) :
    kept E b j ≤ (E.card+1)*(2*B b) := by
  let L := E ∪ Ico j n
  have hL : CutCover b n L (B b) := by
    intro u v hu ht hv hf
    by_cases huj : j ≤ u
    · have huv : u=v := by
        by_contra hh
        exact hf u le_rfl (by omega) (mem_union_right _ (mem_Ico.mpr ⟨huj,by omega⟩))
      subst v
      obtain ⟨m,hp,hm,_⟩ := he j j hb le_rfl le_rfl (by intro i hi hi';omega)
      exact ⟨m,hp,hm,fun i hi hj => by omega⟩
    have hvj : v ≤ j := by
      by_contra! hh
      exact hf j (by omega) hh (mem_union_right _ (mem_Ico.mpr ⟨le_rfl,by omega⟩))
    exact he u v hu ht hvj (fun i hi hi' h => hf i hi hi' (mem_union_left _ h))
  have hh := h.covered_prefix hL hb hj
  have hu : ignored L j ≤ E.card := by
    apply card_le_card
    intro i hi
    obtain ⟨hi,hl⟩ := mem_filter.mp hi
    exact (mem_union.mp hi).resolve_right fun h => hl.not_ge (mem_Ico.mp h).1
  have hx : kept E b j = kept L b j := by
    unfold kept
    apply sum_congr rfl
    intro i hi
    have hni : i ∉ Ico j n := fun h => (mem_Ico.mp hi).2.not_ge (mem_Ico.mp h).1
    simp [L,hni]
  rw [hx]
  exact hh.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hu _))

theorem prefix_cut_cost (hi : j ∈ events b n) (he : CutCover b j E (B b)) :
    expense (fast b j 12) b j ≤ 2^14*(E.card+1)*B b := by
  obtain ⟨⟨hl,hr⟩,hg⟩ := mem_events.mp hi
  have hp : 1 < C j := by unfold C X;omega
  have hq := (Nat.minFac_prime hp.ne').one_lt
  have hsq : (C j).minFac ≤ B b :=
    (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self hp.le (h.jump_comp hl hr hg))).trans
      (Nat.sqrt_le_sqrt (h.candidate_cap hl hr.le))
  have ht := h.duration_at E hl hr.le hq (Nat.minFac_dvd _)
  have hv := Nat.mul_le_mul_right (B b) (show ignored E j ≤ E.card from card_filter_le _ _)
  have hu := h.inside_cover hr.le hl he
  have hm := kept_split b j 12 E
  have hb : 1 ≤ B b := by omega
  unfold expense
  linarith only [hsq,ht,hv,hu,hm,hb,Nat.mul_le_mul_left E.card hb,Nat.zero_le E.card]

end Cycle
end ZeroSpacing

