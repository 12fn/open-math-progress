import OuterBounds
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

variable {m k M : ℕ}

def CutCover (b n : ℕ) (E : Finset ℕ) (M : ℕ) : Prop :=
  ∀ u v, b < u → u ≤ v → v ≤ n → (∀ i, u ≤ i → i < v → i ∉ E) →
    ∃ c : ℕ, 0 < c ∧ c ≤ M ∧ ∀ i, u ≤ i → i < v → 1 < g i → g i ∣ c

theorem fixed_cover (hp : 0 < m) (hm : m ≤ M)
    (hf : ∀ i ∈ events b n, i ∉ E → g i ∣ m) : CutCover b n E M := by
  intro u v hu _ hv hh
  exact ⟨m,hp,hm,fun i hi hj hg => hf i
    (mem_events.mpr ⟨⟨hu.trans_le hi,hj.trans_le hv⟩,hg⟩) (hh _ hi hj)⟩

theorem kept_drift (hu : b < u) (hv : u ≤ v) :
    kept E b v ≤ kept E b u + 2*drift u v := by
  induction v,hv using Nat.le_induction with
  | base => simp [drift]
  | succ v hv ih =>
    rw [next_kept E (hu.trans_le hv),drift,sum_Ico_succ_top hv]
    unfold drift at ih
    split <;> omega

namespace Cycle
variable (h : Cycle b n)
include h

theorem covered_gap (hc : CutCover b n E M) (hu : b < u) (hl : u ≤ v) (hv : v ≤ n)
    (he : ∀ i, u ≤ i → i < v → i ∉ E) :
    kept E b v ≤ kept E b u + 2*M := by
  obtain ⟨m,hp,hm,hd⟩ := hc u v hu hl hv he
  obtain ⟨l,hr,hw⟩ := h.full_record hu hl hv
  have hh : distance l < m := by
    apply hw.under _ hp
    intro r hmem
    obtain ⟨i,hi,hj,hg,rfl⟩ := hr.mem hmem
    exact hd i hi hj hg
  rw [hr.displacement] at hh
  exact (kept_drift hu hl).trans (by omega)

theorem covered_prefix (hc : CutCover b n E M) (ht : b < t) (hn : t ≤ n) :
    kept E b t ≤ (ignored E t+1)*(2*M) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    let L := E.filter fun i => b < i ∧ i < t
    by_cases hl : L.Nonempty
    · let i := L.max' hl
      have hi : i ∈ L := max'_mem _ _
      obtain ⟨hi',hu,hv⟩ := mem_filter.mp hi
      have hh := h.covered_gap hc (show b < i+1 by omega) hv hn (by
        intro j hj hq hm
        have : j ≤ i := le_max' L j (mem_filter.mpr ⟨hm,by omega,hq⟩)
        omega)
      rw [next_kept E hu,if_neg (by simp [hi'])] at hh
      have hp := Nat.mul_le_mul_right (2*M) (mono_ignored E hv)
      rw [next_ignored,if_pos hi'] at hp
      specialize ih i hv hu (hv.le.trans hn)
      rw [Nat.succ_mul]
      omega
    have hh := h.covered_gap hc (by omega : b < b+1) ht hn (by
      intro i hi hj he;exact hl ⟨i,mem_filter.mpr ⟨he,hi,hj⟩⟩)
    rw [show kept E b (b+1) = 0 by simp [kept]] at hh
    rw [Nat.succ_mul]
    omega

theorem covered_kept (hc : CutCover b n E M) : kept E b n ≤ (E.card+1)*(2*M) :=
  (h.covered_prefix hc h.lt le_rfl).trans (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (card_filter_le _ _) _))

end Cycle
end ZeroSpacing

