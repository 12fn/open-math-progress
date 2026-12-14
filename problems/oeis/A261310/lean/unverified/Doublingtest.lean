import Sparse
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem extend_runs {A B : ℕ → Prop} {L d r : ℕ} (ha : shortRuns b n A L)
    (hr : d*L < r) (hd : ∀ x, 1 < x → B x → ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ x)
    (hb : ∀ x, B x → A x ∨ r ∣ x) : shortRuns b n B (2*L) := by
  classical
  intro u t hu hut ht hf
  let E := (Ico u t).filter (fun i => 1 < g i ∧ ¬ A (g i))
  have mem (i : ℕ) : i ∈ E ↔ (u ≤ i ∧ i < t) ∧ 1 < g i ∧ ¬ A (g i) := by simp [E]
  have hv {i : ℕ} (hi : i ∈ E) : r ∣ g i := by
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := (mem i).mp hi
    exact (hb _ (hf i h1 h2 h3)).resolve_left h4
  have hn {i j : ℕ} (hi : i ∈ E) (hj : j ∈ E) (hij : i < j) : False := by
    let F := E.filter (· < j)
    have hn : F.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hij⟩⟩
    let k := F.max' hn
    have hk : k ∈ F := max'_mem _ _
    obtain ⟨hke,hkj⟩ := mem_filter.mp hk
    obtain ⟨⟨h1,h2⟩,h3,_⟩ := (mem k).mp hke
    obtain ⟨⟨h4,h5⟩,h6,_⟩ := (mem j).mp hj
    have hlen : J j < J (k+1)+L := by
      apply ha _ _ (by omega) hkj (by omega)
      intro m hm hm' hgm
      by_contra hbad
      have hmf : m ∈ F := mem_filter.mpr
        ⟨(mem m).mpr ⟨⟨by omega,by omega⟩,hgm,hbad⟩,hm'⟩
      have hh : m ≤ k := le_max' _ _ hmf
      omega
    rw [J.eq_2 k,if_pos h3] at hlen
    have hel := h.elapsed (d:=d) (hu.trans_le h1) hkj.le (h5.trans_le ht) h3 h6
      (fun m hm hm' hgm => hd _ hgm (hf m (by omega) (by omega) hgm))
    have hl := Nat.mul_le_mul_right d (show J j ≤ J k+L by omega)
    rw [Nat.add_mul,mul_comm L] at hl
    have := spacing_dvd (hv hke) (hv hj) hkj
    omega
  have hc : E.card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (hn hi hj h)
    · exact h
    · exact False.elim (hn hj hi h)
  have hh := ha.bound hu hut ht E (fun i hi => ((mem i).mp hi).1) (by
    intro i hi hit hgi hi'
    by_contra hv
    exact hi' ((mem i).mpr ⟨⟨hi,hit⟩,hgi,hv⟩))
  have hl := Nat.mul_le_mul_left L (show E.card+1 ≤ 2 by omega)
  omega

end Cycle
end ZeroSpacing

