import ApproxG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


lemma Model.eliminate {p m : ℕ} [Fact p.Prime] {l : Filter ℕ} [l.NeBot]
    {r v A B c d z : ℝ} {F G : ℕ → ℝ → ℝ} {u : ℕ → ℝ}
    (h : Model p m l r v F 0 A) (g : Model p m l r v G 0 B) (ha : A ≠ 0)
    (hl : l ≤ atTop) (hz : 0 < z) (hzr : z < r) (hr : r < 1)
    (hu : Tendsto u l (𝓝 v)) (he : ScLim l z (fun n => F n (u n)) c)
    (hf : ScLim l z (fun n => G n (u n)) d) (hn : ¬ Clean p m z) : c*B = d*A := by
  have hp := hz.trans hzr
  have hex : ∃ k : ℕ, r^(k+1) ≤ z := by
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hz hr
    exact ⟨k,(pow_le_pow_of_le_one hp.le hr.le (Nat.le_succ k)).trans hk.le⟩
  let k := Nat.find hex
  have hk : r^(k+1) ≤ z := Nat.find_spec hex
  have hlt : z < r^k := by
    by_cases h0 : k=0
    · rw [h0,pow_zero];exact hzr.trans hr
    have hh : ¬ r^(k-1+1) ≤ z :=
      Nat.find_min hex (show k-1 < k by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k),not_le] at hh
  have hi := h.initial_fast ha hl hz hzr hr hu he
  obtain ⟨x,hx,hv,herr⟩ := h.correct ha hl hz hr hp hi he k hlt
  have h1 := (h.adjusted hl hr hp hi he hk hv herr).times (tendsto_const_nhds (x := B))
  have h2 := (g.adjusted hl hr hp hi hf hk hv herr).times (tendsto_const_nhds (x := A))
  have hh : ScLim l z (fun n => F n (x n)*B-G n (x n)*A) (c*B-d*A) :=
    (h1.sub h2).congr (fun n => by ring)
  exact sub_eq_zero.mp (hh.small hl hz (((h.exp _ hx).mul (ExpSum.const p m B)).sub
    ((g.exp _ hx).mul (ExpSum.const p m A))) hn)

end
end Granvik
