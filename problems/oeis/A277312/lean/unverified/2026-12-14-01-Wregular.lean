import Wbudget
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


theorem tile_regular (P : ℕ → Prop) :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p → P k →
      Tile (R/10) (layerTest P (layers k)) (tileWidth R) k := by
  classical
  obtain ⟨s,hs,ha⟩ := peers_scale
  refine ⟨_,hs.union (tileOut_light P),?_⟩
  filter_upwards [ha,eventually_ge_atTop 1] with R h hr p hp he Y hpY hy hout k hk hw hkP
  rw [mem_union,not_or] at hout
  have h2 := (level_ge R).trans_lt (scale_prime he hr)
  obtain ⟨hpk,ho,hsk,hn⟩ := witness_shape hp h2.ne' hk hw
  have ht := two_lam_lt (by omega) ho hsk hn
  have hd := in_layers (by omega) ho hsk hn (by omega : k ≤ Y) (h p hp he Y hpY hy hout.1 k hk hw)
  obtain ⟨hd,hd'⟩ := mem_Icc.mp hd
  by_contra hh
  exact hout.2 (mem_biUnion.mpr ⟨layers k,mem_Icc.mpr ⟨hd,(le_min_iff.mp hd').1⟩,
    mem_image.mpr ⟨k,failedTiles_mem ⟨mem_Icc.mpr ⟨by omega,by omega⟩,⟨hkP,rfl⟩,hh⟩,hw⟩⟩)

lemma tile_max_nat {R : ℕ} (hr : 20 ≤ R) : R^2 * 4^(R/10) ≤ (2:ℕ)^R := by
  have h : R^2 ≤ (2:ℕ)^(R/2) := by
    have h' (n : ℕ) (hn : 10 ≤ n) : (2*n+1)^2 ≤ (2:ℕ)^n := by
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ n hn ih =>
        rw [pow_succ 2 n]
        nlinarith
    refine le_trans ?_ (h' (R/2) (by omega))
    exact Nat.pow_le_pow_left (by omega) _
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma tile_max {R : ℕ} (hr : 20 ≤ R) :
    tileWidth R ^ (4^(R/10) : ℕ) ≤ towerCut R := by
  rw [tileWidth,towerCut,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (tile_max_nat hr)

lemma occ_remove {m q R : ℕ} (hm : 0 < m) (hq : q.Prime) :
    occ (eligible R) (m*q) ≤ occ (eligible R) m + 1 := by
  classical
  unfold occ
  have h : ((m*q).primeFactors.filter (eligible R)) ⊆
      insert q (m.primeFactors.filter (eligible R)) := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rw [Nat.primeFactors_mul hm.ne' hq.ne_zero,hq.primeFactors] at hx
    rcases mem_union.mp hx with h|h
    · exact mem_insert_of_mem (mem_filter.mpr ⟨h,he⟩)
    exact mem_insert.mpr (.inl (mem_singleton.mp h))
  exact (card_le_card h).trans (card_insert_le ..)
#print axioms tile_regular
#print axioms tile_max
end OMA.A277312
