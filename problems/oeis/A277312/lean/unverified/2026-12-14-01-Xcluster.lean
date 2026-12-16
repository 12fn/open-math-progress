import Xmono
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def Preceding (R p k : ℕ) :=
  ∃ S : Finset ℕ, S.card = 2^(R/10) ∧ ∀ u ∈ S, u.Prime ∧ u ≤ p ∧
    towerCut (R-1)*(p-u) ≤ 2*(R/10)*p ∧
    ∃ v ≤ k, Canonical v ∧ gapPrime v = u ∧ layers v = layers k ∧
      towerCut (R-1)*(k-v) ≤ (R/10)*k

lemma cut_sq {R : ℕ} (hr : 1 ≤ R) : towerCut (R-1)^2 = towerCut R := by
  unfold towerCut
  rw [← pow_mul,← pow_succ,Nat.sub_add_cancel hr]

theorem tile_cluster {R p k : ℕ} (hr : 20 ≤ R)
    (hp : p.Prime) (hp2 : 2 < p) (hk : k < p^2) (he : k - carmichael k = p)
    (ht : Tile (R/10) (layerTest Canonical (layers k)) (tileWidth R) k)
    (hn : R/10 ≤ occ (eligible R) k) : Preceding R p k := by
  obtain ⟨hpk,ho,hs,hnp⟩ := witness_shape hp hp2.ne' hk he
  have hlt := two_lam_lt (by omega) ho hs hnp
  have hd := layers_two (by omega) ho hs hnp
  have hj := cut_sq (by omega : 1 ≤ R)
  obtain ⟨S,hS,hv⟩ := tile_vertices ht hn ((tile_max hr).trans_eq hj.symm)
    hj.le (fun _ h => h.1.1)
  have hi : Set.InjOn gapPrime (S:Set ℕ) :=
    fun v hv' w hw' heq => canonical_unique (hv v hv').1.1 (hv w hw').1.1 heq
  refine ⟨S.image gapPrime,by rw [card_image_of_injOn hi,hS],?_⟩
  intro u hu
  obtain ⟨v,hm,rfl⟩ := mem_image.mp hu
  obtain ⟨hc,hvk,hv',hmono⟩ := hv v hm
  have hl := hmono _ (step_monotone hd).1
  have hgp : gapPrime k = p := he
  have hu' := (hmono _ (step_monotone hd).2).trans_eq hgp
  have hvd : towerCut (R-1)*(k-v) ≤ (R/10)*k := by rw [Nat.mul_sub]; omega
  refine ⟨hc.1.2.1,hu',?_,v,hvk,hc.1,rfl,hc.2,hvd⟩
  have hdist : p-gapPrime v ≤ k-v := by unfold gapPrime; omega
  exact (Nat.mul_le_mul_left _ hdist).trans
    (hvd.trans ((Nat.mul_le_mul_left (R/10) (by omega : k ≤ 2*p)).trans_eq (by ring)))

theorem canonical_regular :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p → LeastRow p k →
      Tile (R/10) (layerTest Canonical (layers k)) (tileWidth R) k ∧ Preceding R p k := by
  apply ((tile_regular Canonical).and eligible_regular).imp
  filter_upwards [eventually_ge_atTop 20] with R hr p hp he h k hk hw hl
  have h2 := (level_ge R).trans_lt (scale_prime he (by omega))
  have hc : Canonical k := by
    unfold Canonical
    rw [show gapPrime k = p from hw]
    exact ⟨(witness_shape hp h2.ne' hk hw).2.2.1,hp,hk,hl⟩
  have ht := h.1 k hk hw hc
  exact ⟨ht,tile_cluster hr hp h2 hk hw ht (h.2 k hk hw)⟩
#print axioms canonical_regular
end OMA.A277312
