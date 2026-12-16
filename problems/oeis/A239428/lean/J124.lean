import J123
namespace A239428.Local
open OMA.S_oeis_a239428 Finset Frequency Filter
open Triple (order)
open A239428.Basis (defect)
open Sift hiding cost
open Cyclic (Pack)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

open Triple (depth)

theorem short_gate (hH : 0 < H) (hk : 1600 ≤ order N)
    (hm : N ≤ 16*(order N)^2*(short N H).card) :
    ∃ A ⊆ good N (2*N),
      (∀ q ∈ primes (2*H+8) (depth (order N)), (support A q).card + 2 ≤ q) ∧
      coeff H*N ≤ A.card * log (depth (order N)) ^ 2 := by
  have hn := show 0 < N by have : order N ≤ N := Nat.log_le_self _ _;omega
  have sub : short N H ⊆ enters N := by
    intro x hx
    simp only [short,mem_filter] at hx
    exact hx.1
  let J := Icc 1 H ×ˢ (univ : Finset Bool)
  let C := fun z : ℕ × Bool => (short N H).filter (gateAt z.1 z.2)
  have hY : depth (order N) ≤ N := (Nat.le_self_pow (by decide : 80 ≠ 0) _).trans
    (Triple.depth_pow hn)
  have hj : J.card = H*2 := by simp [J,Nat.card_Icc]
  have hs : short N H ⊆ J.biUnion C := by
    intro x hx
    have hx₁ := hx
    simp only [short,mem_filter] at hx₁
    obtain ⟨j,hj,b,hb⟩ := hx₁.2
    exact mem_biUnion.mpr ⟨(j,b),mem_product.mpr ⟨hj,mem_univ _⟩,mem_filter.mpr ⟨hx,hb⟩⟩
  have hc : (short N H).card ≤ ∑ z ∈ J, (C z).card :=
    (card_le_card hs).trans card_biUnion_le
  obtain ⟨z,hz,hmx⟩ := exists_max_image J (fun z => (C z).card)
    (card_pos.mp (by rw [hj];omega))
  have ht := hc.trans (sum_le_card_nsmul J _ _ hmx)
  rw [smul_eq_mul,hj] at ht
  refine ⟨C z,(filter_subset ..).trans (sub.trans (filter_subset ..)),?_,?_⟩
  · intro p hp
    have hj' := mem_Icc.mp (mem_product.mp hz).1
    obtain ⟨ha,hb,hc⟩ := prime_info.mp hp
    apply two_roots (j := z.1) (b := z.2) ha (by omega) (by omega)
    intro x hx
    obtain ⟨hx,hg⟩ := mem_filter.mp hx
    have he := enter_info hn (sub hx)
    exact ⟨by omega,he.2.2.2,hg⟩
  · have he : (N:ℝ) ≤ 16*(order N:ℝ)^2*(H*2*(C z).card) := by
      exact_mod_cast hm.trans (Nat.mul_le_mul_left _ ht)
    have hl := pow_le_pow_left₀ (Nat.cast_nonneg (order N)) (Triple.depth_log hk) 2
    rw [coeff,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ 16 by norm_num)) (by positivity)),
      show (0:ℝ) ≤ H*(C z).card*log (depth (order N))^2 by positivity]


end
end A239428.Local
