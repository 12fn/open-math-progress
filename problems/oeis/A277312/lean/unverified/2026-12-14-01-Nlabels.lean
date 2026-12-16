import Npacket
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma height_cmp {x L ε : ℝ} (_hx : 0 < x) (h : L ≤ x+16)
    (ha : 16 ≤ L) (hm : 64 ≤ ε*L) (he : ε ≤ 1/4) :
    (1/2-ε/2)*L^2 ≤ (1/2-ε/4)*x^2 := by
  have he0 : 0 ≤ ε := by by_contra! h'; nlinarith
  have hp := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ L-16 by linarith) (show L-16 ≤ x by linarith) 2)
    (show 0 ≤ 1/2-ε/4 by linarith)
  linarith only [hp,mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ L),he,
    mul_nonneg he0 (by linarith : 0 ≤ L)]

lemma label_admissible {R k Y : ℕ} {ε : ℝ} (hk : 1 < k) (hy : k ≤ Y)
    (hb : k ≤ peers R * carmichael k)
    (hw : (1/2-ε/2)*(logScale R)^2 ≤ ((carmichael k).primeFactors.card:ℝ))
    (hc : k.primeFactors.card ≤ peers R) :
    packet R k ∈ packetList ε R Y := by
  have h0 := Nat.zero_lt_of_lt hk
  have hl := lam_pos h0
  have hd := carmichael_dvd_totient k
  have ht := Nat.totient_pos.mpr h0
  have he : k.totient / carmichael k ≤ peers R := by
    apply Nat.le_of_mul_le_mul_left _ hl
    rw [Nat.mul_div_cancel' hd,mul_comm]
    exact (Nat.totient_le k).trans hb
  have hg : k * peers R / carmichael k ≤ peers R^2 := by
    apply Nat.le_of_mul_le_mul_right _ hl
    refine (Nat.div_mul_le_self ..).trans ?_
    rw [sq,mul_right_comm (peers R) (peers R)]
    exact Nat.mul_le_mul_right _ hb
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,(lam_le_self h0).trans hy⟩,hw⟩,
    mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ht hd) hl,he⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨card_pos.mpr (Nat.nonempty_primeFactors.mpr hk),hc⟩,
        mem_Icc.mpr ⟨Nat.zero_le _,hg⟩⟩⟩⟩

lemma label_omega {R : ℕ} (hr : 20000 ≤ R) : 10*R ≤ peers R := by
  have h1 : (20000:ℝ) ≤ R := by exact_mod_cast hr
  have h2 := Real.add_one_le_exp (Real.log (peers R))
  rw [Real.exp_log (by exact_mod_cast peers_pos R)] at h2
  have h3 := (log_peers (by omega : 20 ≤ R)).1
  exact_mod_cast (show (10:ℝ)*R ≤ peers R by nlinarith)
#print axioms label_admissible
end OMA.A277312
