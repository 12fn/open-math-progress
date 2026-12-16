import Nbudget
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def packet (R k : ℕ) :=
  (carmichael k, k.totient / carmichael k, k.primeFactors.card, k * peers R / carmichael k)

noncomputable def packetList (ε : ℝ) (R Y : ℕ) :=
  denseGap ε R Y ×ˢ Icc 1 (peers R) ×ˢ Icc 1 (peers R) ×ˢ Icc 0 (peers R ^ 2)

def packetHits (R Y : ℕ) (a : ℕ × ℕ × ℕ × ℕ) :=
  (Nat.primesLE Y).filter fun p =>
    let k := p + a.1
    k < p^2 ∧ Squarefree k ∧ packet R k = a

noncomputable def packetFirst (ε : ℝ) (R Y : ℕ) :=
  (packetList ε R Y).biUnion fun a => firstTerms (largeClass ε R) (packetHits R Y a)

lemma packetFirst_card {R Y : ℕ} (hr : 20 ≤ R) (ε : ℝ) :
    (packetFirst ε R Y).card ≤ peers R ^ 5 * largeClass ε R * (denseGap ε R Y).card := by
  have hh := sum_le_sum (s:=packetList ε R Y) fun a _ =>
    firstTerms_le (largeClass ε R) (packetHits R Y a)
  refine card_biUnion_le.trans (hh.trans ?_)
  rw [sum_const,smul_eq_mul,packetList,card_product,card_product,card_product]
  simp only [Nat.card_Icc,Nat.add_sub_cancel,Nat.sub_zero]
  have h1 : 2 ≤ peers R := by
    have : 0 < R/10 := by omega
    exact Nat.le_self_pow (by positivity) _
  have h2 : peers R^2 + 1 ≤ peers R^3 := by nlinarith [sq_nonneg (peers R)]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)))) (by exact le_of_eq (by ring))

lemma logScale_top : Tendsto logScale atTop atTop :=
  tendsto_atTop_mono le_logScale tendsto_natCast_atTop_atTop

lemma packetFirst_light {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/4) : Light (packetFirst ε) := by
  intro C hc
  have hm := (Real.tendsto_log_atTop.comp logScale_top).eventually (eventually_ge_atTop (20/ε))
  filter_upwards [eventually_ge_atTop 20,log_size_top.eventually (eventually_ge_atTop 1),
    hm,light_factor hc] with R hr hx hm hf Y _ hy
  have hs := denseGap_count he hr hy hx (by rw [mul_comm]; exact (div_le_iff₀ hε).mp hm)
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (packetFirst_card (Y:=Y) hr ε)
  push_cast at ht
  refine (mul_le_mul hf ht (by positivity) (Real.exp_pos _).le).trans ?_
  rwa [← mul_assoc]
#print axioms packetFirst_light
end OMA.A277312
