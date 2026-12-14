import FineArea
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Fine

def eligible (E : Finset ℕ) (b x i : ℕ) :=
  i ∈ E ∧ 20^x*(21^23*X b) ≤ 21^x*(20^23*g i)

theorem eligible.coarse {E : Finset ℕ} {b x i : ℕ} (he : eligible E b x i) :
    weightAt E b (4*X b) i := by
  have hp : 0 < 20^x*(21^23*X b) := by unfold X; positivity
  have hg : 0 < g i := Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (hp.trans_le he.2))
  exact ⟨he.1,(Nat.lt_two_pow_self (n:=4*X b)).le.trans (Nat.le_mul_of_pos_right _ hg)⟩

theorem ratio_mono {D P d N : ℕ} (hc : 2*21^N*D ≤ 20^N*P) (hd : d ≤ N) :
    2*21^d*D ≤ 20^d*P := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 20^k by positivity)
  calc
    _ ≤ 2*21^d*D*21^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 2*21^(d+k)*D := by rw [pow_add]; ring
    _ ≤ _ := hc
    _ = _ := by rw [pow_add]; ring

theorem ratio_small {D P N : ℕ} (hc : 2*21^N*D ≤ 20^N*P) (hn : 160 ≤ N) :
    1000*D ≤ P := by
  have hu := ratio_mono hc hn
  have hd : 1000*20^160 ≤ 2*21^160 := by decide +kernel
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 20^160 by positivity)
  rw [← mul_assoc,mul_comm _ 1000]
  exact (Nat.mul_le_mul_right D hd).trans hu

set_option maxHeartbeats 800000 in
theorem bound_mass {P D S N d : ℕ} (hp : 0 < P) (hnd : d ≤ N) (hN : 160 ≤ N)
    (hc : 2*21^N * D ≤ 20^N * P)
    (hs : (20^d*21^46)*P^2 ≤ (21^d*20^46)*((P+D)*(D+S))) :
    2783*(20^d*(21^23*P)) < 966*21^d * (20^23*S) := by
  have hd := ratio_mono hc hnd
  have hu := ratio_small hc hN
  have hf : 1000*(P+D) ≤ 1001*P := by omega
  have hv := Nat.mul_le_mul_left (21^d*20^46) (Nat.mul_le_mul_right (D+S) hf)
  have hh : 1000*(20^d*21^46)*P ≤ 1001*(21^d*20^46)*(D+S) := by
    apply Nat.le_of_mul_le_mul_right _ hp
    linarith only [hs,hv]
  have hpos : 0 < 20^d*P := by positivity
  linarith only [hd,hh,hpos]

theorem full_mass {P D S N : ℕ} (hp : 0 < P) (hN : 160 ≤ N)
    (hc : 2*21^N * D ≤ 20^N * P) (hs : P ≤ D+S) :
    2342*(20^42*(21^23*P)) < 966*21^42 * (20^23*S) := by
  have hu := ratio_small hc hN
  linarith only [hu,hs,hp]

end ZeroSpacing.Fine

