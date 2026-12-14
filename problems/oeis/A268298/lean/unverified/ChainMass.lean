import ChainSigns
open Finset OMA.S_oeis_a268298
namespace A268298

lemma chain_mass_neg {u v b r : ℕ} (hu : b < u) (hv : Odd v) (hv' : 3 ≤ v)
    (hl : 5*u ≤ v*2^r) (hh : u*2^(r+1) < 4*v) :
    tailMass (u*v*2^(r+1)) b < -1*chain (r+1) u v := by
  have h := even_block_margin (f:=u) (g:=1) (r:=r) hv hv' (by omega) (by decide)
    (by rwa [mul_one]) (by rwa [mul_one])
  simp only [mul_one] at h
  have hp : u*v*2^(r+1)=u*(2*(v*2^r)) := by ring
  have hm := mass_lt (P:=u*v*2^(r+1)) (by rw [hp];nlinarith [Nat.mul_le_mul_left u hl]) hu
  rw [mag_prod (by omega : 0 < u) hp] at hm
  unfold chain
  omega

lemma chain_mass_pos {u v b : ℕ} (hb : b < u/2) (hu : 15 ≤ u) (ho : Odd u)
    (hl : 2*u < v) (hh : v ≤ 4*u) :
    tailMass (u*v*2^1) b < 1*chain 1 u v := by
  have ht := twice_peak hu hl hh
  have hf : G (2*v) u = (↑((2*v).choose (u-1)):ℤ) := by
    rw [G_F (by omega) (by omega),F_odd _ ho]
  have h := last_term (D:=u) (l:=2*v) (by omega) (by omega)
  rw [mag_prod (by omega : 0 < u) (show u*(2*v)=u*(2*v) by rfl)] at h
  have h' : 9*(u/2)^2 ≤ u*(2*v) := by
    nlinarith [Nat.pow_le_pow_left (by omega : 2*(u/2) ≤ u) 2]
  have hm := mass_lt h' hb
  have hs : chain 1 u v = G (2*v) u - G (2*u) v := by
    simp only [chain,sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,
      pow_one,pow_zero,mul_one,mul_comm u 2,mul_comm v 2]
    rw [G_swap v,sub_eq_add_neg]
  rw [hs,hf,show u*v*2^1=u*(2*v) by ring]
  have := le_abs_self (G (2*u) v)
  omega
