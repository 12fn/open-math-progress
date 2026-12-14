import Seven
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def bitSum (b n : ℕ) := ∑ i ∈ events b n, Nat.log 2 (g i)
def volume (b n : ℕ) := ∏ i ∈ events b n, g i

theorem bit_floor {b n : ℕ} (ht : b < n) : K b n ≤ bitSum b n := by
  rw [← card_events ht]
  have hl (i : ℕ) (hi : i ∈ events b n) : 1 ≤ Nat.log 2 (g i) := by
    have hg := (mem_events.mp hi).2
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simpa using (show 2 ≤ g i from hg))
  simpa [bitSum] using sum_le_sum hl

theorem volume_lower (b n : ℕ) : 2^bitSum b n ≤ volume b n := by
  rw [bitSum,← Finset.prod_pow_eq_pow_sum]
  exact prod_le_prod' (fun i hi =>
    Nat.pow_log_le_self 2 (by have := (mem_events.mp hi).2; omega))

theorem bit_root {b n h : ℕ} (ht : b < n) (hl : 8*h ≤ Nat.log 2 (X b)) :
    G b n*(4*h) ≤ bitSum b n := by
  have hb : 2^(4*h) ≤ B b := by
    apply Nat.le_sqrt.mpr
    rw [← sq,← pow_mul,show 4*h*2=8*h by omega]
    have := Nat.pow_le_of_le_log (show X b ≠ 0 by unfold X; omega) hl
    omega
  have hp : 1 ≤ B b := (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans hb
  have hs : overRoot b n ⊆ events b n := by
    intro i hi
    obtain ⟨hi',hg⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi',hp.trans_lt hg⟩
  have hl' (i : ℕ) (hi : i ∈ overRoot b n) : 4*h ≤ Nat.log 2 (g i) := by
    have hg := (mem_filter.mp hi).2
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (hb.trans hg.le)
  have hx := sum_le_sum hl'
  rw [sum_const,smul_eq_mul,root_card ht] at hx
  exact hx.trans (sum_le_sum_of_subset hs)

theorem cube_exp {h : ℕ} (hh : 27 ≤ h) : 2^12*(h+1)^3 ≤ 2^h := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    rw [pow_succ 2 h]
    have hv := Nat.mul_le_mul_left (h*h) hh
    have hx := Nat.mul_le_mul_left h hh
    nlinarith only [ih,hh,hv,hx]

theorem cube_fraction {h : ℕ} (hh : 27 ≤ h) : 25*(h+1)^3 < 36*h^3 := by
  have hv := Nat.mul_le_mul_left (h*h) hh
  have hx := Nat.mul_le_mul_left h hh
  nlinarith only [hh,hv,hx]


namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem cubic_weight (hc : ¬ (X n).Prime) : (Nat.log 2 (X b))^3 < 512*bitSum b n := by
  let L := Nat.log 2 (X b)
  let u := L/8
  have hl : 222 ≤ L := h.log_lower hc
  have hu : 27 ≤ u := by unfold u; omega
  have hu1 : 8*u ≤ L := by unfold u; omega
  have hu2 : L < 8*(u+1) := by unfold u; omega
  have hlp := Nat.pow_le_of_le_log (show X b ≠ 0 by unfold X; omega)
    (show 8*u ≤ Nat.log 2 (X b) from hu1)
  suffices (u+1)^3 ≤ bitSum b n by
    have hv := Nat.pow_lt_pow_left hu2 (by decide : 3 ≠ 0)
    rw [mul_pow] at hv
    exact hv.trans_le (Nat.mul_le_mul_left 512 this)
  by_contra! hw
  have hk : 2^12*(K b n+1) ≤ 2^u :=
    (Nat.mul_le_mul_left _ (show K b n+1 ≤ (u+1)^3 from (bit_floor h.lt).trans_lt hw)).trans
      (cube_exp hu)
  let r := max (G b n).sqrt 2
  have he : 2^(8*u+24) < 2^(10*r+24+2*u) := by
    calc
      _ = 2^(8*u)*2^24 := pow_add _ _ _
      _ < 2^(10*r+24)*(K b n+1)^2*2^24 :=
        Nat.mul_lt_mul_of_pos_right (hlp.trans_lt (h.precise_large hc)) (by decide)
      _ = 2^(10*r+24)*(2^12*(K b n+1))^2 := by rw [mul_pow]; ring
      _ ≤ 2^(10*r+24)*(2^u)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _)
      _ = 2^(10*r+24+2*u) := by rw [← pow_mul,← pow_add]; congr 1; omega
  have hr : 8*u+24 < 10*r+24+2*u := lt_of_not_ge fun hh =>
    not_lt_of_ge (Nat.pow_le_pow_right (by decide) hh) he
  have hg : 3*u < 5*(G b n).sqrt := by unfold r at hr; omega
  have hg2 : 9*u^2 < 25*G b n := by
    have hv := Nat.pow_lt_pow_left hg (by decide : 2 ≠ 0)
    rw [mul_pow,mul_pow,sq (G b n).sqrt] at hv
    exact hv.trans_le (Nat.mul_le_mul_left 25 (Nat.sqrt_le _))
  have hm := Nat.mul_lt_mul_of_pos_right hg2 (show 0 < 4*u by omega)
  linarith only [hw,cube_fraction hu,hm,bit_root h.lt (h:=u) hu1]

end Cycle
end ZeroSpacing
