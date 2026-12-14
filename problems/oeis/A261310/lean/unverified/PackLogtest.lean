import ShortM
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem pack_exponent {M e k a : ℕ} (hc : ¬(X n).Prime) (he : 0 < e)
    (hm : M ≠ 0) (hk : K b n+1 ≤ 2^k) (r : ℕ) (ha : M^(e+1) ≤ (2^a)^(4*e+2)) :
    Nat.log 2 (X b) < 2*(outside b n M (2^r)).card+4*e+12+4*k+2*r+2*a := by
  let w := (outside b n M (2^r)).card
  let d := w+2*e+4+2*k+r+a
  have hb : 10 ≤ B b := Nat.le_sqrt.mpr (by unfold X; omega)
  have hs : B b^2 ≤ 12*X b := by
    rw [sq]
    apply (Nat.sqrt_le _).trans
    have := h.pos
    unfold X; omega
  have ht : T b n ≤ 2^k*B b :=
    (h.time_bound hc).trans (Nat.mul_le_mul_right _ hk)
  have h1 : K b n*(2^r*(2^a*T b n)) ≤ 2^(2*k+r+a)*B b := by
    calc
      _ ≤ 2^k*(2^r*(2^a*(2^k*B b))) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht))
      _ = _ := by rw [pow_add,pow_add,two_mul,pow_add]; ring
  have hv : 6 ≤ 2^(2*k+r+a) := by
    have := h.jumps387 hc
    exact le_trans (by omega : 6 ≤ 2^k) (Nat.pow_le_pow_right (by decide) (by omega))
  have hv' := Nat.mul_le_mul_right (B b) hv
  have h2 : X b ≤ 2^d*B b := by
    apply (h.packed_bound (R:=2^r) hc he hm ha).trans
    calc
      _ ≤ 2^(w+2*e)*(2^4*(2^(2*k+r+a)*B b)) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = _ := by
        rw [show d=w+2*e+(4+(2*k+r+a)) by unfold d; omega,
          pow_add _ (w+2*e),pow_add _ 4]
        ring
  have hp : 0 < X b := by unfold X; omega
  apply log_from_power hp
  apply Nat.lt_of_mul_lt_mul_right
  calc
    X b * X b = (X b)^2 := (sq _).symm
    _ ≤ (2^d*B b)^2 := Nat.pow_le_pow_left h2 _
    _ ≤ (2^d)^2*(12*X b) := by rw [mul_pow];exact Nat.mul_le_mul_left _ hs
    _ < (2^d)^2*(2^4*X b) := Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_right (by decide) hp) (by positivity)
    _ = 2^(2*w+4*e+12+4*k+2*r+2*a)*X b := by
      rw [← pow_mul,← mul_assoc,← pow_add]
      congr 2
      unfold d
      omega

theorem pack_log {M e k : ℕ} (hc : ¬(X n).Prime) (he : 0 < e)
    (hm : M ≠ 0) (hk : K b n+1 ≤ 2^k) (r : ℕ) :
    (2*e+1)*Nat.log 2 (X b) < (e+1)*(Nat.log 2 M+1) +
      (2*e+1)*(2*(outside b n M (2^r)).card+4*e+14+4*k+2*r) := by
  let m := Nat.log 2 M
  let a := (m+1)*(e+1)/(4*e+2)+1
  have ha : M^(e+1) ≤ (2^a)^(4*e+2) := by
    apply (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le _).trans
    rw [← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.lt_mul_div_succ _ (by omega : 0 < 4*e+2)).le.trans_eq (Nat.mul_comm _ _)
  have h1 := Nat.mul_lt_mul_of_pos_left (h.pack_exponent hc he hm hk r ha)
    (show 0 < 2*e+1 by omega)
  have h2 : a*(4*e+2) ≤ (m+1)*(e+1)+(4*e+2) := by
    unfold a; rw [add_mul,one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  unfold m at *
  linarith only [h1,h2]


theorem common_lower {M : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ 1000)
    (hm : M ≠ 0) (hf : ∀ i ∈ events b n, g i ∣ M) : 2^50*X b < M := by
  have hx : outside b n M (2^0) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi,hl⟩ := mem_filter.mp hi
    rw [Nat.gcd_eq_left (hf i hi),pow_zero,one_mul] at hl
    omega
  have hp := h.pack_log hc (by decide : 0 < 4) hm (by omega : K b n+1 ≤ 2^10) 0
  rw [hx,card_empty] at hp
  have hl := h.log_lower hc
  have hq : 50+(Nat.log 2 (X b)+1) ≤ Nat.log 2 M := by omega
  calc
    _ < 2^50*2^(Nat.log 2 (X b)+1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
    _ = 2^(50+(Nat.log 2 (X b)+1)) := (pow_add _ _ _).symm
    _ ≤ M := Nat.pow_le_of_le_log hm hq

theorem outside_lower {M : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ 1000)
    (hm : M ≠ 0) (hs : M ≤ X b) (r : ℕ) : 15 ≤ (outside b n M (2^r)).card + r := by
  have hp := h.pack_log hc (by decide : 0 < 4) hm (by omega : K b n+1 ≤ 2^10) r
  have hl := h.log_lower hc
  have hv := Nat.log_mono_right (b:=2) hs
  omega

end Cycle
end ZeroSpacing

