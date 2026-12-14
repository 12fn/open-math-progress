import HalfCross
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def mirror (r t d : ℕ) := r + 12*t - 2 + 2*d

theorem size_X (i : ℕ) : g i ∣ X i := Nat.gcd_dvd_right _ _
theorem size_value (i : ℕ) : g i ∣ a i := Nat.gcd_dvd_left _ _
theorem size_clean (i : ℕ) : (g i).Coprime 10 := (x_coprime i).of_dvd_left (size_X _)

theorem size_time {i k : ℕ} (hik : i ≤ k) : (g i).gcd (g k) ∣ k-i := by
  have hi := (Nat.gcd_dvd_left (g i) (g k)).trans (size_X i)
  have hk := (Nat.gcd_dvd_right (g i) (g k)).trans (size_X k)
  exact x_time_mod hik ((x_coprime i).of_dvd_left hi)
    ((Nat.modEq_zero_iff_dvd.mpr hi).trans (Nat.modEq_zero_iff_dvd.mpr hk).symm)

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem mirror_left {i j : ℕ} (hi : b ≤ i) (hl : i < j) (hn : j ≤ n)
    (hd : 2 * a j = X j + g j) :
    g i ∣ mirror (g j) (j-i) (drift (i+1) j) := by
  have he := h.shift_candidate (by omega : b < i+1) hl hn
  have ha : X i + mirror (g j) (j-i) (drift (i+1) j) = 2 * a (i+1) := by
    unfold C X at he
    unfold X at hd
    unfold mirror X
    omega
  apply (Nat.dvd_add_iff_right (size_X i)).mpr
  rw [ha,h.post_eq hi (by omega)]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _


theorem mirror_right {j k : ℕ} (hl : b < j) (hr : j < k) (hk : k ≤ n)
    (hd : 2 * a j = X j + g j) :
    g k = Nat.gcd (mirror (g j) (k-j) (drift (j+1) k)) (X k) := by
  have he := h.shift_candidate (by omega : b < j+1) hr hk
  have hv := h.advance hl (hr.trans_le hk)
  have ha : mirror (g j) (k-j) (drift (j+1) k) + 2 * a k = X k := by
    unfold C X at he
    unfold X at hd
    unfold mirror X
    omega
  have hp : Nat.Coprime 2 (X k) :=
    (x_coprime k).symm.of_dvd_left (by decide)
  rw [g,←hp.gcd_mul_left_cancel,←ha,Nat.gcd_add_self_right,Nat.add_comm (mirror _ _ _) (2 * a k),
    Nat.gcd_add_self_right,Nat.gcd_comm]

theorem mirror_pair {i j k : ℕ} (hi : b ≤ i) (hl : i < j) (hr : j < k) (hk : k ≤ n)
    (hd : 2 * a j = X j + g j) (he : j-i=k-j)
    (hs : drift (i+1) j = drift (j+1) k) :
    g i * g k ∣ (k-j) * mirror (g j) (k-j) (drift (j+1) k) := by
  have hm := h.mirror_left hi hl (by omega) hd
  rw [he,hs] at hm
  have hv : g k ∣ mirror (g j) (k-j) (drift (j+1) k) := by
    rw [h.mirror_right (by omega) hr hk hd];exact Nat.gcd_dvd_left _ _
  rw [←Nat.gcd_mul_lcm]
  apply Nat.mul_dvd_mul _ (Nat.lcm_dvd hm hv)
  have hc := (size_clean i).of_dvd_left (Nat.gcd_dvd_left (g i) (g k))
  apply (hc.of_dvd_right (by decide : 2 ∣ 10)).dvd_of_dvd_mul_left
  rw [show 2*(k-j)=k-i by omega]
  exact size_time (by omega)


theorem mirror_immediate {i : ℕ} (hi : b ≤ i) (hk : i+2 ≤ n)
    (hd : 2 * a (i+1) = X (i+1) + g (i+1)) :
    g i * g (i+2) ∣ g (i+1) + 10 := by
  have h1 : drift (i+1) (i+1) = 0 := by simp [drift]
  have h2 : drift (i+1+1) (i+2) = 0 := by simp [drift]
  have hm := h.mirror_pair hi (Nat.lt_succ_self _) (Nat.lt_succ_self _) hk hd
    (by omega) (h1.trans h2.symm)
  rw [h2,show i+2-(i+1)=1 by omega,one_mul,mirror,
    show g (i+1)+12*1-2+2*0=g (i+1)+10 by omega] at hm
  exact hm

end Cycle
end ZeroSpacing

