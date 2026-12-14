import R3bb
open OMA.S_oeis_a262954
namespace A262954

namespace Bands
open Finset Sift Bilinear
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p : ℕ} {f : ℕ → ℚ} {A M : ℚ}

open DivSum
variable {X K i b : ℕ}
open scoped Classical

variable {D R k l a : ℕ}
open Straight (near)

def leftEnd (R L k : ℕ) := (L+k)*R/L
def rightEnd (D R L k : ℕ) := (D*L-1)/((L+k)*R)
def overlap (D R L b m k : ℕ) :=
  m ≤ leftEnd R L k ∧ b/m ≤ rightEnd D R L k

theorem leftEnd_iff (hL : 0 < L) :
    m ≤ leftEnd R L k ↔ L*m ≤ (L+k)*R := by
  rw [leftEnd,Nat.le_div_iff_mul_le hL,mul_comm]

theorem rightEnd_iff (hD : 0 < D) (hR : 0 < R) (hL : 0 < L) :
    m ≤ rightEnd D R L k ↔ (L+k)*R*m < D*L := by
  rw [rightEnd,Nat.le_div_iff_mul_le (by positivity),mul_comm m]
  have : 0 < D*L := by positivity
  omega

theorem covers (hR : 0 < R) (hL : 0 < L) (hb : 0 < b) (hb' : b ≤ D)
    (hm : m ∣ b) (k : ℕ) :
    m ≤ leftEnd R L k ∨ b/m ≤ rightEnd D R L k := by
  rw [leftEnd_iff hL,rightEnd_iff (hb.trans_le hb') hR hL]
  apply or_iff_not_imp_left.mpr
  intro h
  have hp := Nat.pos_of_dvd_of_pos hm hb
  have hq := Nat.div_pos (Nat.le_of_dvd hb hm) hp
  calc
    _ < L*m*(b/m) := Nat.mul_lt_mul_of_pos_right (lt_of_not_ge h) hq
    _ = b*L := by rw [mul_assoc,Nat.mul_div_cancel' hm,mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ hb'

theorem one_overlap (hR : 0 < R) (hL : 0 < L) (hb : 0 < b) (hb' : b ≤ D)
    (hg : 2*L*(D-b) ≤ D) (hm : m ∣ b)
    (hk : k < L) (hl : l < L) (h₁ : overlap D R L b m k)
    (h₂ : overlap D R L b m l) : k = l := by
  suffices h : ∀ a c, c < L → overlap D R L b m a → overlap D R L b m c → c ≤ a by
    exact le_antisymm (h l k hk h₂ h₁) (h k l hl h₁ h₂)
  intro a c hc ha hc'
  by_contra! ht
  have he := (leftEnd_iff hL).mp ha.1
  have hf := (rightEnd_iff (hb.trans_le hb') hR hL).mp hc'.2
  have hv := Nat.mul_lt_mul_of_pos_right hf (Nat.pos_of_dvd_of_pos hm hb)
  rw [mul_assoc _ (b/m),Nat.div_mul_cancel hm] at hv
  have hy := (Nat.mul_le_mul_right (D-b) (by omega : L+c ≤ 2*L)).trans hg
  rw [Nat.mul_sub] at hy
  have hz : (L+a)*D ≤ (L+c)*b := by
    have hh := Nat.mul_le_mul_right D (by omega : L+a+1 ≤ L+c)
    rw [Nat.add_mul,one_mul] at hh
    omega
  have hu := Nat.mul_le_mul_right R hz
  nlinarith only [hu,hv,Nat.mul_le_mul_left D he]


def pref (Y m : ℕ) : ℝ := if m ≤ Y then (chi 1 m:ℝ) else 0
def defect (D R L b m k : ℕ) : ℝ :=
  pref (leftEnd R L k) m + pref (rightEnd D R L k) (b/m) - (chi 1 m:ℝ)

theorem defect_sum (hR : 0 < R) (hL : 0 < L) (hb : 0 < b) (hb' : b ≤ D)
    (hg : 2*L*(D-b) ≤ D) (ho : b%8=1) (hm : m ∣ b) :
    ∑ k ∈ range L, |defect D R L b m k| ≤ 1 := by
  have h (k : ℕ) : |defect D R L b m k| =
      if overlap D R L b m k then (1:ℝ) else 0 := by
    have he := covers hR hL hb hb' hm k
    have hi : |(chi 1 m:ℝ)| = 1 := by unfold chi; split <;> norm_num
    rw [defect,pref,pref,Straight.complement_chi ho hm,overlap]
    by_cases ha : m ≤ leftEnd R L k <;> by_cases hc : b/m ≤ rightEnd D R L k
    · simp [ha,hc,hi]
    · simp [ha,hc]
    · simp [ha,hc]
    · tauto
  simp_rw [h]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have ht : #{k ∈ range L | overlap D R L b m k} ≤ 1 := by
    apply card_le_one.mpr
    intro k hk l hl
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    obtain ⟨hl,hl'⟩ := mem_filter.mp hl
    exact one_overlap hR hL hb hb' hg hm (mem_range.mp hk) (mem_range.mp hl) hk' hl'
  exact_mod_cast ht

theorem paired_sum (hR : 0 < R) (hL : 0 < L) (hb : 0 < b) (hb' : b ≤ D)
    (hg : 2*L*(D-b) ≤ D) (ho : b%8=1) :
    ∑ k ∈ range L, |near (leftEnd R L k) b + near (rightEnd D R L k) b -
      (sigma 1 b:ℝ)| ≤ b.divisors.card := by
  have hu (Y : ℕ) : near Y b = ∑ m ∈ b.divisors, pref Y m := by
    rw [Straight.near,sum_filter]; rfl
  have hv (Y : ℕ) : near Y b = ∑ m ∈ b.divisors, pref Y (b/m) := by
    rw [hu]
    have he (m : ℕ) (hm : m ∈ b.divisors) : b/m ∈ b.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hm).1,hb.ne'⟩
    have hi (m : ℕ) (hm : m ∈ b.divisors) : b/(b/m) = m :=
      Nat.div_div_self (Nat.mem_divisors.mp hm).1 hb.ne'
    exact (sum_bij' (fun m _ => b/m) (fun m _ => b/m) he he hi hi (fun _ _ => rfl)).symm
  have he (k : ℕ) : near (leftEnd R L k) b + near (rightEnd D R L k) b -
      (sigma 1 b:ℝ) = ∑ m ∈ b.divisors, defect D R L b m k := by
    rw [hu,hv,sigma,Int.cast_sum,← sum_add_distrib,← sum_sub_distrib]
    rfl
  simp_rw [he]
  apply le_trans (sum_le_sum (fun _ _ => abs_sum_le_sum_abs ..))
  rw [sum_comm]
  exact (sum_le_sum (fun m hm =>
    defect_sum hR hL hb hb' hg ho (Nat.mem_divisors.mp hm).1)).trans_eq (by simp)

end
end Bands

end A262954
