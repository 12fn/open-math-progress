import BalancedPass
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

variable {k : ℕ}
namespace Cycle
variable (h : Cycle b n)
include h

theorem hQuot_coprime (hi : b < i) (hn : i < n) : (hQuot i).Coprime (denom i) := by
  have hd := Nat.gcd_dvd_left (hQuot i) (denom i)
  have he := Nat.gcd_dvd_right (hQuot i) (denom i)
  have hp := h.hQuot_denom hi hn
  have hf : Nat.gcd (hQuot i) (denom i) ∣ postNum i+1 :=
    (Nat.dvd_add_iff_right hd).mpr (by rw [hp]; exact he)
  exact Nat.coprime_iff_gcd_eq_one.mpr
    (Nat.eq_one_of_dvd_coprimes (pre_coprime (h.pre_eq hi hn)) he hf)

theorem det_hgcd (hi : b < i) (hij : i < j) (hn : j < n) :
    (hQuot j).gcd (detGap i j) = (hQuot j).gcd (hQuot i+1) := by
  have hh := h.det_hQuot hi hij hn
  have hp := h.hQuot_coprime (hi.trans hij) hn
  rw [Nat.gcd_comm (hQuot j) (hQuot i+1), ←hp.symm.gcd_mul_right_cancel, Nat.gcd_comm _ (hQuot j)]
  apply Nat.dvd_antisymm
  · have hd := Nat.gcd_dvd_left (hQuot j) (detGap i j)
    apply Nat.dvd_gcd hd
    exact (Nat.dvd_add_iff_right (Nat.gcd_dvd_right _ _)).mpr (by
      rw [hh];exact dvd_mul_of_dvd_right hd _)
  · have hd := Nat.gcd_dvd_left (hQuot j) ((hQuot i+1)*denom j)
    apply Nat.dvd_gcd hd
    exact (Nat.dvd_add_iff_left (Nat.gcd_dvd_right _ _)).mpr (by
      rw [hh];exact dvd_mul_of_dvd_right hd _)

theorem balance_formula (hi : b < i) (hw : Nearest b n i j k)
    (he : turnLeft i j k=turnRight i j k) :
    let A := Passage.deficit (hQuot j) (j-i) (k-j)
    let Z := Passage.span (hQuot j) (j-i) (k-j)
    0 < A ∧ hSlack j k*Z*detGap i j=10*(hQuot i+1)*(hQuot j+1)*A ∧
      hSlack i j*Z*detGap j k=10*hQuot j*hQuot k*A := by
  obtain ⟨_,hij,hjk,hn⟩ := hw.indices
  have hu := h.third_order hi hij hjk hn
  rw [he] at hu
  have hv := Nat.eq_of_mul_eq_mul_right (g_positive j) (Nat.add_right_cancel hu)
  unfold turnLeft turnRight at he
  rw [inc_eq,inc_eq] at he
  exact Passage.solve (h.neighbor_slack hi hw.mid hw.first)
    (h.neighbor_slack (hi.trans hij) hw.last hw.later)
    (Nat.succ_pos _) (h.hQuot_pos (hi.trans (hij.trans hjk)) hn.le)
    (h.gap_equations hi.le hij (hjk.trans hn)).1
    ((inc_pos hij).trans_le (h.gap_slack hi hij (hjk.trans hn).le))
    ((inc_pos hjk).trans_le (h.gap_slack (hi.trans hij) hjk hn.le)) he hv
end Cycle
end ZeroSpacing

#check Nat.Coprime.gcd_mul_right_cancel
#check Nat.dvd_add_iff_right
#check Nat.dvd_add_iff_left
