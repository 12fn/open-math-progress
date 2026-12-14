import BalanceLink
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

variable {k l : ℕ}

theorem fraction_content {x y : ℕ} (h : x*d=y*w) :
    x*(w.gcd d) = w*(x.gcd y) := by
  rw [←Nat.gcd_mul_left,h,mul_comm x w,mul_comm y w,Nat.gcd_mul_left]

namespace Cycle
variable (h : Cycle b n)
include h

theorem balance_content (hi : b < i) (hw : Nearest b n i j k)
    (he : turnLeft i j k=turnRight i j k) :
    let A := Passage.deficit (hQuot j) (j-i) (k-j)
    let Z := Passage.span (hQuot j) (j-i) (k-j)
    let c := (hQuot k).gcd (hQuot j+1)
    c ∣ hSlack j k ∧
    hSlack i j*Z*c=hQuot k*((hSlack i j*Z).gcd (10*hQuot j*A)) := by
  obtain ⟨_,hij,hjk,hn⟩ := hw.indices
  have hj := hi.trans hij
  have hv := (h.balance_formula hi hw he).2.2
  rw [mul_right_comm (10*hQuot j)] at hv
  dsimp only
  constructor
  · apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) (g j))).mpr
    rw [h.hQuot_step hj hjk hn.le]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [←h.det_hgcd hj hjk hn]
  exact fraction_content hv

theorem balance_cap (hi : b < i) (hw : Nearest b n i j k)
    (he : turnLeft i j k=turnRight i j k) :
    hQuot k ≤ hSlack i j*Passage.span (hQuot j) (j-i) (k-j)*hSlack j k := by
  obtain ⟨hd,hh⟩ := h.balance_content hi hw he
  obtain ⟨_,hij,hjk,hn⟩ := hw.indices
  have ht := (inc_pos hjk).trans_le (h.gap_slack (hi.trans hij) hjk hn.le)
  have hs := (inc_pos hij).trans_le (h.gap_slack hi hij (hjk.trans hn).le)
  have hz : 0 < Passage.span (hQuot j) (j-i) (k-j) := by
    have := h.neighbor_slack hi hw.mid hw.first
    unfold Passage.span
    exact Nat.add_pos_right (Nat.mul_pos (Nat.succ_pos _) (by omega)) _
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd ht hd))
  rw [hh]
  exact Nat.le_mul_of_pos_right _ (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hs hz))

theorem double_balance (hi : b < i) (hw : Nearest b n i j k) (hv : Nearest b n j k l)
    (he : turnLeft i j k=turnRight i j k) (hf : turnLeft j k l=turnRight j k l) :
    hQuot j*hQuot k*Passage.deficit (hQuot j) (j-i) (k-j)*hSlack k l*
      Passage.span (hQuot k) (k-j) (l-k) =
    (hQuot j+1)*(hQuot k+1)*Passage.deficit (hQuot k) (k-j) (l-k)*hSlack i j*
      Passage.span (hQuot j) (j-i) (k-j) := by
  have h1 := (h.balance_formula hi hw he).2.2
  have h2 := (h.balance_formula (mem_events.mp hw.mid).1.1 hv hf).2.1
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 10)
  linarith only [congrArg (· * (hSlack k l * Passage.span (hQuot k) (k-j) (l-k))) h1,
    congrArg (· * (hSlack i j * Passage.span (hQuot j) (j-i) (k-j))) h2]

end Cycle
end ZeroSpacing

