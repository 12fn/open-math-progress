import Penalty
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def lostTime (b n u t : ℕ) :=
  ∑ i ∈ Ico u t, if 1 < g i then g i-gapTime b n i else 0

def jumpLevel (i : ℕ) := X i + 5*a (i+1)

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem level_at_jump {i : ℕ} (hi : i ∈ events b n) :
    nextLevel b n (i+1) = jumpLevel i+5 ∧ g i ∣ jumpLevel i := by
  obtain ⟨⟨hl,hr⟩,hg⟩ := mem_events.mp hi
  have he : b < i ∧ selectAt (events b n) i := ⟨hl,hi,hg⟩
  constructor
  · rw [nextLevel,gapTime,previousAt.eq_2,if_pos he]
    unfold jumpLevel X;omega
  · have ha := h.advance hl hr
    apply dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_right _ _)
    exact (Nat.dvd_add_iff_left (dvd_refl (g i))).mpr
      (ha.symm ▸ (Nat.gcd_dvd_left (a i) (X i) : g i ∣ a i))

theorem level_balance {u t : ℕ} (hu : b < u) (hut : u ≤ t) (ht : t ≤ n) :
    nextLevel b n t + 5*lostTime b n u t + 5*J u =
      nextLevel b n u + 5*J t := by
  induction t,hut using Nat.le_induction with
  | base => simp [lostTime]
  | succ t hut ih =>
    specialize ih (by omega)
    have hl := hu.trans_le hut
    unfold lostTime at *
    rw [sum_Ico_succ_top hut,J.eq_2 t]
    by_cases he : 1 < g t
    · rw [if_pos he,if_pos he]
      have hi := mem_events.mpr (show (b < t ∧ t < n) ∧ 1 < g t from ⟨⟨hl,ht⟩,he⟩)
      rw [(h.level_at_jump hi).1]
      have ha := h.advance hl ht
      have hh := (h.gap_control hi).1
      unfold nextLevel jumpLevel at *
      omega
    · have hg : g t = 1 := by have := h.pos_g hl ht;omega
      rw [if_neg he,if_neg he,h.idle_level hl ht hg]
      omega

theorem repeated_balance {i j : ℕ} (hi : i ∈ events b n) (hj : j ∈ events b n) (hij : i ≤ j) :
    jumpLevel j + 5*lostTime b n (i+1) (j+1) = jumpLevel i + 5*(J (j+1)-J (i+1)) := by
  have hl := (mem_events.mp hi).1.1
  have hv := h.level_balance (by omega : b < i+1) (show i+1 ≤ j+1 by omega) (mem_events.mp hj).1.2
  rw [(h.level_at_jump hi).1,(h.level_at_jump hj).1] at hv
  have := jmono (show i+1 ≤ j+1 by omega)
  omega


theorem repeat_congr {i j p : ℕ} (hi : i ∈ events b n) (hj : j ∈ events b n)
    (hij : i ≤ j) (hp : p ∣ g i) (hq : p ∣ g j) :
    lostTime b n (i+1) (j+1) ≡ J (j+1)-J (i+1) [MOD p] := by
  have hx : (X i).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left];decide
  have hc : p.Coprime 5 :=
    (hx.of_dvd_left (hp.trans (Nat.gcd_dvd_right _ _))).of_dvd_right (by decide)
  have h1 := Nat.modEq_zero_iff_dvd.mpr (hp.trans (h.level_at_jump hi).2)
  have h2 := Nat.modEq_zero_iff_dvd.mpr (hq.trans (h.level_at_jump hj).2)
  exact Nat.ModEq.cancel_left_of_coprime hc ((h2.trans h1.symm).add_left_cancel
    (by rw [h.repeated_balance hi hj hij])))

end Cycle

theorem loss_cap {b n u t w R : ℕ} (hut : u ≤ t)
    (hf : ∀ i, u ≤ i → i < t → 1 < g i → closePrime b n w i ∧ g i ≤ R) :
    (w+1)*lostTime b n u t ≤ (J t - J u)*R := by
  induction t,hut using Nat.le_induction with
  | base => simp [lostTime]
  | succ t hut ih =>
    specialize ih (fun i hi ht => hf i hi (by omega))
    unfold lostTime at *
    rw [sum_Ico_succ_top hut,J.eq_2 t]
    by_cases hg : 1 < g t
    · rw [if_pos hg,if_pos hg,Nat.mul_add]
      obtain ⟨⟨_,e,he,he',_⟩,hR⟩ := hf t hut (by omega) hg
      have := jmono hut
      rw [show g t-gapTime b n t = e by omega,
        show J t+1-J u=J t-J u+1 by omega,Nat.succ_mul (J t-J u) R]
      omega
    · rw [if_neg hg,if_neg hg,add_zero,add_zero]
      exact ih


theorem Cycle.return_level {b n i j w p R : ℕ} (h : Cycle b n)
    (hi : i ∈ events b n) (hj : j ∈ events b n) (hij : i ≤ j)
    (hp : p ∣ g i) (hq : p ∣ g j)
    (hf : ∀ t, i < t → t ≤ j → 1 < g t → closePrime b n w t ∧ g t ≤ R)
    (hk : J (j+1)-J (i+1) < p) (hc : (J (j+1)-J (i+1))*R < (w+1)*p) :
    lostTime b n (i+1) (j+1) = J (j+1)-J (i+1) ∧
    jumpLevel j = jumpLevel i ∧ a (j+1)+2*(j-i) = a (i+1) := by
  have hv := loss_cap (b:=b) (n:=n) (w:=w) (R:=R) (show i+1 ≤ j+1 by omega)
    (fun t ht ht' => hf t ht (by omega))
  have hl := Nat.lt_of_mul_lt_mul_left (hv.trans_lt hc)
  have he := (h.repeat_congr hi hj hij hp hq).eq_of_lt_of_lt hl hk
  have hh := h.repeated_balance hi hj hij
  unfold jumpLevel X at *
  omega

theorem Cycle.return_max {b n i j w : ℕ} (h : Cycle b n)
    (hi : i ∈ events b n) (hj : j ∈ events b n) (hij : i ≤ j) (he : g i = g j)
    (hf : ∀ t, i < t → t ≤ j → 1 < g t → closePrime b n w t ∧ g t ≤ g i)
    (hk : J (j+1)-J (i+1) ≤ w) (hw : w < g i) :
    lostTime b n (i+1) (j+1) = J (j+1)-J (i+1) ∧
    jumpLevel j = jumpLevel i ∧ a (j+1)+2*(j-i) = a (i+1) :=
  h.return_level hi hj hij (dvd_refl (g i)) (dvd_of_eq he) hf (by omega)
    (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))

end ZeroSpacing

