import NegShift
open Finset OMA.S_oeis_a268298
namespace A268298


lemma choose_neg_four {n i c : ℕ} (hi : 2 ≤ i) (hc : n+4=2^(i+2)*c) :
    (n.choose (3*2^i):ℤ) ≡ ↑((4+3*2^i-1).choose (3*2^i)) + 2*c [ZMOD 4] := by
  have hx : 4 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  have hev : Even (2^i) := Even.pow_of_ne_zero (by decide : Even 2) (by omega)
  rw [choose_neg_shift n 4,choose_negative (by decide : 0 < 4) (hev.mul_left _)]
  apply Int.ModEq.add_left
  let f := fun j : ℕ => (↑((n+4).choose (j+1)):ℤ)*Ring.choose (-(↑(4:ℕ):ℤ)) (3*2^i-(j+1))
  let z := 2^(i+1)-1
  have hz : z+1=2^(i+1) := by unfold z;rw [pow_succ];omega
  have hzi : z ∈ range (3*2^i) := by rw [mem_range];rw [pow_succ] at hz;omega
  change (∑ j ∈ range (3*2^i), f j) ≡ _ [ZMOD _]
  rw [← sum_erase_add _ _ hzi]
  apply Int.ModEq.trans (b:= (0:ℤ)+2*c)
  · apply Int.ModEq.add
    · rw [Int.modEq_zero_iff_dvd]
      apply dvd_sum
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      have hn : ¬2^(i+1) ∣ j+1 := by
        rintro ⟨a,ha⟩
        rw [mem_range] at hj
        rw [pow_succ] at hz ha
        rcases lt_or_ge a 2 with h|h
        · interval_cases a <;> simp at ha;omega
        have := Nat.mul_le_mul_left (2^i*2) h;omega
      exact dvd_mul_of_dvd_left (choose_low_vanish (j:=2)
        (by rw [add_comm 2,hc];exact dvd_mul_right _ _) (by omega) hn (by decide)) _
    unfold f
    rw [hz,show 3*2^i-2^(i+1)=2^i by rw [pow_succ];omega,choose_negative (by decide) hev]
    have h1 := choose_mid_two (b:=i+1) hc (by omega)
    have h2 : (↑((4+2^i-1).choose (2^i)):ℤ) ≡ 1 [ZMOD 2] := by
      have hl := two_choose_scale 1 (4+2^i-1) i
      rw [one_mul,Nat.choose_one_right,show (4+2^i-1)/2^i=1 by
        apply Nat.div_eq_of_lt_le <;> omega,Nat.cast_one] at hl
      exact hl
    apply (h1.mul_right _).trans
    simpa only [mul_one,mul_assoc,show (2:ℤ)*2=4 by decide] using
      (h2.mul_left (c:ℤ)).mul_left' (c:=(2:ℤ))
  rw [zero_add]

