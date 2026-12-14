import LossTurn
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v q r d e : ℕ}
variable {k f : ℕ}
namespace Nearest
variable (w : Nearest b n i j k)
include w

theorem clean_pair (h : Cycle b n) : (g k).Coprime (g j) := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp w.last
  have := (h.previous_candidate hl hn.le).2
  rw [w.later] at this
  exact h.neighbors_coprime w.mid this

theorem mod_last (h : Cycle b n) (he : j-i+e=g j) (hf : k-j+f=g k)
    (hd : q ∣ g k) (hm : e ≡ f [MOD q]) :
    detGap i j ≡ 5*postNum i [MOD q] := by
  have hv := w.change_loss h he hf
  have hu : 10*postNum i*g j + heightAfter i*f ≡
      2*detGap i j*g j+heightAfter i*e [MOD q] := by
    calc
      _ ≡ detGap i k*g k+10*postNum i*g j+heightAfter i*f [MOD q] := by
        exact Nat.ModEq.add_right _ (by
          simpa only [zero_add] using
            (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd (detGap i k))).symm.add_right
              (10*postNum i*g j))
      _ = _ := hv
      _ ≡ _ [MOD q] := Nat.ModEq.add_right _ (by
          simpa only [zero_add] using
            (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd (heightAfter i))).add_right
              (2*detGap i j*g j))
  have hv' := (Nat.ModEq.add_right_cancel (hm.symm.mul_left (heightAfter i)) hu).symm
  have hp := (w.clean_pair h).of_dvd_left hd
  have ht := (size_clean k).of_dvd_left hd
  have hh := Nat.ModEq.cancel_right_of_coprime hp hv'
  rw [show 10*postNum i=2*(5*postNum i) by omega] at hh
  exact Nat.ModEq.cancel_left_of_coprime (ht.of_dvd_right (by decide : 2 ∣ 10)) hh


theorem mod_middle (h : Cycle b n) (he : j-i+e=g j) (hf : k-j+f=g k)
    (hd : q ∣ g j) (hm : e ≡ f [MOD q]) :
    detGap i k ≡ heightAfter i [MOD q] := by
  have hv := w.change_loss h he hf
  have hu : detGap i k*g k + heightAfter i*f ≡
      heightAfter i*g k+heightAfter i*e [MOD q] := by
    calc
      _ ≡ detGap i k*g k+10*postNum i*g j+heightAfter i*f [MOD q] := by
        exact Nat.ModEq.add_right _ (by
          simpa only [add_zero] using
            (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd (10*postNum i))).symm.add_left
              (detGap i k*g k))
      _ = _ := hv
      _ ≡ _ [MOD q] := Nat.ModEq.add_right _ (by
          simpa only [add_zero] using
            (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd (2*detGap i j))).add_left
              (heightAfter i*g k))
  have hv' := Nat.ModEq.add_right_cancel (hm.symm.mul_left (heightAfter i)) hu
  exact Nat.ModEq.cancel_right_of_coprime ((w.clean_pair h).symm.of_dvd_left hd) hv'

end Nearest
end ZeroSpacing

