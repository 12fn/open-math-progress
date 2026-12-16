import Exceptions

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace FourPositiveCubes

def planeCheck (k w x z : ℕ) : Bool :=
  if (k-z)%w=0 then
    let r := k^3-(w^3+x^3+z^3)
    let y := icb r k 0 k
    decide (¬ (0<y ∧ w^3+x^3+y^3+z^3=k^3 ∧ (x+y)%w=0))
  else true

def planeRow (k w : ℕ) : Bool :=
  (List.range' 1 (k-1)).all fun z =>
    (List.range' 1 (k-1)).all fun x => planeCheck k w x z

theorem plane_exclusion (k : ℕ)
    (H : ∀ w, 0<w → w<k → planeRow k w=true)
    (w x y z : ℕ) (hw : 0<w) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hc : k^3=w^3+x^3+y^3+z^3) : ¬ (w ∣ k-z ∧ w ∣ x+y) := by
  rintro ⟨hd1,hd2⟩
  have hw3 : 0<w^3 := pow_pos hw _
  have hx3 : 0<x^3 := pow_pos hx _
  have hy3 : 0<y^3 := pow_pos hy _
  have hz3 : 0<z^3 := pow_pos hz _
  have hwk : w<k := lt_of_cube_lt (by omega)
  have hxk : x<k := lt_of_cube_lt (by omega)
  have hyk : y<k := lt_of_cube_lt (by omega)
  have hzk : z<k := lt_of_cube_lt (by omega)
  have h := H w hw hwk
  simp only [planeRow, List.all_eq_true, List.mem_range'_1] at h
  have h := h z ⟨hz,by omega⟩ x ⟨hx,by omega⟩
  have hr : k^3-(w^3+x^3+z^3)=y^3 := by omega
  simp only [planeCheck, Nat.mod_eq_zero_of_dvd hd1, ite_true, hr,
    icb_spec y k 0 k (Nat.zero_le _) hyk (by omega), decide_eq_true_eq] at h
  exact h ⟨hy, hc.symm, Nat.mod_eq_zero_of_dvd hd2⟩

private theorem plane101_1 : ∀ w, 1≤w → w<11 → planeRow 101 w=true := by decide +kernel
private theorem plane101_11 : ∀ w, 11≤w → w<31 → planeRow 101 w=true := by decide +kernel
private theorem plane101_31 : ∀ w, 31≤w → w<101 → planeRow 101 w=true := by decide +kernel

theorem no_integer_plane_101 (w x y z : ℕ)
    (hw : 0<w) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hc : 101^3=w^3+x^3+y^3+z^3) : ¬ (w ∣ 101-z ∧ w ∣ x+y) := by
  apply plane_exclusion 101 _ w x y z hw hx hy hz hc
  intro w hw hk
  by_cases h : w<11
  · exact plane101_1 w hw h
  by_cases h' : w<31
  · exact plane101_11 w (by omega) h'
  · exact plane101_31 w (by omega) hk

end FourPositiveCubes
