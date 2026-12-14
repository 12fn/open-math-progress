import NineStep
open Finset OMA.S_oeis_a268298
namespace A268298

lemma nine_increase {l D x y : ℕ} (hd : 0 < D) (h : x*D ≤ y*(l-(D-1))) :
    x*l.choose (D-1) ≤ y*l.choose D := by
  have he := Nat.choose_succ_right_eq l (D-1)
  rw [Nat.sub_add_cancel hd] at he
  apply (Nat.mul_le_mul_right_iff hd).mp
  rw [mul_assoc y,he]
  nlinarith [Nat.mul_le_mul_left (l.choose (D-1)) h]

lemma nine_near {m D l : ℕ} (hm : 0 < m) (hl : 9*m ≤ l) (hl' : l < 9*m+9)
    (hd : m < D) (hd' : D ≤ 3*m) :
    2*(l*D/m).choose (m-1) ≤ l.choose (D-1) := by
  by_cases h : m < 8
  · exact nine_near_small hm h hl hl' hd hd'
  have hh (d : ℕ) (h1 : m ≤ d) (h2 : d ≤ 2*m) :
      2*(l*(d+1)/m).choose (m-1) ≤ 7*(l*d/m).choose (m-1) := by
    obtain ⟨hu,hv⟩ := nine_increment (by omega) hl hl' h1
    exact (Nat.mul_le_mul_left 2 hu).trans (nine_step_ratio hm (by omega))
  induction D,hd using Nat.le_induction with
  | base =>
    have h0 := hh _ le_rfl (by omega)
    rw [Nat.mul_div_cancel _ hm] at h0
    rw [Nat.succ_sub_one]
    exact h0.trans (by simpa using nine_increase (l:=l) (x:=7) (y:=1) hm (by omega))
  | succ d hd ih =>
    have ih' := ih (by omega)
    rw [Nat.add_sub_cancel]
    rcases le_or_gt d (2*m) with h|h
    · have hg := hh d (by omega) h
      have ht := nine_increase (l:=l) (x:=7) (y:=2) (by omega : 0 < d) (by omega)
      omega
    obtain ⟨hu,hv⟩ := nine_increment (by omega) hl hl' (by omega : m ≤ d)
    have hg := eighteen_step_ratio hm (by omega : 18*m ≤ l*d/m)
    have ht := nine_increase (l:=l) (x:=2) (y:=1) (by omega : 0 < d) (by omega)
    omega

lemma nine_cut {D l : ℕ} (hd : 3 ≤ D) (hl : 3*D ≤ 2*l) (hu : l < 9*D) :
    9*(l/9)^2 ≤ D*l ∧
    ∑ i ∈ Ico 1 (l/9+1), mag (D*l) i < mag (D*l) D := by
  let m := l/9
  have h1 : 9*m ≤ l := by unfold m;omega
  have h2 : l < 9*m+9 := by unfold m;omega
  have hm : m < D := by omega
  have hb : 9*m^2 ≤ D*l := by nlinarith [Nat.mul_le_mul h1 hm.le]
  refine ⟨hb,?_⟩
  rw [mag_prod (by omega : 0 < D) rfl]
  by_cases hm0 : m=0
  · rw [show l/9=0 from hm0];simp;exact Nat.choose_pos (by omega)
  have ht := mag_total (Nat.pos_of_ne_zero hm0) hb
  rw [sum_Ico_succ_top (by omega : 1 ≤ m)]
  have he : 2*mag (D*l) m ≤ l.choose (D-1) := by
    rw [mag,mul_comm D l]
    rcases le_total D (3*m) with h|h
    · exact nine_near (by omega) h1 h2 hm h
    exact nine_far (by omega) h1 h2 h hl
  omega
