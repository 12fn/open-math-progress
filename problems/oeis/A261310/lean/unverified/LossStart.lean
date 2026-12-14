import RateOne
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

theorem prime_tiny10 {y : ℕ} (hy : 1<y) (hc : y.Coprime 10) (hl : y≤10) :
    y=3 ∨ y=7 ∨ y=9 := by
  have h2 : ¬2 ∣ y := fun hd => absurd (hc.of_dvd_left hd) (by decide)
  have h5 : ¬5 ∣ y := fun hd => absurd (hc.of_dvd_left hd) (by decide)
  omega

theorem loss_cancel {x y l : ℕ} (hl : 1≤l) (hk : l≤10) (_hx : 1<x) (hy : 1<y)
    (he : e<y) (hm : 1+11*e=l*x) (hc : y.Coprime 10) (hc' : x.Coprime 10) (hxy : y.Coprime x)
    (hd : 12*x ≡ 2*(1+11*e) [MOD y]) : l=6 := by
  rw [hm,←mul_assoc] at hd
  have ha : 12 ≡ 2*l [MOD y] := hd.cancel_right_of_coprime hxy
  by_contra! hn
  have hb : y ∣ 12-2*l ∧ y ∣ 2*l-12 :=
    ⟨by rcases le_total 12 (2*l) with ht|ht
        · simp [Nat.sub_eq_zero_of_le ht]
        exact (Nat.modEq_iff_dvd' ht).mp ha.symm,
      by rcases le_total 12 (2*l) with ht|ht
         · exact (Nat.modEq_iff_dvd' ht).mp ha
         simp [Nat.sub_eq_zero_of_le ht]⟩
  have ht : y≤10 := by
    rcases lt_or_gt_of_ne hn with hu|hu
    · have := Nat.le_of_dvd (show 0<12-2*l by omega) hb.1;omega
    have := Nat.le_of_dvd (show 0<2*l-12 by omega) hb.2;omega
  rcases prime_tiny10 hy hc ht with rfl|rfl|rfl
  · change 12%3 = (2*l)%3 at ha
    have : 3∣l := by omega
    have := dvd_mul_of_dvd_left this x
    rw [←hm] at this
    have he1 : e=1 := by omega
    rw [he1] at hm
    have he2 : l=3 ∨ l=9 := by omega
    have hx2 : ¬2 ∣ x := fun hd => absurd (hc'.of_dvd_left hd) (by decide)
    rcases he2 with rfl|rfl <;> omega
  · change 12%7 = (2*l)%7 at ha;omega
  change 12%9 = (2*l)%9 at ha;omega


theorem loss_six {x y : ℕ} (hx : 1<x) (hy : 1<y)
    (hxe : e<x) (hye : e<y) (hc : y.Coprime 10) (hc' : x.Coprime 10)
    (hxy : y.Coprime x) (hm : x ∣ 1+11*e)
    (hd : 12*x ≡ 2*(1+11*e) [MOD y]) : 1+11*e=6*x := by
  obtain ⟨l,hl⟩ := hm
  rw [mul_comm x l] at hl
  have h1 : 1 ≤ l := Nat.pos_of_mul_pos_right (show 0<l*x by omega)
  have h2 : l≤10 := by
    have hu : l*x < 11*x := by omega
    have := Nat.lt_of_mul_lt_mul_right hu;omega
  have := loss_cancel h1 h2 hx hy hye hl hc hc' hxy hd
  rwa [←this]

end ZeroSpacing
