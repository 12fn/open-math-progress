import CubeDigits
open Finset OMA.S_oeis_a268298
namespace A268298

lemma constant_block {p b m w z : ℕ} (hp : p.Prime) (hw : 0 < w) (hwz : w ≤ z)
    (h : ∀ i : ℕ, w ≤ i → i < z → ¬p^b ∣ i) :
    F (p^(b+m)-1) w ≡ F (p^(b+m)-1) z [ZMOD (p:ℤ)^(m+1)] := by
  have hp0 := hp.pos
  induction z, hwz using Nat.le_induction with
  | base => exact Int.ModEq.refl _
  | succ z hz ih =>
    apply (ih (fun i hi hiz => h i hi (by omega))).trans
    have hd := Int.modEq_zero_iff_dvd.mpr (choose_front (b:=b) (m:=m) hp (dvd_refl (p^(b+m))) (by positivity) (by omega : 1 < z+1)
      (by simpa using h z hz (by omega)))
    have hh : F (p^(b+m)-1) (z+1) = F (p^(b+m)-1) z + F (p^(b+m)) (z+1) := by
      obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : p^(b+m) ≠ 0)
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
      rw [hm,hn]
      simp only [F,Nat.succ_sub_one,Nat.choose_succ_succ',Nat.cast_add,pow_succ]
      ring
    rw [hh]
    simpa using hd.symm.add_left (F (p^(b+m)-1) z)

lemma three_signed {p : ℕ} (hp : p.Prime) :
    2*F (p-1) 3 ≡ 2-3*(p:ℤ) [ZMOD (p:ℤ)^2] := by
  have hp2 : 2 ≤ p := hp.two_le
  have hv := Nat.descFactorial_eq_factorial_mul_choose (p-1) 2
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one,
    show Nat.factorial 2 = 2 by decide] at hv
  rw [F,show 3-1=2 by decide,show (-1:ℤ)^2=1 by decide,one_mul,← Nat.cast_ofNat (n:=2) (R:=ℤ),
    ← Nat.cast_mul,← hv,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p-1),Nat.cast_sub (by omega : 1 ≤ p),
    Nat.cast_one, Int.modEq_iff_dvd]
  exact ⟨-1,by push_cast;ring⟩

lemma cube_end_block {p u : ℕ} (hp : p.Prime) (ho : Odd p) (hu : 0 < u) (hu' : u < p) :
    2*F (p^2-1) (2*p+u) ≡ 2-3*(p:ℤ) [ZMOD (p:ℤ)^2] := by
  have h := constant_block (b:=1) (m:=1) hp (by omega : 0 < 2*p+u) (by omega : 2*p+u ≤ 3*p) (by
    intro i h1 h2
    rw [pow_one]
    rintro ⟨w,rfl⟩
    rcases lt_or_ge w 3 with h|h
    · have := Nat.mul_le_mul_left p (show w ≤ 2 by omega);omega
    have := Nat.mul_le_mul_left p h;omega)
  have hs := F_shift_scale (a:=0) (y:=3) hp ho (by simp) (by decide) hp.pos
  rw [← sq] at hs
  apply ((h.trans hs).mul_left 2).trans
  exact three_signed hp
#print axioms cube_end_block

lemma cube_end_expansion {p u : ℕ} (hp : p.Prime) (ho : Odd p) (hu : Odd u) (hu' : u < p) :
    2*(2*(p:ℤ)+u)*↑((p^3).choose (p*(2*p+u))) ≡
      (p:ℤ)^2*(2-3*(p:ℤ)) [ZMOD (p:ℤ)^4] := by
  have hp0 := hp.pos
  have hu0 : 0 < u := by obtain ⟨v,hv⟩ := hu;omega
  have hw : Odd (2*p+u) := (even_two.mul_right p).add_odd hu
  have he := (choose_lift_strong hp ho (dvd_refl (p^2)) (2*p+u)).mul_left (2*(2*(p:ℤ)+u))
  rw [← pow_succ,mul_comm (2*p+u)] at he
  apply he.trans
  have h := (cube_end_block hp ho hu0 hu').mul_left' (c:=(p:ℤ)^2)
  rw [← pow_add] at h
  have hh := F_shift_id (show 0 < p^2 by positivity) (by omega : 0 < 2*p+u)
  conv_rhs at hh => unfold F
  rw [Nat.add_sub_cancel,hw.neg_one_pow,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,neg_one_mul,mul_neg,neg_neg] at hh
  rw [mul_assoc 2,← hh]
  convert! h using 1
  ring
#print axioms cube_end_expansion
