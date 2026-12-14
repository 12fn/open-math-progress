import SevenCertificate
import Mathlib
set_option linter.unusedVariables false
set_option pp.proofs false

namespace ModThreeSpread

def span (x y z : ℤ) : ℤ := max |x| (max |y| |z|) - min |x| (min |y| |z|)
def Balanced (n : ℤ) : Prop := ∃ x y z : ℤ, x^2+y^2+z^2=n ∧ 2*(span x y z)^2 ≤ n

theorem span_nonneg (x y z : ℤ) : 0 ≤ span x y z := by
  dsimp [span]
  have h₁ : min |x| (min |y| |z|) ≤ |x| := min_le_left _ _
  have h₂ : |x| ≤ max |x| (max |y| |z|) := le_max_left _ _
  omega

theorem span_ordered {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) :
    span x y z = x-z := by
  simp [span, abs_of_nonneg hz, abs_of_nonneg (by omega : 0 ≤ y),
    abs_of_nonneg (by omega : 0 ≤ x), max_eq_left hyx, max_eq_left hzy,
    min_eq_right hzy, min_eq_right (by omega : z ≤ x)]

theorem geometric_plus {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (hgap : y+2*z < x) :
    2*span (-x-2*y+2*z) (2*x+y+2*z) (2*x-2*y-z) ≤ 3*(x+y) := by
  have ha : -x-2*y+2*z ≤ 0 := by omega
  have hb : 0 ≤ 2*x+y+2*z := by omega
  have hc : 0 ≤ 2*x-2*y-z := by omega
  rw [span, abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonneg hc]
  rw [max_eq_left (show 2*x-2*y-z ≤ 2*x+y+2*z by omega)]
  rw [max_eq_right (show -(-x-2*y+2*z) ≤ 2*x+y+2*z by omega)]
  rw [min_eq_right (show 2*x-2*y-z ≤ 2*x+y+2*z by omega)]
  rcases le_total (-(-x-2*y+2*z)) (2*x-2*y-z) with h | h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

theorem geometric_minus {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (hgap : y+2*z < x) :
    2*span (-x-2*y-2*z) (2*x+y-2*z) (2*x-2*y+z) ≤ 3*(x+y) := by
  have ha : -x-2*y-2*z ≤ 0 := by omega
  have hb : 0 ≤ 2*x+y-2*z := by omega
  have hc : 0 ≤ 2*x-2*y+z := by omega
  rw [span, abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonneg hc]
  rw [max_eq_left (show 2*x-2*y+z ≤ 2*x+y-2*z by omega)]
  rw [min_eq_right (show 2*x-2*y+z ≤ 2*x+y-2*z by omega)]
  rcases le_total (-(-x-2*y-2*z)) (2*x+y-2*z) with hab | hba
  · rw [max_eq_right hab]
    rcases le_total (-(-x-2*y-2*z)) (2*x-2*y+z) with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega
  · rw [max_eq_left hba]
    rw [min_eq_right (show 2*x-2*y+z ≤ -(-x-2*y-2*z) by omega)]
    omega



theorem reflection_norm (x y z : ℤ) :
    (-x + 2*y + 2*z)^2 + (2*x - y + 2*z)^2 + (2*x + 2*y - z)^2 =
      9 * (x^2 + y^2 + z^2) := by ring

theorem reflection_integral (x y z : ℤ) (h : 3 ∣ x+y+z) :
    3 ∣ -x+2*y+2*z ∧ 3 ∣ 2*x-y+2*z ∧ 3 ∣ 2*x+2*y-z := by
  obtain ⟨k,hk⟩ := h
  refine ⟨⟨2*k-x, ?_⟩, ⟨2*k-y, ?_⟩, ⟨2*k-z, ?_⟩⟩ <;> omega

theorem reflection_rep (x y z : ℤ) (h : 3 ∣ x+y+z) :
    ((-x+2*y+2*z)/3)^2 + ((2*x-y+2*z)/3)^2 + ((2*x+2*y-z)/3)^2 =
      x^2+y^2+z^2 := by
  obtain ⟨hx,hy,hz⟩ := reflection_integral x y z h
  have ha := Int.ediv_mul_cancel hx
  have hb := Int.ediv_mul_cancel hy
  have hc := Int.ediv_mul_cancel hz
  have ha2 := congrArg (fun a : ℤ => a^2) ha
  have hb2 := congrArg (fun a : ℤ => a^2) hb
  have hc2 := congrArg (fun a : ℤ => a^2) hc
  nlinarith only [reflection_norm x y z, ha2, hb2, hc2]


theorem span_three (x y z : ℤ) : span (3*x) (3*y) (3*z) = 3*span x y z := by
  simp only [span, abs_mul]
  norm_num
  simp only [← mul_max_of_nonneg, ← mul_min_of_nonneg, mul_sub, show (0:ℤ) ≤ 3 by omega]

theorem balanced_of_linear {n x y z : ℤ} (he : x^2+y^2+z^2=n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 2*span x y z ≤ x+y) : Balanced n := by
  refine ⟨x,y,z,he,?_⟩
  have hs := span_nonneg x y z
  have hprod : 0 ≤ (x+y-2*span x y z)*(x+y+2*span x y z) := mul_nonneg (by omega) (by omega)
  nlinarith [sq_nonneg (x-y), sq_nonneg z]

theorem reflected_balanced {n x y z : ℤ} (he : x^2+y^2+z^2=n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 3 ∣ x-y+z)
    (hw : 2*span (-x-2*y+2*z) (2*x+y+2*z) (2*x-2*y-z) ≤ 3*(x+y)) :
    Balanced n := by
  let a := (-x-2*y+2*z)/3
  let b := (2*x+y+2*z)/3
  let c := (2*x-2*y-z)/3
  have hr := reflection_rep x (-y) z (by simpa [sub_eq_add_neg] using hd)
  have hnorm : a^2+b^2+c^2=n := by simpa [a,b,c, sub_eq_add_neg] using hr.trans (by nlinarith [he])
  obtain ⟨ha,hb,hc⟩ := reflection_integral x (-y) z (by simpa [sub_eq_add_neg] using hd)
  have ea : 3*a = -x-2*y+2*z := by simpa [a, mul_comm, sub_eq_add_neg] using Int.ediv_mul_cancel ha
  have eb : 3*b = 2*x+y+2*z := by simpa [b, mul_comm] using Int.ediv_mul_cancel hb
  have ec : 3*c = 2*x-2*y-z := by simpa [c, mul_comm, sub_eq_add_neg] using Int.ediv_mul_cancel hc
  rw [←ea,←eb,←ec,span_three] at hw
  refine ⟨a,b,c,hnorm,?_⟩
  have hs := span_nonneg a b c
  have hprod : 0 ≤ (x+y-2*span a b c)*(x+y+2*span a b c) :=
    mul_nonneg (by omega) (by omega)
  nlinarith [sq_nonneg (x-y), sq_nonneg z]

theorem ordered_balanced {n x y z : ℤ} (he : x^2+y^2+z^2=n)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (hd : 3 ∣ x-y+z ∨ 3 ∣ x-y-z) : Balanced n := by
  by_cases hg : x ≤ y+2*z
  · apply balanced_of_linear he (by omega) (by omega)
    rw [span_ordered hz hzy hyx]
    omega
  rcases hd with hd | hd
  · exact reflected_balanced he (by omega) (by omega) hd (geometric_plus hz hzy hyx (by omega))
  · have he' : x^2+y^2+(-z)^2=n := by nlinarith [he]
    apply reflected_balanced he' (by omega) (by omega) (by simpa [sub_eq_add_neg] using hd)
    simpa only [mul_neg, sub_neg_eq_add, sub_eq_add_neg, neg_neg] using geometric_minus hz hzy hyx (by omega)


theorem residue_alternative {x y z : ℤ} (h : (x^2+y^2+z^2)%3 = 2) :
    (3 ∣ x-2*y ∧ 3 ∣ z) ∨ 3 ∣ x-y+z ∨ 3 ∣ x-y-z := by
  have hx : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  have hy : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
  have hz : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  have hm := (((Int.mod_modEq x 3).pow 2).add ((Int.mod_modEq y 3).pow 2)).add
    ((Int.mod_modEq z 3).pow 2)
  have hm' : ((x%3)^2+(y%3)^2+(z%3)^2)%3=2 := (show _ = _ from hm).trans h
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    rcases hz with hz | hz | hz <;> norm_num [hx,hy,hz] at hm' <;>
    simp only [Int.dvd_iff_emod_eq_zero] <;> omega

def Maximizer (n x y z : ℤ) : Prop :=
  x^2+y^2+z^2=n ∧ ∀ u v w : ℤ, u^2+v^2+w^2=n → 2*u+v ≤ 2*x+y

theorem maximizer_ordered {n x y z : ℤ} (h : Maximizer n x y z) :
    0 ≤ y ∧ y ≤ x ∧ |z| ≤ y := by
  have hx := h.2 (-x) y z (by nlinarith [h.1])
  have hy := h.2 x (-y) z (by nlinarith [h.1])
  have hxy := h.2 y x z (by nlinarith [h.1])
  have hyz := h.2 x z y (by nlinarith [h.1])
  have hyz' := h.2 x (-z) y (by nlinarith [h.1])
  exact ⟨by omega, by omega, abs_le.mpr ⟨by omega, by omega⟩⟩

theorem exists_maximizer {n : ℤ} (hrep : ∃ x y z : ℤ, x^2+y^2+z^2=n) :
    ∃ x y z, Maximizer n x y z := by
  let s : Set ℤ := {t | ∃ x y z : ℤ, x^2+y^2+z^2=n ∧ 2*x+y=t}
  have hs : s.Nonempty := by
    obtain ⟨x,y,z,he⟩ := hrep
    exact ⟨2*x+y,x,y,z,he,rfl⟩
  have hb : BddAbove s := by
    refine ⟨3*(n+1),?_⟩
    rintro t ⟨x,y,z,he,rfl⟩
    have hn : 0 ≤ n := by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]
    have hx : x ≤ n+1 := by nlinarith [sq_nonneg (x-1),sq_nonneg y,sq_nonneg z]
    have hy : y ≤ n+1 := by nlinarith [sq_nonneg (y-1),sq_nonneg x,sq_nonneg z]
    omega
  obtain ⟨x,y,z,he,ht⟩ := Int.csSup_mem hs hb
  refine ⟨x,y,z,he,fun u v w huv => ?_⟩
  rw [ht]
  exact le_csSup hb ⟨u,v,w,huv,rfl⟩

theorem maximizer_divisible {n x y z : ℤ} (hn : n%3=2) (hbad : ¬ Balanced n)
    (h : Maximizer n x y z) : 3 ∣ x-2*y ∧ 3 ∣ z := by
  obtain ⟨hy,hyx,hzy⟩ := maximizer_ordered h
  have he : x^2+y^2+|z|^2=n := by simpa only [sq_abs] using h.1
  rcases residue_alternative (by rw [he]; exact hn) with hd | hd
  · exact ⟨hd.1,(dvd_abs 3 z).mp hd.2⟩
  · exact (hbad (ordered_balanced he (abs_nonneg _) hzy hyx hd)).elim


theorem maximizer_images {n x y z : ℤ} (h : Maximizer n x y z)
    (hd : 3 ∣ x-2*y ∧ 3 ∣ z) :
    (∃ a b c : ℤ, Maximizer n a b c ∧ 3*c = -(x-2*y)+2*z) ∧
    (∃ a b c : ℤ, Maximizer n a b c ∧ 3*c = (x-2*y)+2*z) := by
  obtain ⟨e,he⟩ := hd.2
  obtain ⟨d,hd⟩ := hd.1
  have hx : x=2*y+3*d := by omega
  have hn := h.1
  rw [hx,he] at hn
  constructor
  · refine ⟨2*y+2*d-e,y+2*d+2*e,-d+2*e,⟨?_,?_⟩,by omega⟩
    · nlinarith only [hn]
    · intro u v w huv
      have hh := h.2 u v w huv
      omega
  · refine ⟨2*y+2*d+e,y+2*d-2*e,d+2*e,⟨?_,?_⟩,by omega⟩
    · nlinarith only [hn]
    · intro u v w huv
      have hh := h.2 u v w huv
      omega

theorem maximizer_divisible_pow {n : ℤ} (hn : n%3=2) (hbad : ¬Balanced n) :
    ∀ k : ℕ, ∀ x y z : ℤ, Maximizer n x y z →
      (3:ℤ)^k ∣ x-2*y ∧ (3:ℤ)^k ∣ z := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro x y z h
    obtain ⟨⟨a,b,c,hc,ec⟩,⟨u,v,w,hw,ew⟩⟩ :=
      maximizer_images h (maximizer_divisible hn hbad h)
    have hc' := (ih a b c hc).2
    have hw' := (ih u v w hw).2
    have hsum : (3:ℤ)^(k+1) ∣ 4*z := by
      obtain ⟨j,hj⟩ := hc'
      obtain ⟨l,hl⟩ := hw'
      refine ⟨j+l,?_⟩
      rw [pow_succ]
      nlinarith only [ec,ew,hj,hl]
    have hdiff : (3:ℤ)^(k+1) ∣ 2*(x-2*y) := by
      obtain ⟨j,hj⟩ := hc'
      obtain ⟨l,hl⟩ := hw'
      refine ⟨l-j,?_⟩
      rw [pow_succ]
      nlinarith only [ec,ew,hj,hl]
    have hp2 : IsCoprime (3:ℤ) 2 := ⟨1,-1,by norm_num⟩
    have hp4 : IsCoprime (3:ℤ) 4 := ⟨-1,1,by norm_num⟩
    exact ⟨hp2.pow_left.dvd_of_dvd_mul_left hdiff,
      hp4.pow_left.dvd_of_dvd_mul_left hsum⟩


theorem eq_zero_of_three_pow_dvd {x : ℤ} (h : ∀ k : ℕ, (3:ℤ)^k ∣ x) : x=0 := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt |x| (by norm_num : (1:ℤ)<3)
  exact Int.eq_zero_of_abs_lt_dvd (h k) hk

/-- Apart from five times squares, a representable integer congruent to two
modulo three has a representation whose squared spread is at most half its norm. -/
theorem balanced_of_mod_three {n : ℤ} (hn : n%3=2)
    (hrep : ∃ x y z : ℤ, x^2+y^2+z^2=n) (hex : ∀ y : ℤ, n ≠ 5*y^2) :
    Balanced n := by
  by_contra hbad
  obtain ⟨x,y,z,hm⟩ := exists_maximizer hrep
  have hd : x-2*y=0 := eq_zero_of_three_pow_dvd
    (fun k => (maximizer_divisible_pow hn hbad k x y z hm).1)
  have hz : z=0 := eq_zero_of_three_pow_dvd
    (fun k => (maximizer_divisible_pow hn hbad k x y z hm).2)
  apply hex y
  have he := hm.1
  rw [hz] at he
  have hx : x=2*y := by omega
  rw [hx] at he
  nlinarith only [he]


theorem sorted_representation {n : ℤ} (h : Balanced n) :
    ∃ x y z : ℤ, 0 ≤ z ∧ z ≤ y ∧ y ≤ x ∧ x^2+y^2+z^2=n ∧ 2*(x-z)^2 ≤ n := by
  obtain ⟨a,b,c,he,hw⟩ := h
  have ha : 0 ≤ |a| := abs_nonneg a
  have hb : 0 ≤ |b| := abs_nonneg b
  have hc : 0 ≤ |c| := abs_nonneg c
  have he' : |a|^2+|b|^2+|c|^2=n := by simpa only [sq_abs] using he
  rcases le_total |a| |b| with hab | hba
  · rcases le_total |b| |c| with hbc | hcb
    · refine ⟨|c|,|b|,|a|,ha,hab,hbc,by nlinarith only [he'],?_⟩
      simpa [span, max_eq_right hab, max_eq_right hbc,
        min_eq_left hab, min_eq_left hbc, max_eq_right (hab.trans hbc),
        min_eq_left (hab.trans hbc)] using hw
    · rcases le_total |a| |c| with hac | hca
      · refine ⟨|b|,|c|,|a|,ha,hac,hcb,by nlinarith only [he'],?_⟩
        simpa [span, max_eq_right hab, max_eq_left hcb,
          min_eq_left hac, min_eq_right hcb] using hw
      · refine ⟨|b|,|a|,|c|,hc,hca,hab,by nlinarith only [he'],?_⟩
        simpa [span, max_eq_right hab, max_eq_left hcb,
          min_eq_right hca, min_eq_right hcb] using hw
  · rcases le_total |a| |c| with hac | hca
    · refine ⟨|c|,|a|,|b|,hb,hba,hac,by nlinarith only [he'],?_⟩
      simpa [span, max_eq_right (hba.trans hac), max_eq_right hac,
        min_eq_left (hba.trans hac), min_eq_right hba] using hw
    · rcases le_total |b| |c| with hbc | hcb
      · refine ⟨|a|,|c|,|b|,hb,hbc,hca,by nlinarith only [he'],?_⟩
        simpa [span, max_eq_right hbc, max_eq_left hca,
          min_eq_left hbc, min_eq_right hba] using hw
      · refine ⟨|a|,|b|,|c|,hc,hcb,hba,he',?_⟩
        simpa [span, max_eq_left hba, max_eq_left hcb,
          min_eq_right (hcb.trans hba), min_eq_right hcb] using hw


theorem balanced_nat {n : ℕ} (hn : n%3=2)
    (hrep : ∃ x y z : ℕ, x^2+y^2+z^2=n) (hex : ∀ y : ℕ, n ≠ 5*y^2) :
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ x^2+y^2+z^2=n ∧ 2*(x-z)^2 ≤ n := by
  have hr : ∃ x y z : ℤ, x^2+y^2+z^2=(n:ℤ) := by
    obtain ⟨x,y,z,he⟩ := hrep
    refine ⟨x,y,z,?_⟩
    exact_mod_cast he
  have hex' : ∀ y : ℤ, (n:ℤ) ≠ 5*y^2 := by
    intro y he
    apply hex y.natAbs
    have he' : (n:ℤ)=5*(y.natAbs:ℤ)^2 := by simpa only [Int.natCast_natAbs,sq_abs] using he
    exact_mod_cast he'
  obtain ⟨x,y,z,hz,hzy,hyx,he,hw⟩ := sorted_representation
    (balanced_of_mod_three (by exact_mod_cast hn) hr hex')
  lift z to ℕ using hz
  lift y to ℕ using (by omega : 0 ≤ y)
  lift x to ℕ using (by omega : 0 ≤ x)
  have hzy' : z ≤ y := by exact_mod_cast hzy
  have hyx' : y ≤ x := by exact_mod_cast hyx
  refine ⟨x,y,z,hzy',hyx',by exact_mod_cast he,?_⟩
  rw [← Int.natCast_sub (hzy'.trans hyx')] at hw
  exact_mod_cast hw

end ModThreeSpread

namespace ModThreeSpread

theorem seven_rep_bound {n x y z : ℤ} (he : x^2+y^2+z^2=n)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) : Balanced (49*n) := by
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  have finish (a b c : ℤ) (hn : a^2+b^2+c^2=49*n)
      (hw : 2*span a b c ≤ 9*x+3*y) : Balanced (49*n) := by
    refine ⟨a,b,c,hn,?_⟩
    have hs := span_nonneg a b c
    have hp : 0 ≤ (9*x+3*y-2*span a b c)*(9*x+3*y+2*span a b c) :=
      mul_nonneg (by omega) (by omega)
    nlinarith [sq_nonneg (x-3*y),sq_nonneg x,sq_nonneg y,sq_nonneg z]
  by_cases h : x ≤ 2*z
  · apply finish (-2*x+6*y+3*z) (6*x+3*y-2*z) (3*x-2*y+6*z)
    · nlinarith only [he]
    · rw [span,abs_of_nonneg (show 0 ≤ -2*x+6*y+3*z by omega),
        abs_of_nonneg (show 0 ≤ 6*x+3*y-2*z by omega),
        abs_of_nonneg (show 0 ≤ 3*x-2*y+6*z by omega)]
      omega
  by_cases h' : 4*y ≤ x
  · apply finish (6*x-2*y-3*z) (-2*x+3*y-6*z) (3*x+6*y+2*z)
    · nlinarith only [he]
    · rw [span,abs_of_nonneg (show 0 ≤ 6*x-2*y-3*z by omega),
        abs_of_nonpos (show -2*x+3*y-6*z ≤ 0 by omega),
        abs_of_nonneg (show 0 ≤ 3*x+6*y+2*z by omega)]
      omega
  · apply finish (-2*x-6*y+3*z) (6*x-3*y-2*z) (3*x+2*y+6*z)
    · nlinarith only [he]
    · rw [span,abs_of_nonpos (show -2*x-6*y+3*z ≤ 0 by omega),
        abs_of_nonneg (show 0 ≤ 6*x-3*y-2*z by omega),
        abs_of_nonneg (show 0 ≤ 3*x+2*y+6*z by omega)]
      omega

end ModThreeSpread

namespace ModThreeSpread

set_option maxHeartbeats 0 in
theorem seven_descent_certificate (x y z : ℤ) (h : 49 ∣ x^2+y^2+z^2) :
    SevenDescent.Certificate x y z := by
  have hm := (((Int.mod_modEq x 49).pow 2).add ((Int.mod_modEq y 49).pow 2)).add
    ((Int.mod_modEq z 49).pow 2)
  have hh : ((x%49)^2+(y%49)^2+(z%49)^2)%49=0 := (show _=_ from hm).trans
    (Int.dvd_iff_emod_eq_zero.mp h)
  have ht := SevenDescent.residue_certificate ⟨(x%49).toNat,by omega⟩
    ⟨(y%49).toNat,by omega⟩ ⟨(z%49).toNat,by omega⟩
  have hxt : ((x%49).toNat:ℤ)=x%49 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hyt : ((y%49).toNat:ℤ)=y%49 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hzt : ((z%49).toNat:ℤ)=z%49 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  simp only [hxt,hyt,hzt] at ht
  have ho := ht hh
  have hx7 : (x%49)%7=x%7 := by omega
  have hy7 : (y%49)%7=y%7 := by omega
  have hz7 : (z%49)%7=z%7 := by omega
  simpa only [SevenDescent.Certificate,Int.add_emod,Int.mul_emod,Int.sub_emod,
    Int.neg_emod,Int.emod_emod,hx7,hy7,hz7] using ho

theorem descent_fortynine (n : ℤ) (hrep : ∃ x y z : ℤ, x^2+y^2+z^2=49*n) :
    ∃ x y z : ℤ, x^2+y^2+z^2=n := by
  obtain ⟨x,y,z,he⟩ := hrep
  have hh := seven_descent_certificate x y z ⟨n,he⟩
  unfold SevenDescent.Certificate at hh
  simp only [← Int.dvd_iff_emod_eq_zero] at hh
  rcases hh with h | h | h | h | h | h | h | h | h
  · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩ := h
    exact ⟨a,b,c,by nlinarith only [he]⟩
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]

theorem balanced_fortynine {n : ℤ} (hdiv : 49 ∣ n)
    (hrep : ∃ x y z : ℤ, x^2+y^2+z^2=n) : Balanced n := by
  obtain ⟨m,rfl⟩ := hdiv
  obtain ⟨x,y,z,hm⟩ := exists_maximizer (descent_fortynine m hrep)
  obtain ⟨hy,hyx,hzy⟩ := maximizer_ordered hm
  have he : x^2+y^2+|z|^2=m := by simpa only [sq_abs] using hm.1
  exact seven_rep_bound he (abs_nonneg _) hzy hyx

end ModThreeSpread
