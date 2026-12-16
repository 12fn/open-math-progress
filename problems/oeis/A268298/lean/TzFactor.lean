import TzCompare
open Finset OMA.S_oeis_a268298
namespace A268298

lemma tz_factor {P a b : ℕ} (ha : 0<a) (hab : a<b) (haP : a∣P) (hbP : b∣P) :
    ∃ g h x y : ℕ, P=g*y*(h*x) ∧ a=g*x ∧ b=g*y ∧ 0 < g ∧ 0 < x ∧ x < y := by
  let g := Nat.gcd a b
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hx : g*(a/g)=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hy : g*(b/g)=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hx0 : 0 < a/g := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)) hg
  have hxy : a/g < b/g := (Nat.mul_lt_mul_left hg).mp (by rwa [hx,hy])
  have hcop : (a/g).Coprime (b/g) := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨v,hv⟩ := hbP
  have hd : a/g ∣ b/g*v := by
    apply (mul_dvd_mul_iff_left hg.ne').mp
    rw [hx,← mul_assoc,hy,← hv];exact haP
  obtain ⟨u,hu⟩ := hcop.dvd_of_dvd_mul_left hd
  exact ⟨g,u,a/g,b/g,by rw [hy,mul_comm u,← hu,← hv],hx.symm,hy.symm,hg,hx0,hxy⟩

lemma tz_extract {k p n B C L U : ℕ} (r : TmRow k n) (hp : p.Prime)
    (hu : U≤C*p) (he : r.M=L*p) (hf : 3^(k+1)*r.M=U*p) (hp' : p≤18*U)
    (hout : ∀ i, (∀ j, |r.W j|≤|r.W i|) → ∀ j, j∉tzGood p B r →
        (4:ℤ)*↑(U*p:ℕ)*|r.W j| < |r.W i|) :
    ∃ g h x y, U*p=g*y*(h*x) ∧ EntPair (18*U^2) (20*↑(B*C+2*B:ℕ)+30) g h x y ∧
      h*y≤B*C*p := by
  obtain ⟨i,hi,j,hj,hij,hs,h1,h2⟩ := tz_pair r hp hu he hf hout
  have h3 := (tm_row_factor r i).symm.trans hf
  have h4 := (tm_row_factor r j).symm.trans hf
  have hx0 : 0<r.x i := Nat.zero_lt_of_lt (tz_mag r i).1
  have hj0 := hx0.trans hij
  obtain ⟨g,h,x,y,hP,hi',hj',hg,hx,hxy⟩ := tz_factor hx0 hij ⟨_,h3.symm⟩ ⟨_,h4.symm⟩
  have hy' : r.y j=h*x := Nat.eq_of_mul_eq_mul_left hj0 (by rw [h4,hj',hP])
  have hx' : r.y i=h*y := Nat.eq_of_mul_eq_mul_left hx0 (by rw [h3,hi',hP];ring)
  have hl := (tz_mag r j).2.1
  rw [hj',hy'] at hl
  have hh : h*x < 18*(g*y) := by
    rw [hj',hP] at hs
    apply (Nat.mul_lt_mul_left (show 0<g*y by omega)).mp
    nlinarith
  have hb : U*p ≤ 18*U^2 := by nlinarith
  refine ⟨g,h,x,y,hP,⟨hg,hx,hxy,hl,hh,hP ▸ hb,?_⟩,hx' ▸ (tz_index hp hu hf hi).1⟩
  have ha := tz_score hp hu hf hi hj h1
  have hd := tz_score hp hu hf hj hi h2
  rw [hi',hj',hy',hx'] at ha hd
  unfold entDiff
  rw [←Nat.cast_mul,←Nat.cast_mul,←Nat.cast_mul,←Nat.cast_mul]
  exact abs_le.mpr ⟨by linarith only [hd],ha⟩
