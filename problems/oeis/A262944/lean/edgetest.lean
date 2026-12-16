import Mathlib
namespace QuarticShift

namespace Boundary
noncomputable section
open Finset
open scoped Classical

def h3 (x y : ℝ) := (x+y)*(x^2+y^2)
def h2 (x y z : ℝ) := x*x+y*y+z*z+x*y+y*z+x*z
def slope (x y a b : ℝ) := (a-b)/(y-x)
def bend (x z u v : ℝ) := (v-u)/(z-x)

lemma slopeEq {x y a b A c : ℝ} (hx : a^2+c*x^4=A) (hy : b^2+c*y^4=A)
    (hxy : x < y) :
    (y-x)*slope x y a b=a-b ∧
    (a+b)*slope x y a b = c*h3 x y := by
  have he : (y-x)*slope x y a b=a-b := mul_div_cancel₀ _ (sub_ne_zero.mpr hxy.ne')
  refine ⟨he,?_⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr hxy.ne')
  unfold h3
  linear_combination (a+b)*he + hx - hy

lemma bendEq {x y z a b e c u v : ℝ} (hx : (y-x)*u=a-b) (hy : (z-y)*v=b-e)
    (hu : (a+b)*u=c*h3 x y) (hv : (b+e)*v=c*h3 y z) (hxz : x<z) :
    (z-x)*bend x z u v=v-u ∧
    (a+e)*bend x z u v=c*h2 x y z+u*v := by
  have he : (z-x)*bend x z u v=v-u := mul_div_cancel₀ _ (sub_ne_zero.mpr hxz.ne')
  refine ⟨he,?_⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr hxz.ne')
  unfold h2
  unfold h3 at hu hv
  linear_combination (a+e)*he + hv - hu - v*hx - u*hy

lemma thirdEq {x y z w a b e f c u v q i j : ℝ}
    (hx : (y-x)*u=a-b) (hz : (w-z)*q=e-f)
    (hi : (z-x)*i=v-u) (hj : (w-y)*j=q-v)
    (hi' : (a+e)*i=c*h2 x y z+u*v) (hj' : (b+f)*j=c*h2 y z w+v*q) :
    (a+f)*(j-i)=(w-x)*(c*(x+y+z+w)+u*j+i*q) := by
  unfold h2 at hi' hj'
  linear_combination hj'-hi'-j*hx-i*hz-q*hi-u*hj

lemma slopeBound {x y a b u t c : ℝ}
    (hx : 0≤x) (hxy : x < y) (hy : y≤t^32) (ht : 1≤t)
    (ha : t^62≤a) (hb : t^62≤b) (hc : 0 < c) (hc' : c≤24)
    (hu : (a+b)*u=c*h3 x y) : 0 < u ∧ u≤96*t^34 := by
  have ht' : 0 < t := by linarith
  have hy' := hx.trans_lt hxy
  have hpos : 0 < c*h3 x y := by unfold h3;positivity
  have h0 : 0 < t^62 := by positivity
  have hu' : 0 < u := pos_of_mul_pos_right (hu.symm ▸ hpos) (by linarith)
  refine ⟨hu',?_⟩
  apply le_of_mul_le_mul_left _ h0
  calc
    _ ≤ (a+b)*u := mul_le_mul_of_nonneg_right (by linarith) hu'.le
    _ = c*h3 x y := hu
    _ ≤ 24*((t^32+t^32)*((t^32)^2+(t^32)^2)) := by
      unfold h3
      have := hxy.le.trans hy
      gcongr
    _ = _ := by ring

lemma bendBound {x y z a e u v i t c : ℝ}
    (hx : 0≤x) (hxy : x < y) (hyz : y < z) (hz : z≤t^32) (ht : 1≤t)
    (ha : t^62≤a) (he : t^62≤e) (hc : 0 < c) (hc' : c≤24)
    (hu : 0 < u ∧ u≤96*t^34) (hv : 0 < v ∧ v≤96*t^34)
    (hi : (a+e)*i=c*h2 x y z+u*v) : 0 < i ∧ i≤9360*t^6 := by
  have ht' : 0 < t := by linarith
  have hy' := hx.trans_lt hxy
  have hz' := hy'.trans hyz
  have h0 : 0 < t^62 := by positivity
  have hpos : 0 < c*h2 x y z+u*v := by
    have := hu.1
    have := hv.1
    unfold h2;positivity
  have hi0 : 0 < i := pos_of_mul_pos_right (hi.symm ▸ hpos) (by linarith)
  refine ⟨hi0,?_⟩
  have h1 : h2 x y z ≤ h2 (t^32) (t^32) (t^32) := by
    have := hyz.le.trans hz
    have := hxy.le.trans this
    unfold h2
    gcongr
  have h2' : h2 x y z ≥ 0 := by unfold h2;positivity
  have h3 : t^64≤t^68 := pow_le_pow_right₀ ht (by decide)
  apply le_of_mul_le_mul_left _ h0
  calc
    _ ≤ (a+e)*i := mul_le_mul_of_nonneg_right (by linarith) hi0.le
    _ = _ := hi
    _ ≤ 24*h2 (t^32) (t^32) (t^32)+96*t^34*(96*t^34) :=
      add_le_add (mul_le_mul hc' h1 h2' (by norm_num))
        (mul_le_mul hu.2 hv.2 hv.1.le (by positivity))
    _ ≤ _ := by unfold h2;linarith

def det (x y z w : ℝ) := (y-x)*(z-y)*(w-z)*(z-x)*(w-y)

lemma thirdInt {x y z w a b e f : ℕ} {u v q i j : ℝ}
    (hx : ((y:ℝ)-x)*u=(a:ℝ)-b) (hy : ((z:ℝ)-y)*v=(b:ℝ)-e) (hz : ((w:ℝ)-z)*q=(e:ℝ)-f)
    (hi : ((z:ℝ)-x)*i=v-u) (hj : ((w:ℝ)-y)*j=q-v) :
    ∃ k : ℤ, det x y z w*(j-i) = k := by
  let prod (x y z a b e : ℤ) := (y-x)*(b-e)-(z-y)*(a-b)
  refine ⟨((y:ℤ)-x)*(z-x)*prod y z w b e f - ((w:ℤ)-z)*(w-y)*prod x y z a b e,?_⟩
  dsimp [prod,det]
  push_cast
  have h1 : ((z:ℝ)-x)*(y-x:ℝ)*(z-y:ℝ)*i =
      (y-x:ℝ)*(b-e:ℝ)-(z-y:ℝ)*(a-b:ℝ) := by
    linear_combination (y-x:ℝ)*(z-y:ℝ)*hi+(y-x:ℝ)*hy-(z-y:ℝ)*hx
  have h2 : ((w:ℝ)-y)*(z-y:ℝ)*(w-z:ℝ)*j =
      (z-y:ℝ)*(e-f:ℝ)-(w-z:ℝ)*(b-e:ℝ) := by
    linear_combination (z-y:ℝ)*(w-z:ℝ)*hj+(z-y:ℝ)*hz-(w-z:ℝ)*hy
  linear_combination (y-x:ℝ)*(z-x:ℝ)*h2 - (w-z:ℝ)*(w-y:ℝ)*h1

lemma thirdImpossible {x y z w a f c i j u q t : ℝ}
    (hx : 0≤x) (h1 : x < y) (h2 : y < z) (h3 : z < w) (hw : w≤t^32) (ht : 4≤t)
    (hc : 0 < c) (hc' : c≤24) (hgap : w-x<t) (ha : t^62≤a) (hf : t^62≤f)
    (hi : 0 < i ∧ i≤9360*t^6) (hj : 0 < j ∧ j≤9360*t^6)
    (hu : 0 < u ∧ u≤96*t^34) (hq : 0 < q ∧ q≤96*t^34)
    (he : (a+f)*(j-i)=(w-x)*(c*(x+y+z+w)+u*j+i*q))
    (hInt : ∃ k : ℤ, det x y z w*(j-i) = k) : False := by
  have ht' : 1≤t := by linarith
  have ht0 : 0 < t := by linarith
  have h0 : 0 < t^62 := by positivity
  have hy := hx.trans_lt h1
  have hz := hy.trans h2
  have hw' := hz.trans h3
  have hsub : 0 < w-x := by linarith
  obtain ⟨hi0,hi'⟩ := hi
  obtain ⟨hj0,hj'⟩ := hj
  obtain ⟨hu0,hu'⟩ := hu
  obtain ⟨hq0,hq'⟩ := hq
  have hpos : 0 < (w-x)*(c*(x+y+z+w)+u*j+i*q) := by positivity
  have hji : 0 < j-i := pos_of_mul_pos_right (he.symm ▸ hpos) (by linarith)
  have hd : 0 < det x y z w := by
    have := sub_pos.mpr (h1.trans h2)
    have := sub_pos.mpr (h2.trans h3)
    unfold det
    exact mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2))
      (sub_pos.mpr h3)) (sub_pos.mpr (h1.trans h2))) (sub_pos.mpr (h2.trans h3))
  have hd' : det x y z w ≤ t^5 := by
    have := sub_pos.mpr h1
    have := sub_pos.mpr h2
    have := sub_pos.mpr h3
    have := sub_pos.mpr (h1.trans h2)
    have := sub_pos.mpr (h2.trans h3)
    unfold det
    rw [show t^5=t*t*t*t*t by ring]
    gcongr <;> linarith
  obtain ⟨k,hk⟩ := hInt
  have hL : 1≤det x y z w*(j-i) := by
    have hkp : (0:ℝ)<k := hk ▸ mul_pos hd hji
    have hk' : 0 < k := by exact_mod_cast hkp
    rw [hk]; exact_mod_cast (show 1≤k by omega)
  have hS : c*(x+y+z+w)+u*j+i*q ≤ 1800000*t^40 := by
    have h4 : x+y+z+w ≤ 4*t^32 := by linarith
    have h5 := mul_le_mul hc' h4 (by positivity) (by norm_num)
    have h6 := mul_le_mul hu' hj' hj0.le (by positivity)
    have h7 := mul_le_mul hi' hq' hq0.le (by positivity)
    linarith [pow_le_pow_right₀ ht' (show 32 ≤ 40 by decide),show 0≤t^40 by positivity]
  have h8 : t^62 ≤ t^5*(t*(1800000*t^40)) := by
    calc
      _ ≤ (a+f)*(det x y z w*(j-i)) :=
        (show t^62≤a+f by linarith).trans (le_mul_of_one_le_right (by linarith) hL)
      _ = det x y z w*((w-x)*(c*(x+y+z+w)+u*j+i*q)) := by rw [← he];ring
      _ ≤ _ := mul_le_mul hd' (mul_le_mul hgap.le hS (by positivity) (by positivity))
        hpos.le (by positivity)
  have h9 : 1800000 < t^16 :=
    lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 16)
  linarith [mul_lt_mul_of_pos_right h9 (show 0 < t^46 by positivity)]

lemma fourSmall {t c A x y z w a b e f : ℕ}
    (h1 : x < y) (h2 : y < z) (h3 : z < w) (hw : w≤t^32) (ht : 4≤t)
    (hc : 0 < c) (hc' : c≤24) (hgap : w<x+t)
    (ha : t^62≤a) (hb : t^62≤b) (he : t^62≤e) (hf : t^62≤f)
    (hx1 : a^2+c*x^4=A) (hy1 : b^2+c*y^4=A) (hz1 : e^2+c*z^4=A) (hw1 : f^2+c*w^4=A) : False := by
  have hgap' : (w:ℝ)-x<t := sub_lt_iff_lt_add.mpr (by rw [add_comm];exact_mod_cast hgap)
  have h1' : (x:ℝ)<y := by exact_mod_cast h1
  have h2' : (y:ℝ)<z := by exact_mod_cast h2
  have h3' : (z:ℝ)<w := by exact_mod_cast h3
  have hw' : (w:ℝ)≤(t:ℝ)^32 := by exact_mod_cast hw
  have ht' : (4:ℝ)≤t := by exact_mod_cast ht
  have ht1 : (1:ℝ)≤t := by linarith
  have hc1 : (0:ℝ)<c := by exact_mod_cast hc
  have hc2 : (c:ℝ)≤24 := by exact_mod_cast hc'
  have hA : (t:ℝ)^62≤a := by exact_mod_cast ha
  have hB : (t:ℝ)^62≤b := by exact_mod_cast hb
  have hE : (t:ℝ)^62≤e := by exact_mod_cast he
  have hF : (t:ℝ)^62≤f := by exact_mod_cast hf
  have hx : (a:ℝ)^2+c*(x:ℝ)^4=A := by exact_mod_cast hx1
  have hy : (b:ℝ)^2+c*(y:ℝ)^4=A := by exact_mod_cast hy1
  have hz : (e:ℝ)^2+c*(z:ℝ)^4=A := by exact_mod_cast hz1
  have hww : (f:ℝ)^2+c*(w:ℝ)^4=A := by exact_mod_cast hw1
  obtain ⟨hu,hu'⟩ := slopeEq hx hy h1'
  obtain ⟨hv,hv'⟩ := slopeEq hy hz h2'
  obtain ⟨hq,hq'⟩ := slopeEq hz hww h3'
  obtain ⟨hi,hi'⟩ := bendEq hu hv hu' hv' (h1'.trans h2')
  obtain ⟨hj,hj'⟩ := bendEq hv hq hv' hq' (h2'.trans h3')
  have h4 := slopeBound (Nat.cast_nonneg _) h1' ((h2'.trans h3').le.trans hw') ht1 hA hB hc1 hc2 hu'
  have h5 := slopeBound (Nat.cast_nonneg _) h2' (h3'.le.trans hw') ht1 hB hE hc1 hc2 hv'
  have h6 := slopeBound (Nat.cast_nonneg _) h3' hw' ht1 hE hF hc1 hc2 hq'
  have h7 := bendBound (Nat.cast_nonneg _) h1' h2' (h3'.le.trans hw') ht1 hA hE hc1 hc2 h4 h5 hi'
  have h8 := bendBound (Nat.cast_nonneg _) h2' h3' hw' ht1 hB hF hc1 hc2 h5 h6 hj'
  exact thirdImpossible (Nat.cast_nonneg _) h1' h2' h3' hw' ht' hc1 hc2 hgap' hA hF
    h7 h8 h4 h6 (thirdEq hu hq hi hj hi' hj') (thirdInt hu hv hq hi hj)

lemma chunk {t c A : ℕ} (ht : 4≤t) (hc : 0 < c) (hc' : c≤24)
    (s : Finset ℕ) (j : ℕ) (f : ℕ → ℕ)
    (hs : ∀ x ∈ s, x ≤ t^32 ∧ x/t=j ∧ t^62≤f x ∧ (f x)^2+c*x^4=A) : s.card ≤ 3 := by
  by_contra! h
  let g := s.orderEmbOfCardLe (show 4 ≤ s.card from h)
  have hg (i : Fin 4) := hs (g i) (s.orderEmbOfCardLe_mem _ _)
  have he : g 3 < g 0+t := by
    have h1 := Nat.mul_div_le (g 0) t
    have h2 := Nat.lt_mul_div_succ (g 3) (by omega : 0 < t)
    rw [(hg 0).2.1] at h1
    rw [(hg 3).2.1,mul_add,mul_one] at h2
    omega
  exact fourSmall (g.strictMono (by decide : (0:Fin 4)<1))
    (g.strictMono (by decide : (1:Fin 4)<2)) (g.strictMono (by decide : (2:Fin 4)<3))
    (hg 3).1 ht hc hc' he (hg 0).2.2.1 (hg 1).2.2.1 (hg 2).2.2.1 (hg 3).2.2.1
    (hg 0).2.2.2 (hg 1).2.2.2 (hg 2).2.2.2 (hg 3).2.2.2

lemma farEnd {t c A : ℕ} (ht : 4≤t) (hc : 0 < c)
    (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ x ∈ s, t^31≤x ∧ f x<t^62 ∧ (f x)^2+c*x^4=A) :
    s.card ≤ t^31 := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  let z := s.min' h
  obtain ⟨hz,hfz,he⟩ := hs z (s.min'_mem h)
  have hsub : s ⊆ Ico z (z+t^31) := by
    intro w hw
    have hwz := s.min'_le w hw
    change z ≤ w at hwz
    refine mem_Ico.mpr ⟨hwz,?_⟩
    by_contra! hf
    have hw' := Nat.pow_le_pow_left hf 4
    have hq : z^4+(t^62)^2 ≤ w^4 := by
      calc
        _ = z^4+(t^31)^4 := by ring
        _ ≤ (z+t^31)^4 := by
          linarith [Nat.zero_le (z^3*t^31),Nat.zero_le (z^2*t^62),Nat.zero_le (z*t^93)]
        _ ≤ _ := hw'
    have hh := Nat.mul_le_mul_left c hq
    have hf' := Nat.pow_lt_pow_left hfz (by decide : 2≠0)
    have hh' := Nat.le_mul_of_pos_left ((t^62)^2) hc
    linarith [(hs w hw).2.2,Nat.zero_le ((f w)^2)]
  exact (card_le_card hsub).trans (by rw [Nat.card_Ico];omega)

lemma highCount {t c A : ℕ} (ht : 4≤t) (hc : 0 < c) (hc' : c≤24)
    (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ x ∈ s, x ≤ t^32 ∧ t^62≤f x ∧ (f x)^2+c*x^4=A) :
    s.card ≤ (t^31+1)*3 := by
  let g (x : ℕ) := x/t
  have hg : Set.MapsTo g ↑s ↑(range (t^31+1)) := by
    intro x hx
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply (Nat.div_le_div_right (hs x hx).1).trans
    rw [show t^32 = t^31*t by ring, Nat.mul_div_cancel _ (by omega)]
  rw [card_eq_sum_card_fiberwise hg]
  have h1 (j : ℕ) : (s.filter (fun x => g x=j)).card ≤ 3 := by
    apply chunk (A:=A) ht hc hc' _ j f
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact ⟨(hs x hx).1,he,(hs x hx).2⟩
  apply (sum_le_sum (s:=range (t^31+1)) (fun j _ => h1 j)).trans
  simp

lemma sparse {t c A : ℕ} (ht : 4≤t) (hc : 0 < c) (hc' : c≤24)
    (s : Finset ℕ) (hs : ∀ x ∈ s, x ≤ t^32 ∧ ∃ y : ℕ, y^2+c*x^4=A) :
    s.card ≤ 6*t^31 := by
  choose! f hf using (show ∀ x ∈ s, ∃ y : ℕ, y^2+c*x^4=A from fun x hx => (hs x hx).2)
  let small := s.filter (fun x => f x<t^62)
  let big := s.filter (fun x => ¬f x<t^62)
  have hb : big.card ≤ (t^31+1)*3 := by
    apply highCount (A:=A) ht hc hc' _ f
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact ⟨(hs x hx).1,le_of_not_gt he,hf x hx⟩
  have hl : (small.filter (· < t^31)).card ≤ t^31 := by
    exact (card_le_card (show small.filter (· < t^31) ⊆ range (t^31) from
      fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans (card_range _).le
  have hr : (small.filter (fun x => ¬x<t^31)).card ≤ t^31 := by
    apply farEnd (A:=A) ht hc _ f
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hx,h1⟩ := mem_filter.mp hx
    exact ⟨le_of_not_gt he,h1,hf x hx⟩
  have h1 := card_filter_add_card_filter_not (s:=small) (fun x => x<t^31)
  have h2 : small.card+big.card=s.card := card_filter_add_card_filter_not (s:=s) (fun x => f x<t^62)
  have h3 := Nat.le_self_pow (by decide : 31≠0) t
  omega

end
end Boundary
