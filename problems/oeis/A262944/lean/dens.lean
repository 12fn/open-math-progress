import Mathlib
namespace OMA.S_oeis_a262944

/-- The condition in the name of A262944 on a tuple, for a given n. -/
def P (n : ℕ) (x y : ℕ) : Prop :=
  0 < y ∧
  ∃ k : ℕ, x ^ 4 + y * (y + 1) / 2 + k ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + k * (3 * k - 1) / 2 = n

/-- A262944: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ | P n t.1 t.2}

end OMA.S_oeis_a262944
open OMA.S_oeis_a262944
namespace QuarticShift
lemma triIdentity (y : ℕ) : (2*(y:ℤ)+1)^2 = 8*((y*(y+1)/2:ℕ):ℤ)+1 := by
  have h2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self y).two_dvd
  zify at h2 ⊢
  linarith

lemma finitePairs (n : ℕ) : Set.Finite {t : ℕ × ℕ | P n t.1 t.2} := by
  apply (Set.finite_Iic (n,n)).subset
  rintro ⟨x,y⟩ ⟨hy,k,hk⟩
  change x ≤ n ∧ y ≤ n
  have hx : x ≤ x^4 := Nat.le_self_pow (by decide) _
  have ht : 2*y ≤ y*(y+1) := by nlinarith
  rcases hk with h|h <;> dsimp at h <;> omega

lemma doubleShift (x y k : ℕ) (h : 0 < y+k) :
    1 < a (x^4 + 9*(k^2 + y*(y+1)/2) + 1) := by
  apply (Set.one_lt_ncard_iff (finitePairs _)).mpr
  refine ⟨(x,3*y+1),(x,y+4*k),?_,?_,?_⟩
  · refine ⟨by dsimp; omega,3*k,.inl ?_⟩
    dsimp
    rw [← Int.natCast_inj]
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    have ht := triIdentity (3*y+1)
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at ht
    linarith [triIdentity y]
  · refine ⟨by dsimp; omega,(2*(y:ℤ)+1-k).natAbs,.inl ?_⟩
    dsimp
    rw [← Int.natCast_inj]
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    rw [Int.natAbs_sq]
    have ht := triIdentity (y+4*k)
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at ht
    linarith [triIdentity y]
  · simp only [ne_eq,Prod.mk.injEq]
    omega


namespace Density

open Finset

lemma fibers {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β}
    (f : α → β) (hm : ∀ a ∈ s, f a ∈ t) {B : ℕ}
    (h : ∀ b ∈ t, ∀ v : Finset α, (∀ x ∈ v, x ∈ s ∧ f x = b) → v.card ≤ B) :
    s.card ≤ t.card * B := by
  rw [Finset.card_eq_sum_card_fiberwise (show Set.MapsTo f ↑s ↑t from hm)]
  simpa using (Finset.sum_le_sum (s := t) (f := fun b => (s.filter (fun x => f x = b)).card)
    (g := fun _ => B) (fun b hb => h b hb _ (fun _ hx => Finset.mem_filter.mp hx)))

set_option maxHeartbeats 2000000 in
lemma vandermonde {x g a b c d e : ℕ} (ha : (g:ℤ) ∣ (a:ℤ)^4-x^4)
    (hb : (g:ℤ) ∣ (b:ℤ)^4-x^4) (hc : (g:ℤ) ∣ (c:ℤ)^4-x^4)
    (hd : (g:ℤ) ∣ (d:ℤ)^4-x^4) (he : (g:ℤ) ∣ (e:ℤ)^4-x^4) :
    (g:ℤ) ∣ ((b:ℤ)-a)*(c-a:ℤ)*(d-a:ℤ)*(e-a:ℤ)*(c-b:ℤ)*
      (d-b:ℤ)*(e-b:ℤ)*(d-c:ℤ)*(e-c:ℤ)*(e-d:ℤ) := by
  let v (i j k l : ℤ) := (j-i)*(k-i)*(l-i)*(k-j)*(l-j)*(l-k)
  have ht := dvd_add (dvd_sub (dvd_add (dvd_sub
    (dvd_mul_of_dvd_left ha (v b c d e))
    (dvd_mul_of_dvd_left hb (v a c d e)))
    (dvd_mul_of_dvd_left hc (v a b d e)))
    (dvd_mul_of_dvd_left hd (v a b c e)))
    (dvd_mul_of_dvd_left he (v a b c d))
  convert ht using 1
  · rfl
  dsimp [v]
  ring

lemma fewRoots {g t x : ℕ} (hgt : t^10 ≤ g) (s : Finset ℕ) (j : ℕ)
    (hs : ∀ w ∈ s, w / t = j ∧ (g:ℤ) ∣ (w:ℤ)^4-x^4) (ht : 0 < t) :
    s.card ≤ 4 := by
  by_contra! hf
  have h5 : 5 ≤ s.card := hf
  let f := s.orderEmbOfCardLe h5
  have hw (i : Fin 5) := hs (f i) (s.orderEmbOfCardLe_mem h5 i)
  have hd := vandermonde (hw 0).2 (hw 1).2 (hw 2).2 (hw 3).2 (hw 4).2
  have hbound (i k : Fin 5) (hik : i < k) :
      0 < (f k:ℤ)-f i ∧ (f k:ℤ)-f i < t := by
    have := f.strictMono hik
    have hi := Nat.mul_div_le (f i) t
    have hk := Nat.lt_mul_div_succ (f k) ht
    rw [(hw i).1] at hi
    rw [(hw k).1,mul_add,mul_one] at hk
    omega
  have h0 := hbound 0 1 (by decide)
  have h1 := hbound 0 2 (by decide)
  have h2 := hbound 0 3 (by decide)
  have h3 := hbound 0 4 (by decide)
  have h4 := hbound 1 2 (by decide)
  have h5' := hbound 1 3 (by decide)
  have h6 := hbound 1 4 (by decide)
  have h7 := hbound 2 3 (by decide)
  have h8 := hbound 2 4 (by decide)
  have h9 := hbound 3 4 (by decide)
  have step {a b c : ℤ} (ha : 0 < a ∧ a < c) (hb : 0 < b ∧ b < t) :
      0 < a*b ∧ a*b < c*t :=
    ⟨mul_pos ha.1 hb.1,mul_lt_mul ha.2 hb.2.le hb.1 (ha.1.trans ha.2).le⟩
  have hp := step (step (step (step (step (step (step (step (step h0 h1) h2) h3) h4)
    h5') h6) h7) h8) h9
  have hu := Int.le_of_dvd hp.1 hd
  have he : (t:ℤ)*t*t*t*t*t*t*t*t*t ≤ g := by
    rw [show (t:ℤ)*t*t*t*t*t*t*t*t*t = (t:ℤ)^10 by ring]; exact_mod_cast hgt
  exact hp.2.not_ge (he.trans hu)

def roots (x g H : ℕ) : Finset ℕ :=
  (range H).filter (fun w => (g:ℤ) ∣ (w:ℤ)^4-x^4)

lemma rootBound {g t H : ℕ} (x : ℕ) (hgt : t^10 ≤ g) (ht : 0 < t) (hh : t ≤ H) :
    (roots x g H).card * t ≤ 8*H := by
  have h : (roots x g H).card ≤ (range (H/t+1)).card * 4 := by
    apply fibers (fun w => w/t)
    · intro w hw
      have h' := mem_range.mp (mem_filter.mp hw).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h'.le))
    · intro j _ s hs
      apply fewRoots (x := x) hgt s j _ ht
      intro w hw
      exact ⟨(hs w hw).2,(mem_filter.mp (hs w hw).1).2⟩
  rw [card_range] at h
  nlinarith [Nat.div_mul_le_self H t]

abbrev Point := ℕ × ℕ × ℕ
abbrev Pair := Point × Point

def F (p : Point) := p.1 ^ 4 + 9 * (p.2.1 ^ 2 + 2*p.2.2^2 + 3*p.2.2 + 1) + 1

lemma doubleF (p : Point) : 1 < a (F p) := by
  rcases p with ⟨x,u,v⟩
  have ht : (2*v+1)*(2*v+1+1)/2 = 2*v^2+3*v+1 := by
    rw [show (2*v+1)*(2*v+1+1) = (2*v^2+3*v+1)*2 by ring, Nat.mul_div_cancel _ (by decide)]
  have h := doubleShift x (2*v+1) u (by omega)
  rw [ht,← add_assoc,← add_assoc] at h
  exact h

def U (p : Pair) : ℕ := p.1.2.1
def V (p : Pair) : ℕ := p.1.2.2
def I (p : Pair) : ℕ := p.2.2.1
def J (p : Pair) : ℕ := p.2.2.2
def W (p : Pair) : ℕ := p.2.1
def X (p : Pair) : ℕ := p.1.1

def Fits (M x : ℕ) (p : Pair) : Prop :=
  X p = x ∧ U p < M ∧ V p < M ∧ I p < M ∧ J p < M ∧ F p.1 = F p.2

def du (p : Pair) : ℤ := (U p:ℤ)-I p
def dv (p : Pair) : ℤ := (V p:ℤ)-J p
def G (p : Pair) := (du p).natAbs.gcd (dv p).natAbs
def A (p : Pair) : ℤ := du p / G p
def B (p : Pair) : ℤ := dv p / G p
def height (p : Pair) : ℕ := max (A p).natAbs (B p).natAbs

lemma coeffs (p : Pair) : (G p:ℤ) * A p = du p ∧ (G p:ℤ) * B p = dv p := by
  have hu : (G p:ℤ) ∣ du p := Int.natAbs_dvd_natAbs.mp (by
    rw [Int.natAbs_natCast]; exact Nat.gcd_dvd_left _ _)
  have hv : (G p:ℤ) ∣ dv p := Int.natAbs_dvd_natAbs.mp (by
    rw [Int.natAbs_natCast]; exact Nat.gcd_dvd_right _ _)
  exact ⟨by rw [mul_comm];exact Int.ediv_mul_cancel hu,
    by rw [mul_comm];exact Int.ediv_mul_cancel hv⟩

lemma cop (p : Pair) (hg : 0 < G p) : (A p).natAbs.Coprime (B p).natAbs := by
  have hu : (G p:ℤ) ∣ du p := ⟨_,(coeffs p).1.symm⟩
  have hv : (G p:ℤ) ∣ dv p := ⟨_,(coeffs p).2.symm⟩
  rw [A,B,Int.natAbs_ediv_of_dvd hu,Int.natAbs_ediv_of_dvd hv,Int.natAbs_natCast]
  exact Nat.coprime_div_gcd_div_gcd hg

lemma heightBounds {p : Pair} {M x : ℕ} (hp : Fits M x p) (hg : 0 < G p) :
    0 < height p ∧ height p * G p ≤ M := by
  have hc := cop p hg
  have ha := congrArg Int.natAbs (coeffs p).1
  have hb := congrArg Int.natAbs (coeffs p).2
  rw [Int.natAbs_mul,Int.natAbs_natCast,mul_comm] at ha hb
  obtain ⟨_,hu,hv,hi,hj,_⟩ := hp
  unfold height
  constructor
  · by_contra! hz
    rw [show (A p).natAbs = 0 by omega,show (B p).natAbs = 0 by omega] at hc
    simp at hc
  · rw [← max_mul_mul_right,ha,hb]
    unfold du dv
    omega

def linearPart (p : Pair) : ℤ :=
  A p * ((U p:ℤ)+I p) + B p * (2*((V p:ℤ)+J p)+3)

lemma collision {p : Pair} {M x : ℕ} (hp : Fits M x p) :
    (W p:ℤ)^4 - (x:ℤ)^4 = 9*(G p:ℤ)*linearPart p := by
  obtain ⟨hx,_,_,_,_,h⟩ := hp
  change X p ^ 4 + 9 * (U p ^ 2 + 2*V p^2 + 3*V p + 1) + 1 =
    W p ^ 4 + 9 * (I p ^ 2 + 2*J p^2 + 3*J p + 1) + 1 at h
  rw [hx] at h
  zify at h
  obtain ⟨ha,hb⟩ := coeffs p
  unfold du at ha
  unfold dv at hb
  unfold linearPart
  linear_combination -h - 9*((U p:ℤ)+I p) * ha - 9*(2*((V p:ℤ)+J p)+3) * hb

lemma collisionLine {p q : Pair} {M x : ℕ} (hp : Fits M x p) (hq : Fits M x q)
    (hg : 0 < G p) (hw : W p = W q) (hgg : G p = G q) (ha : A p = A q) (hb : B p = B q) :
    A p * (2*(U p:ℤ)-2*U q) + B p * (4*(V p:ℤ)-4*V q) = 0 := by
  have he := collision hq
  rw [← hw,← hgg,collision hp] at he
  have hz := mul_left_cancel₀ (show (9:ℤ)*G p ≠ 0 by positivity) he
  have hu : du p = du q := by rw [← (coeffs p).1,hgg,ha,(coeffs q).1]
  have hv : dv p = dv q := by rw [← (coeffs p).2,hgg,hb,(coeffs q).2]
  unfold du at hu
  unfold dv at hv
  unfold linearPart at hz
  rw [← ha,← hb] at hz
  linear_combination hz + A p * hu + 2 * B p * hv

lemma extPair {p q : Pair} {M x : ℕ} (hp : Fits M x p) (hq : Fits M x q)
    (hw : W p = W q) (hgg : G p = G q) (ha : A p = A q) (hb : B p = B q)
    (hu : U p = U q) (hv : V p = V q) : p = q := by
  have hx := hp.1.trans hq.1.symm
  have h1 : du p = du q := by rw [← (coeffs p).1,hgg,ha,(coeffs q).1]
  have h2 : dv p = dv q := by rw [← (coeffs p).2,hgg,hb,(coeffs q).2]
  unfold du at h1
  unfold dv at h2
  exact Prod.ext (Prod.ext hx (Prod.ext hu hv))
    (Prod.ext hw (Prod.ext (show I p = I q by omega) (show J p = J q by omega)))

lemma copDiv {a b s t : ℤ} (hc : a.natAbs.Coprime b.natAbs)
    (h : a*s+b*t = 0) : (a.natAbs:ℤ) ∣ t := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  apply hc.dvd_of_dvd_mul_left
  rw [← Int.natAbs_mul]
  apply Int.natAbs_dvd_natAbs.mpr
  exact ⟨-s,by linarith⟩

lemma divEqual {a b h : ℕ} (hd : (h:ℤ) ∣ (a:ℤ)-b) (he : a/h = b/h) : a = b := by
  have hc := Nat.modEq_iff_dvd.mpr hd
  change b % h = a % h at hc
  have hm := Nat.div_add_mod a h
  rw [he,← hc,Nat.div_add_mod] at hm
  exact hm.symm

noncomputable def strip (h : ℕ) : Finset (ℤ × ℤ) :=
  ({(h:ℤ),-(h:ℤ)} ×ˢ Icc (-(h:ℤ)) h) ∪ (Icc (-(h:ℤ)) h ×ˢ {(h:ℤ),-(h:ℤ)})

lemma strip_card {h : ℕ} (hh : 0 < h) : (strip h).card ≤ 12*h := by
  have h2 : ({(h:ℤ),-(h:ℤ)} : Finset ℤ).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  unfold strip
  apply (card_union_le _ _).trans
  rw [card_product,card_product,Int.card_Icc]
  nlinarith [show ((h:ℤ)+1- -(h:ℤ)).toNat = 2*h+1 by omega]

lemma strip_mem (p : Pair) : (A p,B p) ∈ strip (height p) := by
  simp only [strip,mem_union,mem_product,mem_insert,mem_singleton,mem_Icc,
    ← Int.natAbs_eq_iff,height]
  omega

def slot (p : Pair) :=
  if (B p).natAbs ≤ (A p).natAbs then 4*V p/height p else 2*U p/height p

lemma slotInj {p q : Pair} {M x : ℕ} (hp : Fits M x p) (hq : Fits M x q)
    (hg : 0 < G p) (hw : W p = W q) (hgg : G p = G q) (ha : A p = A q) (hb : B p = B q)
    (he : slot p = slot q) : p = q := by
  have hl := collisionLine hp hq hg hw hgg ha hb
  have hh := (heightBounds hp hg).1
  unfold slot height at he
  unfold height at hh
  rw [← ha,← hb] at he
  by_cases h : (B p).natAbs ≤ (A p).natAbs
  · rw [if_pos h,if_pos h,max_eq_left h] at he
    rw [max_eq_left h] at hh
    have hdiv := copDiv (cop p hg) hl
    have hv : 4*V p = 4*V q := divEqual (by push_cast only [Nat.cast_mul,Nat.cast_ofNat]; exact hdiv) he
    have hv' : V p = V q := by omega
    rw [hv',sub_self,mul_zero,add_zero] at hl
    have hu := (mul_eq_zero.mp hl).resolve_left (Int.natAbs_ne_zero.mp hh.ne')
    exact extPair hp hq hw hgg ha hb (by omega) hv'
  · rw [if_neg h,if_neg h,max_eq_right (le_of_not_ge h)] at he
    rw [max_eq_right (le_of_not_ge h)] at hh
    rw [add_comm] at hl
    have hdiv := copDiv (cop p hg).symm hl
    have hu : 2*U p = 2*U q := divEqual (by push_cast only [Nat.cast_mul,Nat.cast_ofNat]; exact hdiv) he
    have hu' : U p = U q := by omega
    rw [hu',sub_self,mul_zero,add_zero] at hl
    have hv := (mul_eq_zero.mp hl).resolve_left (Int.natAbs_ne_zero.mp hh.ne')
    exact extPair hp hq hw hgg ha hb hu' (by omega)

lemma heightCount {M x w g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hm : h ≤ M)
    (s : Finset Pair) (hs : ∀ p ∈ s, Fits M x p ∧ W p=w ∧ G p=g ∧ height p=h) :
    s.card ≤ 60*M := by
  let target := strip h ×ˢ range (4*M/h+1)
  have hle : s.card ≤ target.card := by
    apply card_le_card_of_injOn (fun p => ((A p,B p),slot p))
    · intro p hp
      obtain ⟨hfit,_,_,hht⟩ := hs p hp
      have hu := hfit.2.1
      have hv := hfit.2.2.1
      apply mem_product.mpr
      refine ⟨by rw [← hht]; exact strip_mem p,mem_range.mpr ?_⟩
      change slot p < _
      unfold slot
      rw [hht]
      split <;> exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    · intro p hp q hq he
      obtain ⟨hp',hw,hgp,_⟩ := hs p hp
      obtain ⟨hq',hw',hgq,_⟩ := hs q hq
      simp only [Prod.mk.injEq] at he
      exact slotInj hp' hq' (by omega) (hw.trans hw'.symm) (hgp.trans hgq.symm)
        he.1.1 he.1.2 he.2
  apply hle.trans
  unfold target
  rw [card_product,card_range]
  exact (Nat.mul_le_mul_right _ (strip_card hh)).trans (by nlinarith [Nat.mul_div_le (4*M) h])

lemma fixedCount {M x w g : ℕ} (hg : 0 < g) (s : Finset Pair)
    (hs : ∀ p ∈ s, Fits M x p ∧ W p=w ∧ G p=g) :
    s.card ≤ M/g * (60*M) := by
  have hh : ∀ p ∈ s, height p ∈ Icc 1 (M/g) := by
    intro p hp
    obtain ⟨hfit,_,hgp⟩ := hs p hp
    have hb := heightBounds hfit (hgp.symm ▸ hg)
    rw [hgp] at hb
    exact mem_Icc.mpr ⟨hb.1,(Nat.le_div_iff_mul_le hg).mpr hb.2⟩
  have hl : s.card ≤ (Icc 1 (M/g)).card * (60*M) := by
    apply fibers height hh
    intro h hmem v hv
    obtain ⟨h1,h2⟩ := mem_Icc.mp hmem
    apply heightCount (x := x) (w := w) hg h1 (h2.trans (Nat.div_le_self _ _))
    intro p hp
    obtain ⟨hs',hh'⟩ := hv p hp
    obtain ⟨hfit,hw,hgp⟩ := hs p hs'
    exact ⟨hfit,hw,hgp,hh'⟩
  simpa using hl

def Valid (H x : ℕ) (p : Pair) := Fits (H^2) x p ∧ W p < H

lemma chunkCount {H t g x : ℕ} (ht : 0 < t) (htH : t ≤ H) (htg : t^10 ≤ g)
    (s : Finset Pair) (hs : ∀ p ∈ s, Valid H x p ∧ G p=g) :
    s.card ≤ (8*H/t) * (H^2/t^10 * (60*H^2)) := by
  have ht10 : 0 < t^10 := by positivity
  have hg := ht10.trans_le htg
  have hw (p) (hp : p ∈ s) : W p ∈ roots x g H := by
    obtain ⟨⟨hfit,hw⟩,hgp⟩ := hs p hp
    apply mem_filter.mpr
    refine ⟨mem_range.mpr hw,?_⟩
    rw [collision hfit,hgp]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hr := (Nat.le_div_iff_mul_le ht).mpr (rootBound x htg ht htH)
  apply le_trans _ (Nat.mul_le_mul_right _ hr)
  apply fibers W hw
  intro w _ v hv
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.div_le_div_left htg ht10))
  apply fixedCount (x := x) (w := w) hg
  intro p hp
  obtain ⟨hsp,hwp⟩ := hv p hp
  exact ⟨(hs p hsp).1.1,hwp,(hs p hsp).2⟩

lemma bandCount {H t x : ℕ} (ht : 0 < t) (htH : t ≤ H)
    (s : Finset Pair) (hs : ∀ p ∈ s, Valid H x p ∧ t^10 ≤ G p ∧ G p < (2*t)^10) :
    s.card * t ≤ 491520 * H^5 := by
  have hc : s.card ≤ (Ico (t^10) ((2*t)^10)).card * ((8*H/t) * (H^2/t^10 * (60*H^2))) := by
    apply fibers G (fun p hp => mem_Ico.mpr (hs p hp).2)
    intro g hmem v hv
    apply chunkCount (x := x) ht htH (mem_Ico.mp hmem).1
    intro p hp
    exact ⟨(hs p (hv p hp).1).1,(hv p hp).2⟩
  have hb : (Ico (t^10) ((2*t)^10)).card ≤ 1024*t^10 := by
    rw [Nat.card_Ico,mul_pow]; norm_num
  calc
    _ ≤ 1024*t^10 * ((8*H/t) * (H^2/t^10 * (60*H^2))) * t :=
      Nat.mul_le_mul_right _ (hc.trans (Nat.mul_le_mul_right _ hb))
    _ = 1024 * (8*H/t*t) * (H^2/t^10*t^10) * (60*H^2) := by ring
    _ ≤ 1024 * (8*H) * H^2 * (60*H^2) := by
      gcongr 1024 * ?_ * ?_ * (60*H^2) <;> apply Nat.div_mul_le_self
    _ = _ := by ring

lemma offCount {H x t : ℕ} (ht : 0 < t)
    (s : Finset Pair) (hs : ∀ p ∈ s, Valid H x p ∧ t^10 ≤ G p) :
    s.card * t ≤ 983040 * H^5 := by
  by_cases htH : t ≤ H
  · have ha : (s.filter (fun p => G p < (2*t)^10)).card * t ≤ 491520 * H^5 := by
      apply bandCount (x := x) ht htH
      intro p hp
      obtain ⟨hp',hg⟩ := mem_filter.mp hp
      exact ⟨(hs p hp').1,(hs p hp').2,hg⟩
    have hb : (s.filter (fun p => ¬G p < (2*t)^10)).card * (2*t) ≤ 983040 * H^5 := by
      apply offCount (x := x) (by omega)
      intro p hp
      obtain ⟨hp',hg⟩ := mem_filter.mp hp
      exact ⟨(hs p hp').1,le_of_not_gt hg⟩
    rw [← card_filter_add_card_filter_not (s := s) (fun p => G p < (2*t)^10)]
    linarith
  · have hem : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨⟨hf,_⟩,hg⟩ := hs p hp
      obtain ⟨hh,hm⟩ := heightBounds hf ((show 0 < t^10 by positivity).trans_le hg)
      have hle : G p ≤ H^2 := (Nat.le_mul_of_pos_left _ hh).trans hm
      have hlo := Nat.pow_lt_pow_left (lt_of_not_ge htH) (by decide : 2 ≠ 0)
      have ht2 : t^2 ≤ t^10 := Nat.pow_le_pow_right ht (by decide)
      omega
    simp [hem]
termination_by H + 1 - t
decreasing_by omega

lemma diagCount {H x : ℕ} (s : Finset Pair)
    (hs : ∀ p ∈ s, Valid H x p ∧ G p = 0) : s.card ≤ H^4 := by
  have he (p : Pair) (hp : p ∈ s) : U p = I p ∧ V p = J p ∧ W p = x := by
    obtain ⟨⟨hf,_⟩,hg⟩ := hs p hp
    have h := collision hf
    rw [hg] at h
    norm_num at h
    obtain ⟨hu,hv⟩ := Nat.gcd_eq_zero_iff.mp hg
    unfold du at hu
    unfold dv at hv
    refine ⟨by omega,by omega,?_⟩
    have hw : W p ^ 4 = x ^ 4 := by exact_mod_cast (sub_eq_zero.mp h)
    exact (Nat.pow_left_injective (by decide : 4 ≠ 0)) hw
  have hle : s.card ≤ (range (H^2) ×ˢ range (H^2)).card := by
    apply card_le_card_of_injOn (fun p => (U p,V p))
    · intro p hp
      have hf := (hs p hp).1.1
      exact mem_product.mpr ⟨mem_range.mpr hf.2.1,mem_range.mpr hf.2.2.1⟩
    · intro p hp q hq h
      obtain ⟨hup,hvp,hwp⟩ := he p hp
      obtain ⟨huq,hvq,hwq⟩ := he q hq
      have hx := (hs p hp).1.1.1.trans (hs q hq).1.1.1.symm
      have hu : U p = U q := congrArg Prod.fst h
      have hv : V p = V q := congrArg Prod.snd h
      exact Prod.ext (Prod.ext hx h) (Prod.ext (hwp.trans hwq.symm)
        (Prod.ext (hup.symm.trans (hu.trans huq)) (hvp.symm.trans (hv.trans hvq))))
  rw [card_product,card_range,← pow_add] at hle
  exact hle

lemma collisionCount {H : ℕ} (s : Finset Pair)
    (hs : ∀ p ∈ s, X p < H ∧ Valid H (X p) p) : s.card ≤ 983041 * H^6 := by
  have hle : s.card ≤ (range H).card * (983041 * H^5) := by
    apply fibers X (fun p hp => mem_range.mpr (hs p hp).1)
    intro x _ v hv
    have hh (p) (hp : p ∈ v) : Valid H x p := by
      obtain ⟨hp',hx⟩ := hv p hp
      rw [← hx];exact (hs p hp').2
    have hd := diagCount (x := x) (H := H) (v.filter (fun p => G p = 0))
      (fun p hp => ⟨hh p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
    have ho := offCount (x := x) (H := H) (t := 1) (by decide)
      (v.filter (fun p => G p ≠ 0))
      (fun p hp => ⟨hh p (mem_filter.mp hp).1,by
        have := (mem_filter.mp hp).2
        exact Nat.pos_of_ne_zero this⟩)
    have he := card_filter_add_card_filter_not (s := v) (fun p => G p = 0)
    have hpow : H^4 ≤ H^5 := by
      rcases H.eq_zero_or_pos with rfl|h
      · decide
      · exact Nat.pow_le_pow_right h (by decide)
    linarith
  rw [card_range] at hle
  exact hle.trans_eq (by ring)

lemma imageSquare (s : Finset Point) :
    s.card ^ 2 ≤ (s.image F).card * ((s ×ˢ s).filter (fun p => F p.1 = F p.2)).card := by
  let pairs := (s ×ˢ s).filter (fun p => F p.1 = F p.2)
  let fiber (i : ℕ) := s.filter (fun p => F p = i)
  have h1 : s.card = ∑ i ∈ s.image F, (fiber i).card :=
    card_eq_sum_card_fiberwise (f := F) (fun _ hp => mem_image_of_mem _ hp)
  have h2 : pairs.card = ∑ i ∈ s.image F, (fiber i).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun p : Pair => F p.1) (t := s.image F)
      (s := pairs) (fun _ hp => mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).1)]
    apply sum_congr rfl
    intro i _
    have he : pairs.filter (fun p => F p.1 = i) = fiber i ×ˢ fiber i := by
      ext p
      simp only [pairs,fiber,mem_filter,mem_product]
      grind
    rw [he,card_product,sq]
  have hh := sum_mul_sq_le_sq_mul_sq (s.image F) (fun _ => (1:ℕ)) (fun i => (fiber i).card)
  simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,← h1,← h2] using hh

def box (H : ℕ) : Finset Point := range H ×ˢ range (H^2) ×ˢ range (H^2)

lemma boxLower (H : ℕ) : H^4 ≤ 983041 * ((box H).image F).card := by
  rcases H.eq_zero_or_pos with rfl|hh
  · simp
  have hc : (((box H) ×ˢ (box H)).filter (fun p => F p.1 = F p.2)).card ≤ 983041*H^6 := by
    apply collisionCount
    intro p hp
    simp only [box,mem_filter,mem_product,mem_range] at hp
    obtain ⟨⟨⟨hx,hu,hv⟩,hw,hi,hj⟩,he⟩ := hp
    exact ⟨hx,⟨rfl,hu,hv,hi,hj,he⟩,hw⟩
  have hb := (imageSquare (box H)).trans (Nat.mul_le_mul_left _ hc)
  have hb' : (box H).card = H^5 := by simp [box]; ring
  rw [hb'] at hb
  apply Nat.le_of_mul_le_mul_right _ (show 0 < H^6 by positivity)
  calc
    H^4 * H^6 = (H^5)^2 := by ring
    _ ≤ _ := hb
    _ = _ := by ring

lemma boxUpper {H : ℕ} {p : Point} (hp : p ∈ box H) : F p < 64*H^4 := by
  rcases p with ⟨x,u,v⟩
  simp only [box,mem_product,mem_range] at hp
  obtain ⟨hx,hu,hv⟩ := hp
  have h1 := Nat.pow_lt_pow_left hx (by decide : 4 ≠ 0)
  have h2 := Nat.pow_lt_pow_left hu (by decide : 2 ≠ 0)
  have h3 := Nat.pow_lt_pow_left hv (by decide : 2 ≠ 0)
  rw [← pow_mul] at h2 h3
  have h4 := Nat.le_self_pow (by decide : 2 ≠ 0) v
  dsimp [F]
  norm_num at h2 h3
  omega

open scoped Classical in
lemma manyDouble (H : ℕ) :
    H^4 ≤ 983041 * ((range (64*H^4)).filter (fun n => 1 < a n)).card := by
  apply (boxLower H).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro n hn
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
  exact mem_filter.mpr ⟨mem_range.mpr (boxUpper hp),doubleF p⟩

end Density
