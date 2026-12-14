import Mathlib
namespace FourSquareRefinement

structure Point where
  x : ℤ
  y : ℤ
  z : ℤ
  w : ℤ
  t : ℤ

namespace Point

def N (v : Point) := v.x^2+v.y^2+v.z^2+v.w^2
def Q (v : Point) := v.x*v.y+2*v.z*v.w-v.t^2
def dot (v u : Point) := v.x*u.x+v.y*u.y+v.z*u.z+v.w*u.w
def polar (v u : Point) := v.x*u.y+v.y*u.x+2*v.z*u.w+2*v.w*u.z-2*v.t*u.t
def comb (v u : Point) (a b : ℤ) : Point :=
  ⟨a*v.x+b*u.x,a*v.y+b*u.y,a*v.z+b*u.z,a*v.w+b*u.w,a*v.t+b*u.t⟩

lemma norm_comb (v u : Point) (a b : ℤ) :
    (v.comb u a b).N = a^2*v.N + 2*a*b*(v.dot u) + b^2*u.N := by
  simp only [N,comb,dot]
  ring

lemma cone_comb {v u : Point} (hv : v.Q=0) (hu : u.Q=0) (hp : v.polar u=0)
    (a b : ℤ) : (v.comb u a b).Q=0 := by
  simp only [Q,comb,polar] at *
  linear_combination a^2*hv + b^2*hu + a*b*hp


def left (p : Point) := p.x+p.y
def right (p : Point) := p.z+p.w

lemma zeroNorm {p : Point} (hq : p.Q=0) (hl : p.left=0) (hr : p.right=0) : p.N=0 := by
  unfold Q at hq
  unfold left at hl
  unfold right at hr
  unfold N
  nlinarith [sq_nonneg p.t,sq_nonneg p.x,sq_nonneg p.z,
    congrArg (fun a : ℤ => a^2) hl,congrArg (fun a : ℤ => a^2) hr,
    sq_nonneg p.y, sq_nonneg p.w]

lemma direction {p u : Point} (hq : p.Q=0) (hp : (p.comb u 1 1).Q=0)
    (hm : (p.comb u 1 (-1)).Q=0) : u.Q=0 := by
  unfold Q comb at *
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  linear_combination hp + hm - 2*hq

def triple (p q r : Point) (a b c : ℤ) := (p.comb q a b).comb r 1 c

lemma tripleLeft (p q r : Point) (a b c : ℤ) :
    (triple p q r a b c).left = a*p.left+b*q.left+c*r.left := by
  unfold triple comb left
  ring

lemma tripleRight (p q r : Point) (a b c : ℤ) :
    (triple p q r a b c).right = a*p.right+b*q.right+c*r.right := by
  unfold triple comb right
  ring

lemma projectedKernel (p q r : Point) :
    ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      (triple p q r a b c).left=0 ∧ (triple p q r a b c).right=0 := by
  simp only [tripleLeft,tripleRight]
  by_cases h : p.left*q.right-p.right*q.left = 0
  · by_cases h₁ : p.left = 0
    · by_cases h₂ : p.right = 0
      · exact ⟨1,0,0,by simp [h₁,h₂]⟩
      · exact ⟨q.right,-p.right,0,Or.inr (.inl (neg_ne_zero.mpr h₂)),
          by linear_combination h,by ring⟩
    · exact ⟨q.left,-p.left,0,Or.inr (.inl (neg_ne_zero.mpr h₁)),
        by ring,by linear_combination -h⟩
  exact ⟨q.left*r.right-q.right*r.left,r.left*p.right-r.right*p.left,
    p.left*q.right-p.right*q.left,Or.inr (.inr h),by ring,by ring⟩


theorem ternaryCone (base p q r : Point) (hb : base.Q=0)
    (h : ∀ a b c k : ℤ, (base.comb (triple p q r a b c) 1 k).Q=0) :
    ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ (triple p q r a b c).N=0 := by
  obtain ⟨a,b,c,hn,hl,hr⟩ := projectedKernel p q r
  exact ⟨a,b,c,hn,zeroNorm (direction hb (h a b c _) (h a b c _)) hl hr⟩

def cross (u : Point) := u.x*u.y+2*u.z*u.w

lemma kernelCross (u : Point) (hl : u.left=0) (hr : u.right=0) :
    u.N=0 ∨ u.cross ≤ -1 := by
  unfold left at hl
  unfold right at hr
  have h₁ : u.y = -u.x := by omega
  have h₂ : u.w = -u.z := by omega
  unfold N cross
  rw [h₁,h₂]
  by_cases h : u.x^2+2*u.z^2 = 0
  · left
    nlinarith [sq_nonneg u.x,sq_nonneg u.z]
  right
  have : 0 ≤ u.x^2+2*u.z^2 := by positivity
  have : 1 ≤ u.x^2+2*u.z^2 := by omega
  linarith

lemma crossSum (v u : Point) (k : ℤ) :
    (v.comb u 1 k).cross + (v.comb u 1 (-k)).cross = 2*v.cross+2*k^2*u.cross := by
  simp only [comb,cross]
  ring


lemma crossDirection (base u : Point) (h : ∀ k : ℤ, IsSquare (base.comb u 1 k).cross)
    (hl : u.left=0) (hr : u.right=0) : u.N=0 := by
  apply (kernelCross u hl hr).resolve_right
  intro hu
  let k := base.cross+1
  have h₁ : base.cross < k^2 := by
    unfold k
    nlinarith [sq_nonneg (2*base.cross+1)]
  obtain ⟨a,ha⟩ := h k
  obtain ⟨b,hb⟩ := h (-k)
  have h₂ := crossSum base u k
  rw [ha,hb] at h₂
  nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg k),sq_nonneg a,sq_nonneg b]

theorem rankBound (base p q r : Point)
    (h : ∀ a b c : ℤ, IsSquare (base.comb (triple p q r a b c) 1 1).cross) :
    ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ (triple p q r a b c).N=0 := by
  obtain ⟨a,b,c,hn,hl,hr⟩ := projectedKernel p q r
  refine ⟨a,b,c,hn,crossDirection base _ ?_ hl hr⟩
  intro k
  have he : (base.comb (triple p q r a b c) 1 k).cross =
      (base.comb (triple p q r (k*a) (k*b) (k*c)) 1 1).cross := by
    simp only [triple,comb,cross]
    ring
  rw [he]
  apply h

end Point


lemma smallPrimeSquare {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (hp₈ : p % 8 = 7) (h : (p : ZMod q) = -1) : IsSquare (q : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  by_cases h₂ : q = 2
  · subst q
    norm_cast
    exact (ZMod.exists_sq_eq_two_iff (by omega)).mpr (.inr hp₈)
  have hodd := hq.mod_two_eq_one_iff_ne_two.mpr h₂
  rcases (show q%4 = 1 ∨ q%4 = 3 by omega) with h₁|h₃
  · rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := q) h₁ (by omega : p ≠ 2)]
    rw [h, ZMod.exists_sq_eq_neg_one_iff]
    omega
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (by omega : p%4 = 3) h₃ hqp.ne']
    rw [h, ZMod.exists_sq_eq_neg_one_iff]
    omega


lemma arbitrarilyLargeInert (B M : ℕ) :
    ∃ p : ℕ, M < p ∧ p.Prime ∧ p % 40 = 39 ∧
      ∀ D : ℕ, 0 < D → D ≤ B → ¬IsSquare (-(D : ZMod p)) := by
  obtain ⟨p,hp,hpr,hpm⟩ := Nat.forall_exists_prime_gt_and_zmodEq (M+B)
    (q := 40 * B.factorial) (a := -1) (by positivity) (by exact ⟨-1,0,by ring⟩)
  have : Fact p.Prime := ⟨hpr⟩
  have hr : (p : ℤ) ≡ -1 [ZMOD 40] :=
    hpm.of_dvd (by norm_cast; exact dvd_mul_right _ _)
  have hr' : p % 40 = 39 := by
    unfold Int.ModEq at hr
    omega
  have hp₈ : p % 8 = 7 := by omega
  refine ⟨p,by omega,hpr,hr',?_⟩
  have hs : ∀ D : ℕ, 0 < D → D ≤ B → IsSquare (D : ZMod p) := by
    intro D
    induction D using induction_on_primes with
    | zero => simp
    | one => simp
    | prime_mul q n hq ih =>
      intro h₁ h₂
      have hq' := (Nat.le_of_dvd h₁ (dvd_mul_right q n)).trans h₂
      have hn := (Nat.le_of_dvd h₁ (dvd_mul_left n q)).trans h₂
      have hm := hpm.of_dvd (Int.natCast_dvd_natCast.mpr
        (dvd_mul_of_dvd_right (Nat.dvd_factorial hq.pos hq') 40))
      have he := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hm
      push_cast at he
      rw [Nat.cast_mul]
      exact (smallPrimeSquare hpr hq (by omega) hp₈ he).mul
        (ih (Nat.pos_of_mul_pos_left h₁) hn)
  intro D hD hl hsq
  obtain ⟨a,ha⟩ := hs D hD hl
  obtain ⟨b,hb⟩ := hsq
  have hne : (D : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hD (by omega)
  have hna : a ≠ 0 := by intro h; simp [h] at ha; contradiction
  apply (show ¬IsSquare (-1 : ZMod p) by rw [ZMod.exists_sq_eq_neg_one_iff]; omega)
  refine ⟨b/a, ?_⟩
  rw [div_mul_div_comm, ← ha, ← hb]
  field_simp


lemma determinantRoot {p : ℕ} [Fact p.Prime] {a b c u v : ZMod p}
    (h : a*u^2+2*b*u*v+c*v^2 = 0) (hv : v ≠ 0) :
    IsSquare (-(a*c-b^2)) := by
  refine ⟨(a*u+b*v)/v, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hv hv)]
  linear_combination -a*h

lemma rootOfBinaryRep {p D : ℕ} {s : ℤ} (hp : p.Prime) (hs : ¬ (p:ℤ) ∣ s) {a b c u v : ℤ}
    (hd : a*c-b^2 = D) (h : (p:ℤ)*s = a*u^2+2*b*u*v+c*v^2) :
    IsSquare (-(D : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hh := congrArg (fun x : ℤ => (x : ZMod p)) h.symm
  have hd' := congrArg (fun x : ℤ => (x : ZMod p)) hd
  push_cast at hh hd'
  rw [ZMod.natCast_self, zero_mul] at hh
  rw [← hd']
  by_cases hv : (v : ZMod p) = 0
  · by_cases hu : (u : ZMod p) = 0
    · obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu
      obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hv
      rw [hx,hy] at h
      have hp' : (p:ℤ) ∣ s := by
        refine ⟨a*x^2+2*b*x*y+c*y^2, ?_⟩
        apply mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)
        linear_combination h
      exact (hs hp').elim
    · rw [mul_comm (a : ZMod p) (c : ZMod p)]
      exact determinantRoot (u := v) (by linear_combination hh) hu
  · exact determinantRoot hh hv


theorem missBoundedDeterminants (B M : ℕ) :
    ∃ p : ℕ, M < p ∧ p.Prime ∧ p % 40 = 39 ∧
      ∀ a b c u v : ℤ, 0 < a*c-b^2 → a*c-b^2 ≤ B →
        4*(p:ℤ) ≠ a*u^2+2*b*u*v+c*v^2 := by
  obtain ⟨p,hm,hp,hr,hs⟩ := arbitrarilyLargeInert B M
  refine ⟨p,hm,hp,hr,?_⟩
  intro a b c u v hd hl he
  have h4 : ¬ (p:ℤ) ∣ 4 := by
    have : ¬ p ∣ 4 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact_mod_cast this
  apply hs (a*c-b^2).toNat (by omega) (by omega)
  exact rootOfBinaryRep hp h4 (by omega : a*c-b^2 = ((a*c-b^2).toNat:ℤ))
    (u := u) (v := v) (by rw [mul_comm (p:ℤ), he])


lemma meet {m p : ℕ} (h : p.Coprime m) (a b : ℤ) :
    ∃ c : ℤ, c ≡ a [ZMOD m] ∧ c ≡ b [ZMOD p] := by
  obtain ⟨u,v,he⟩ := h.isCoprime
  refine ⟨a*u*p+b*v*m,Int.modEq_iff_dvd.mpr ⟨(a-b)*v,?_⟩,
    Int.modEq_iff_dvd.mpr ⟨(b-a)*u,?_⟩⟩
  · linear_combination -a*he
  · linear_combination -b*he

lemma larger {m : ℕ} (hm : 0 < m) (a B : ℤ) :
    ∃ b : ℤ, b ≡ a [ZMOD m] ∧ B < b := by
  let k := |B-a|+1
  have h₁ : (1:ℤ) ≤ m := by omega
  have h₂ : 0 ≤ k := by unfold k; positivity
  have h₃ : B-a < k := by unfold k; linarith [le_abs_self (B-a)]
  refine ⟨a+m*k,Int.modEq_iff_dvd.mpr ⟨-k,by ring⟩,?_⟩
  nlinarith

structure BadPolynomial where
  eval : ℤ → ℤ → ℤ → ℤ
  neg : ∃ a b c, eval a b c < 0
  compatible : ∀ (m : ℤ) {a b c x y z}, x ≡ a [ZMOD m] → y ≡ b [ZMOD m] →
    z ≡ c [ZMOD m] → eval x y z ≡ eval a b c [ZMOD m]

lemma nonsquareOfNegative (d : ℤ) (hd : d < 0) (m : ℕ) :
    ∃ p : ℕ, m < p ∧ p.Prime ∧ ¬IsSquare (d : ZMod p) := by
  obtain ⟨p,hp,hp',_,he⟩ := arbitrarilyLargeInert (-d).toNat m
  refine ⟨p,hp,hp',?_⟩
  have h : d = -(((-d).toNat : ℕ) : ℤ) := by omega
  rw [h]
  push_cast
  exact he _ (by omega) le_rfl


lemma simultaneous (F : List BadPolynomial) (m : ℕ) (hm : 0 < m) (a b c B : ℤ) :
    ∃ x y z : ℤ, B < x ∧ B < y ∧ B < z ∧ x ≡ a [ZMOD m] ∧ y ≡ b [ZMOD m] ∧
      z ≡ c [ZMOD m] ∧ ∀ f ∈ F, ¬IsSquare (f.eval x y z) := by
  induction F generalizing m a b c with
  | nil =>
    obtain ⟨x,hx,hx'⟩ := larger hm a B
    obtain ⟨y,hy,hy'⟩ := larger hm b B
    obtain ⟨z,hz,hz'⟩ := larger hm c B
    exact ⟨x,y,z,hx',hy',hz',hx,hy,hz,by simp⟩
  | cons f F ih =>
    obtain ⟨u,v,w,hn⟩ := f.neg
    obtain ⟨p,hp,hpr,hns⟩ := nonsquareOfNegative _ hn m
    have hc := hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm hp)
    obtain ⟨a',ha,hu⟩ := meet hc a u
    obtain ⟨b',hb,hv⟩ := meet hc b v
    obtain ⟨c',hc,hw⟩ := meet hc c w
    obtain ⟨x,y,z,hx,hy,hz,h₁,h₂,h₃,hf⟩ := ih (m*p) (Nat.mul_pos hm hpr.pos) a' b' c'
    rw [Nat.cast_mul] at h₁ h₂ h₃
    have hdm := dvd_mul_right (m:ℤ) (p:ℤ)
    have hdp := dvd_mul_left (p:ℤ) (m:ℤ)
    refine ⟨x,y,z,hx,hy,hz,(h₁.of_dvd hdm).trans ha,(h₂.of_dvd hdm).trans hb,
      (h₃.of_dvd hdm).trans hc,?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · intro hs
      apply hns
      have he := g.compatible p ((h₁.of_dvd hdp).trans hu)
        ((h₂.of_dvd hdp).trans hv) ((h₃.of_dvd hdp).trans hw)
      rw [← (ZMod.intCast_eq_intCast_iff _ _ _).mpr he]
      exact hs.map (Int.castRingHom (ZMod p))
    exact hf g hg


structure Formula where
  base : Point
  p : Point
  q : Point
  r : Point
  indep : ∀ a b c : ℤ, a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 → (Point.triple p q r a b c).N ≠ 0

namespace Formula
open Point

def val (f : Formula) (a b c : ℤ) := f.base.comb (triple f.p f.q f.r a b c) 1 1

lemma neg (f : Formula) : ∃ a b c, (f.val a b c).cross < 0 := by
  obtain ⟨a,b,c,hn,hl,hr⟩ := projectedKernel f.p f.q f.r
  let u := triple f.p f.q f.r a b c
  have hu : u.cross ≤ -1 := (kernelCross u hl hr).resolve_left (f.indep a b c hn)
  let k := f.base.cross+1
  have h₁ : f.base.cross < k^2 := by
    unfold k
    nlinarith [sq_nonneg (2*f.base.cross+1)]
  have h₂ := crossSum f.base u k
  have hneg : (f.base.comb u 1 k).cross < 0 ∨ (f.base.comb u 1 (-k)).cross < 0 := by
    by_contra! he
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg k)]
  have he (l : ℤ) : (f.val (l*a) (l*b) (l*c)).cross = (f.base.comb u 1 l).cross := by
    simp only [val,comb,u,triple,cross]
    ring
  rcases hneg with h|h
  · exact ⟨k*a,k*b,k*c,by rw [he]; exact h⟩
  · exact ⟨-k*a,-k*b,-k*c,by rw [he]; exact h⟩


def polynomial (f : Formula) : BadPolynomial where
  eval a b c := (f.val a b c).cross
  neg := f.neg
  compatible := by
    intro m a b c x y z hx hy hz
    have he (d u v w : ℤ) :
        d+(x*u+y*v+z*w) ≡ d+(a*u+b*v+c*w) [ZMOD m] :=
      (Int.ModEq.refl d).add (((hx.mul_right u).add (hy.mul_right v)).add (hz.mul_right w))
    simp only [val,comb,triple,cross,one_mul]
    exact ((he _ _ _ _).mul (he _ _ _ _)).add
      (((he _ _ _ _).mul_left 2).mul (he _ _ _ _))

theorem simultaneousFailure (F : List Formula) (m : ℕ) (hm : 0 < m) (a b c B : ℤ) :
    ∃ x y z : ℤ, B < x ∧ B < y ∧ B < z ∧ x ≡ a [ZMOD m] ∧ y ≡ b [ZMOD m] ∧
      z ≡ c [ZMOD m] ∧ ∀ f ∈ F, ¬IsSquare (f.val x y z).cross := by
  obtain ⟨x,y,z,hx,hy,hz,h₁,h₂,h₃,hf⟩ := simultaneous (F.map polynomial) m hm a b c B
  exact ⟨x,y,z,hx,hy,hz,h₁,h₂,h₃,fun f h => hf f.polynomial (List.mem_map_of_mem h)⟩

end Formula

