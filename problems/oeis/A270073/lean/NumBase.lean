import ExactSearch
namespace FourSquareRefinement
def ZeroCross (n : ℕ) : Prop :=
  ∃ x y z w : ℤ, 0 ≤ x*y ∧ (n:ℤ)=x^2+y^2+z^2+w^2 ∧ x*y+2*z*w=0

lemma ofZeroCross {n : ℕ} (h : ZeroCross n) : Good n := by
  obtain ⟨x,y,z,w,hxy,hn,hc⟩ := h
  exact ofInt x y z w 0 hxy hn (by simpa using hc)


lemma shortForm {D : ℤ} (hD : 0 < D) (a b c : ℤ) (ha : 0 < a)
    (hd : a*c = D+b^2) :
    ∃ u v m : ℤ, 0 < m ∧ 3*m^2 ≤ 4*D ∧ m = a*u^2+2*b*u*v+c*v^2 := by
  obtain ⟨k,hk,hk'⟩ := center a b ha
  let r := b-a*k
  let s := c-2*b*k+a*k^2
  have h₁ : a*s = D+r^2 := by unfold s r; linear_combination hd
  rcases lt_or_ge s a with hsa|has
  · have hs : 0 < s := pos_of_mul_pos_right (by rw [h₁]; positivity : 0 < a*s) ha.le
    obtain ⟨u,v,m,hp,hb,he⟩ := shortForm hD s r a hs (by rw [mul_comm, h₁])
    refine ⟨v-k*u,u,m,hp,hb,?_⟩
    rw [he]
    unfold s r
    ring
  refine ⟨1,0,a,ha,?_,by ring⟩
  change -a ≤ 2*r at hk
  change 2*r ≤ a at hk'
  nlinarith [mul_nonneg (show 0 ≤ a+2*r by omega) (show 0 ≤ a-2*r by omega)]
termination_by a.toNat
decreasing_by omega


lemma shortLattice {p : ℕ} {A D : ℤ} (hp : 0 < p) (ha : 0 < A) (hd : 0 < D)
    (hr : ∃ r : ZMod p, (A:ZMod p)*r^2+D=0) :
    ∃ x y m : ℤ, 0 < m ∧ 3*m^2 ≤ 4*(A*D) ∧ (p:ℤ)*m = A*x^2+D*y^2 := by
  let : NeZero p := ⟨hp.ne'⟩
  obtain ⟨r,hr⟩ := hr
  have hc : (p:ℤ) ∣ A*(r.val:ℤ)^2+D := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hr
  obtain ⟨c,hc⟩ := hc
  obtain ⟨u,v,m,hm,hb,he⟩ := shortForm (mul_pos ha hd)
    (A*p) (A*r.val) c (by positivity) (by linear_combination -A*hc)
  refine ⟨p*u+r.val*v,v,m,hm,hb,?_⟩
  rw [he]
  linear_combination -v^2*hc

lemma rootAD {p : ℕ} [Fact p.Prime] {A D : ℕ}
    (ha : 0 < A) (hl : A < p) (hs : IsSquare (A : ZMod p)) (ht : IsSquare (-(D : ZMod p))) :
    ∃ r : ZMod p, (A:ZMod p)*r^2+D=0 := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := ht
  have hx' : x ≠ 0 := by
    intro h
    rw [h,zero_mul,ZMod.natCast_eq_zero_iff] at hx
    exact Nat.not_dvd_of_pos_of_lt ha hl hx
  refine ⟨y/x,?_⟩
  rw [hx,div_pow,sq y,← hy,← sq]
  field_simp
  ring


lemma zeroVector {n a b : ℕ} {x y : ℤ}
    (he : (n:ℤ) = (↑(a^2+b^2 : ℕ):ℤ)*x^2+(↑(a^2+4*b^2 : ℕ):ℤ)*y^2) :
    ZeroCross n := by
  refine ⟨(a:ℤ)*|x|,2*b*|y|,(b:ℤ)*|x|,-((a:ℤ)*|y|),by positivity,?_,by ring⟩
  rw [he]
  push_cast
  ring_nf
  simp only [sq_abs]

namespace Fractions
variable {p : ℕ} [Fact p.Prime]
lemma pointUnique (h₂ : (2 : ZMod p) ≠ 0) {u v U V : ZMod p}
    (h : u^2=1+v^2) (h' : U^2=1+V^2) (he : u+v=U+V) : u=U ∧ v=V := by
  have ha : (u+v)*(u-v) = 1 := by linear_combination h
  have hb : (U+V)*(U-V) = 1 := by linear_combination h'
  rw [← he] at hb
  have hne : u+v ≠ 0 := by intro e; simp [e] at ha
  have hd := mul_left_cancel₀ hne (ha.trans hb.symm)
  constructor
  · apply mul_left_cancel₀ h₂
    linear_combination he + hd
  · apply mul_left_cancel₀ h₂
    linear_combination he - hd

def sgn (b : Bool) (x : ZMod p) := if b then -x else x

lemma sgn_sq (b : Bool) (x : ZMod p) : (sgn b x)^2=x^2 := by
  cases b <;> simp [sgn]

lemma signInj (h₂ : (2 : ZMod p) ≠ 0) {x : ZMod p} (hx : x ≠ 0)
    {b c : Bool} (he : sgn b x=sgn c x) : b=c := by
  have h : x ≠ -x := fun hh => (mul_ne_zero h₂ hx) (by linear_combination hh)
  cases b <;> cases c <;> simp_all [sgn,h.symm]


lemma sqSign {p : ℕ} [Fact p.Prime] (h : ¬IsSquare (-1 : ZMod p)) (c : ZMod p) :
    IsSquare c ∨ IsSquare (-c) := by
  by_cases hc : IsSquare c
  · exact .inl hc
  right
  by_contra hh
  have hn := (legendreSym.eq_neg_one_iff p (a := -1)).mpr (by simpa using h)
  have hp := (legendreSym.eq_neg_one_iff p (a := c.val)).mpr (by simpa using hc)
  have hq := (legendreSym.eq_neg_one_iff p (a := (-1)*c.val)).mpr (by simpa using hh)
  rw [legendreSym.mul, hn, hp] at hq
  norm_num at hq


end Fractions
lemma noAxis {p a b : ℕ} (h : ¬IsSquare ((↑(a^2+b^2 : ℕ)) : ZMod p)) :
    0 < a ∧ 0 < b := by
  constructor
  · by_contra! hh
    apply h
    refine ⟨b,?_⟩
    simp [show a=0 by omega,sq]
  · by_contra! hh
    apply h
    refine ⟨a,?_⟩
    simp [show b=0 by omega,sq]

lemma halfPair {a b : ℕ} (ha : a%2=1) (hb : b%2=1) :
    ∃ u v : ℕ, a^2+b^2=2*(u^2+v^2) := by
  obtain ⟨u,hu⟩ : ∃ u : ℕ, 2*u=a+b := ⟨(a+b)/2,by omega⟩
  rcases le_total a b with h|h
  · obtain ⟨v,hv⟩ : ∃ v : ℕ, 2*v+a=b := ⟨(b-a)/2,by omega⟩
    exact ⟨u,v,by nlinarith [congrArg (fun x : ℕ => x^2) hu]⟩
  obtain ⟨v,hv⟩ : ∃ v : ℕ, 2*v+b=a := ⟨(a-b)/2,by omega⟩
  exact ⟨u,v,by nlinarith [congrArg (fun x : ℕ => x^2) hu]⟩


end FourSquareRefinement
