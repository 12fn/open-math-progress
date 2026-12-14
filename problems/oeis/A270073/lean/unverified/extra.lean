import Mathlib

namespace FourSquareRefinement

def Good (n : ℕ) : Prop :=
  ∃ x y z : ℕ, ∃ w : ℤ, x ≤ y ∧ |w| ≤ z ∧ (n : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    IsSquare ((x * y : ℤ) + 2 * z * w)

lemma orderPair (z w : ℤ) :
    ∃ c : ℕ, ∃ d : ℤ, |d| ≤ c ∧ (c : ℤ)^2 + d^2 = z^2 + w^2 ∧ (c : ℤ)*d = z*w := by
  suffices h : ∀ a b : ℤ, |b| ≤ |a| →
      ∃ c : ℕ, ∃ d : ℤ, |d| ≤ c ∧ (c : ℤ)^2 + d^2 = a^2 + b^2 ∧ (c : ℤ)*d = a*b by
    rcases le_total |w| |z| with h'|h'
    · exact h z w h'
    · rw [add_comm (z^2), mul_comm z]
      exact h w z h'
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact ⟨a.natAbs, b, by simpa, by simp, by rw [Int.natAbs_of_nonneg ha]⟩
  · refine ⟨a.natAbs, -b, by simpa, by simp, ?_⟩
    rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge ha), neg_mul_neg]


lemma ofInt {n : ℕ} (x y z w t : ℤ) (hxy : 0 ≤ x*y)
    (hn : (n : ℤ) = x^2+y^2+z^2+w^2) (hs : x*y+2*z*w = t^2) : Good n := by
  obtain ⟨c,d,hd,hcd,hprod⟩ := orderPair z w
  refine ⟨min x.natAbs y.natAbs, max x.natAbs y.natAbs, c, d,
    min_le_max, hd, ?_, t, ?_⟩
  · rw [add_assoc (_ + _), hcd, hn, add_assoc (x^2 + y^2)]
    rcases le_total x.natAbs y.natAbs with h|h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, add_comm (y^2) (x^2)]
  · rw [← Int.natCast_mul, min_mul_max, ← Int.natAbs_mul, Int.natAbs_of_nonneg hxy,
        mul_assoc (2 : ℤ), hprod, ← mul_assoc, hs, sq]

lemma scale {n : ℕ} (s : ℕ) (h : Good n) : Good (s^2 * n) := by
  obtain ⟨x,y,z,w,_,_,hn,t,ht⟩ := h
  refine ofInt ((s:ℤ)*x) (s*y) (s*z) (s*w) (s*t) (by positivity) ?_ ?_
  · push_cast
    rw [hn]
    ring
  · linear_combination (s:ℤ)^2 * ht

lemma ofSquarefree (h : ∀ n : ℕ, Squarefree n → Good n) (n : ℕ) : Good n := by
  obtain ⟨a,b,rfl,ha⟩ := Nat.sq_mul_squarefree n
  exact scale b (h a ha)


lemma center (a b : ℤ) (ha : 0 < a) :
    ∃ k : ℤ, -a ≤ 2*(b-a*k) ∧ 2*(b-a*k) ≤ a := by
  let k := b / a
  have h : b % a + a*k = b := Int.emod_add_mul_ediv b a
  have h₀ := Int.emod_nonneg b ha.ne'
  have h₁ := Int.emod_lt_of_pos b ha
  by_cases h₂ : 2*(b-a*k) ≤ a
  · exact ⟨k, by omega, h₂⟩
  · refine ⟨k+1, ?_⟩
    rw [mul_add, mul_one]
    omega


def ReducedRep (D n : ℤ) : Prop :=
  ∃ a b c u v : ℤ, 0 < a ∧ 0 ≤ b ∧ 2*b ≤ a ∧ a ≤ c ∧ 3*a^2 ≤ 4*D ∧
    a*c = D+b^2 ∧ n = a*u^2+2*b*u*v+c*v^2

lemma reduceForm {D n : ℤ} (hD : 0 < D) (a b c u v : ℤ) (ha : 0 < a)
    (hd : a*c = D+b^2) (hn : n = a*u^2+2*b*u*v+c*v^2) : ReducedRep D n := by
  obtain ⟨k,hk,hk'⟩ := center a b ha
  let r := b-a*k
  let s := c-2*b*k+a*k^2
  let t := u+k*v
  have h₁ : a*s = D+r^2 := by unfold s r; linear_combination hd
  have h₂ : n = a*t^2+2*r*t*v+s*v^2 := by unfold s r t; linear_combination hn
  rcases lt_or_ge s a with hsa|has
  · have hs : 0 < s := pos_of_mul_pos_right (by rw [h₁]; positivity : 0 < a*s) ha.le
    exact reduceForm hD s r a v t hs (by rw [mul_comm, h₁]) (by rw [h₂]; ring)
  · have hbound : 3*a^2 ≤ 4*D := by
      change -a ≤ 2*r at hk
      change 2*r ≤ a at hk'
      nlinarith [mul_nonneg (show 0 ≤ a+2*r by omega) (show 0 ≤ a-2*r by omega)]
    rcases le_total 0 r with hr|hr
    · exact ⟨a,r,s,t,v,ha,hr,hk',has,hbound,h₁,h₂⟩
    · exact ⟨a,-r,s,-t,v,ha,neg_nonneg.mpr hr,by change -a ≤ 2*r at hk; omega,
        has,hbound,by rw [neg_sq,h₁],by rw [h₂]; ring⟩
termination_by a.toNat
decreasing_by omega


lemma reducedOfRoot {n : ℕ} {D : ℤ} (hn : 0 < n) (hD : 0 < D)
    (h : IsSquare (-(D : ZMod n))) : ReducedRep D n := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨r,hr⟩ := h
  have hd : (n : ℤ) ∣ D+(r.val : ℤ)^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hr, add_neg_cancel]
  obtain ⟨c,hc⟩ := hd
  exact reduceForm hD n r.val c 1 0 (by exact_mod_cast hn) hc.symm (by ring)


namespace Pell

lemma nonsquare {d a b : ℤ} (hd : ¬IsSquare d) (hb : b ≠ 0) :
    a^2 ≠ d*b^2 := by
  intro he
  apply hd
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨(a:ℚ)/b,?_⟩
  rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ (by exact_mod_cast hb))]
  exact_mod_cast he.symm

def Q (a b : ℤ) := a^2-6*b^2

lemma nonzero {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) : Q a b ≠ 0 := by
  unfold Q
  by_cases hb : b=0
  · have ha := h.resolve_right (not_not.mpr hb)
    simpa [hb] using pow_ne_zero 2 ha
  apply sub_ne_zero.mpr
  exact nonsquare (by decide +kernel) hb

lemma move {a b m : ℤ} (hm : 0 < m) (ha : |2*a| ≤ m) (hb : |2*b| ≤ m)
    (h : m^2 ≤ 6*b^2-a^2) : |(|a|+m)^2-6*b^2| < m^2 := by
  have ha' : 2*|a| ≤ m := by simpa [abs_mul] using ha
  have hl : 4*b^2 ≤ m^2 := by
    have hh := abs_le.mp hb
    nlinarith [mul_nonneg (sub_nonneg.mpr hh.1) (sub_nonneg.mpr hh.2)]
  rw [abs_lt]
  constructor
  · nlinarith [sq_nonneg a,abs_nonneg a,sq_abs a]
  · by_contra! ht
    have h' : 2*|a|=m := by
      by_contra! hn
      nlinarith [sq_abs a,mul_pos hm (sub_pos.mpr (lt_of_le_of_ne ha' hn))]
    have he : 24*b^2=5*m^2 := by nlinarith [sq_abs a]
    exact nonsquare (d:=30) (a:=12*b) (b:=m) (by decide +kernel) hm.ne'
      (by linear_combination 6*he)


lemma centered (x m : ℤ) (hm : 0 < m) :
    ∃ a : ℤ, a ≡ x [ZMOD m] ∧ |2*a| ≤ m := by
  obtain ⟨k,h₁,h₂⟩ := center m x hm
  exact ⟨x-m*k,Int.modEq_iff_dvd.mpr ⟨k,by ring⟩,abs_le.mpr ⟨h₁,h₂⟩⟩

lemma reduceQ (x y m : ℤ) (hm : 0 < m) :
    ∃ a b : ℤ, a ≡ x [ZMOD m] ∧ b ≡ y [ZMOD m] ∧ |Q a b| < m^2 := by
  obtain ⟨a,ha,ha'⟩ := centered x m hm
  obtain ⟨b,hb,hb'⟩ := centered y m hm
  by_cases h : m^2 ≤ 6*b^2-a^2
  · have hh := move hm ha' hb' h
    rcases le_total 0 a with hz|hz
    · rw [abs_of_nonneg hz] at hh
      exact ⟨a+m,b,(show a+m ≡ a [ZMOD m] from
        Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩).trans ha,hb,hh⟩
    rw [abs_of_nonpos hz,show (-a+m)^2=(a-m)^2 by ring] at hh
    exact ⟨a-m,b,(show a-m ≡ a [ZMOD m] from
      Int.modEq_iff_dvd.mpr ⟨1,by ring⟩).trans ha,hb,hh⟩
  have hl := abs_le.mp ha'
  refine ⟨a,b,ha,hb,abs_lt.mpr ?_⟩
  unfold Q
  constructor
  · linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hl.1) (sub_nonneg.mpr hl.2),sq_nonneg b]


lemma smaller {m : ℕ} {x y : ℤ} (hm : 0 < m) (hd : (m:ℤ) ∣ Q x y)
    (hn : ¬ ((m:ℤ) ∣ x ∧ (m:ℤ) ∣ y)) :
    ∃ a b : ℤ, ∃ k : ℕ, a ≡ x [ZMOD m] ∧ b ≡ y [ZMOD m] ∧
      0 < k ∧ k < m ∧ (Q a b).natAbs=m*k := by
  obtain ⟨a,b,ha,hb,hl⟩ := reduceQ x y m (by omega)
  have he : Q a b ≡ Q x y [ZMOD m] :=
    (ha.pow 2).sub ((hb.pow 2).mul_left 6)
  have hd' : (m:ℤ) ∣ Q a b := by
    simpa using dvd_sub hd (Int.modEq_iff_dvd.mp he)
  obtain ⟨s,hs⟩ := hd'
  have hp : Q a b ≠ 0 := by
    apply nonzero
    by_contra! hh
    apply hn
    exact ⟨by simpa [hh.1] using Int.modEq_iff_dvd.mp ha,
      by simpa [hh.2] using Int.modEq_iff_dvd.mp hb⟩
  refine ⟨a,b,s.natAbs,ha,hb,?_,?_,?_⟩
  · rw [hs] at hp
    exact Int.natAbs_pos.mpr (right_ne_zero_of_mul hp)
  · rw [hs,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),sq] at hl
    have := lt_of_mul_lt_mul_left hl (Int.natCast_nonneg _)
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  · rw [hs,Int.natAbs_mul,Int.natAbs_natCast]

lemma product {p m k : ℕ} {x y a b : ℤ} (hm : 0 < m)
    (h : (Q x y).natAbs=p*m) (ha : a ≡ x [ZMOD m]) (hb : b ≡ y [ZMOD m])
    (h' : (Q a b).natAbs=m*k) :
    ∃ u v : ℤ, (Q u v).natAbs=p*k := by
  have hd : (m:ℤ) ∣ Q x y := by
    rw [← Int.dvd_natAbs,Int.natCast_dvd_natCast,h]
    exact dvd_mul_left m p
  have h₁ : x*a-6*y*b ≡ Q x y [ZMOD m] :=
    (ha.mul_left x).sub (hb.mul_left (6*y)) |>.trans (by unfold Q; ring_nf; exact Int.ModEq.refl _)
  have h₂ : x*b-y*a ≡ 0 [ZMOD m] :=
    (hb.mul_left x).sub (ha.mul_left y) |>.trans (by rw [mul_comm x,sub_self])
  obtain ⟨u,hu⟩ := (show (m:ℤ) ∣ x*a-6*y*b by simpa using dvd_sub hd (Int.modEq_iff_dvd.mp h₁))
  obtain ⟨v,hv⟩ := (show (m:ℤ) ∣ x*b-y*a by simpa using Int.modEq_iff_dvd.mp h₂.symm)
  have he : Q x y*Q a b=(m:ℤ)^2*Q u v := by
    unfold Q
    linear_combination (x*a-6*y*b+m*u)*hu - 6*(x*b-y*a+m*v)*hv
  have he' := congrArg Int.natAbs he
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,h,h'] at he'
  refine ⟨u,v,?_⟩
  exact mul_left_cancel₀ (show m^2 ≠ 0 by positivity) (he'.symm.trans (by ring))



lemma descent {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hl : m < p)
    (x y : ℤ) (he : (Q x y).natAbs=p*m) : ∃ u v : ℤ, (Q u v).natAbs=p := by
  by_cases h : m=1
  · exact ⟨x,y,by simpa [h] using he⟩
  have hd : (m:ℤ) ∣ Q x y := Int.natCast_dvd.mpr (by rw [he]; exact dvd_mul_left _ _)
  have hn : ¬ ((m:ℤ) ∣ x ∧ (m:ℤ) ∣ y) := by
    rintro ⟨⟨r,hr⟩,⟨s,hs⟩⟩
    have hq : (↑(m*m):ℤ) ∣ Q x y := by
      refine ⟨Q r s,?_⟩
      rw [hr,hs,Nat.cast_mul]
      unfold Q
      ring
    rw [Int.natCast_dvd,he] at hq
    have hmp : m ∣ p := (mul_dvd_mul_iff_right hm.ne').mp hq
    rcases (Nat.dvd_prime hp).mp hmp with h₁|h₁ <;> omega
  obtain ⟨a,b,k,ha,hb,hk,hk',hf⟩ := smaller hm hd hn
  obtain ⟨u,v,hu⟩ := product hm he ha hb hf
  exact descent hp hk (hk'.trans hl) u v hu
termination_by m


lemma ofRoot {p : ℕ} (hp : p.Prime) (hr : IsSquare (6:ZMod p)) :
    ∃ x y : ℤ, (Q x y).natAbs=p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := hr
  have hd : (p:ℤ) ∣ Q r.val 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold Q
    push_cast
    rw [ZMod.natCast_zmod_val,sq,← hr]
    ring
  have hn : ¬ ((p:ℤ) ∣ (r.val:ℤ) ∧ (p:ℤ) ∣ 1) := by
    intro h
    exact hp.not_dvd_one (by exact_mod_cast h.2)
  obtain ⟨a,b,k,_,_,hk,hl,he⟩ := smaller hp.pos hd hn
  exact descent hp hk hl a b he

lemma bounded {p : ℕ} (hp : 0 < p) (x y : ℤ) (h : (p:ℤ)=6*y^2-x^2) :
    ∃ r s : ℤ, 0 ≤ r ∧ 0 < s ∧ r ≤ 2*s ∧ (p:ℤ)=6*s^2-r^2 := by
  have h₁ : (p:ℤ)=6*|y|^2-|x|^2 := by simpa [sq_abs] using h
  have h₂ : (0:ℤ) < p := by exact_mod_cast hp
  have hy : 0 < |y| := by
    have hh := abs_nonneg y
    by_contra! hf
    have : |y|=0 := by omega
    rw [this] at h₁
    nlinarith [sq_nonneg |x|]
  by_cases hl : |x| ≤ 2*|y|
  · exact ⟨|x|,|y|,abs_nonneg _,hy,hl,h₁⟩
  have hb : 2*|x| < 5*|y| := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 2*|x|+5*|y| by positivity)]
  exact bounded hp (5*|x|-12*|y|) (5*|y|-2*|x|) (by rw [h₁]; ring)
termination_by y.natAbs
decreasing_by
  have hi : abs (5*|y|-2*|x|) < |y| := abs_lt.mpr (by constructor <;> omega)
  exact Int.ofNat_lt.mp (by simpa only [Int.natCast_natAbs] using hi)


lemma negativePrimary {p : ℕ} (hp : p.Prime) (h : p%24=23) :
    ∃ r s : ℤ, 0 ≤ r ∧ 0 < s ∧ r ≤ 2*s ∧ (p:ℤ)=6*s^2-r^2 := by
  have : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h₂ : IsSquare (2:ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (.inr (by omega))
  have h₃ : IsSquare (3:ZMod p) := by
    have he := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
      (p:=p) (q:=3) (by omega) (by decide) (by omega)
    have hn : ¬IsSquare (p : ZMod 3) := by
      rw [← ZMod.natCast_mod p 3,show p%3=2 by omega]
      have hx : ∀ r : ZMod 3, (2:ZMod 3) ≠ r*r := by decide
      rintro ⟨x,hx'⟩
      exact hx x (by simpa using hx')
    simpa using he.mpr hn
  obtain ⟨x,y,hxy⟩ := ofRoot hp (by simpa using (show IsSquare (6:ZMod p) from
      (by convert h₂.mul h₃ using 1 <;> first | rfl | norm_num)))
  apply bounded hp.pos x y
  unfold Q at hxy
  have hh : x^2-6*y^2 ≠ (p:ℤ) := by
    intro h'
    have he := congrArg (fun z : ℤ => (z:ZMod 3)) h'
    push_cast at he
    rw [← ZMod.natCast_mod p 3,show p%3=2 by omega] at he
    have hn : ∀ a b : ZMod 3, a^2-6*b^2 ≠ (↑(2:ℕ):ZMod 3) := by decide
    exact hn _ _ he
  omega


lemma positivePrimary {p : ℕ} (hp : p.Prime) (h : p%24=7) :
    ∃ u v : ℤ, (p:ℤ)=u^2+6*v^2 := by
  have : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h₂ : IsSquare (2:ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (.inr (by omega))
  have h₃ : IsSquare (-3:ZMod p) := by
    have he := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
      (p:=p) (q:=3) (by omega) (by decide) (by omega)
    have hs : IsSquare (p:ZMod 3) := by
      rw [← ZMod.natCast_mod p 3,show p%3=1 by omega]
      exact ⟨1,by simp⟩
    have hn := (legendreSym.eq_neg_one_iff' p (a:=3)).mpr (mt he.mp (not_not.mpr hs))
    have ht : legendreSym p (-1) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      push_cast
      rw [ZMod.exists_sq_eq_neg_one_iff]
      omega
    by_contra hh
    have hne := (legendreSym.eq_neg_one_iff p (a:= -1*(↑(3:ℕ)))).mpr (by simpa using hh)
    rw [legendreSym.mul,ht,hn] at hne
    norm_num at hne
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ := reducedOfRoot (D:=6)
    hp.pos (by decide) (by convert h₂.mul h₃ using 1 <;> first | rfl | norm_num)
  have ha' : a ≤ 2 := by nlinarith
  have hb' : b ≤ 1 := by omega
  have cases : (a=1 ∧ b=0 ∧ c=6) ∨ (a=2 ∧ b=0 ∧ c=3) := by
    interval_cases a <;> interval_cases b <;> norm_num at hd <;> omega
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨u,v,by rw [he]; ring⟩
  have hmod := congrArg (fun z : ℤ => (z:ZMod 8)) he
  push_cast at hmod
  rw [← ZMod.natCast_mod p 8,show p%8=7 by omega] at hmod
  have hn : ∀ i j : ZMod 8, (↑(7:ℕ):ZMod 8) ≠ 2*i^2+2*0*i*j+3*j^2 := by decide +kernel
  exact (hn u v hmod).elim

end Pell
def EisensteinSlice (n : ℕ) : Prop :=
  ∃ a b x y : ℕ, n = a^2+a*b+b^2 ∧ a*b=x^2+y^2

lemma ofEisenstein {n : ℕ} (h : EisensteinSlice n) : Good n := by
  obtain ⟨a,b,x,y,hn,h⟩ := h
  have he : (a:ℤ)*b=x^2+y^2 := by exact_mod_cast h
  refine ofInt a b x y ((x:ℤ)+y) (by positivity) ?_ ?_
  · rw [hn]
    push_cast
    linear_combination he
  · linear_combination he

lemma ofEisensteinRoot {n a b : ℕ} (h : n=a^2+a*b+b^2)
    (hr : IsSquare (-1:ZMod (a*b))) : Good n := by
  obtain ⟨x,y,he⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hr
  exact ofEisenstein ⟨a,b,x,y,h,he⟩


lemma ofEisensteinProduct {n a b x y z w : ℕ} (h : n=a^2+a*b+b^2)
    (ha : a=x^2+y^2) (hb : b=z^2+w^2) : Good n := by
  obtain ⟨r,s,he⟩ := Nat.sq_add_sq_mul ha hb
  exact ofEisenstein ⟨a,b,r,s,h,he⟩

def SixSlice (n : ℕ) : Prop :=
  ∃ u v l t : ℤ, (n:ℤ)=u^2+6*v^2 ∧ l^2+4*t^2=u^2+8*v^2 ∧ u^2 ≤ l^2

lemma ofSixSlice {n : ℕ} (h : SixSlice n) : Good n := by
  obtain ⟨u,v,l,t,hn,he,hl⟩ := h
  have hd : 2 ∣ l-u := by
    have hr := congrArg (fun x : ℤ => (x : ZMod 2)) he
    push_cast at hr
    have hh : ∀ i j a b : ZMod 2, i^2 + 4*a^2 = j^2 + 8*b^2 → i=j := by decide
    have heq := (ZMod.intCast_eq_intCast_iff l u 2).mp (hh _ _ _ _ hr)
    norm_num [Int.modEq_iff_dvd] at heq
    omega
  obtain ⟨x,hx⟩ := hd
  obtain ⟨y,hy⟩ : ∃ y : ℤ,l+u=2*y := ⟨x+u,by omega⟩
  have hx' : l=x+y := by omega
  have hy' : u=y-x := by omega
  rw [hx',hy'] at he hl
  rw [hy'] at hn
  refine ofInt x y (t+v) (t-v) t (by nlinarith) ?_ ?_
  · apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination 2*hn - he
  · apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination he


def NegativeSixSlice (n : ℕ) : Prop :=
  ∃ s r m l : ℤ, (n:ℤ)=6*s^2-r^2 ∧ m^2+2*l^2=16*s^2-5*r^2 ∧
    4 ∣ m+r ∧ 4 ∣ r-m+2*l ∧ 4 ∣ r-m-2*l ∧ 4*l^2 ≤ (r-m)^2

lemma ofNegativeSixSlice {n : ℕ} (h : NegativeSixSlice n) : Good n := by
  obtain ⟨s,r,m,l,hn,he,⟨d,hd⟩,⟨x,hx⟩,⟨y,hy⟩,hl⟩ := h
  have hr : r=x+y+2*d := by omega
  have hm : m=2*d-(x+y) := by omega
  have hℓ : l=x-y := by omega
  rw [hr,hm,hℓ] at he hl
  rw [hr] at hn
  refine ofInt x y (s+d) (s-d) (x+y+d) (by nlinarith) ?_ ?_
  · apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination 4*hn - he
  · apply mul_left_cancel₀ (by decide : (8:ℤ) ≠ 0)
    linear_combination -he


lemma eisensteinPrimary {p : ℕ} (hp : p.Prime) (h : p%24=7) :
    ∃ x y : ℕ, p=x^2+x*y+y^2 := by
  have : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h₃ : IsSquare (-3:ZMod p) := by
    have he := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
      (p:=p) (q:=3) (by omega) (by decide) (by omega)
    have hs : IsSquare (p:ZMod 3) := by
      rw [← ZMod.natCast_mod p 3,show p%3=1 by omega]
      exact ⟨1,by simp⟩
    have hn := (legendreSym.eq_neg_one_iff' p (a:=3)).mpr (mt he.mp (not_not.mpr hs))
    have ht : legendreSym p (-1) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      push_cast
      rw [ZMod.exists_sq_eq_neg_one_iff]
      omega
    by_contra hh
    have hne := (legendreSym.eq_neg_one_iff p (a:= -1*(↑(3:ℕ)))).mpr (by simpa using hh)
    rw [legendreSym.mul,ht,hn] at hne
    norm_num at hne
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ := reducedOfRoot (D:=3)
    hp.pos (by decide) (by simpa)
  have ha' : a ≤ 2 := by nlinarith
  have hb' : b ≤ 1 := by omega
  have cases : (a=1 ∧ b=0 ∧ c=3) ∨ (a=2 ∧ b=1 ∧ c=2) := by
    interval_cases a <;> interval_cases b <;> norm_num at hd <;> omega
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · have h₁ : (p:ℤ)=|u|^2+3*|v|^2 := by rw [sq_abs,sq_abs,he];ring
    have h₂ : p=u.natAbs^2+3*v.natAbs^2 := by
      rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at h₁
      exact_mod_cast h₁
    rcases le_total v.natAbs u.natAbs with hs|hs
    · refine ⟨u.natAbs-v.natAbs,2*v.natAbs,?_⟩
      zify [hs] at h₂ ⊢
      linear_combination h₂
    · refine ⟨v.natAbs-u.natAbs,v.natAbs+u.natAbs,?_⟩
      zify [hs] at h₂ ⊢
      linear_combination h₂
  have hdiv : (2:ℤ) ∣ p := ⟨u^2+u*v+v^2,by rw [he];ring⟩
  omega


lemma eisensteinObstruction {p : ℕ} (hp : p.Prime) (h : p%24=7) (hf : ¬Good p) :
    ∃ x y q : ℕ, p=x^2+x*y+y^2 ∧ q.Prime ∧ q%4=3 ∧ q^2 ≤ p ∧ q ∣ x*y ∧
      ¬Even (padicValNat q (x*y)) ∧ ¬IsSquare (q:ZMod p) := by
  obtain ⟨x,y,he⟩ := eisensteinPrimary hp h
  have hns : ¬ ∃ a b : ℕ, x*y=a^2+b^2 := by
    rintro ⟨a,b,ha⟩
    exact hf (ofEisenstein ⟨x,y,a,b,he,ha⟩)
  rw [Nat.eq_sq_add_sq_iff] at hns
  push Not at hns
  obtain ⟨q,hq,hr,hv⟩ := hns
  obtain ⟨hpr,hd,hne⟩ := Nat.mem_primeFactors.mp hq
  have hh : q^2 ≤ p ∧ IsSquare (p:ZMod q) := by
    rcases hpr.dvd_mul.mp hd with hx|hy
    · have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (left_ne_zero_of_mul hne)) hx
      have hx' : (x:ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hx
      exact ⟨by nlinarith,⟨y,by rw [he]; push_cast; simp [hx',sq]⟩⟩
    · have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (right_ne_zero_of_mul hne)) hy
      have hy' : (y:ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hy
      exact ⟨by nlinarith,⟨x,by rw [he]; push_cast; simp [hy',sq]⟩⟩
  refine ⟨x,y,q,he,hpr,hr,hh.1,hd,hv,?_⟩
  have hne' : p ≠ q := by have := hpr.two_le; nlinarith [hh.1]
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hpr⟩
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (by omega : p%4=3) hr hne']
  exact not_not.mpr hh.2

