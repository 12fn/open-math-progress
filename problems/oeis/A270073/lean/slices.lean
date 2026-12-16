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

