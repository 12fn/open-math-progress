import Criterion14
namespace FourSquareRefinement.Seven

def I (x y : ℤ) := x^2+14*y^2
def J (x y : ℤ) := 2*x^2+7*y^2
def L (x y : ℤ) := 3*x^2+2*x*y+5*y^2

lemma il (x y s t : ℤ) :
    I x y*L s t = L (x*s-y*s-5*y*t) (x*t+3*y*s+y*t) := by
  unfold I L; ring

lemma jl (x y s t : ℤ) :
    J x y*L s t = L (x*s-x*t-2*y*s-3*y*t) (-x*s-x*t-y*s+2*y*t) := by
  unfold J L; ring

lemma ll (x y s t : ℤ) :
    L x y*L s t = J (x*s-2*x*t-2*y*s-3*y*t) (x*s+x*t+y*s-y*t) := by
  unfold L J; ring

lemma represents {n : ℕ} (hn : 0<n) (hr : IsSquare (-14:ZMod n)) :
    ∃ x y : ℤ, (n:ℤ)=I x y ∨ (n:ℤ)=J x y ∨ (n:ℤ)=L x y := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ :=
    reducedOfRoot (D := 14) hn (by decide) (by simpa)
  have cases := smallForms ha hb hab hac hbound hd (by decide)
  norm_num at cases
  refine ⟨u,v,?_⟩
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · left; unfold I; linarith
  · right; left; unfold J; linarith
  · right; right; unfold L; linarith

lemma ofJ {n : ℕ} {x y : ℤ} (h : (n:ℤ)=J x y) : Good n := by
  unfold J at h
  exact ofInt (|x|+|y|) (2*|y|) (|x|-|y|) (-|y|) (2*|y|) (by positivity)
    (by rw [h]; ring_nf; simp [sq_abs]) (by ring)

lemma ofL {n : ℕ} {x y : ℤ} (h : (n:ℤ)=L x y) : Good n := by
  unfold L at h
  exact ofInt x x (x+y) (2*y) (x+2*y) (mul_self_nonneg _) (by rw [h]; ring) (by ring)

lemma dividesRoot {n m : ℕ} (hd : m ∣ n) (hr : IsSquare (-14:ZMod n)) :
    IsSquare (-14:ZMod m) := by
  simpa only [map_neg,map_ofNat] using hr.map (ZMod.castHom hd (ZMod m))

lemma ofFactorL {n m : ℕ} (hn : 0<n) (hr : IsSquare (-14:ZMod n))
    (hd : m ∣ n) {s t : ℤ} (he : (m:ℤ)=L s t) : Good n := by
  obtain ⟨k,hk⟩ := hd
  have hkd : k ∣ n := ⟨m,by rw [hk,mul_comm]⟩
  have hkp := Nat.pos_of_dvd_of_pos hkd hn
  obtain ⟨x,y,h|h|h⟩ := represents hkp (dividesRoot hkd hr)
  · exact ofL (n:=n) (x:=x*s-y*s-5*y*t) (y:=x*t+3*y*s+y*t)
      (by rw [hk,Nat.cast_mul,he,h,mul_comm,il])
  · exact ofL (n:=n) (x:=x*s-x*t-2*y*s-3*y*t) (y:= -x*s-x*t-y*s+2*y*t)
      (by rw [hk,Nat.cast_mul,he,h,mul_comm,jl])
  · exact ofJ (n:=n) (x:=x*s-2*x*t-2*y*s-3*y*t) (y:=x*s+x*t+y*s-y*t)
      (by rw [hk,Nat.cast_mul,he,h,mul_comm,ll])


theorem ofDivisor {n m : ℕ} (hn : 0<n) (hr : IsSquare (-14:ZMod n))
    (hd : m ∣ n) (hs : ¬IsSquare (m:ZMod 7)) : Good n := by
  obtain ⟨x,y,h|h|h⟩ := represents (Nat.pos_of_dvd_of_pos hd hn) (dividesRoot hd hr)
  · unfold I at h
    have hh := congrArg (fun t : ℤ => (t:ZMod 7)) h
    push_cast at hh
    exact (hs ⟨x,by rw [hh,show (14:ZMod 7)=0 by decide]; ring⟩).elim
  · unfold J at h
    have hh := congrArg (fun t : ℤ => (t:ZMod 7)) h
    push_cast at hh
    exact (hs ⟨3*x,by rw [hh,show (7:ZMod 7)=0 by decide,show (2:ZMod 7)=3*3 by decide]; ring⟩).elim
  exact ofFactorL hn hr hd h

theorem alternative {n : ℕ} (hn : 0<n) (hr : IsSquare (-14:ZMod n))
    (hf : ¬Good n) :
    (∃ x y : ℤ, (n:ℤ)=I x y) ∧ Good (n*2) ∧ Good (n*7) ∧
    ∀ m : ℕ, m ∣ n → IsSquare (m:ZMod 7) := by
  obtain ⟨x,y,h|h|h⟩ := represents hn hr
  · refine ⟨⟨x,y,h⟩,ofJ (x:=x) (y:=2*y) ?_,ofJ (x:=7*y) (y:=x) ?_,?_⟩
    · rw [Nat.cast_mul,h]; unfold I J; norm_num; ring
    · rw [Nat.cast_mul,h]; unfold I J; norm_num; ring
    intro m hd
    by_contra hs
    exact hf (ofDivisor hn hr hd hs)
  · exact (hf (ofJ h)).elim
  exact (hf (ofL h)).elim

end FourSquareRefinement.Seven
