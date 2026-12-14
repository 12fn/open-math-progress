import SmallMean3
namespace FourSquareRefinement.Aux67
open Blade
variable {r s M l : ℤ} {n : ℕ}

def aux (r s : ℤ) := 24*r^2-32*r*s+167*s^2
def beta (r s : ℤ) := -30*r+20*s
def shift (r s : ℤ) := 44*r+60*s

lemma orient (he : M^2+67*l^2=4*aux r s) :
    67 ∣ M-beta r s ∨ 67 ∣ -M-beta r s := by
  rw [show -M-beta r s= -(M+beta r s) by ring,dvd_neg]
  apply (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 67)).dvd_or_dvd
  unfold aux at he
  unfold beta
  exact ⟨-12*r^2+16*r*s+4*s^2-l^2,by linear_combination he⟩

lemma build (hn : (n:ℤ)=r^2+6*s^2) (he : M^2+67*l^2=4*aux r s)
    (hd : 67 ∣ M-beta r s) (hs : (shift r s+ -3*M)^2 ≤ (67*l)^2) : Good n := by
  obtain ⟨k,hk⟩ := hd
  unfold beta at hk
  have hm : M= -30*r+20*s+67*k := by omega
  unfold shift at hs
  rw [hm] at he hs
  unfold aux at he
  apply Frame.ofReadyPlus (p:=⟨2*(2*r-3*k),-2*r+2*s+5*k+(-r+2*k),
    -2*r+2*s+5*k-(-r+2*k),2*(s-k)⟩)
  · simp only [Frame.posF]
    linear_combination -4*hn
  refine ⟨2*r-3*k,s-k,-2*r+2*s+5*k,-r+2*k,l,rfl,rfl,rfl,rfl,?_,?_⟩
  · simp only [Frame.C]
    linarith
  change (2*r-3*k)^2 ≤ l^2
  linarith

lemma both (hn : (n:ℤ)=r^2+6*s^2) (he : M^2+67*l^2=4*aux r s)
    (hs : (shift r s+ -3*M)^2 ≤ (67*l)^2) (ht : (shift r s+ -3*(-M))^2 ≤ (67*l)^2) :
    Good n := by
  rcases orient he with h|h
  · exact build hn he h hs
  exact build hn (M:=-M) (by rwa [neg_sq]) h ht

end FourSquareRefinement.Aux67
