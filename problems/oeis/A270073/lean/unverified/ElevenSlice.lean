import NormSwitch
namespace FourSquareRefinement.Core

variable {n H : ℕ} {r s M l : ℤ}

def aux (r s : ℤ) := (2*r+s)^2+22*s^2
def offset (r s : ℤ) := 22*s-2*(2*r+s)

lemma auxSeven (hn : (n:ℤ)=r^2+6*s^2) (hp : n%8=7) (he : (H:ℤ)=aux r s) :
    H%8=7 := by
  have h := congrArg (fun z : ℤ => (z:ZMod 8)) hn
  unfold aux at he
  have h' := congrArg (fun z : ℤ => (z:ZMod 8)) he
  push_cast at h h'
  rw [← ZMod.natCast_mod n 8,hp] at h
  have hh : ∀ x y : ZMod 8, (↑(7:ℕ):ZMod 8)=x^2+6*y^2 →
      (2*x+y)^2+22*y^2=(↑(7:ℕ):ZMod 8) := by decide +kernel
  have hu : H%8=7 := (ZMod.natCast_eq_natCast_iff _ _ _).mp (h'.trans (hh _ _ h))
  omega

lemma orient (he : M^2+11*l^2=4*aux r s) :
    (11:ℤ) ∣ M-2*(2*r+s) ∨ (11:ℤ) ∣ M+2*(2*r+s) := by
  apply (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 11)).dvd_or_dvd
  exact ⟨8*s^2-l^2,by unfold aux at he; linear_combination he⟩

lemma ofEleven (hn : (n:ℤ)=r^2+6*s^2) (he : M^2+11*l^2=4*aux r s)
    (hd : (11:ℤ) ∣ M-2*(2*r+s)) (hf : (M+offset r s)^2 ≤ 121*l^2) :
    Good n := by
  obtain ⟨k,hk⟩ := hd
  have hm : M=2*(2*r+s)+11*k := by linarith
  rw [hm] at he hf
  unfold offset at hf
  unfold aux at he
  apply Frame.ofReadyPlus (p:=⟨2*(2*s+k),r+2*k+k,r+2*k-k,2*(k-s)⟩)
  · simp only [Frame.posF]
    linear_combination -4*hn
  refine ⟨2*s+k,k-s,r+2*k,k,l,rfl,rfl,rfl,rfl,?_,?_⟩
  · simp only [Frame.C]; linarith
  change (2*s+k)^2 ≤ l^2
  linarith

lemma ofBoth (hn : (n:ℤ)=r^2+6*s^2) (he : M^2+11*l^2=4*aux r s)
    (hf : (M+offset r s)^2 ≤ 121*l^2) (hf' : (-M+offset r s)^2 ≤ 121*l^2) :
    Good n := by
  rcases orient he with h|h
  · exact ofEleven hn he h hf
  exact ofEleven hn (M:=-M) (l:=l) (by rwa [neg_sq]) (by omega) hf'

end FourSquareRefinement.Core
