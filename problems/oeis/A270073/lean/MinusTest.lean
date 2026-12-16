import MinusRoot
namespace FourSquareRefinement.Boost

lemma align {r s M L : ℤ} (h : 3 ∣ r+s) (he : M^2+6*L^2=aux r s)
    (hr : r%2=1) : 12 ∣ M-(11*r-16*s) ∨ 12 ∣ -M-(11*r-16*s) := by
  obtain ⟨j,hj⟩ := h
  have he' : 3 ∣ M^2 := by
    unfold aux at he
    refine ⟨(r+s)*j+5*s^2+10*r*s-6*r^2-2*L^2,?_⟩
    linear_combination he+(r+s)*hj
  have hm := (show Prime (3:ℤ) from Nat.prime_iff_prime_int.mp
    (by decide : Nat.Prime 3)).dvd_of_dvd_pow he'
  have ht : M%2=1 := by
    by_contra! hf
    have hw : M^2=4*(M/2)^2 :=
      by
        have hz : M=2*(M/2) := by omega
        linear_combination (M+2*(M/2))*hz
    have hu : r^2=4*((r/2)^2+r/2)+1 :=
      by
        have hz : r=2*(r/2)+1 := by omega
        linear_combination (r+2*(r/2)+1)*hz
    unfold aux at he
    rw [hw,hu,mul_assoc (32:ℤ)] at he
    omega
  omega

theorem minusRoot {n H : ℕ} {r s : ℤ} (hp : n%8=7) (hn : (n:ℤ)=6*s^2-r^2)
    (he : (H:ℤ)=aux r s) (hb : 0 ≤ 3*r^2-8*r*s+3*s^2)
    (hd : 3 ∣ r+s) (h : IsSquare (-6:ZMod H)) : Good n := by
  obtain ⟨M,L,hm⟩ := sixNorm (oddAux hp hn he) h
  have hr : r%2=1 := by
    by_contra! hf
    have hw : r^2=4*(r/2)^2 :=
      by
        have hz : r=2*(r/2) := by omega
        linear_combination (r+2*(r/2))*hz
    omega
  rcases align hd (hm.trans he) hr with hi|hi
  · exact minus hn (hm.trans he) hi hb
  · exact minus (L:=L) hn (by rw [neg_sq,hm,he]) hi hb

end FourSquareRefinement.Boost
#print axioms FourSquareRefinement.Boost.minusRoot
