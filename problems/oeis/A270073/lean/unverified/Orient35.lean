import Character35
namespace FourSquareRefinement.Aux35
variable {n H : ℕ} {r s M l : ℤ}

lemma orientation (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (hu : 0<7*s+r)
    (he : M^2+35*l^2=4*aux r s) (hd : 5 ∣ 2*(7*s+r)-M) :
    (35 ∣ M-offset r s ↔ IsSquare (r:ZMod 7)) := by
  obtain ⟨k,hk⟩ := hd
  have ha := character hs hn hu he hk
  have h₇ : (35 ∣ M-offset r s) ↔ (7 ∣ M+r) := by unfold offset; omega
  have hh : ∀ a b c : ZMod 7, IsSquare c → 2*a-b=5*c → b^2=a^2 →
      (b+a=0 ↔ IsSquare a) := by decide +kernel
  rw [h₇,← show ((7:ℕ):ℤ)=7 by decide,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  apply hh _ _ _ ha
  · have h := congrArg (fun t : ℤ => (t:ZMod 7)) hk
    push_cast at h
    simpa [show (7:ZMod 7)=0 by decide] using h
  unfold aux at he
  have h := congrArg (fun t : ℤ => (t:ZMod 7)) he
  push_cast at h
  rw [show (7:ZMod 7)=0 by decide,show (35:ZMod 7)=0 by decide] at h
  linear_combination h + (r:ZMod 7)^2*(by decide : (-77:ZMod 7)=0)

lemma orientFive (he : M^2+35*l^2=4*aux r s) :
    5 ∣ 2*(7*s+r)-M ∨ 5 ∣ 2*(7*s+r)-(-M) := by
  rw [sub_neg_eq_add]
  apply (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)).dvd_or_dvd
  unfold aux at he
  exact ⟨16*r^2+7*l^2,by linear_combination -he⟩

theorem criterion (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (hu : 0<7*s+r)
    (ho : H%2=1) (hh : (H:ℤ)=aux r s) :
    (∃ M l : ℤ, M^2+35*l^2=4*aux r s ∧ 35 ∣ M-offset r s) ↔
    IsSquare (r:ZMod 7) ∧ ∃ x y : ℤ, x^2+7*y^2=H := by
  constructor
  · rintro ⟨M,l,he,hd⟩
    have ht : 5 ∣ 2*(7*s+r)-M := by unfold offset at hd; omega
    exact ⟨(orientation hs hn hu he ht).mp hd,(switch ho hh).mpr ⟨_,_,he⟩⟩
  rintro ⟨hr,h⟩
  obtain ⟨M,l,he⟩ := (switch ho hh).mp h
  rcases orientFive he with hd|hd
  · exact ⟨M,l,he,(orientation hs hn hu he hd).mpr hr⟩
  have he' : (-M)^2+35*l^2=4*aux r s := by rwa [neg_sq]
  exact ⟨-M,l,he',(orientation hs hn hu he' hd).mpr hr⟩

end FourSquareRefinement.Aux35
