import PellTwo
namespace FourSquareRefinement.Seven

lemma factor {m : ℕ} (h : ¬IsSquare (m:ZMod 7)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ ¬IsSquare (q:ZMod 7) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm : 1 < m := by
      by_contra! hl
      interval_cases m <;> apply h
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    have hp := Nat.minFac_prime hm.ne'
    obtain ⟨k,hk⟩ := Nat.minFac_dvd m
    by_cases he : IsSquare (m.minFac:ZMod 7)
    · have hl : k < m := by nlinarith [hp.two_le]
      have hn : ¬IsSquare (k:ZMod 7) := by
        intro h'
        apply h
        have hmk := he.mul h'
        rw [hk,Nat.cast_mul]
        exact hmk
      obtain ⟨q,hq,hq',hns⟩ := ih k hl hn
      exact ⟨q,hq,dvd_trans hq' (by rw [hk]; exact dvd_mul_left _ _),hns⟩
    exact ⟨_,hp,Nat.minFac_dvd m,he⟩

lemma reciprocity {q : ℕ} [Fact q.Prime] (ho : q≠2) (h₇ : q≠7) :
    IsSquare (-7:ZMod q) ↔ IsSquare (q:ZMod 7) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp : q.Prime := Fact.out
  have hne : (7:ZMod q)≠0 := by
    intro h
    have hd : q ∣ 7 := (ZMod.natCast_eq_zero_iff 7 q).mp (by simpa)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd with he|he
    · exact hp.ne_one he
    · exact h₇ he
  have hodd := hp.eq_two_or_odd.resolve_left ho
  rcases (show q%4=1 ∨ q%4=3 by omega) with hr|hr
  · have hc := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=q) (q:=7) hr (by decide)
    have hm : IsSquare (-1:ZMod q) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
    have hrel : IsSquare (-7:ZMod q) ↔ IsSquare (7:ZMod q) := by
      constructor <;> intro h <;> simpa using hm.mul h
    exact hrel.trans (by simpa using hc)
  have hc : IsSquare (q:ZMod 7) ↔ ¬IsSquare (7:ZMod q) := by
    simpa using ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p:=7) (q:=q)
      (by decide) hr h₇.symm
  rw [hc]
  have hm : ¬IsSquare (-1:ZMod q) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  constructor
  · intro h h'
    exact hm (by simpa [hne] using h.div h')
  · intro h
    by_contra h'
    have ht := (legendreSym.eq_neg_one_iff q (a:=(7:ℤ))).mpr (by simpa)
    have ht' := (legendreSym.eq_neg_one_iff q (a:=(-7:ℤ))).mpr (by simpa)
    have ht'' := (legendreSym.eq_neg_one_iff q (a:=(-1:ℤ))).mpr (by simpa)
    rw [show (-7:ℤ)= -1*7 by norm_num,legendreSym.mul,ht,ht''] at ht'
    norm_num at ht'

end FourSquareRefinement.Seven
