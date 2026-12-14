import SmallInert
namespace FourSquareRefinement.Triple

variable {n H q : ℕ} {r s : ℤ}

lemma notBoth (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (hq : q.Prime)
    (hr : (r:ZMod q)=0) (ht : (s:ZMod q)=0) : False := by
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ht
  apply hq.not_isUnit
  apply hs q
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_mul,hn,hu,hv]
  exact ⟨6*v^2-u^2,by ring⟩

lemma rootThree (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (hq : q.Prime)
    (hr : q%4=3) (he : (H:ℤ)=aux r s) (hd : q ∣ H) :
    IsSquare (3:ZMod q) := by
  let : Fact q.Prime := ⟨hq⟩
  unfold aux at he
  have h := congrArg (fun z : ℤ => (z:ZMod q)) he
  push_cast at h
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd] at h
  have ht : (r:ZMod q)-s ≠ 0 := by
    intro hc
    have h₂ : (2:ZMod q) ≠ 0 := by
      have h₂ : ¬ q ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
      simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp h₂
    have hh : (2*(s:ZMod q))^2=0 := by rw [hc] at h; linear_combination -h
    have hw := (mul_eq_zero.mp (sq_eq_zero_iff.mp hh)).resolve_left h₂
    exact notBoth hs hn hq ((sub_eq_zero.mp hc).trans hw) hw
  refine ⟨(2*s:ZMod q)/(r-s),?_⟩
  rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ ht)]
  linear_combination h

lemma modTwelve (hq : q.Prime) (hr : q%4=3) (h : IsSquare (3:ZMod q)) :
    q=3 ∨ q%12=11 := by
  by_cases he : q=3
  · exact .inl he
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hu := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hr (by decide : 3%4=3) he).mp
    (by simpa using h)
  have h1 : q%3≠1 := by
    intro hq'
    apply hu
    rw [← ZMod.natCast_mod q 3,hq']
    exact ⟨1,by simp⟩
  have h0 : q%3≠0 := by
    intro hq'
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hq') with h|h <;> omega
  omega

end FourSquareRefinement.Triple
