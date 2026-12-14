import ElevenSlice
namespace FourSquareRefinement.Core

variable {q n H : ℕ}

lemma inert (hn : Squarefree n) (h : ¬ IsSquare (2:ZMod n)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ (q%8=3 ∨ q%8=5) := by
  obtain ⟨q,hp,hd,hq⟩ := primeObstruction hn 2 (by simpa using h)
  have ht : q ≠ 2 := by
    rintro rfl
    exact hq ⟨0,by decide⟩
  have : Fact q.Prime := ⟨hp⟩
  have ho := hp.eq_two_or_odd.resolve_left ht
  have hq' : ¬ IsSquare (2:ZMod q) := by simpa using hq
  rw [ZMod.exists_sq_eq_two_iff ht] at hq'
  exact ⟨q,hp,hd,by omega⟩

lemma notTwo (hn : n%8=3 ∨ n%8=5) : ¬ Two n := by
  rintro ⟨x,y,h⟩
  have he := congrArg (fun z : ℤ => (z:ZMod 8)) h
  push_cast at he
  rw [← ZMod.natCast_mod n 8] at he
  have ht : ∀ a b : ZMod 8, a^2-2*b^2≠(↑(3:ℕ):ZMod 8) ∧ a^2-2*b^2≠(↑(5:ℕ):ZMod 8) :=
    by decide
  rcases hn with h|h <;> rw [h] at he
  · exact (ht x y).1 he
  exact (ht x y).2 he

lemma leastInert (hn : Squarefree n) (hs : n%8=7) (h : ¬ IsSquare (2:ZMod n)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ (q%8=3 ∨ q%8=5) ∧ q^2 ≤ n := by
  obtain ⟨q,hq,hd,hm⟩ := inert hn h
  rcases le_or_gt (q^2) n with hh|hh
  · exact ⟨q,hq,hd,hm,hh⟩
  obtain ⟨k,rfl⟩ := hd
  rw [Nat.mul_mod] at hs
  have hk : k%8=3 ∨ k%8=5 := by
    rcases hm with h|h <;> rw [h] at hs <;> omega
  have hlt : k<q := by rw [sq] at hh; exact lt_of_mul_lt_mul_left hh (Nat.zero_le _)
  have hp : 0<k := by omega
  obtain ⟨p,hpr,hpd,hm⟩ := inert hn.of_mul_right (mt (twoRoot hp) (notTwo hk))
  have hle := Nat.le_of_dvd hp hpd
  exact ⟨p,hpr,dvd_mul_of_dvd_right hpd _,hm,by rw [sq]; exact Nat.mul_le_mul (by omega) hle⟩

lemma valuation {g : ℕ} (hn : Squarefree n) (hg : g≠0) (hq : q.Prime) (hd : q ∣ n) :
    ¬Even (padicValNat q (g^2*n)) := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨k,rfl⟩ := hd
  have hk := right_ne_zero_of_mul hn.ne_zero
  have hqk : ¬q ∣ k := fun h => hq.not_isUnit (hn q (mul_dvd_mul_left _ h))
  rw [sq,padicValNat.mul (mul_ne_zero hg hg) hn.ne_zero,padicValNat.mul hg hg,
    padicValNat.mul hq.ne_zero hk,padicValNat.eq_zero_of_not_dvd hqk]
  simp

end FourSquareRefinement.Core
