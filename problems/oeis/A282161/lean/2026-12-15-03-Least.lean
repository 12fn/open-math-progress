import Density
namespace A282161
open OMA.S_oeis_a282161

def dilate (p : ℕ) (v : Quad) : Quad :=
  (p^2*v.1,p^2*v.2.1,p^2*v.2.2.1,p^2*v.2.2.2)

theorem fourth_mono (n : ℕ) {p : ℕ} (hp : 0<p) : a n ≤ a (p^4*n) := by
  change (reps n).ncard ≤ (reps (p^4*n)).ncard
  apply Set.ncard_le_ncard_of_injOn (dilate p) _ _ (finite_reps _)
  · rintro ⟨x,y,z,w⟩ h
    change P n x y z w at h
    obtain ⟨hw,⟨t,rfl⟩,⟨q,hq⟩,he⟩ := h
    change P (p^4*n) (p^2*(t*t)) (p^2*y) (p^2*z) (p^2*w)
    refine ⟨by positivity,⟨p*t,by ring⟩,⟨(p:ℤ)^2*q,?_⟩,by rw [← he];ring⟩
    push_cast at *
    linear_combination (p:ℤ)^4*hq
  · rintro ⟨x,y,z,w⟩ _ ⟨x',y',z',w'⟩ _ h
    simp only [dilate,Prod.mk.injEq] at h ⊢
    have h' : ∀ {a b : ℕ}, p^2*a=p^2*b → a=b :=
      fun {a b} => Nat.eq_of_mul_eq_mul_left (by positivity)
    exact ⟨h' h.1,h' h.2.1,h' h.2.2.1,h' h.2.2.2⟩

lemma hard_fourth {n p : ℕ} (hh : Hard (p^4*n)) : Odd p ∧ Hard n := by
  have hp : Odd p := by
    by_contra h
    obtain ⟨k,hk⟩ : 2 ∣ p := by rw [Nat.odd_iff] at h;omega
    rw [hk,mul_pow,mul_assoc] at hh
    unfold Hard at hh
    omega
  have h : p^4%8=1 := (odd_pow hp).2
  have h' : p^4*n%8=n%8 := by rw [Nat.mul_mod,h,one_mul,Nat.mod_mod]
  refine ⟨hp,?_⟩
  unfold Hard at hh ⊢
  rcases hh with hh|hh
  · exact .inl (h'.symm.trans hh)
  right
  have e : 4 ∣ n := by omega
  obtain ⟨k,rfl⟩ := e
  have he : p^4*(4*k)=4*(p^4*k) := by ring
  have he' : p^4*k%8=k%8 := by rw [Nat.mul_mod,h,one_mul,Nat.mod_mod]
  omega

def FourthFree (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → ¬p^4 ∣ n

lemma hard_not_sixteen {n : ℕ} (h : Hard n) : ¬16 ∣ n := by
  unfold Hard at h
  omega

theorem reduce_fourth
    (hfree : ∀ n ≥ 8388608, Hard n → FourthFree n → 1 < a n)
    (hpowers : ∀ m ∈ seeds, Hard m → ∀ p : ℕ, p.Prime → Odd p →
      8388608 ≤ p^4*m → Hard (p^4*m) → 1 < a (p^4*m)) :
    ∀ n : ℕ, 0 < n → GoalAt n := by
  apply tail_iff.mpr
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hh
    by_cases hf : FourthFree n
    · exact hfree n hn hh hf
    unfold FourthFree at hf
    push Not at hf
    obtain ⟨p,hp,m,rfl⟩ := hf
    obtain ⟨ho,hm⟩ := hard_fourth hh
    by_cases hs : m ∈ seeds
    · exact hpowers m hs hm p hp ho hn hh
    have hpos : 0 < m := by unfold Hard at hm; omega
    have hlt : m < p^4*m := by
      have := Nat.pow_le_pow_left hp.two_le 4
      nlinarith
    refine lt_of_lt_of_le ?_ (fourth_mono m hp.pos)
    by_cases hl : m<8388608
    · exact Check.big_interval hm hs hl
    exact ih m hlt (by omega) hm
end A282161
