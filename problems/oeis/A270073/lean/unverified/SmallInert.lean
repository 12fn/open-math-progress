import Symmetric3
namespace FourSquareRefinement.Triple

lemma notThree {k : ℕ} (hk : k%4=3) : ¬ ∃ a b : ℕ, k=a^2+b^2 := by
  rintro ⟨a,b,h⟩
  have he := congrArg (fun m : ℕ => (m:ZMod 4)) h
  push_cast at he
  rw [← ZMod.natCast_mod k 4,hk] at he
  have hh : ∀ x y : ZMod 4, (↑(3:ℕ):ZMod 4) ≠ x^2+y^2 := by decide
  exact hh _ _ he

theorem smallInert {H : ℕ} (h₄ : H%4=1) (h : ¬ ∃ x y : ℕ, H=x^2+y^2) :
    ∃ q : ℕ, q.Prime ∧ q%4=3 ∧ q ∣ H ∧ q^2 ≤ H ∧ ¬Even (padicValNat q H) := by
  rw [Nat.eq_sq_add_sq_iff] at h
  push Not at h
  obtain ⟨q,hq,hr,hv⟩ := h
  obtain ⟨hp,hd,hne⟩ := Nat.mem_primeFactors.mp hq
  rcases le_or_gt (q^2) H with hs|hs
  · exact ⟨q,hp,hr,hd,hs,hv⟩
  obtain ⟨k,rfl⟩ := hd
  rw [Nat.mul_mod,hr] at h₄
  have hk : k%4=3 := by
    rcases (show k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with h|h|h|h <;>
      rw [h] at h₄ <;> first | exact h | contradiction
  have h := notThree hk
  rw [Nat.eq_sq_add_sq_iff] at h
  push Not at h
  obtain ⟨p,hp',hr',hv'⟩ := h
  obtain ⟨hpr,hpd,hpk⟩ := Nat.mem_primeFactors.mp hp'
  have hlt : k<q := by rw [sq] at hs; exact lt_of_mul_lt_mul_left hs (Nat.zero_le _)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hpk) hpd
  have hnd : ¬ p ∣ q := fun h => (Nat.dvd_prime hp).mp h |>.elim hpr.ne_one
    (show p≠q by omega)
  let : Fact p.Prime := ⟨hpr⟩
  refine ⟨p,hpr,hr',dvd_mul_of_dvd_right hpd _,?_,?_⟩
  · rw [sq]
    exact Nat.mul_le_mul (by omega) hle
  simpa [padicValNat.mul hp.ne_zero hpk,padicValNat.eq_zero_of_not_dvd hnd] using hv'

lemma auxMod {n H : ℕ} {r s : ℤ} (hn : (n:ℤ)=6*s^2-r^2) (hp : n%8=7)
    (hh : (H:ℤ)=aux r s) : H%8=5 := by
  have h₁ := congrArg (fun z : ℤ => (z:ZMod 8)) hn
  unfold aux at hh
  have h₂ := congrArg (fun z : ℤ => (z:ZMod 8)) hh
  push_cast at h₁ h₂
  rw [← ZMod.natCast_mod n 8,hp] at h₁
  have hall : ∀ x y : ZMod 8, (↑(7:ℕ):ZMod 8)=6*y^2-x^2 →
      4*y^2-3*(x-y)^2=(↑(5:ℕ):ZMod 8) := by decide +kernel
  have hu := (ZMod.natCast_eq_natCast_iff _ _ _).mp (h₂.trans (hall _ _ h₁))
  exact hu

end FourSquareRefinement.Triple
