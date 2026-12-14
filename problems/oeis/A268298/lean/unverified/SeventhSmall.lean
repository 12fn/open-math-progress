import EvenStrong
open Finset OMA.S_oeis_a268298
namespace A268298

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
lemma small_seventh_test : ∀ i : Fin 256, i.val.Prime → 5 ≤ i.val →
    ∀ j : Fin 36, let p := i.val; let t := 3^j.val
    2*p^3<3*t → 3*t≤2*p^7 → (20≤p → 2*t<3*p^3 ∨ (2*t<3*p^5 ∧ 2*p^5<3*t)) →
    (p ∣ t+t/p ∨ (p^3 ∣ t-1 ∧ p ∣ (t-1)/p^3*(t+t/p)+1)) →
    lucasPure 23 p 5 t % 23 ≠ 0 := by decide +kernel
#print axioms small_seventh_test

theorem seventh_restriction {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (he : a (3^k*p^7)=1) :
    256 ≤ p ∧ (2*3^(k+1)<3*p^3 ∨ (2*3^(k+1)<3*p^5 ∧ 2*p^5<3*3^(k+1))) := by
  have h5 : 5 ≤ p := by
    by_cases h : p=2
    · rw [h] at he;exact (cofactor_power_two k 6 he).elim
    have := hp.two_le
    obtain ⟨w,hw⟩ := hp.odd_of_ne_two h
    omega
  have ht : 3*3^(k+1) ≤ 2*p^7 := le_of_not_gt fun h => cofactor_seventh_top hp hp3 h he
  have hl : 2*p^3 < 3*3^(k+1) := lt_of_not_ge fun h => cofactor_cubic hp hp3 (by decide : 0 < 7) h he
  have hu (h : 20 ≤ p) : 2*3^(k+1)<3*p^3 ∨ (2*3^(k+1)<3*p^5 ∧ 2*p^5<3*3^(k+1)) := by
    obtain ⟨_,b,m,hm,h1,h2⟩ := pure_window hp h (by decide : 3 ≤ 7) he
    by_cases hb : b=5
    · subst b;exact Or.inr ⟨h1,h2⟩
    have hb' : b ≤ 3 := by
      by_contra! hn;rw [show b=7 by omega] at h2;omega
    have := Nat.pow_le_pow_right hp.pos hb'
    exact Or.inl (by omega)
  by_cases hp' : 256 ≤ p
  · exact ⟨hp',hu (by omega)⟩
  have hk : k+1 < 36 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) h
    have := Nat.pow_le_pow_left (by omega : p ≤ 255) 7
    omega
  have htest := small_seventh_test ⟨p,by omega⟩ hp h5 ⟨k+1,hk⟩ hl ht hu
  have hh := (pure_odd_obstruction (s:=3) hp hp3 (by omega) (by decide) he).2
  have hc := lucasPure_zero (r:=5) (l:=23) hp hp3 (by omega) (by decide) he
  exfalso
  refine htest ?_ hc
  rcases hh with h|⟨v,hv,hv'⟩
  · exact Or.inl h.1
  refine Or.inr ⟨⟨v,hv⟩,?_⟩
  dsimp only
  rw [hv,Nat.mul_div_cancel_left _ (by positivity : 0 < p^3)]
  exact hv'
#print axioms seventh_restriction
