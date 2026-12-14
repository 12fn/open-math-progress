import FastLucas
open Finset OMA.S_oeis_a268298
namespace A268298

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
lemma small_fifth_test : ∀ i : Fin 256, i.val.Prime → 5 ≤ i.val →
    ∀ j : Fin 26, let p := i.val; let t := 3^j.val
    2*p^3<3*t → 3*t≤2*p^5 → (20≤p → 2*t<3*p^3) →
    (p ∣ t+t/p ∨ (p^2 ∣ t-1 ∧ p ∣ (t-1)/p^2*(t+t/p)+1)) →
    (p=7 ∧ j.val=6) ∨ (p=7 ∧ j.val=7) ∨ (p=11 ∧ j.val=9) ∨ (p=109 ∧ j.val=13) := by
  decide +kernel
#print axioms small_fifth_test

lemma fifth_window {p k : ℕ} (hp : p.Prime) (hp' : 20 ≤ p) (ht : 3*3^(k+1) ≤ 2*p^5)
    (he : a (3^k*p^5)=1) : 2*3^(k+1)<3*p^3 := by
  obtain ⟨_,b,m,hm,h1,h2⟩ := pure_window hp hp' (by decide : 3 ≤ 5) he
  have hb : b ≤ 3 := by
    by_contra! h;rw [show b=5 by omega] at h2;omega
  have hh := Nat.pow_le_pow_right hp.pos hb
  omega

theorem cofactor_fifth {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (k : ℕ) :
    a (3^k*p^5) ≠ 1 := by
  intro he
  have h5 : 5 ≤ p := by
    by_cases h : p=2
    · rw [h] at he;exact (cofactor_power_two k 4 he).elim
    have := hp.two_le
    obtain ⟨w,hw⟩ := hp.odd_of_ne_two h
    omega
  have ht : 3*3^(k+1) ≤ 2*p^5 := le_of_not_gt fun h => cofactor_fifth_top hp hp3 h he
  have hl : 2*p^3 < 3*3^(k+1) := lt_of_not_ge fun h => cofactor_cubic hp hp3 (by decide : 0 < 5) h he
  have hu := fun h => fifth_window hp h ht he
  by_cases hp' : 256 ≤ p
  · exact fifth_low hp hp' hl (hu (by omega)) he
  have hk : k+1 < 26 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) h
    have := Nat.pow_le_pow_left (by omega : p ≤ 255) 5
    omega
  have htest := small_fifth_test ⟨p,by omega⟩ hp h5 ⟨k+1,hk⟩ hl ht hu
  have hh := (pure_odd_obstruction (s:=2) hp hp3 (by omega) (by decide) he).2
  have hc := lucasPure_zero (r:=3) (l:=31) hp hp3 (by omega) (by decide) he
  have hx : (p=7 ∧ k+1=6) ∨ (p=7 ∧ k+1=7) ∨ (p=11 ∧ k+1=9) ∨ (p=109 ∧ k+1=13) := by
    apply htest
    rcases hh with h|⟨v,hv,hv'⟩
    · exact Or.inl h.1
    refine Or.inr ⟨⟨v,hv⟩,?_⟩
    dsimp only
    rw [hv,Nat.mul_div_cancel_left _ (by positivity : 0 < p^2)]
    exact hv'
  rcases hx with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] at hc
  · exact fifth_checks.1 hc
  · exact fifth_checks.2.1 hc
  · exact fifth_checks.2.2.1 hc
  exact fifth_checks.2.2.2 hc
#print axioms cofactor_fifth
