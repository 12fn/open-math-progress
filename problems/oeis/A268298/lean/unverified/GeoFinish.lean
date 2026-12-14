import GeoFront
open Finset OMA.S_oeis_a268298
namespace A268298

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma small_23_test : ∀ i : Fin 256, let p := i.val
    5 ≤ p → p%2=1 → p%3=1 → ∀ j : Fin 120, let t := 3^j.val
    2*p^23<3*t → t<p^23 → ¬(p ∣ t+t/p ∨ p^11 ∣ t-1) := by decide +kernel

theorem top_23 {p k : ℕ} (hp : p.Prime) (hp' : 5 ≤ p) (hc : p ≡ 1 [MOD 3])
    (hl : 2*p^23<3*3^(k+1)) : a (3^k*p^23) ≠ 1 := by
  intro he
  have hp3 : p ≠ 3 := by omega
  have h3 : ¬3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  by_cases h : 256 ≤ p
  · have hd : ∀ i : Fin 23, 0 < i.val → i.val ∣ 232792560 := by decide +kernel
    exact geo_nonzero h3 hc geom_test_23
      (geo_result (r:=21) hp h hl (fun i hi hu => hd ⟨i,by omega⟩ hi) (by decide) he)
  have hu : 3^(k+1) < p^23 := (inner_endpoint (r:=21) hp hp3 (by omega) he).1
  have hk : k+1<120 := by
    by_contra! h'
    have := Nat.pow_le_pow_right (by decide : 0 < 3) h'
    have := Nat.pow_le_pow_left (by omega : p ≤ 255) 23
    omega
  apply small_23_test ⟨p,by omega⟩ hp' (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))) hc
    ⟨k+1,hk⟩ hl hu
  rcases (pure_odd_obstruction (s:=11) hp hp3 (by omega) (by decide) he).2 with h1|⟨v,hv,_⟩
  · exact Or.inl h1.1
  exact Or.inr ⟨v,hv⟩

theorem top_46 {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hc : p ≡ 2 [MOD 3])
    (hl : 2*p^46<3*3^(k+1)) : a (3^k*p^46) ≠ 1 := by
  intro he
  have hh := (even_restriction (s:=23) hp hp3 (by decide) he).2.1
  have h3 : ¬3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hd : ∀ i : Fin 46, 0 < i.val → i.val ∣ 9419588158802421600 := by decide +kernel
  exact geo_nonzero h3 hc geom_test_46
    (geo_result (r:=44) hp (by omega) hl (fun i hi hu => hd ⟨i,by omega⟩ hi) (by decide) he)
#print axioms top_23
#print axioms top_46
