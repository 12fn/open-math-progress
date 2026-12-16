import TopOddTests
open Finset OMA.S_oeis_a268298
namespace A268298

theorem top_17 {p k : ℕ} (hp : p.Prime) (hp' : 5 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hl : 2*p^17<3*3^(k+1)) : a (3^k*p^17) ≠ 1 := by
  intro he
  have hp3 : p ≠ 3 := by omega
  by_cases h : 256 ≤ p
  · have hd : ∀ i : Fin 17, 0 < i.val → i.val ∣ 12252240 := by decide +kernel
    have hh := stride_result (u:=1) (n:=17) (W:=12252240) (m:=243)
      hp h (by decide) (by decide) (by simpa using hl)
      (fun i hi hu => hd ⟨i,hu⟩ hi) (by decide) (by decide) (by decide)
      (fun i _ _ hn => (hn (one_dvd i)).elim) (by simpa using he)
    rw [pow_one] at hh
    exact odd_geo_nonzero hc (by decide) geom_test_17 hh
  have hu : 3^(k+1) < p^17 := (inner_endpoint (r:=15) hp hp3 (by omega) he).1
  have hk : k+1<90 := by
    by_contra! h'
    have := Nat.pow_le_pow_right (by decide : 0 < 3) h'
    have := Nat.pow_le_pow_left (by omega : p ≤ 255) 17
    omega
  apply small_17_test ⟨p,by omega⟩ hp' (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))) hc
    ⟨k+1,hk⟩ hl hu
  rcases (pure_odd_obstruction (s:=8) hp hp3 (by omega) (by decide) he).2 with h1|⟨v,hv,_⟩
  · exact Or.inl h1.1
  exact Or.inr ⟨v,hv⟩
#print axioms top_17

theorem top_47 {p k : ℕ} (hp : p.Prime) (hp' : 5 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hl : 2*p^47<3*3^(k+1)) : a (3^k*p^47) ≠ 1 := by
  intro he
  have hp3 : p ≠ 3 := by omega
  by_cases h : 256 ≤ p
  · have hd : ∀ i : Fin 47, 0 < i.val → i.val ∣ 442720643463713815200 := by decide +kernel
    have hh := stride_result (u:=1) (n:=47) (W:=442720643463713815200) (m:=243)
      hp h (by decide) (by decide) (by simpa using hl)
      (fun i hi hu => hd ⟨i,hu⟩ hi) (by decide) (by decide) (by decide)
      (fun i _ _ hn => (hn (one_dvd i)).elim) (by simpa using he)
    rw [pow_one] at hh
    exact odd_geo_nonzero hc (by decide) geom_test_47 hh
  have hu : 3^(k+1) < p^47 := (inner_endpoint (r:=45) hp hp3 (by omega) he).1
  have hk : k+1<240 := by
    by_contra! h'
    have := Nat.pow_le_pow_right (by decide : 0 < 3) h'
    have := Nat.pow_le_pow_left (by omega : p ≤ 255) 47
    omega
  apply small_47_test ⟨p,by omega⟩ hp' (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))) hc
    ⟨k+1,hk⟩ hl hu
  rcases (pure_odd_obstruction (s:=23) hp hp3 (by omega) (by decide) he).2 with h1|⟨v,hv,_⟩
  · exact Or.inl h1.1
  exact Or.inr ⟨v,hv⟩
#print axioms top_47
