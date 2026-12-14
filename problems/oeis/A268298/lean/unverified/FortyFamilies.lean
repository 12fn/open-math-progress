import FortyTop
open Finset OMA.S_oeis_a268298
namespace A268298

def tallW51 : ℕ := 26771144400

lemma tall_factor_51 : ∀ l : Fin 26, 0 < l.val → l.val ∣ tallW51 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
lemma forty_test_51 : ∀ u : Fin 6,
    ¬3^(2+1) ∣ sumWeights tallW51 25 + 2*(tallW51/51)*stepResidue u.val := by
  decide +kernel

theorem forty_51 {p k w : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hl : 2*p^(3^w*51)<3*3^(k+1)) : a (3^k*p^(3^w*51)) ≠ 1 := by
  intro he
  have hr : 7 ≤ 3^w*51 := by have := pow_pos (by decide : 0 < 3) w;omega
  obtain ⟨u,hu⟩ := forty_top (j:=2) (w:=w) (n:=51) (L:=25) hp hp' hc (by decide)
    (by decide) rfl hr (by decide) (by decide) (by decide)
    (fun i hi hu => tall_factor_51 ⟨i,by omega⟩ hi)
    (by decide) (by decide) hl he
  exact forty_test_51 u hu
#print axioms forty_51

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
lemma forty_test_1269 : ∀ u : Fin 6,
    ¬3^(5+1) ∣ sumWeights tallW1269 634 + 2*(tallW1269/1269)*stepResidue u.val := by
  decide +kernel

theorem forty_1269 {p k w : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hl : 2*p^(3^w*1269)<3*3^(k+1)) : a (3^k*p^(3^w*1269)) ≠ 1 := by
  intro he
  have hr : 7 ≤ 3^w*1269 := by have := pow_pos (by decide : 0 < 3) w;omega
  obtain ⟨u,hu⟩ := forty_top (j:=5) (w:=w) (n:=1269) (L:=634) hp hp' hc (by decide)
    (by decide) rfl hr (by decide) (by decide) (by decide)
    (fun i hi hu => tall_factor_1269 ⟨i,by omega⟩ hi)
    (by decide) (by decide) hl he
  exact forty_test_1269 u hu
#print axioms forty_1269

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
lemma forty_test_10773 : ∀ u : Fin 6,
    ¬3^(7+1) ∣ sumWeights tallW10773 5386 + 2*(tallW10773/10773)*stepResidue u.val := by
  decide +kernel

theorem forty_10773 {p k w : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hl : 2*p^(3^w*10773)<3*3^(k+1)) : a (3^k*p^(3^w*10773)) ≠ 1 := by
  intro he
  have hr : 7 ≤ 3^w*10773 := by have := pow_pos (by decide : 0 < 3) w;omega
  obtain ⟨u,hu⟩ := forty_top (j:=7) (w:=w) (n:=10773) (L:=5386) hp hp' hc (by decide)
    (by decide) rfl hr (by decide) (by decide) (by decide)
    (fun i hi hu => tall_factor_10773 ⟨i,by omega⟩ hi)
    (by decide) (by decide) hl he
  exact forty_test_10773 u hu
#print axioms forty_10773
theorem forty_seven {p k r : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    p ≡ 2 [MOD 3] ∧ (r=16 ∨ r=133 ∨ r=141 ∨ r=399 ∨ r=423 ∨ r=1197 ∨ r=3591) := by
  obtain ⟨hc,h⟩ := top_progressions hp (by omega) hr hl he
  refine ⟨hc,?_⟩
  rcases h with h|⟨w,rfl,_⟩|⟨_,w,rfl⟩|⟨w,rfl,_⟩
  · exact .inl h
  · by_cases hw : w<2
    · interval_cases w <;> decide
    have heq : 3^(w+1)*47=3^(w-2)*1269 := by
      rw [show w+1=w-2+3 by omega,pow_add];ring
    rw [heq] at he hl
    exact (forty_1269 hp hp' hc hl he).elim
  · exact (forty_51 hp hp' hc hl he).elim
  by_cases hw : w<4
  · interval_cases w <;> decide
  have heq : 3^w*133=3^(w-4)*10773 := by
    rw [show (10773:ℕ)=3^4*133 by decide,← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : 4 ≤ w)]
  rw [heq] at he hl
  exact (forty_10773 hp hp' hc hl he).elim

