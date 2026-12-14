import TallFinish
open Finset OMA.S_oeis_a268298
namespace A268298

theorem top_progressions {p k r : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    p ≡ 2 [MOD 3] ∧ (r=16 ∨ (∃ w, r=3^(w+1)*47 ∧ (729 ≤ p → w<2)) ∨
      (p<256 ∧ ∃ w, r=3^w*51) ∨ ∃ w, r=3^w*133 ∧ (6561 ≤ p → w<4)) := by
  rcases top_pattern hp hp' hr hl he with ⟨hc,rfl⟩|⟨hc,h⟩
  · exact (top_23 hp (by omega) hc hl he).elim
  refine ⟨hc,?_⟩
  rcases h with rfl|rfl|rfl|⟨w,h|h|h⟩
  · exact .inl rfl
  · exact (top_46 hp (by omega) hc hl he).elim
  · exact (top_17 hp (by omega) hc hl he).elim
  · subst r
    cases w with
    | zero => exact (top_47 hp (by omega) hc (by simpa using hl) (by simpa using he)).elim
    | succ w =>
      refine .inr (.inl ⟨w,rfl,?_⟩)
      intro hp''
      by_contra! hw
      have heq : 3^(w+1)*47=3^(w-2)*1269 := by
        rw [show w+1=w-2+3 by omega,pow_add];ring
      rw [heq] at he hl
      exact top_1269 hp hp'' hc hl he
  · subst r
    exact .inr (.inr (.inl ⟨lt_of_not_ge fun h => top_51 hp h hc hl he,w,rfl⟩))
  subst r
  refine .inr (.inr (.inr ⟨w,rfl,?_⟩))
  intro hp''
  by_contra! hw
  have heq : 3^w*133=3^(w-4)*10773 := by
    rw [show (10773:ℕ)=3^4*133 by decide,← mul_assoc,← pow_add,Nat.sub_add_cancel hw]
  rw [heq] at he hl
  exact top_10773 hp hp'' hc hl he

theorem top_seven {p k r : ℕ} (hp : p.Prime) (hp' : 6561 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    p ≡ 2 [MOD 3] ∧ (r=16 ∨ r=133 ∨ r=141 ∨ r=399 ∨ r=423 ∨ r=1197 ∨ r=3591) := by
  obtain ⟨hc,h⟩ := top_progressions hp (by omega) hr hl he
  refine ⟨hc,?_⟩
  rcases h with h|⟨w,rfl,hw⟩|⟨h,_⟩|⟨w,rfl,hw⟩
  · exact .inl h
  · have := hw (by omega);interval_cases w <;> decide
  · omega
  have := hw hp'
  interval_cases w <;> decide
#print axioms top_seven
