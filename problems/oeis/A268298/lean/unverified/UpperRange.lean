import WindowOthers
open Finset OMA.S_oeis_a268298
namespace A268298

theorem uniform_seven {p k r : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    p ≡ 2 [MOD 3] ∧ (r=16 ∨ r=133 ∨ r=141 ∨ r=399 ∨ r=423 ∨ r=1197 ∨ r=3591) := by
  obtain ⟨hc,h⟩ := top_progressions hp (by omega) hr hl he
  refine ⟨hc,?_⟩
  rcases h with h|⟨w,rfl,_⟩|⟨h,_⟩|⟨w,rfl,_⟩
  · exact .inl h
  · by_cases hw : w<2
    · interval_cases w <;> decide
    have heq : 3^(w+1)*47=3^(w-2)*1269 := by
      rw [show w+1=w-2+3 by omega,pow_add];ring
    rw [heq] at he hl
    exact (uniform_1269 hp hp' hc hl he).elim
  · omega
  by_cases hw : w<4
  · interval_cases w <;> decide
  have heq : 3^w*133=3^(w-4)*10773 := by
    rw [show (10773:ℕ)=3^4*133 by decide,← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : 4 ≤ w)]
  rw [heq] at he hl
  exact (uniform_10773 hp hp' hc hl he).elim

lemma odd_window_fail {p k r : ℕ} (hp : p.Prime) (hp' : 5 ≤ p) (hr : 7 ≤ r) (ho : Odd r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) : windowTest p r ≠ true := by
  obtain ⟨s,rfl⟩ := ho
  have hu := (inner_endpoint (r:=2*s+1-2) hp (by omega) (by omega) (k:=k)
    (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ 2*s+1)])).1
  rw [Nat.sub_add_cancel (by omega : 2 ≤ 2*s+1)] at hu
  have hk := Nat.log_eq_of_pow_le_of_lt_pow hu.le
    (show p^(2*s+1)<3^(k+1+1) by rw [pow_succ' 3 (k+1)];omega)
  rw [windowTest,hk,show (2*s+1)/2=s by omega]
  intro hh
  apply of_decide_eq_true hh hl
  rcases (pure_odd_obstruction hp (by omega) (by omega) (by omega : 0 < s) he).2 with h|⟨v,hv,_⟩
  · exact Or.inl h.1
  exact Or.inr ⟨v,hv⟩
#print axioms odd_window_fail

theorem upper_pair {p k r : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    p ≡ 2 [MOD 3] ∧ 6561 ≤ p ∧ (r=16 ∨ r=423) := by
  obtain ⟨hc,h⟩ := uniform_seven hp hp' hr hl he
  by_cases hbig : 6561 ≤ p
  · exact ⟨hc,hbig,(top_pair hp hbig hr hl he).2⟩
  exfalso
  have h2 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h3 : p%3=2 := hc
  have hi : 6*(p/6)+5=p := by omega
  let i : Fin 1093 := ⟨p/6,by omega⟩
  have hh := check_other_windows i (by dsimp [i];omega)
  have hh' := check_3591 i (by dsimp [i];omega)
  dsimp only [i] at hh hh'
  rw [hi] at hh hh'
  rcases h with rfl|h
  · have hh := (even_restriction (s:=8) hp (by omega) (by decide) he).2.1
    omega
  apply odd_window_fail hp (by omega) hr _ hl he
  · obtain ⟨ha,hb,hc,hd,hf⟩ := hh
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact hf
    exact hh'
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
#print axioms upper_pair
