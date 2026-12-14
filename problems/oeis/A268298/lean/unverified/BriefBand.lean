import BriefMass
open Finset OMA.S_oeis_a268298
namespace A268298

def briefBand (p t M : ℕ) : Prop :=
  (p=11 ∧ 62*t ≤ 243*(M+1-t) ∧ 243*(M+1-t)<67*t) ∨
  ((p=17 ∨ p=23) ∧ 21*t ≤ 243*(M+1-t) ∧ 243*(M+1-t)<54*t) ∨
  (p=29 ∧ 19*t ≤ 243*(M+1-t) ∧ 243*(M+1-t)<20*t)

instance (p t M : ℕ) : Decidable (briefBand p t M) := by unfold briefBand;infer_instance

lemma brief_small (p : ℕ) (hp : p.Prime) (hp' : 5 ≤ p) (hu : p<41) (hc : p ≡ 2 [MOD 3]) :
    p=5 ∨ p=11 ∨ p=17 ∨ p=23 ∨ p=29 := by
  rw [Nat.ModEq] at hc
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hn : p≠35 := fun h => (by decide : ¬Nat.Prime 35) (h ▸ hp)
  omega

lemma brief_band {p k r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hu : p<41) (hc : p ≡ 2 [MOD 3])
    (hr : 7 ≤ r) (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    briefBand p (3^(k+1)) (p^r) := by
  obtain ⟨ht,hl',h1,h2⟩ := brief_mass hp hp5 hr hl he
  have hp0 := hp.pos
  have hq : 1000000 ≤ p^(r-1) := by
    by_cases h : 11 ≤ p
    · exact le_trans (by decide : 1000000 ≤ 11^6)
        ((Nat.pow_le_pow_left h 6).trans (Nat.pow_le_pow_right hp0 (by omega)))
    have h' : p=5 := by have := brief_small p hp hp5 hu hc;omega
    have hr' : 10 ≤ r := by
      by_contra! h''
      rcases Nat.even_or_odd r with ⟨m,hm⟩|ho
      · rw [hm,← two_mul] at he
        have := (even_restriction hp (by omega) (by omega : 0 < m) he).2.1
        omega
      apply odd_window_fail hp hp5 hr ho hl he
      subst p
      have := Nat.odd_iff.mp ho
      interval_cases r <;> decide +kernel
    exact le_trans (by decide : 1000000 ≤ 5^9)
      ((Nat.pow_le_pow_left hp5 9).trans (Nat.pow_le_pow_right hp0 (by omega)))
  rw [show p^r=p*p^(r-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ r)]]
  rcases brief_small p hp hp5 hu hc with rfl|rfl|rfl|rfl|rfl
  · exact ((brief_low_5 hq ht hl' (by omega)).not_ge h1).elim
  · exact .inl ⟨rfl,le_of_not_gt (fun h => (brief_low_11 hq ht hl' h).not_ge h1),
      lt_of_not_ge (fun h => (brief_high_11 hq ht hl' h).not_ge h2)⟩
  · exact .inr (.inl ⟨.inl rfl,le_of_not_gt (fun h => (brief_low_17 hq ht hl' h).not_ge h1),
      lt_of_not_ge (fun h => (brief_high_17 hq ht hl' h).not_ge h2)⟩)
  · exact .inr (.inl ⟨.inr rfl,le_of_not_gt (fun h => (brief_low_23 hq ht hl' h).not_ge h1),
      lt_of_not_ge (fun h => (brief_high_23 hq ht hl' h).not_ge h2)⟩)
  exact .inr (.inr ⟨rfl,le_of_not_gt (fun h => (brief_low_29 hq ht hl' h).not_ge h1),
    lt_of_not_ge (fun h => (brief_high_29 hq ht hl' h).not_ge h2)⟩)
