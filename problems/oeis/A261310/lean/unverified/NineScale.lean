import NineLCM
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

def cutScale (b : ℕ) := 2^(12+(Nat.log 2 (X b)-222)/9)

theorem nine_cheap (hl : 222 ≤ Nat.log 2 (X b)) (hh : E.card+1 ≤ cutScale b) :
    nineCost E (X b) ≤ (X b)^9 := by
  let d := (Nat.log 2 (X b)-222)/9
  have he : 12*(3*2^21*(E.card+1)^2)^2 ≤ 2^(97+4*d) := by
    have hv := Nat.pow_le_pow_left hh 4
    unfold cutScale at hv
    change (E.card+1)^4 ≤ (2^(12+d))^4 at hv
    rw [←pow_mul,add_mul,mul_comm d 4,pow_add] at hv
    rw [pow_add 2 97]
    rw [mul_pow (3*2^21),←pow_mul]
    rw [←mul_assoc 12]
    apply (Nat.mul_le_mul_left (12*(3*2^21)^2) hv).trans
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  have hx : (2^(97+4*d))^9 ≤ (X b)^4 := by
    have hv := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (show X b ≠ 0 by unfold X;omega)) 4
    rw [←pow_mul] at hv ⊢
    exact le_trans (Nat.pow_le_pow_right (by decide) (by unfold d;omega)) hv
  unfold nineCost
  apply (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left he 9).trans hx)).trans
  rw [←pow_add]

theorem Cycle.nine_needed (h : Cycle b n) (hc : ¬(X n).Prime)
    (he : CutCover b n E (B b)) (hh : E.card+1 ≤ cutScale b) :
    ∃ S ⊆ E, S.card = 9 ∧ ∀ m : ℕ, 0 < m → (∀ i ∈ S, g i ∣ m) → X b < m := by
  by_contra! hv
  apply (h.nine_limit hc he (by unfold X;omega : 0 < X b) _).not_ge (nine_cheap (h.log_lower hc) hh)
  intro S hs hm
  obtain ⟨m,hp,hd,hL⟩ := hv S hs hm
  exact ⟨m,hp,hL,hd⟩

end ZeroSpacing
