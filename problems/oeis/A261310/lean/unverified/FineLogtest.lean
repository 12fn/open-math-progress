import FineWidth
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem refined_base (r : ℕ) : 21^(70*(r+1)) ≤ 20^(70*(r+1))*2^(5*(r+1)) := by
  rw [pow_mul,pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by decide +kernel) _

theorem log_from_power {p d : ℕ} (hp : 0 < p) (hh : p < 2^d) : Nat.log 2 p < d := by
  by_contra! hn
  exact not_lt_of_ge (Nat.pow_le_of_le_log hp.ne' hn) hh

theorem sqrt_envelope (t : ℕ) :
    20+11*t ≤ 2^(2*t.sqrt+6) := by
  have hs : t < (t.sqrt+1)*(t.sqrt+1) := Nat.lt_succ_sqrt t
  have hu := Nat.mul_le_mul (Nat.lt_two_pow_self (n:=t.sqrt)) (Nat.lt_two_pow_self (n:=t.sqrt))
  rw [pow_add,two_mul,pow_add]
  nlinarith only [hs,hu,Nat.one_le_pow t.sqrt 2 (by decide),Nat.zero_le t]

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem precise_drop (E : Finset ℕ) :
    X b < 2^(5*(max E.card.sqrt 2+1)+1) * expense E b n := by
  let r := max E.card.sqrt 2
  have hr : E.card.sqrt ≤ r := le_max_left _ _
  have hr2 : 2 ≤ r := le_max_right _ _
  have hs : E.card < (E.card.sqrt+1)*(E.card.sqrt+1) := Nat.lt_succ_sqrt _
  by_contra! hh
  have h1 : 2*21^(70*(r+1))*expense E b n ≤ 20^(70*(r+1))*X b := by
    calc
      _ ≤ 2*(20^(70*(r+1))*2^(5*(r+1)))*expense E b n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (refined_base r))
      _ = 20^(70*(r+1))*(2^(5*(r+1)+1)*expense E b n) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hh
  have h2 := h.fine_square_cost h1 (by omega)
  nlinarith only [hs,h2,Nat.mul_le_mul (Nat.succ_le_succ hr) (Nat.succ_le_succ hr)]

theorem precise_time :
    Nat.log 2 (X b) < 7*max (T b n).sqrt 2 + 12 := by
  let E := Ico (b+1) n
  have he : E.card = T b n := Nat.card_Ico _ _
  have hh : kept E b n = 0 := by
    apply sum_eq_zero
    intro i hi
    exact if_neg (fun h => h.2 hi)
  have hv := h.precise_drop E
  rw [expense,hh,add_zero,he] at hv
  apply log_from_power (by unfold X; omega)
  apply hv.trans_le
  apply (Nat.mul_le_mul_left _ (sqrt_envelope (T b n))).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem precise_large (hc : ¬(X n).Prime) :
    X b < 2^(10*max (G b n).sqrt 2+24)*(K b n+1)^2 := by
  let r := max (G b n).sqrt 2
  have h1 : 20 ≤ B b := by
    have := h.starts_after hc
    apply Nat.le_sqrt.mpr
    unfold N₂ at this
    unfold X
    omega
  have hs : B b^2 ≤ 12*X b := by
    have := h.pos
    rw [sq]
    apply (Nat.sqrt_le _).trans
    unfold X; omega
  have h2 : n-(b+1) ≤ (K b n+1)*B b := h.time_bound hc
  have h3 := root_kept h.lt (le_refl n)
  have hd : expense (overRoot b n) b n ≤ 12*(K b n+1)*B b := by
    unfold expense
    linarith only [h1,h2,h3]
  have hv := h.precise_drop (overRoot b n)
  rw [root_card h.lt] at hv
  have hp : 0 < X b := by unfold X; omega
  apply Nat.lt_of_mul_lt_mul_right
  calc
    X b * X b = (X b)^2 := (sq _).symm
    _ < (2^(5*(r+1)+1)*(12*(K b n+1)*B b))^2 :=
      Nat.pow_lt_pow_left (hv.trans_le (Nat.mul_le_mul_left _ hd)) (by decide)
    _ = 2^((5*(r+1)+1)*2)*(K b n+1)^2*(12^2*(B b)^2) := by rw [pow_mul]; ring
    _ ≤ 2^((5*(r+1)+1)*2)*(K b n+1)^2*(12^2*(12*X b)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
    _ ≤ 2^(10*r+24)*(K b n+1)^2*X b := by
      rw [show 10*r+24 = (5*(r+1)+1)*2+12 by omega,pow_add]
      nlinarith only [Nat.zero_le (2^((5*(r+1)+1)*2)*(K b n+1)^2*X b)]

end Cycle
end ZeroSpacing

