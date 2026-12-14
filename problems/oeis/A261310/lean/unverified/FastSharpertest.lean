import JumpLimit
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

variable {m k : ℕ}
namespace Cycle
variable (h : Cycle b n)
include h

theorem next_square (hc : ¬(X n).Prime) : (B b+1)^2 ≤ 12*X b := by
  have hb := h.many_units_scale hc
  have hv : B b*B b ≤ 11*X b+10 := Nat.sqrt_le _
  nlinarith only [hb,hv,Nat.mul_le_mul_left (B b) hb]

theorem fast_kept (s : ℕ) : kept (fast b n s) b n ≤ K b n*(2^s*(B b+1)) := by
  apply kept_cap h.lt
  intro i hi hn
  by_contra! hh
  exact hn (mem_filter.mpr ⟨hi,hh⟩)

theorem fast_expense (hc : ¬(X n).Prime) (hk : K b n ≤ 2^k) (hk' : 10 ≤ k) (hs : 10 ≤ s) :
    64*expense (fast b n s) b n ≤ 65*2^(k+s)*(B b+1) := by
  have ht : n-(b+1) ≤ (K b n+1)*B b := h.time_bound hc
  have hb := h.many_units_scale hc
  have h1 := h.fast_kept s
  have h2 : 2^10 ≤ 2^s := Nat.pow_le_pow_right (by decide) hs
  have h3 : 2^10 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk'
  have h4 := Nat.mul_le_mul_right (B b+1) (Nat.mul_le_mul_left (2^k) h2)
  rw [pow_add]
  unfold expense
  linarith only [ht,hb,h1,h3,h4,Nat.zero_le (2^k * B b),Nat.mul_le_mul_right (2^s*(B b+1)) hk,
    Nat.mul_le_mul_right (B b) hk,Nat.mul_le_mul_right (B b) h3]

theorem fast_cost (hc : ¬(X n).Prime) (hk : K b n ≤ 2^k) (hk' : 10 ≤ k) (hs : 10 ≤ s)
    (hl : 2*(k+s+5*m+1)+4 ≤ Nat.log 2 (X b)) :
    2^(5*m+1)*expense (fast b n s) b n ≤ X b := by
  have hp : 0 < X b := by unfold X;omega
  have he := h.fast_expense hc hk hk' hs
  have hu : 2^(2*(k+s+5*m+1)+4) ≤ X b :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans (Nat.pow_log_le_self _ hp.ne')
  let w := 2^(k+s+5*m+1)
  have hw : w^2*16 ≤ X b := by
    unfold w
    rw [←pow_mul,mul_comm _ 2]
    rwa [pow_add _ _ 4] at hu
  have hb := h.next_square hc
  have hx : (65*w*(B b+1))^2 ≤ (64*X b)^2 := by
    rw [mul_pow,mul_pow,mul_pow]
    calc
      _ ≤ 65^2*w^2*(12*X b) := Nat.mul_le_mul_left _ hb
      _ ≤ 64^2*X b^2 := by
        nlinarith only [Nat.mul_le_mul_right (X b) hw,Nat.zero_le (w^2*X b)]
  have hf : 65*w*(B b+1) ≤ 64*X b :=
    le_of_not_gt fun ht => hx.not_gt (Nat.pow_lt_pow_left ht (by decide))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 64)
  apply le_trans _ hf
  unfold w
  rw [show k+s+5*m+1=k+s+(5*m+1) by omega,pow_add 2 (k+s)]
  linarith only [Nat.mul_le_mul_left (2^(5*m+1)) he]


theorem fast_card_sharp (hc : ¬(X n).Prime) (hk : K b n ≤ 2^k) (hk' : 10 ≤ k) (hs : 10 ≤ s) (hm : 3 ≤ m)
    (hl : 2*(k+s+5*m+1)+4 ≤ Nat.log 2 (X b)) : m^2 ≤ (fast b n s).card := by
  by_contra! hh
  have hx := h.fast_cost hc hk hk' hs hl
  have hv := h.precise_drop (fast b n s)
  have hq : (fast b n s).card.sqrt < m := by
    by_contra! hq
    exact hh.not_ge ((Nat.pow_le_pow_left hq 2).trans (Nat.le_sqrt'.mp le_rfl))
  exact hv.not_ge ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))).trans hx)

end Cycle
end ZeroSpacing


