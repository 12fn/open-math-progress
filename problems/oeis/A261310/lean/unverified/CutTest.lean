import CutExpense
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

variable {k m : ℕ}
namespace Cycle
variable (h : Cycle b n)
include h

theorem cut_cost (hc : ¬(X n).Prime) (he : CutCover b n E (panel b s)) (hk : E.card+1 ≤ 2^k) (hs : 12 ≤ s)
    (hl : 2*(k+s+5*m+1)+4 ≤ Nat.log 2 (X b)) :
    2^(5*m+1)*expense (fast b n s) b n ≤ X b := by
  have hp : 0 < X b := by unfold X;omega
  have he := h.cut_expense hc he hk hs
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


theorem cut_count (hc : ¬(X n).Prime) (he : CutCover b n E (panel b s)) (hk : E.card+1 ≤ 2^k) (hs : 12 ≤ s) (hm : 3 ≤ m)
    (hl : 2*(k+s+5*m+1)+4 ≤ Nat.log 2 (X b)) : m^2 ≤ (fast b n s).card := by
  by_contra! hh
  have hx := h.cut_cost hc he hk hs hl
  have hv := h.precise_drop (fast b n s)
  have hq : (fast b n s).card.sqrt < m := by
    by_contra! hq
    exact hh.not_ge ((Nat.pow_le_pow_left hq 2).trans (Nat.le_sqrt'.mp le_rfl))
  exact hv.not_ge ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))).trans hx)

end Cycle

theorem Cycle.cut_split {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    (hE : CutCover b n E (panel b (swiftCut b))) :
    swiftD b * (4*(Nat.log 2 (X b)+1)) ≤ E.card ∨
    X b ^ 4 * strongGap b n (swiftCut b) < strongVol b n (swiftCut b) := by
  have hl := h.log_lower hc
  by_cases hk : E.card+1 ≤ 2^(64+5*(Nat.log 2 (X b)-222)/12)
  · right

    have hc25 := h.cut_count (s:=swiftCut b) (m:=5) hc hE hk
      (by unfold swiftCut;omega) (by decide) (by unfold swiftCut;omega)
    have he : 4*(Nat.log 2 (X b)+1) ≤ 2*swiftCut b*(fast b n (swiftCut b)).card := by
      apply le_trans _ (Nat.mul_le_mul_left _ hc25)
      unfold swiftCut
      omega
    have ht : X b^4 < 2^(4*(Nat.log 2 (X b)+1)) := by
      rw [mul_comm 4,pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
    have hx := ht.trans_le (Nat.pow_le_pow_right (by decide) he)
    have hu := prod_le_prod' (s:=fast b n (swiftCut b)) (fun i hi => (h.fast_jump hi).le)
    rw [prod_mul_distrib,prod_const,←pow_mul] at hu
    exact (Nat.mul_lt_mul_of_pos_right hx (strongGap_pos b n (swiftCut b))).trans_le hu
  · exact .inl ((swift_multiplier hl).trans (by omega))

def panelTest (b n : ℕ) (E : Finset ℕ) :=
  (swiftD b+1)^E.card * strongVol b n (swiftCut b) ≤
    swiftD b ^ E.card * ((X b)^4 * strongGap b n (swiftCut b))

theorem Cycle.no_panel {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    (hE : CutCover b n E (panel b (swiftCut b))) :
    ¬panelTest b n E := by
  have hp : 0 < swiftD b := by unfold swiftD;positivity
  have hg := strongGap_pos b n (swiftCut b)
  unfold panelTest
  apply not_le.mpr
  rcases h.cut_split hc hE with hk|hk
  · have hu := ratio_block hp _ hk
    have ht : X b^4 < 2^(4*(Nat.log 2 (X b)+1)) := by
      rw [mul_comm 4,pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
    rw [←mul_assoc,mul_comm (swiftD b ^ _)]
    exact (Nat.mul_lt_mul_of_pos_right
      ((Nat.mul_lt_mul_of_pos_right ht (by positivity : 0 < swiftD b ^ E.card)).trans_le hu)
      hg).trans_le (Nat.mul_le_mul_left _ (h.strong_le _))
  · exact (Nat.mul_lt_mul_of_pos_left hk (by positivity : 0 < swiftD b ^ E.card)).trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))

end ZeroSpacing

