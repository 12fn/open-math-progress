import Explicit
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem gap_telescopes {b n t : ℕ} (ht : b < t) :
    (∑ i ∈ Ico (b+1) t, if i ∈ events b n then gapTime b n i else 0) + b =
       previousAt (events b n) b t := by
  induction t,ht using Nat.le_induction with
  | base => simp [previousAt_base _ (show b.succ ≤ b+1 from le_rfl)]
  | succ t ht ih =>
    rw [sum_Ico_succ_top (show b+1 ≤ t from ht),previousAt.eq_2]
    by_cases hi : t ∈ events b n
    · have hh : b < t ∧ selectAt (events b n) t := ⟨ht,hi,(mem_events.mp hi).2⟩
      rw [if_pos hi,if_pos hh,gapTime]
      have := (previousAt_bound (events b n) ht).2
      omega
    · have hh : ¬ (b < t ∧ selectAt (events b n) t) := fun h => hi h.2.1
      rw [if_neg hi,if_neg hh,add_zero,ih]

def highRatio (b n s : ℕ) := (events b n).filter fun i => 2^s*gapTime b n i ≤ g i

theorem kept_waits {b n : ℕ} (hn : b < n) (s : ℕ) :
    kept (highRatio b n s) b n ≤ 2^s * T b n := by
  let f := fun i => if i ∈ events b n then gapTime b n i else 0
  have ht : ∑ i ∈ Ico (b+1) n, f i ≤ T b n := by
    have ht := gap_telescopes (n:=n) hn
    have := (previousAt_bound (events b n) hn).2
    unfold T f; omega
  apply le_trans _ (Nat.mul_le_mul_left _ ht)
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  split
  · rename_i hh
    have hm := mem_events.mpr (show (b < i ∧ i < n) ∧ 1 < g i from ⟨mem_Ico.mp hi,hh.1⟩)
    simp only [f,if_pos hm]
    exact le_of_not_ge (fun hv => hh.2 (mem_filter.mpr ⟨hm,hv⟩))
  · exact Nat.zero_le _


def RatioFour (b n : ℕ) := volume b n ≤ (X b)^4*gapProd b n

theorem Cycle.filtered_ratio {b n : ℕ} (h : Cycle b n) (hr : RatioFour b n)
    (p : ℕ → Prop) [DecidablePred p] {A D : ℕ}
    (hp : ∀ i ∈ events b n, p i → A*gapTime b n i ≤ D*g i) :
    A^((events b n).filter p).card ≤ (X b)^4 * D^((events b n).filter p).card := by
  have hi (i : ℕ) (hv : i ∈ events b n) :
      (if p i then A else 1)*gapTime b n i ≤ (if p i then D else 1)*g i := by
    by_cases hh : p i
    · simpa only [if_pos hh] using hp i hv hh
    · simp only [if_neg hh,one_mul]
      exact (h.gap_control hv).1
  have hs := prod_le_prod' hi
  rw [prod_mul_distrib,prod_mul_distrib,←prod_filter,←prod_filter,prod_const,prod_const] at hs
  apply Nat.le_of_mul_le_mul_right _ (gapProd_pos b n)
  apply hs.trans
  rw [mul_comm ((X b)^4) (D^_),mul_assoc (D^_) ((X b)^4)]
  exact Nat.mul_le_mul_left _ hr

theorem Cycle.high_count {b n m : ℕ} (h : Cycle b n) (hr : RatioFour b n)
    (hm : 0 < m) (hl : Nat.log 2 (X b) < m^3) :
    (highRatio b n (4*m)).card ≤ m^2 := by
  have hh : 2^(4*m*(highRatio b n (4*m)).card) ≤ (X b)^4 := by
    rw [pow_mul]
    simpa only [highRatio,one_pow,mul_one] using
      (h.filtered_ratio hr (fun i => 2^(4*m)*gapTime b n i ≤ g i)
        (A:=2^(4*m)) (D:=1) (fun _ _ hh => by simpa only [one_mul] using hh))
  have hp : X b < 2^(m^3) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X b)).trans_le
      (Nat.pow_le_pow_right (by decide) hl)
  have he := hh.trans (Nat.pow_le_pow_left hp.le 4)
  rw [←pow_mul,Nat.pow_le_pow_iff_right (by decide),show m^3*4=4*m*m^2 by ring] at he
  exact Nat.le_of_mul_le_mul_left he (by positivity)


theorem Cycle.time_of_four {b n m : ℕ} (h : Cycle b n) (hr : RatioFour b n)
    (hm : 2 ≤ m) (hl : Nat.log 2 (X b) < m^3) :
    X b < 2^(9*m+11) * (T b n + 1) := by
  have h1 := h.high_count hr (by omega : 0 < m) hl
  have hs := max_le (Nat.sqrt_le_sqrt h1) (show 2 ≤ (m^2).sqrt by
    exact Nat.le_sqrt'.mpr (Nat.pow_le_pow_left hm _))
  rw [Nat.sqrt_eq] at hs
  have hk := kept_waits h.lt (4*m)
  have he : expense (highRatio b n (4*m)) b n ≤ 2^(4*m+5)*(T b n+1) := by
    change 20+11*T b n+_ ≤ _
    rw [pow_add]
    have h2 := Nat.le_mul_of_pos_left (T b n) (show 0 < (2:ℕ)^(4*m) by positivity)
    have h3 : 1 ≤ (2:ℕ)^(4*m) := by positivity
    linarith only [hk,h2,h3,Nat.zero_le (T b n)]
  apply (h.precise_drop (highRatio b n (4*m))).trans_le
  apply (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 5*(max (highRatio b n (4*m)).card.sqrt 2+1)+1 ≤ 5*(m+1)+1 by omega)) he).trans
  rw [← mul_assoc,←pow_add,show 5*(m+1)+1+(4*m+5)=9*m+11 by omega]

end ZeroSpacing
#check Nat.sqrt_eq
#check Nat.sqrt_eq'
#check Nat.sqrt_sq_eq
