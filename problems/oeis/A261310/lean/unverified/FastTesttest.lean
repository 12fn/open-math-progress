import FastCubic
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def strongVol (b n s : ℕ) := ∏ i ∈ fast b n s, g i
def strongGap (b n s : ℕ) := ∏ i ∈ fast b n s, gapTime b n i

theorem strongGap_pos (b n s : ℕ) : 0 < strongGap b n s :=
  prod_pos fun _ hi => gapPos (mem_filter.mp hi).1

theorem Cycle.strong_le {b n : ℕ} (h : Cycle b n) (s : ℕ) :
    strongGap b n s ≤ strongVol b n s :=
  prod_le_prod' fun _ hi => (h.gap_control (mem_filter.mp hi).1).1

theorem Cycle.strong_product {b n k u s a : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    (hk : K b n+1 ≤ 2^k) (hl : u+24+2*k+2*s ≤ Nat.log 2 (X b))
    (hu : 20 ≤ u) (hs : 2 ≤ s)
    (ha : 300*(a*(Nat.log 2 (X b)+1)) + cubicMass 19 ≤ cubicMass u + 6*(s-1)*u^2) :
    X b ^ a * strongGap b n s < strongVol b n s := by
  have he := h.exponent_lower hc hk hl (le_refl u) hu hs
  have hp : X b ^ a < 2^exponentSum b n s u := by
    by_cases hz : a=0
    · have : 0 < exponentSum b n s u := by omega
      rw [hz,pow_zero]
      exact Nat.one_lt_two_pow this.ne'
    have hh := Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X b)) hz
    rw [Nat.succ_eq_add_one,←pow_mul,mul_comm _ a] at hh
    exact hh.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact (Nat.mul_lt_mul_of_pos_right hp (strongGap_pos b n s)).trans_le
    (h.fast_total_prod (by omega) (by omega))

def strongCut (b : ℕ) := 14 + (Nat.log 2 (X b)-222)/12
def strongD (b : ℕ) := 2^(51 + (Nat.log 2 (X b)-222)/4)

theorem cubic_enough {u s L : ℕ} (hu : 48 ≤ u) (hs : 14 ≤ s)
    (hl : L ≤ 6*(u-48)+227) :
    300*(4*(L+1))+cubicMass 19 ≤ cubicMass u + 6*(s-1)*u^2 := by
  have hh := Nat.mul_le_mul_right (u^2) (show 13 ≤ s-1 by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hu
  rw [show 48+v-48=v by omega] at hl
  unfold cubicMass
  linarith only [hh,hl,Nat.zero_le v,Nat.zero_le (v^2),Nat.zero_le (v^3)]


theorem strong_multiplier {L : ℕ} (hl : 222 ≤ L) :
    2^(51+(L-222)/4) * (4*(L+1)) ≤ 2^(61+(L-222)/3) := by
  have hh : 4*(L+1) ≤ 2^(10+(L-222)/12) := by
    have hv := Nat.lt_two_pow_self (n:=(L-222)/12)
    rw [pow_add]
    omega
  apply (Nat.mul_le_mul_left _ hh).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Cycle.strong_split {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) :
    strongD b * (4*(Nat.log 2 (X b)+1)) ≤ K b n ∨
    X b ^ 4 * strongGap b n (strongCut b) < strongVol b n (strongCut b) := by
  have hl := h.log_lower hc
  by_cases hk : K b n + 1 ≤ 2^(61+(Nat.log 2 (X b)-222)/3)
  · right
    unfold strongCut
    apply h.strong_product (u:=48+(Nat.log 2 (X b)-222)/6) hc hk
      (by omega) (by omega) (by omega)
    apply cubic_enough <;> omega
  · exact .inl ((strong_multiplier hl).trans (Nat.le_of_lt_succ (not_le.mp hk)))

def strongBound (b n : ℕ) :=
  (strongD b+1)^K b n * strongVol b n (strongCut b) ≤
    strongD b ^ K b n * ((X b)^4 * strongGap b n (strongCut b))

theorem Cycle.no_strong {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) :
    ¬strongBound b n := by
  have hp : 0 < strongD b := by unfold strongD;positivity
  have hg := strongGap_pos b n (strongCut b)
  unfold strongBound
  apply not_le.mpr
  rcases h.strong_split hc with hk|hk
  · have hu := ratio_block hp _ hk
    have ht : X b^4 < 2^(4*(Nat.log 2 (X b)+1)) := by
      rw [mul_comm 4,pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
    rw [←mul_assoc,mul_comm (strongD b ^ _)]
    exact (Nat.mul_lt_mul_of_pos_right
      ((Nat.mul_lt_mul_of_pos_right ht (by positivity : 0 < strongD b ^ K b n)).trans_le hu)
      hg).trans_le (Nat.mul_le_mul_left _ (h.strong_le _))
  · exact (Nat.mul_lt_mul_of_pos_left hk (by positivity : 0 < strongD b ^ K b n)).trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))

end ZeroSpacing

