import R7
namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift
open Finset
open Real (log)

noncomputable def window (n h : ℕ) := ∑ i ∈ range h, count (n-i)

theorem window_even_odd (n h : ℕ) :
    window n (2*h) = ∑ i ∈ range h, (count (n-(i+i))+count (n-(i+(i+1)))) := by
  induction h with
  | zero => simp [window]
  | succ h ih =>
    unfold window at *
    rw [show 2*(h+1)=2*h+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ,
      show 2*h = h+h by omega,show h+(h+1)=h+h+1 by omega,add_assoc]

theorem near_sum (n h : ℕ) :
    (∑ i ∈ range h, (count (n-i)+count (n-i)+(count (n-i)+count (n-(i+1))))) =
      4 * window n h - count n + count (n-h) := by
  have he := sum_range_succ' (fun i => count (n-i)) h
  rw [sum_range_succ,Nat.sub_zero] at he
  unfold window
  simp only [sum_add_distrib]
  linarith

theorem window_growth {K Y X h n : ℕ} (s : Settings K Y X h)
    (hn : 2*h ≤ n) (hx : n+h < X) :
    4 * window n h + count (n-h) ≤ window n (2*h) + (8*h+1) * count n +
      4*h*budget K Y X h := by
  have he (i : ℕ) (hi : i ∈ range h) :
      count (n-i)+count (n-i)+(count (n-i)+count (n-(i+1))) ≤
        count (n-(i+i))+count (n-(i+(i+1))) + (8*count n+4*budget K Y X h) := by
    have hh := mem_range.mp hi
    linarith only [adjacent s hn hx hh.le hh.le,adjacent s hn hx hh.le (Nat.succ_le_of_lt hh)]
  have hh := sum_le_sum he
  rw [near_sum,sum_add_distrib,← window_even_odd,sum_const,card_range,nsmul_eq_mul] at hh
  linarith only [hh]

theorem missing_window {K Y X h n : ℕ} (s : Settings K Y X h)
    (hn : 2*h ≤ n) (hx : n+h < X) (ha : a n ≤ 1) :
    4 * window n h ≤ window n (2*h) + 16*h + 2 + 4*h*budget K Y X h := by
  have hc : count n ≤ 2 := by unfold count;exact_mod_cast ordered_small ha
  have ht : 0 ≤ count (n-h) := Nat.cast_nonneg _
  linarith only [window_growth s hn hx,ht,
    mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 8*h+1)]

theorem window_suffices {K Y X h n : ℕ} (s : Settings K Y X h)
    (hn : 2*h ≤ n) (hx : n+h < X)
    (hl : 16*h + 2 + 4*h*budget K Y X h < window n h)
    (hu : window n (2*h) ≤ 3 * window n h) : 1 < a n := by
  by_contra! ha
  linarith only [missing_window s hn hx ha,hl,hu]

theorem of_windows (B : ℕ) (hb : ∀ n : ℕ, 53 ≤ n → n ≤ B → 1 < a n)
    (h : ∀ n > B, ∃ K Y X d : ℕ, Settings K Y X d ∧
    2*d ≤ n ∧ n+d < X ∧ 16*d + 2 + 4*d*budget K Y X d < window n d ∧
    window n (2*d) ≤ 3 * window n d) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro n hn
  rcases le_or_gt n B with h₁|h₁
  · exact hb n hn h₁
  obtain ⟨K,Y,X,d,s,h₂,h₃,h₄,h₅⟩ := h n h₁
  exact window_suffices s h₂ h₃ h₄ h₅
end A239428.Triple
#print axioms A239428.Triple.of_windows
