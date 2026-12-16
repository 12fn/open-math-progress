import Sieve
namespace TernaryBound
open Finset Real HilbertDB.BrunTitchmarsh

def pcAP (r q N : ℕ) := ((range N).filter (fun j => (r+q*j).Prime)).card

theorem pcAP_bound (r q N z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (pcAP r q N : ℝ) ≤ z + (N:ℝ) / ((Nat.totient q:ℝ) / q * log z) + (z:ℝ)^2 := by
  let big := (range N).filter (fun j => (r+q*j).Prime ∧ z ≤ r+q*j)
  have sub : (range N).filter (fun j => (r+q*j).Prime) ⊆ range z ∪ big := by
    intro j hj
    obtain ⟨hj,hp⟩ := mem_filter.mp hj
    by_cases h : j < z
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,hp,by nlinarith⟩)
  have ub : pcAP r q N ≤ z+big.card := by
    simpa [pcAP] using (card_le_card sub).trans (card_union_le _ _)
  have ub' : (pcAP r q N:ℝ) ≤ z+(big.card:ℝ) := by exact_mod_cast ub
  have qpos : q ≠ 0 := by omega
  have t := Nat.totient_pos.mpr (show 0 < q by omega)
  have hp : 0 < log z := log_pos (by exact_mod_cast (by omega : 1 < z))
  have G := totient_mul_log_le_selbergG z q (by omega) qpos
  have hi := (BTSharp.sifted_count_sharp r q N z hq hz).trans (add_le_add
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) G) le_rfl)
  rw [add_assoc]
  exact ub'.trans (add_le_add le_rfl hi)

lemma sieve_level {m N : ℕ} (lo : 150 ≤ m) (hi : m ≤ 500) (n : 3^(m-1) ≤ N) :
    ∃ z : ℕ, 2 ≤ z ∧ (m:ℝ) / 2 ≤ log z ∧
      ((z:ℝ) + (z:ℝ)^2)*m ≤ (N:ℝ)/100 := by
  let d := m/2-6
  have dh : 1 ≤ d := by dsimp [d]; omega
  refine ⟨3^d, (by exact Nat.one_lt_pow (by omega) (by decide)), ?_, ?_⟩
  · rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
    have h : (m:ℝ) ≤ 2*d+13 := by
      exact_mod_cast (show m ≤ 2*d+13 by dsimp [d]; omega)
    have h' : (150:ℝ) ≤ m := by exact_mod_cast lo
    linarith only [h,h', mul_le_mul_of_nonneg_left Real.log_three_gt_d9.le (Nat.cast_nonneg (α := ℝ) d)]
  · have h : (3^d + (3^d)^2) * m * 100 ≤ N := by
      have hs : 3^d ≤ (3^d)^2 := Nat.le_self_pow (by decide) _
      calc
        _ ≤ (2 * (3^d)^2) * 500 * 100 := by gcongr; omega
        _ ≤ (3^d)^2 * 3^11 := by omega
        _ = 3^(d*2+11) := by rw [pow_add, pow_mul]
        _ ≤ 3^(m-1) := Nat.pow_le_pow_right (by decide) (by dsimp [d]; omega)
        _ ≤ N := n
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<100)]
    exact_mod_cast h

lemma progression_estimate {m N q : ℕ} {D : ℝ} (r : ℕ) (hq : 1 ≤ q)
    (hd : D * ((q.totient:ℝ)/q) = 2) (lo : 150 ≤ m) (hi : m ≤ 500)
    (n : 3^(m-1) ≤ N) : (pcAP r q N : ℝ) * m ≤ (D+0.01)*N := by
  obtain ⟨z,hz,hl,he⟩ := sieve_level lo hi n
  have ht := Nat.totient_pos.mpr (show 0 < q by omega)
  have hp : 0 < log z := log_pos (by exact_mod_cast (by omega : 1 < z))
  have cost : (N:ℝ) / ((q.totient:ℝ)/q * log z) * m ≤ D*N := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [show D*N*((q.totient:ℝ)/q * log z) = D*((q.totient:ℝ)/q)*N*log z by ring,hd]
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) N)]
  linarith only [he,cost,mul_le_mul_of_nonneg_right (pcAP_bound r q N z hq hz)
    (Nat.cast_nonneg (α := ℝ) m)]

