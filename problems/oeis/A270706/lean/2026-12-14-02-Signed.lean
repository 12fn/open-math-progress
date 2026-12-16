import Central
namespace A270706
namespace Curve
open Finset
noncomputable section

def tailSum (n X T : ℕ) : ℝ := ∑ x ∈ center X, (wings n T x:ℝ)

theorem plain_decomposition {n X T : ℕ} (hn : 3*X^4 ≤ n) (ht : T < X^2) :
    (plainSum n X:ℝ) =
      2 * (shortSum n T X (start 1 X) + shortSum n T X (start (-1) X)) + tailSum n X T := by
  have hp (x : ℤ) (hx : x ∈ center X) := (mem_filter.mp (center_active hn hx)).2.2
  rw [short_eq (fun x hx => hp x (mem_union_left _ hx)),
    short_eq (fun x hx => hp x (mem_union_right _ hx)),←sum_union (sides_disjoint X),
    plainSum,tailSum,center,mul_sum,←sum_add_distrib,Int.cast_sum]
  apply sum_congr rfl
  intro x hx
  rw [wings_eq (hp x hx) (center_cut hn ht hx)]
  push_cast
  rfl

def sumRoots (n T : ℕ) : ℝ := ∑ q ∈ Icc 1 T, ((rootsAt n q).card:ℝ)

lemma direct_error (n T X : ℕ) (A : ℤ) :
    |shortSum n T X A - X*shortAvg n T| ≤ sumRoots n T := by
  rw [shortAvg,shortSum,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro d hd
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  rw [show (chi d:ℝ) * incidences n d X A - X*(chi d * ((rootsAt n d).card:ℝ)/d) =
      (chi d:ℝ)*(incidences n d X A - ((rootsAt n d).card:ℝ)*(X/d:ℝ)) by ring,abs_mul]
  exact (mul_le_mul (chi_abs d) (incidences_error hd0 n X A) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

lemma signed_error {n X T : ℕ} (hn : 3*X^4 ≤ n) (ht : T < X^2) :
    |4*X*shortAvg n T + tailSum n X T - plainSum n X| ≤ 4*sumRoots n T := by
  rw [plain_decomposition hn ht,abs_le]
  have h1 := abs_le.mp (direct_error n T X (start 1 X))
  have h2 := abs_le.mp (direct_error n T X (start (-1) X))
  constructor <;> linarith

theorem signed_failure {n X T L : ℕ} (hn : 3*X^4 ≤ n) (ht : T < X^2)
    (hl : 10*L^6 ≤ X) (hL : 0 < L) (hf : ¬DoubleRep n) :
    |4*X*shortAvg n T + tailSum n X T| ≤
      2+6*((X/L:ℕ)+1:ℝ)+4*sumRoots n T := by
  obtain ⟨h1,h2⟩ := plain_bound hn hl hL hf
  have h1' : 0 ≤ (plainSum n X:ℝ) := by exact_mod_cast h1
  have h2' : (plainSum n X:ℝ) ≤ 2+6*((X/L:ℕ)+1:ℝ) := by
    have hh := (Int.cast_le (R := ℝ)).mpr h2
    push_cast at hh
    exact hh
  have he := abs_le.mp (signed_error hn ht)
  rw [abs_le]
  constructor <;> linarith

theorem uniform_failure {n X T L : ℕ} (hn : 3*X^4 ≤ n) (ht : T < X^2)
    (hT : 2 ≤ T) (hl : 10*L^6 ≤ X) (hL : 0 < L) (hf : ¬DoubleRep n) :
    |4*X*shortAvg n T + tailSum n X T| ≤
      2+6*((X/L:ℕ)+1:ℝ)+4*T*penalty T := by
  have hh : sumRoots n T ≤ T*penalty T := root_sum hT le_rfl n
  linarith [signed_failure hn ht hl hL hf]

end
end Curve
end A270706
