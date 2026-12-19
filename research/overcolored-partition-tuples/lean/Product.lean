import Gauss
noncomputable section
namespace OC
open PowerSeries Finset

/-- Euler product, coefficientwise. -/
def f : S := mk fun n => coeff n (fac n)

def Agree (n : ℕ) (a b : S) := ∀ i ≤ n, coeff i a = coeff i b

lemma Agree.mul {n : ℕ} {a b c d : S} (hab : Agree n a b) (hcd : Agree n c d) :
    Agree n (a*c) (b*d) := by
  intro i hi
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro p hp
  rw [mem_antidiagonal] at hp
  rw [hab _ (by omega : p.1 ≤ n),hcd _ (by omega : p.2 ≤ n)]

lemma Agree.substE {n : ℕ} {a b : S} (hab : Agree n a b) : Agree n (E a) (E b) := by
  intro i hi
  rw [E,coeff_expand,coeff_expand,hab (i/2) (by omega)]

lemma prod_approx {n m : ℕ} (h : n ≤ m) : Agree n (fac m) f := by
  intro i hi
  rw [f, coeff_mk]
  have hl : i ≤ m := hi.trans h
  clear h
  induction m,hl using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [fsucc, mul_sub, mul_one, map_sub, coeff_mul_X_pow', if_neg (by omega),
      sub_zero, ih]

lemma fconst : constantCoeff f = 1 := by
  rw [← coeff_zero_eq_constantCoeff, ← prod_approx (le_refl 0) 0 (le_refl 0),
    coeff_zero_eq_constantCoeff, cf]

/-- At cutoff 2n each ratio is invisible through degree n, or the square
exponent already exceeds n. -/
lemma Tapprox {n k : ℕ} (hk : k ≤ 2*n) : Agree n (T (2*n) k) (term k) := by
  by_cases small : k ≤ n
  · let d := fac (2*n-k)*fac (2*n+k)
    have h : Agree n (fac (2*n)^2) d := by
      rw [sq]
      have a := prod_approx (show n ≤ 2*n by omega)
      have b := prod_approx (show n ≤ 2*n-k by omega)
      have c := prod_approx (show n ≤ 2*n+k by omega)
      exact fun i hi => (a.mul a i hi).trans (b.mul c i hi).symm
    rw [T, if_pos hk]
    have e := (Agree.mul (a:=term k) (b:=term k) (fun _ _ => rfl) h).mul
      (c:=d⁻¹) (d:=d⁻¹) (fun _ _ => rfl)
    rw [mul_assoc (term k) d, PowerSeries.mul_inv_cancel d (by simp [d,cf]),mul_one] at e
    exact e
  · intro i hi
    have e : ¬ k^2 ≤ i := by nlinarith
    rw [T,if_pos hk,term]
    simp only [mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_neg e,mul_zero,coeff_X_pow,
      if_neg (show i ≠ k^2 by omega)]

lemma pair_sum (m : ℕ) : part chi m = 2 * ∑ k ∈ range (m+1), term k - 1 := by
  induction m with
  | zero => simp [part,box,term,chi]; ring
  | succ m ih =>
    have e : box (m+1) = insert (-(↑(m+1:ℕ):ℤ)) (insert (↑(m+1:ℕ):ℤ) (box m)) := by
      ext i; simp only [box_mem,mem_insert]; omega
    have ne : chi (-(↑(m+1:ℕ):ℤ)) = chi (m+1:ℕ) := by unfold chi; split_ifs <;> first | omega | rfl
    rw [part,e,sum_insert (by simp only [mem_insert,box_mem]; omega),
      sum_insert (by rw [box_mem]; omega), ne,Int.natAbs_neg, Int.natAbs_natCast]
    rw [part] at ih
    rw [ih,sum_range_succ _ (m+1)]
    unfold term; ring

lemma Happrox (n : ℕ) : Agree n (H (2*n)) A := by
  intro i hi
  rw [A,approx chi (show i ≤ 2*n by omega), pair_sum, H,two_mul (α := S),two_mul (α := S),map_sub,map_sub,
    map_add,map_add,map_sum,map_sum]
  have h := sum_congr (s₁:=range (2*n+1)) rfl (fun k hk =>
    Tapprox (n:=n) (k:=k) (by rw [mem_range] at hk; omega) i hi)
  rw [h]

theorem gauss : A * E f = f^2 := by
  ext n
  have h := prod_approx (show n ≤ 2*n by omega)
  rw [← (Happrox n).mul h.substE n le_rfl, finite_gauss, sq, sq, h.mul h n le_rfl]
end OC
