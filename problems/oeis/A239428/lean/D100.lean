import D99
namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


open Scale Triple

theorem growth {j B : ℕ} (ha : a n ≤ 1)
    (h : ∀ i < j, 4*F n (i+1) ≤ 9*F n i+B*2^i) :
    (F n j+B*2^j)*4^j ≤ (B+2)*9^j := by
  induction j with
  | zero =>
    have h₀ : F n 0 ≤ 2 := by simpa [F] using ordered_small ha
    simp
    omega
  | succ j ih =>
    have ht := ih fun i hi => h i (by omega)
    have he := Nat.mul_le_mul_right (4^j) (h j (by omega))
    rw [pow_succ 2,pow_succ 4,pow_succ 9]
    linarith only [ht,he]

theorem sharp (hn : 8389969 < n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, 9*F n i+bonus (order n)*2^i < 4*F n (i+1) := by
  have hu : n < 2^(order n+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hl : 2^order n ≤ n := Nat.pow_log_le_self _ (by omega)
  by_contra! h
  have hh := growth (j:=order n+1) ha (fun i hi => h i (by omega))
  have he := (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hh
  rcases lt_or_ge (order n) 200 with hm|hm
  · exact (bonus_mid hn hl hu hm).not_ge he
  · exact (bonus_high hm hl hu).not_ge he

theorem sharp_drop {i : ℕ} (hj : 9*F n i+bonus (order n)*2^i < 4*F n (i+1)) :
    ∃ z ∈ shell n i, 5*(ordered (z+2^i)).card + bonus (order n) < 4*(ordered z).card := by
  have h' : 9*(F n i:ℝ)+bonus (order n)*(2:ℝ)^i < 4*(F n (i+1):ℝ) := by
    exact_mod_cast hj
  obtain ⟨z,hz,h⟩ := Scale.drop (B:=bonus (order n)) (n:=n) (i:=i)
    (by norm_num : (2:ℝ) ≤ 9/4) (by positivity) (by linarith)
  refine ⟨z,hz,?_⟩
  unfold count at h
  have he : 5*((ordered (z+2^i)).card:ℝ)+bonus (order n) < 4*((ordered z).card:ℝ) := by
    linarith only [h]
  exact_mod_cast he

end

end A239428.Explicit
