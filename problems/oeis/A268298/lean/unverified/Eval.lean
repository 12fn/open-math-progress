import SemiWindow
open Finset OMA.S_oeis_a268298
namespace A268298

def exactF (d e : ℕ) : ℤ := if d < e-1 then 0 else
  (-1)^(e-1)*(fastC d (e-1) : ℤ)

lemma exactF_eq (x y : ℕ) : exactF x y = F x y := by
  rw [F,choose_short,shortC,exactF]
  split <;> simp

def summand (n d : ℕ) : ℤ :=
  if n%d = 0 then exactF (3*(n/d)) d - exactF (n/d) (3*d) else 0

def coefficient (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => coefficient n i + summand n (i+1)

lemma coefficient_formula (n b : ℕ) :
    coefficient n b = ∑ d ∈ Icc 1 b, summand n d := by
  induction b with
  | zero => simp [coefficient]
  | succ b ih =>
    rw [coefficient,ih,sum_Icc_succ_top (by omega : 1 ≤ b+1)]

lemma summand_cut {n d b : ℕ} (hn : 0 < n) (h : 3*n ≤ b^2) (hb : b < d) : summand n d = 0 := by
  have h1 : 3*(n/d) < d-1 := by
    by_contra! hh
    have hd : b ≤ 3*(n/d) := by omega
    have h2 := Nat.mul_div_le n d
    have hb0 : 0 < b := by
      by_contra! h0
      rw [show b=0 by omega] at h;omega
    nlinarith [Nat.mul_le_mul_left d hd]
  have h2 : n/d < 3*d-1 := by omega
  unfold summand exactF
  simp [h1,h2]

theorem coefficient_eq {n b : ℕ} (hn : 0 < n) (h : 3*n ≤ b^2) : a n = coefficient n b := by
  rw [divisor_sum hn]
  unfold B
  rw [sum_sub_distrib,
    Nat.sum_divisorsAntidiagonal' (fun x y => F (3*x) y),
    Nat.sum_divisorsAntidiagonal (fun x y => F y (3*x)), ← sum_sub_distrib]
  have he : n.divisors = (Icc 1 (max n b)).filter (fun d => n%d=0) := by
    ext d
    rw [Nat.mem_divisors,mem_filter,mem_Icc,Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro hh
      have hd := Nat.dvd_of_mod_eq_zero hh.1
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn,(Nat.le_of_dvd hn hd).trans (le_max_left _ _)⟩,hh.1⟩
    · exact fun hh => ⟨hh.2,hn.ne'⟩
  rw [he,sum_filter,coefficient_formula]
  simp_rw [summand,exactF_eq]
  symm
  apply sum_subset (Icc_subset_Icc_right (le_max_right n b))
  intro d hd hd'
  have hh : b < d := by rw [mem_Icc] at hd hd';omega
  simpa only [summand,exactF_eq] using summand_cut hn h hh
