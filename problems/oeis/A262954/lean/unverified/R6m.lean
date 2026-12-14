import R6l
open OMA.S_oeis_a262954
namespace A262954
namespace Loss
open Finset Local Sift Moment DivSum
open Repeat (support split_root bad_sum multiple_sum tail_clear6)
open Shield (completed)
open scoped Classical
noncomputable section
variable {J K N H b T w : ℕ}

def ample (J K : ℕ) := ∀ d ≤ K^((4*J+74+1+1)*(J+19)), (Nat.divisors d).card ≤ K

def listS (J K n : ℕ) :=
  (Icc 1 K).biUnion fun v => (((8*n+1)*v)^(J+19)).divisors

theorem list_size {K n : ℕ} (hk : 10 ≤ K) (hx : ample J K) (hn : n < K^(4*J+74)) :
    (listS J K n).card ≤ K^2 := by
  apply card_biUnion_le.trans
  apply le_trans (b:=∑ _v ∈ Icc 1 K, K)
  · apply sum_le_sum
    intro v hv
    have hp : 0 < K := by omega
    have hh : 8*n+1 ≤ K^(4*J+74+1) := by
      rw [pow_succ]
      exact (show 8*n+1 ≤ K^(4*J+74)*10 by omega).trans (Nat.mul_le_mul_left _ hk)
    apply hx
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul hh (mem_Icc.mp hv).2) (J+19)).trans
    rw [← pow_succ,← pow_mul]
  · simp [sq]

theorem list_pos {K n s : ℕ} (hs : s ∈ listS J K n) : 0 < s := by
  obtain ⟨v,_,h⟩ := mem_biUnion.mp hs
  exact Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp h).1
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h).2)

theorem list_contains {K n s : ℕ} (hs : 0 < s) (hv : s ≤ K^(J+19))
    (h : ∀ p : ℕ, p.Prime → p ∣ s → p ∣ 8*n+1) : s ∈ listS J K n := by
  obtain ⟨v,hv',he,hd⟩ := support hs (by omega : 0 < (J+19)) h
  have hv₁ : v ≤ K := le_of_not_gt fun h => (Nat.pow_lt_pow_left h
    (by omega : (J+19) ≠ 0)).not_ge (he.trans hv)
  exact mem_biUnion.mpr ⟨v,mem_Icc.mpr ⟨hv',hv₁⟩,Nat.mem_divisors.mpr ⟨hd,by positivity⟩⟩


def budget (J K n q : ℕ) := K^60 + ∑ s ∈ listS J K n, if s ∣ q then s else 0

theorem root_charge {q e K : ℕ} (_hk : 0 < K) (hq : q ≤ K^(J+19))
    (ho : q%2=1) (he : e ∈ q.divisors) (n : ℕ) :
    K^12 * (blocked n e).card ≤ budget J K n q * q.divisors.card^2 := by
  obtain ⟨hd,hq'⟩ := Nat.mem_divisors.mp he
  obtain ⟨s,hs,h₁,h₂⟩ := split_root (odd_dvd ho hd) n
  have hd' := (Nat.mem_divisors.mp hs).1.trans hd
  have hp := Nat.pos_of_dvd_of_pos hd' (Nat.pos_of_ne_zero hq')
  obtain ⟨hv,hw⟩ := height_spec hp
  have ha : K^12*s ≤ height s * budget J K n q := by
    by_cases hl : s ≤ K^48
    · apply (Nat.mul_le_mul_left _ hl).trans
      rw [← pow_add]
      exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ hv)
    have hh : K^12 ≤ height s := by
      by_contra! hh
      have h₀ := Nat.pow_lt_pow_left hh (by decide : 4 ≠ 0)
      rw [← pow_mul] at h₀
      exact hl ((Nat.le_of_dvd (pow_pos hv 4) hw).trans h₀.le)
    have hm := list_contains hp ((Nat.le_of_dvd (Nat.pos_of_ne_zero hq') hd').trans hq) h₁
    apply Nat.mul_le_mul hh
    apply le_trans _ (Nat.le_add_left _ _)
    have h₀ := single_le_sum (f:=fun a : ℕ => if a ∣ q then a else 0)
      (fun _ _ => Nat.zero_le _) hm
    rwa [if_pos hd'] at h₀
  have ht := Nat.pow_le_pow_left (card_le_card (Nat.divisors_subset_of_dvd hq' hd)) 2
  apply Nat.le_of_mul_le_mul_left _ hv
  calc
    _ = K^12*(height s * (blocked n e).card) := by ring
    _ ≤ K^12*(e.divisors.card^2*s) := Nat.mul_le_mul_left _ h₂
    _ = (K^12*s)*e.divisors.card^2 := by ring
    _ ≤ (height s * budget J K n q)*q.divisors.card^2 := Nat.mul_le_mul ha ht
    _ = _ := by ring

theorem term_charge {q H e K : ℕ} (hk : 0 < K) (hq : q ≤ K^(J+19))
    (ho : q%2=1) (hH : q ≤ H) (he : e ∈ q.divisors) (n : ℕ) :
    K^12 * (e*(rootsOn (range H) n e).card) ≤ budget J K n q * (2*H*q.divisors.card^2) := by
  obtain ⟨hd,hq'⟩ := Nat.mem_divisors.mp he
  have hp := Nat.pos_of_ne_zero hq'
  have h₁ := class_total (Nat.pos_of_dvd_of_pos hd hp) ((Nat.le_of_dvd hp hd).trans hH) n
  apply (Nat.mul_le_mul_left _ h₁).trans
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ (root_charge hk hq ho he n)).trans_eq (by ring)
theorem charged {H q K : ℕ} (hk : 0 < K) (hh : q ≤ K^(J+19)) (hq : 0 < q) (hH : q ≤ H) (n : ℕ) :
    (K:ℝ)^12 * |mass H q n| ≤ budget J K n q*(2*H*((q.divisors.card:ℝ)^3))/q := by
  rw [mass_eq,abs_mul]
  by_cases ho : q%2=1
  swap
  · simp only [Arc.kernelL,Arc.char2,if_neg ho,zero_div,abs_zero,zero_mul,mul_zero]
    positivity
  have hs : (K:ℝ)^12 * ‖traceR (range H) n q‖ ≤
      budget J K n q*(2*H*((q.divisors.card:ℝ)^3)) := by
    rw [trace_eq _ n hq]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity))
    rw [mul_sum]
    apply le_trans (b := ∑ _e ∈ q.divisors, (budget J K n q:ℝ)*(2*H*(q.divisors.card:ℝ)^2))
    · apply sum_le_sum
      intro e he
      have hm : ‖(ArithmeticFunction.moebius (q/e):ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q/e))
      rw [_root_.norm_mul,_root_.norm_mul,Complex.norm_natCast,Complex.norm_natCast]
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm
        (by positivity : (0:ℝ) ≤ e * ((rootsOn (range H) n e).card:ℝ))) (by positivity))
      rw [one_mul]
      exact_mod_cast term_charge hk hh ho hH he n
    · rw [sum_const,nsmul_eq_mul]
      exact le_of_eq (by ring)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul (Mesh.kernel_abs hq)
    (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)) (by positivity))
  rw [mul_left_comm,one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hs (by positivity)
theorem budget_sum {K R n : ℕ} {T : Finset ℕ} (hk : 10 ≤ K) (hx : ample J K)
    (hn : n < K^(4*J+74)) (ht : T ⊆ Icc 1 R) (hb : ∀ q ∈ T, ¬q ≤ K^128*height q)
    (hr : Mesh.har R ≤ (K:ℝ)) :
    ∑ q ∈ T, (budget J K n q:ℝ)/q ≤ 2*(K:ℝ)^3 := by
  have hp : 0 < K := by omega
  simp only [budget,Nat.cast_add,Nat.cast_sum,Nat.cast_pow,Nat.cast_ite,Nat.cast_zero,
    add_div,sum_div,sum_add_distrib]
  rw [sum_comm (s:=T) (t:=listS J K n)]
  have he : (∑ q ∈ T, (K:ℝ)^60/q) ≤ (K:ℝ)^3 := by
    rw [show (∑ q ∈ T, (K:ℝ)^60/q) = (K:ℝ)^60 * ∑ q ∈ T, 1/(q:ℝ) by
      rw [mul_sum]; simp only [mul_one_div]]
    apply le_trans (mul_le_mul_of_nonneg_left (bad_sum hp ht hb) (by positivity))
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 2/(K:ℝ)^64)) (by positivity))
    have hh : 2 ≤ (K:ℝ) := by exact_mod_cast (show 2 ≤ K by omega)
    field_simp
    exact hh.trans (le_self_pow₀ (by linarith) (by decide))
  rw [two_mul]
  apply add_le_add he
  apply le_trans (b:= ∑ _s ∈ listS J K n, (K:ℝ))
  · exact sum_le_sum fun _ h => (multiple_sum ht (list_pos h)).trans hr
  rw [sum_const,nsmul_eq_mul,pow_succ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast list_size hk hx hn) (by positivity)


theorem repeat_bound {K R H n : ℕ} {T : Finset ℕ} (hk : 10 ≤ K) (hx : ample J K)
    (hn : n < K^(4*J+74)) (ht : T ⊆ Icc 1 R) (hb : ∀ q ∈ T, ¬q ≤ K^128*height q)
    (hr : Mesh.har R ≤ (K:ℝ)) (hR : R ≤ H) (hh : H ≤ K^(J+19)) :
    ∑ q ∈ T, |Moment.mass H q n| ≤ (H:ℝ)/K^4 := by
  have hp : 0 < K := by omega
  have hc (q) (h : q ∈ T) :
      (K:ℝ)^12 * |Moment.mass H q n| ≤ (budget J K n q/q : ℝ) * (2*H*(K:ℝ)^3) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (ht h)
    have h₃ := (h₂.trans hR).trans hh
    have h₄ := hx q (h₃.trans (Nat.pow_le_pow_right hp (show J+19 ≤ (4*J+74+1+1)*(J+19) by nlinarith)))
    apply (charged hp h₃ h₁ (h₂.trans hR) n).trans
    rw [div_mul_eq_mul_div]
    gcongr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (K:ℝ)^12)
  rw [mul_sum]
  apply (sum_le_sum hc).trans
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (budget_sum hk hx hn ht hb hr) (by positivity)).trans
  have h₅ : (10:ℝ) ≤ K := by exact_mod_cast hk
  have h₆ : 0 ≤ (H:ℝ) := by positivity
  field_simp
  gcongr; linarith

end
end Loss


end A262954
