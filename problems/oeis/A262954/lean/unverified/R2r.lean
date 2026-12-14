import R2q
open OMA.S_oeis_a262954
namespace A262954

namespace Mesh
open Finset
noncomputable section

def tax (k : ℕ) := (k^k)^(2^k)

theorem tau_local {p k : ℕ} (hp : 2 ≤ p) (hk : 0 < k) (a : ℕ) :
    (a+1)^k ≤ (if p < 2^k then k^k else 1)*p^a := by
  split
  · have hh : a+1 ≤ k*2^(a/k) := by
      have h := Nat.lt_mul_div_succ a hk
      exact le_trans h (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)
    apply (Nat.pow_le_pow_left hh k).trans
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hp _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self ..)))
  · rename_i h
    rw [one_mul]
    apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self : a+1 ≤ 2^a) k).trans
    rw [← pow_mul,mul_comm a k,pow_mul]
    exact Nat.pow_le_pow_left (le_of_not_gt h) _

theorem tau_bound {k : ℕ} (hk : 0 < k) (r : ℕ) : r.divisors.card^k ≤ tax k*r := by
  by_cases hr : r=0
  · simp [hr,zero_pow hk.ne']
  rw [Nat.card_divisors hr,← prod_pow]
  apply (prod_le_prod' (s:=r.primeFactors)
    (fun p hp => tau_local (Nat.prime_of_mem_primeFactors hp).two_le hk (r.factorization p))).trans
  rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hr,← prod_filter,prod_const]
  have hs : {p ∈ r.primeFactors | p < 2^k} ⊆ range (2^k) := fun _ h =>
    mem_range.mpr (mem_filter.mp h).2
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity)
    ((card_le_card hs).trans_eq (card_range _)))

theorem har_eq (D : ℕ) : har D = ∑ q ∈ Icc 1 D, 1/(q:ℝ) := by
  induction D with
  | zero => simp [har]
  | succ D ih =>
    rw [har,sum_range_succ,sum_Icc_succ_top (by omega),← ih,Nat.cast_add,Nat.cast_one,har]

def dupl (T : Finset ℕ) (x y : ℕ) :=
  ∑ q ∈ T, ((if 8*x^4 ≡ 8*y^4 [MOD q] then 1 else 0):ℝ)/q

theorem dupl_self {T : Finset ℕ} {D : ℕ} (ht : T ⊆ Icc 1 D) (x : ℕ) :
    dupl T x x ≤ har D := by
  rw [har_eq]
  simp only [dupl,if_pos (Nat.ModEq.refl _)]
  exact sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity)

theorem dupl_off {T : Finset ℕ} {Z : ℕ} (hz : 0 < Z)
    (ht : ∀ q ∈ T, Z ≤ q) {x y : ℕ} (hxy : x ≠ y) :
    dupl T x y ≤ ((Int.natAbs ((8:ℤ)*y^4-8*x^4)).divisors.card:ℝ)/Z := by
  let m := Int.natAbs ((8:ℤ)*y^4-8*x^4)
  have h₀ : m ≠ 0 := by
    have h : 8*y^4 ≠ 8*x^4 := by
      exact fun he => hxy ((Nat.pow_left_inj (by decide : 4 ≠ 0)).mp
        (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) he.symm))
    unfold m
    exact Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast h))
  let S := {q ∈ T | 8*x^4 ≡ 8*y^4 [MOD q]}
  have hs : S ⊆ m.divisors := by
    intro q hq
    have h := (mem_filter.mp hq).2.dvd
    exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (by push_cast at h; exact h),h₀⟩
  have he : dupl T x y = ∑ q ∈ S, 1/(q:ℝ) := by
    rw [dupl,show S = _ from rfl,sum_filter]
    apply sum_congr rfl
    intro q _
    split <;> simp
  rw [he]
  apply le_trans (b := ∑ _q ∈ S, 1/(Z:ℝ))
  · exact sum_le_sum fun q hq => one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast ht q (mem_filter.mp hq).1)
  rw [sum_const,nsmul_eq_mul,mul_one_div]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)


theorem meet_sum {T : Finset ℕ} {D Z V H : ℕ} (ht : T ⊆ Icc 1 D) (hz : 0 < Z)
    (hT : ∀ q ∈ T, Z ≤ q) (hv : ∀ r ≤ 8*H^4, (Nat.divisors r).card ≤ V) :
    (∑ q ∈ T, meet H q / q) ≤ H*har D + (H:ℝ)^2*(V/(Z:ℝ)) := by
  have he : (∑ q ∈ T, meet H q / q) = ∑ x ∈ range H, ∑ y ∈ range H, dupl T x y := by
    simp_rw [meet,sum_div]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    rfl
  rw [he]
  apply le_trans (b := ∑ x ∈ range H, ∑ y ∈ range H,
    ((if x=y then har D else 0) + V/(Z:ℝ)))
  · refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
    split
    · rename_i hxy
      subst y
      exact (dupl_self ht x).trans (le_add_of_nonneg_right (by positivity))
    · rename_i hxy
      rw [zero_add]
      have h₁ := Nat.pow_le_pow_left (mem_range.mp hx).le 4
      have h₂ := Nat.pow_le_pow_left (mem_range.mp hy).le 4
      have hh : Int.natAbs ((8:ℤ)*y^4-8*x^4) ≤ 8*H^4 := by
        have h₃ : (x:ℤ)^4 ≤ (H:ℤ)^4 := by exact_mod_cast h₁
        have h₄ : (y:ℤ)^4 ≤ (H:ℤ)^4 := by exact_mod_cast h₂
        have h₅ : (0:ℤ) ≤ (x:ℤ)^4 := by positivity
        have h₆ : (0:ℤ) ≤ (y:ℤ)^4 := by positivity
        have h₇ : |(8:ℤ)*y^4-8*x^4| ≤ 8*(H:ℤ)^4 := abs_le.mpr (by constructor <;> linarith)
        rw [← Int.natCast_natAbs] at h₇
        exact_mod_cast h₇
      exact (dupl_off hz hT hxy).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hv _ hh)) (by positivity))
  · simp_rw [sum_add_distrib,sum_ite_eq]
    simp [sum_const,card_range,nsmul_eq_mul]
    rw [sum_congr rfl (fun _ hx => if_pos (mem_range.mp hx)),sum_const,card_range,nsmul_eq_mul]
    ring_nf
    exact le_rfl

theorem meet_tax {T : Finset ℕ} {D Z V H k : ℕ} (ht : T ⊆ Icc 1 D) (hz : 0 < Z)
    (hT : ∀ q ∈ T, Z ≤ q) (hk : 0 < k) (hv : tax k*(8*H^4) ≤ V^k) :
    (∑ q ∈ T, meet H q / q) ≤ H*har D + (H:ℝ)^2*(V/(Z:ℝ)) := by
  apply meet_sum ht hz hT
  intro r hr
  by_contra! h
  exact (Nat.pow_lt_pow_left h hk.ne').not_ge
    ((tau_bound hk _).trans ((Nat.mul_le_mul_left _ hr).trans hv))

end
end Mesh
end A262954
