import Abound
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def lev (R i : ℕ) := levelR R ^ (R/i)
def capAt (R i : ℕ) := if i = 1 then sizeR R else lev R (i-1) ^ 1000

lemma lev_bounds {R i : ℕ} (hi : i ∈ Icc 1 R) :
    levelR R ≤ lev R i ∧ lev R i ≤ levelR R ^ R := by
  obtain ⟨hi,hir⟩ := mem_Icc.mp hi
  have h : 1 ≤ R/i := (Nat.le_div_iff_mul_le hi).mpr (by simpa)
  exact ⟨Nat.le_self_pow (by omega) _,
    Nat.pow_le_pow_right (by have := level_ge R; omega) (Nat.div_le_self ..)⟩

lemma lev_lt {R i p : ℕ} (hi : i ∈ Icc 1 R) (hs : scale p = R) : lev R i < p := by
  obtain ⟨hi',hir⟩ := mem_Icc.mp hi
  have hr : 1 ≤ R := hi'.trans hir
  have hx : 2 * lev R i ≤ sizeR (R-1) := by
    refine (Nat.mul_le_mul (level_ge R) (lev_bounds hi).2).trans ?_
    rw [← pow_succ',level_prev hr,← pow_mul,sizeR]
    exact Nat.pow_le_pow_right (by have := level_ge (R-1); omega) (by unfold exponentR; omega)
  have := scale_lt hs hr
  omega

lemma log_lev {R i : ℕ} (hi : i ∈ Icc 1 R) :
    Real.log (sizeR R) ≤ (4000*i:ℝ) * Real.log (lev R i) := by
  have hV := Real.log_pos (by exact_mod_cast level_ge R : (1:ℝ) < levelR R)
  obtain ⟨hi,hir⟩ := mem_Icc.mp hi
  have h : 1 ≤ R/i := (Nat.le_div_iff_mul_le hi).mpr (by simpa)
  have hn : exponentR R ≤ 4000*i*(R/i) := by
    have h0 := Nat.mod_lt R hi
    have h1 := Nat.mod_add_div R i
    unfold exponentR
    nlinarith [Nat.le_mul_of_pos_right i h]
  rw [(log_sizes R).2,lev,Nat.cast_pow,Real.log_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hV.le

lemma capAt_ge {R i : ℕ} (hi : i ∈ Icc 1 R) : 2 ≤ capAt R i := by
  unfold capAt
  split
  · exact (level_ge R).trans (Nat.le_self_pow (by unfold exponentR; omega) _)
  · obtain ⟨hi,hir⟩ := mem_Icc.mp hi
    exact (level_ge R).trans ((lev_bounds (mem_Icc.mpr (show 1 ≤ i-1 ∧ i-1 ≤ R by omega))).1.trans
      (Nat.le_self_pow (by decide) _))

lemma log_capAt {R i : ℕ} (hi : i ∈ Icc 1 R) (hi1 : i ≠ 1) :
    ((i:ℝ)-1) * Real.log (capAt R i) ≤
      (R:ℝ)*Real.log ((levelR R ^ 1000:ℕ):ℝ) := by
  obtain ⟨hi,hir⟩ := mem_Icc.mp hi
  rw [capAt,if_neg hi1,lev,← pow_mul,mul_comm (R/(i-1)),pow_mul,Nat.cast_pow,Real.log_pow,
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (log_nat_nonneg _)
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub hi]
  exact_mod_cast Nat.mul_div_le R (i-1)

lemma coSize {R p m q i : ℕ} (hi : i ∈ Icc 1 R) (hs : scale p = R) (hp : 0 < p)
    (hm : 0 < m) (hpk : p < m*q) (hq : q ≤ capAt R i) :
    4*(i:ℝ)-260 ≤ (128 / Real.log (capAt R i)) * Real.log m := by
  have hZ := capAt_ge hi
  have hl := Real.log_pos (by exact_mod_cast hZ : (1:ℝ) < capAt R i)
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  by_cases hi1 : i = 1
  · subst i
    push_cast
    linarith [log_nat_nonneg m]
  have h1 := log_capAt hi hi1
  obtain ⟨hi,hR⟩ := mem_Icc.mp hi
  have h2 := block_log (hi.trans hR) (scale_lt hs (hi.trans hR)).le
  have hu : 2*p ≤ m*(capAt R i)^2 :=
    (Nat.mul_le_mul_left 2 (hpk.le.trans (Nat.mul_le_mul_left _ hq))).trans
      ((Nat.mul_le_mul_right _ hZ).trans (le_of_eq (by ring)))
  have hh := Real.log_le_log (by positivity : 0 < ((2*p:ℕ):ℝ))
    (by exact_mod_cast hu : ((2*p:ℕ):ℝ) ≤ (m:ℝ)*(capAt R i:ℝ)^2)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [h1,h2,hh,hl,log_nat_nonneg m]

lemma choose_lev {R k : ℕ} (hr : 1 ≤ R) (hk : k ≤ sizeR R)
    (hq : ∃ q ∈ k.primeFactors, levelR R ^ 1000 < q) :
    ∃ i ∈ Icc 1 R, (∃ q ∈ k.primeFactors, lev R i ^ 1000 < q) ∧
      k.primeFactors ⊆ Nat.primesLE (capAt R i) := by
  let s := (Icc 1 R).filter fun i => ∃ q ∈ k.primeFactors, lev R i ^ 1000 < q
  have hne : s.Nonempty := ⟨R,mem_filter.mpr ⟨mem_Icc.mpr ⟨hr,le_rfl⟩,by
    simpa only [lev,Nat.div_self hr,pow_one] using hq⟩⟩
  let i := s.min' hne
  obtain ⟨hi,h⟩ := mem_filter.mp (min'_mem s hne)
  refine ⟨i,hi,h,?_⟩
  intro r hmem
  refine Nat.mem_primesLE.mpr ⟨?_,Nat.prime_of_mem_primeFactors hmem⟩
  unfold capAt
  split
  · exact (Nat.le_of_mem_primeFactors hmem).trans hk
  · have hii : 1 ≤ i ∧ i ≤ R := mem_Icc.mp hi
    by_contra! he
    have : i ≤ i-1 := min'_le s _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,r,hmem,he⟩)
    omega

#print axioms coSize
#print axioms choose_lev
