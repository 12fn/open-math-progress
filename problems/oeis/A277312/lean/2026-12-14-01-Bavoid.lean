import Btotal
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma small_bounded {R : ℕ} (_hr : High R) :
    smallMods R ⊆ Nat.primesLE (sizeR R) := by
  have hrv : R ≤ levelR R := by
    have h0 := Nat.lt_two_pow_self (n := 4*(R+1))
    have h1 := Nat.lt_two_pow_self (n := 2^(4*(R+1)))
    unfold levelR; omega
  have hX : levelR R ≤ sizeR R := Nat.le_self_pow (by unfold exponentR; omega) _
  intro l hl
  obtain ⟨hp,hs,_⟩ := small_mem.mp hl
  exact Nat.mem_primesLE.mpr ⟨hs.trans ((Nat.sqrt_le_self R).trans (hrv.trans hX)),hp⟩

noncomputable def omits (S : Finset ℕ) (R Y i : ℕ) :=
  (fullPool R Y i).filter fun m => Disjoint m.primeFactors S

lemma budget_omits {R Y i : ℕ} (hr : Ready R) (hi : i ∈ Icc 1 R) (hy : Y ≤ sizeR R)
    {S : Finset ℕ} (hS : S ⊆ Nat.primesLE (sizeR R)) (hd : Disjoint S (smallMods R)) :
    Budget R i (Real.exp (expCost - mass S)) (omits S R Y i) := by
  classical
  let U := S ∪ smallMods R
  have hs : mass S + mass (smallMods R) ≤ primeMass (· ∈ U) R := by
    have he : mass S + mass (smallMods R) = mass U := (sum_union hd).symm
    rw [he]
    exact mass_le_primeMass (union_subset hS (small_bounded hr.toHigh)) fun _ h => h
  have hx : 2 ≤ sizeR R :=
    (level_ge R).trans (Nat.le_self_pow (by unfold exponentR; omega) _)
  have hh : mass (omits S R Y i) ≤ factorSave R i U * Real.log (sizeR R) := by
    unfold mass
    simp only [one_div]
    apply rank_mass_co (capAt_ge hi) hx hr.large
    intro m hm
    obtain ⟨hm,hdis⟩ := mem_filter.mp hm
    obtain ⟨h,hsq,hd',hz,he,_⟩ := mem_filter.mp (mem_filter.mp hm).1
    exact ⟨hsq,((mem_Icc.mp h).2.trans (Nat.div_le_self ..)).trans hy,
      disjoint_union_right.mpr ⟨hdis,hd'⟩,hz,he⟩
  refine (mul_le_mul_of_nonneg_left hh (Real.exp_pos (mass (smallMods R))).le).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (log_nat_nonneg _)
  unfold factorSave expCost
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [hs,Nat.cast_nonneg (α:=ℝ) i]

noncomputable def avoidK (S : Finset ℕ) (R Y : ℕ) := selected R Y (omits S R Y)

lemma avoidK_mem {R Y p k : ℕ} (hr : High R) (hs : scale p = R)
    (hpr : p.Prime) (hp : 2*p ≤ Y) (hy : Y ≤ sizeR R)
    (hk : k < p^2) (he : k - carmichael k = p)
    {S : Finset ℕ} (hd : Disjoint k.primeFactors S) :
    k ∈ avoidK S R Y := by
  by_cases h : k ∈ skipK R Y
  · exact mem_union_left _ h
  obtain ⟨i,hi,m,hm,q,_,heq,_,hrow⟩ := pool_mem hr hs hpr hp hy hk he h
  have hmk : m ∣ k := heq.symm ▸ dvd_mul_right ..
  have hdis := hd.mono_left (Nat.primeFactors_mono hmk (by rintro rfl; have := hpr.pos; simp at he; omega))
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr
    ⟨m,mem_filter.mpr ⟨hm,hdis⟩,hrow⟩⟩)

noncomputable def countCost := 2 * cellCost * Real.exp expCost

lemma countCost_pos : 0 < countCost := by
  have := cellCost_pos
  unfold countCost
  positivity

theorem avoidK_count {R Y : ℕ} (hr : Ready R) (hY : sizeR (R-1) ≤ Y) (hy : Y ≤ sizeR R)
    {S : Finset ℕ} (hS : S ⊆ Nat.primesLE (sizeR R)) (hd : Disjoint S (smallMods R)) :
    Real.log (sizeR R) * ((avoidK S R Y).card:ℝ) ≤
      (countCost * Real.exp (-mass S) + 1/(R:ℝ)^2) * Y := by
  have hb := budget_total hr hY hy (Real.exp_pos (expCost - mass S)).le
    (A:=omits S R Y) (fun i hi => ⟨filter_subset _ _,budget_omits hr hi hy hS hd⟩)
  rw [sub_eq_add_neg,Real.exp_add,← mul_assoc] at hb
  exact hb

#print axioms avoidK_count
#print axioms avoidK_mem
