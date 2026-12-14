import Brare
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Filter Real ArithmeticFunction

noncomputable def fee (A : Finset ℕ) :=
  ∏ p ∈ A, (primeEulerFactor p)⁻¹

lemma fee_pos {A : Finset ℕ} (ha : ∀ p ∈ A, Nat.Prime p) : 0 < fee A :=
  prod_pos fun p hp => inv_pos.mpr (primeEulerFactor_bounds (ha p hp)).1

lemma fee_mono {A B : Finset ℕ} (h : A ⊆ B) (hb : ∀ p ∈ B, Nat.Prime p) :
    fee A ≤ fee B := by
  apply prod_le_prod_of_subset_of_one_le h
  · exact fun p hp => (inv_pos.mpr (primeEulerFactor_bounds (hb p (h hp))).1).le
  intro p hp _
  obtain ⟨h1,h2⟩ := primeEulerFactor_bounds (hb p hp)
  exact (one_le_inv₀ h1).mpr h2

lemma fee_upper {A : Finset ℕ} (ha : ∀ p ∈ A, Nat.Prime p) :
    fee A ≤ Real.exp (2 + mass A) := by
  let f := fun p : ℕ => 2 * (1/((p:ℝ)*p)) + 1/(p:ℝ)
  have hs : A ⊆ Icc 2 (A.sup id) :=
    fun p hp => mem_Icc.mpr ⟨(ha p hp).two_le,le_sup (f:=id) hp⟩
  have hu := (sum_le_sum_of_subset_of_nonneg hs (f:=fun x : ℕ => 1/((x:ℝ)*x))
    (fun _ _ _ => by positivity)).trans (sum_inv_sq_Icc_le (by decide : 2 ≤ 2))
  norm_num only [Nat.cast_ofNat,show (2:ℝ)-1 = 1 by norm_num,div_one] at hu
  calc
    _ ≤ ∏ p ∈ A, Real.exp (f p) := by
      apply prod_le_prod (fun p hp => (inv_pos.mpr (primeEulerFactor_bounds (ha p hp)).1).le)
      intro p hp
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast (ha p hp).two_le
      have h1 : 0 < (p:ℝ) - 1 := by linarith
      have h0 : (0:ℝ) < p := by linarith
      apply le_trans _ (Real.add_one_le_exp _)
      unfold primeEulerFactor f
      rw [show (1 - (p:ℝ)⁻¹) = ((p:ℝ)-1)/p by field_simp,inv_div]
      field_simp
      linarith
    _ ≤ _ := by
      rw [← Real.exp_sum,Real.exp_le_exp]
      unfold f mass
      rw [sum_add_distrib,← mul_sum]
      linarith only [hu]

lemma small_prime (R : ℕ) : ∀ p ∈ smallMods R, Nat.Prime p :=
  fun _ hp => (small_mem.mp hp).1

lemma small_lower {R : ℕ} (hr : 2 ≤ R.sqrt) :
    Real.log R.sqrt ≤ 2 * fee (smallMods R) := by
  classical
  let A := smallMods R
  let P := Nat.primesLE R.sqrt
  have hP : ∀ p ∈ P, Nat.Prime p := fun p hp => (Nat.mem_primesLE.mp hp).2
  have hsub : A ⊆ P := filter_subset _ _
  obtain ⟨e,he⟩ := single_exception (by exact_mod_cast hr : (2:ℝ) ≤ R.sqrt)
  have h : P \ A ⊆ {e} := by
    intro p hp
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hm
    exact mem_singleton.mpr (by
      by_contra hne
      exact hn (small_mem.mpr ⟨hpr,hle,he p hpr (by exact_mod_cast hle) hne⟩))
  have hd : fee (P \ A) ≤ 2 := by
    by_cases hb : (P \ A).Nonempty
    · obtain ⟨p,hp⟩ := hb
      have heq : P \ A = {p} := by
        have he' := mem_singleton.mp (h hp)
        exact Subset.antisymm (by simpa [he'] using h) (singleton_subset_iff.mpr hp)
      rw [heq,fee,prod_singleton,primeEulerFactor]
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hP p (Finset.mem_sdiff.mp hp).1).two_le
      have h3 := inv_anti₀ (by norm_num : (0:ℝ)<2) h2
      apply (inv_le_iff_one_le_mul₀ (by linarith : (0:ℝ) < 1-(p:ℝ)⁻¹)).mpr
      linarith
    rw [not_nonempty_iff_eq_empty.mp hb,fee,prod_empty]
    norm_num
  have hx : fee (P \ A) * fee A = fee P := prod_sdiff hsub
  exact (primeEulerProduct_ge _).trans (hx.ge.trans
    (mul_le_mul_of_nonneg_right hd (fee_pos (small_prime R)).le))

noncomputable def feeCost := (16160:ℝ) * Real.exp 24

lemma High.fee {R : ℕ} (h : High R) : sharpW R ≤ feeCost * fee (smallMods R) := by
  have hr : 2 ≤ R.sqrt := Nat.le_sqrt.mpr h.hr
  apply (sharpW_upper (by have := h.hr; omega) h.hl).trans
  unfold feeCost
  nlinarith only [mul_le_mul_of_nonneg_left (log_sqrt hr) (Real.exp_pos 24).le,
    mul_le_mul_of_nonneg_left (small_lower hr) (Real.exp_pos 24).le]

#print axioms High.fee
#print axioms fee_upper
