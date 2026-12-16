import OMAReductions.R_oeis_a275345_R1

namespace Granvik
open OMA.S_oeis_a275345
open Polynomial Filter Topology
section
open Matrix
open scoped NNReal ENNReal
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/reductions/oeis-a275345.R1.lean (via LTS Wiki)
private theorem charpoly_split (n : ℕ) :
    (B n).charpoly = (((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))).charpoly *
      (X - C 1) ^ Fintype.card ({i : Fin n // ¬ i.val + 1 ∣ n}) := by
  classical
  let e : {i : Fin n // i.val + 1 ∣ n} ⊕ {i : Fin n // ¬ i.val + 1 ∣ n} ≃ Fin n := Equiv.sumCompl (fun i : Fin n => i.val + 1 ∣ n)
  let R : Matrix ({i : Fin n // ¬ i.val + 1 ∣ n}) ({i : Fin n // ¬ i.val + 1 ∣ n}) ℂ := (B n).submatrix Subtype.val Subtype.val
  have ndlast (i : {i : Fin n // ¬ i.val + 1 ∣ n}) : i.val.val + 1 ≠ n := fun hi => i.property (by rw [hi])
  have zeros (i : {i : Fin n // i.val + 1 ∣ n}) (j : {i : Fin n // ¬ i.val + 1 ∣ n}) : B n i.val j.val = 0 := by
    simp only [B, ndlast j, ↓reduceIte]
    exact if_neg fun h => j.property (dvd_trans h i.property)
  have blocks : reindex e.symm e.symm (B n) =
      fromBlocks (((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))) 0 ((B n).submatrix
        (fun i : {i : Fin n // ¬ i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val)) R := by
    ext i j
    cases i <;> cases j
    · rfl
    · exact zeros _ _
    · rfl
    · rfl
  have upper : Rᵀ.IsUpperTriangular := by
    intro i j h
    change B n j.val i.val = 0
    have hij : j.val.val + 1 < i.val.val + 1 := Nat.succ_lt_succ h
    simp only [B, ndlast i, ↓reduceIte]
    exact if_neg fun hd => (not_le_of_gt hij) (Nat.le_of_dvd (Nat.succ_pos _) hd)
  have diag (i : {i : Fin n // ¬ i.val + 1 ∣ n}) : R i i = 1 := by simp [R, B, ndlast]
  rw [← charpoly_reindex e.symm, blocks, charpoly_fromBlocks_zero₁₂, ← charpoly_transpose R,
    charpoly_of_isUpperTriangular _ upper]
  congr 1
  simpa only [Matrix.transpose_apply, diag, Finset.prod_const, Finset.card_univ]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/reductions/oeis-a275345.R1.lean (via LTS Wiki)
private theorem root_mem_iff (n : ℕ) (z : ℂ) :
    z ∈ (B n).charpoly.roots ↔
      z ∈ (((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))).charpoly.roots ∨ (Fintype.card ({i : Fin n // ¬ i.val + 1 ∣ n}) ≠ 0 ∧ z = 1) := by
  rw [charpoly_split, Polynomial.roots_mul (mul_ne_zero (charpoly_monic _).ne_zero
    (pow_ne_zero _ (X_sub_C_ne_zero _))), Multiset.mem_add, Polynomial.roots_pow, roots_X_sub_C]
  simp [Multiset.mem_nsmul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/reductions/oeis-a275345.R1.lean (via LTS Wiki)
private theorem dr_ge_one_small {n : ℕ} (hn : 0 < n) (hs : n ≤ 2) : 1 ≤ ((((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))).charpoly.roots.toFinset.sup (fun z => ‖z‖₊)) := by
  have hx : n = 1 ∨ n = 2 := by omega
  rcases hx with rfl | rfl
  · let e : Fin 1 ≃ {i : Fin 1 // i.val + 1 ∣ 1} :=
      { toFun := fun i => ⟨i, by fin_cases i; decide⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun i => Subtype.ext rfl }
    have eh : reindex e.symm e.symm (((B 1).submatrix (fun i : {i : Fin 1 // i.val + 1 ∣ 1} => i.val) (fun i : {i : Fin 1 // i.val + 1 ∣ 1} => i.val))) = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [e, B]
    have hz : (1 : ℂ) ∈ (((B 1).submatrix (fun i : {i : Fin 1 // i.val + 1 ∣ 1} => i.val) (fun i : {i : Fin 1 // i.val + 1 ∣ 1} => i.val))).charpoly.roots := by
      rw [← charpoly_reindex e.symm, eh, Matrix.charpoly_one]
      rw [Fintype.card_fin, pow_one, ← Polynomial.C_1, Polynomial.roots_X_sub_C]
      exact Multiset.mem_singleton_self _
    have hsup : ‖(1 : ℂ)‖₊ ≤ ((((B 1).submatrix (fun i : {i : Fin 1 // i.val + 1 ∣ 1} => i.val) (fun i : {i : Fin 1 // i.val + 1 ∣ 1} => i.val))).charpoly.roots.toFinset.sup (fun z => ‖z‖₊)) := Finset.le_sup (Multiset.mem_toFinset.mpr hz)
    simpa only [nnnorm_one] using hsup
  · let e : Fin 2 ≃ {i : Fin 2 // i.val + 1 ∣ 2} :=
      { toFun := fun i => ⟨i, by fin_cases i <;> decide⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun i => Subtype.ext rfl }
    have eh : reindex e.symm e.symm (((B 2).submatrix (fun i : {i : Fin 2 // i.val + 1 ∣ 2} => i.val) (fun i : {i : Fin 2 // i.val + 1 ∣ 2} => i.val))) = !![1, 1; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [e, B]
    let z : ℝ := (1 + Real.sqrt 5) / 2
    have hsqrt : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hpos : 1 ≤ z := by
      have := Real.sqrt_nonneg 5
      nlinarith only [hsqrt, this, show z = (1 + Real.sqrt 5) / 2 by rfl]
    have heq : (z - 1) * z - 1 = 0 := by dsimp [z]; nlinarith only [hsqrt]
    have hz : (z : ℂ) ∈ (((B 2).submatrix (fun i : {i : Fin 2 // i.val + 1 ∣ 2} => i.val) (fun i : {i : Fin 2 // i.val + 1 ∣ 2} => i.val))).charpoly.roots := by
      rw [← charpoly_reindex e.symm, eh, Polynomial.mem_roots (charpoly_monic _).ne_zero,
        Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.det_fin_two]
      change (((z : ℂ) - 1) * ((z : ℂ) - 0) - (0 - 1) * (0 - 1)) = 0
      norm_num
      exact_mod_cast heq
    have hsup : ‖(z : ℂ)‖₊ ≤ ((((B 2).submatrix (fun i : {i : Fin 2 // i.val + 1 ∣ 2} => i.val) (fun i : {i : Fin 2 // i.val + 1 ∣ 2} => i.val))).charpoly.roots.toFinset.sup (fun z => ‖z‖₊)) := Finset.le_sup (Multiset.mem_toFinset.mpr hz)
    exact le_trans (by
      change (1 : ℝ) ≤ ‖(z : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      exact hpos) hsup

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/reductions/oeis-a275345.R1.lean (via LTS Wiki)
private theorem radius_eq_sup (n : ℕ) :
    b n = (((B n).charpoly.roots.toFinset.sup (fun z => ‖z‖₊) : ℝ≥0) : ℝ) := by
  have hs : spectralRadius ℂ (B n) =
      (((B n).charpoly.roots.toFinset.sup (fun z => ‖z‖₊) : ℝ≥0) : ℝ≥0∞) := by
    rw [spectralRadius, ENNReal.coe_finset_sup]
    apply le_antisymm
    · refine iSup_le fun z => iSup_le fun hz => Finset.le_sup (f := fun x : ℂ => (‖x‖₊ : ℝ≥0∞)) ?_
      exact Multiset.mem_toFinset.mpr (Polynomial.mem_roots (B n).charpoly_monic.ne_zero |>.mpr
        (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz))
    · refine Finset.sup_le fun z hz => ?_
      refine le_iSup_of_le z (le_iSup_of_le ?_ le_rfl)
      exact Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
        ((Polynomial.mem_roots (B n).charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hz))
  rw [b, hs]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/reductions/oeis-a275345.R1.lean (via LTS Wiki)
private theorem radius_normalized {n : ℕ} (hn : 0 < n) :
    b n = ((max (((((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))).charpoly.roots.toFinset.sup (fun z => ‖z‖₊))) 1 : ℝ≥0) : ℝ) := by
  rw [radius_eq_sup]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun z hz => ?_
    rcases (root_mem_iff n z).1 (Multiset.mem_toFinset.mp hz) with h | ⟨_, rfl⟩
    · exact (Finset.le_sup (Multiset.mem_toFinset.mpr h) : ‖z‖₊ ≤ ((((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))).charpoly.roots.toFinset.sup (fun z => ‖z‖₊))).trans (le_max_left ..)
    · simpa using (le_max_right (((((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))).charpoly.roots.toFinset.sup (fun z => ‖z‖₊))) (1 : ℝ≥0))
  · apply max_le
    · refine Finset.sup_le fun z hz => ?_
      exact Finset.le_sup (Multiset.mem_toFinset.mpr ((root_mem_iff n z).2
        (Or.inl (Multiset.mem_toFinset.mp hz))))
    · by_cases hsmall : n ≤ 2
      · exact (dr_ge_one_small hn hsmall).trans (Finset.sup_le fun z hz =>
          Finset.le_sup (Multiset.mem_toFinset.mpr ((root_mem_iff n z).2
            (Or.inl (Multiset.mem_toFinset.mp hz)))))
      · have hnd : Fintype.card ({i : Fin n // ¬ i.val + 1 ∣ n}) ≠ 0 := by
          let t : {i : Fin n // ¬ i.val + 1 ∣ n} := ⟨⟨n - 2, by omega⟩, by
            change ¬ (n - 2 + 1) ∣ n
            intro h
            have heq : n - (n - 2 + 1) = 1 := by omega
            have h1 := Nat.dvd_sub h (dvd_refl (n - 2 + 1))
            rw [heq, Nat.dvd_one] at h1
            omega⟩
          exact (Fintype.card_pos_iff.mpr ⟨t⟩).ne'
        have hz := (root_mem_iff n 1).2 (Or.inr ⟨hnd, rfl⟩)
        simpa using (Finset.le_sup (f := fun z : ℂ => ‖z‖₊)
          (Multiset.mem_toFinset.mpr hz))
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private def sigPolyVal (sig : Multiset ℕ) (j : ℕ) : ℕ :=
  (sig.map fun e => (e + j - 1).choose e).prod

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma signature_pos {n e : ℕ} (he : e ∈ signature n) : 1 ≤ e := by
  unfold signature at he
  rcases Multiset.mem_map.mp he with ⟨p, hp, rfl⟩
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    simp at hp
  exact (hpp.dvd_iff_one_le_factorization hn0).mp hpdvd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma signature_one : signature 1 = 0 := by
  simp [signature]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma signature_eq_zero_iff {n : ℕ} (hn : 0 < n) : signature n = 0 ↔ n = 1 := by
  constructor
  · intro h
    have hpf : n.primeFactors = ∅ := by
      unfold signature at h
      have hcard := congrArg Multiset.card h
      simp only [Multiset.card_map, Multiset.card_zero] at hcard
      exact Finset.card_eq_zero.mp hcard
    by_contra hne1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hn.ne'⟩
    rw [hpf] at hmem
    simp at hmem
  · rintro rfl
    exact signature_one

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma signature_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    signature (p ^ a) = {a} := by
  unfold signature
  have ha0 : a ≠ 0 := by omega
  rw [Nat.primeFactors_pow p ha0, hp.primeFactors]
  simp [Nat.Prime.factorization_pow hp]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma signature_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    signature (a * b) = signature a + signature b := by
  unfold signature
  have hdisj : Disjoint a.primeFactors b.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have hpp := Nat.prime_of_mem_primeFactors hpa
    have hd : p ∣ Nat.gcd a b :=
      Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
    rw [hcop.gcd_eq_one] at hd
    exact hpp.not_dvd_one hd
  rw [Nat.primeFactors_mul ha hb, ← Finset.disjUnion_eq_union _ _ hdisj,
    Finset.disjUnion_val, Multiset.map_add]
  congr 1
  · refine Multiset.map_congr rfl fun p hp => ?_
    have hnot : p ∉ b.primeFactors := Finset.disjoint_left.mp hdisj hp
    have hnb : ¬ p ∣ b := fun hd =>
      hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hb⟩)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnb, add_zero]
  · refine Multiset.map_congr rfl fun p hp => ?_
    have hnot : p ∉ a.primeFactors := Finset.disjoint_right.mp hdisj hp
    have hna : ¬ p ∣ a := fun hd =>
      hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, ha⟩)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hna, zero_add]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPolyVal_empty (j : ℕ) : sigPolyVal 0 j = 1 := by
  simp [sigPolyVal]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPolyVal_singleton (e j : ℕ) : sigPolyVal {e} j = (e + j - 1).choose e := by
  simp [sigPolyVal]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPolyVal_add (s₁ s₂ : Multiset ℕ) (j : ℕ) :
    sigPolyVal (s₁ + s₂) j = sigPolyVal s₁ j * sigPolyVal s₂ j := by
  simp [sigPolyVal, Multiset.map_add, Multiset.prod_add]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPolyVal_zero_of_ne_zero {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e)
    (hne : sig ≠ 0) : sigPolyVal sig 0 = 0 := by
  obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero hne
  have he1 : 1 ≤ e := hpos e he
  unfold sigPolyVal
  refine Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨e, he, ?_⟩)
  exact Nat.choose_eq_zero_of_lt (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPolyVal_one (sig : Multiset ℕ) : sigPolyVal sig 1 = 1 := by
  unfold sigPolyVal
  have h : sig.map (fun e => (e + 1 - 1).choose e) = sig.map (fun _ => 1) := by
    refine Multiset.map_congr rfl fun e _ => ?_
    simp
  rw [h, Multiset.map_const', Multiset.prod_replicate, one_pow]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPolyVal_pos {sig : Multiset ℕ} {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ sigPolyVal sig j := by
  induction sig using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    rw [show e ::ₘ s = {e} + s from rfl, sigPolyVal_add, sigPolyVal_singleton]
    have h1 : 1 ≤ (e + j - 1).choose e := Nat.choose_pos (by omega)
    exact Nat.mul_pos h1 ih

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPolyVal_mono {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) :
    Monotone (sigPolyVal sig) := by
  intro j₁ j₂ hj
  induction sig using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    have he1 : 1 ≤ e := hpos e (Multiset.mem_cons_self e s)
    have hs : ∀ x ∈ s, 1 ≤ x := fun x hx => hpos x (Multiset.mem_cons_of_mem hx)
    rw [show e ::ₘ s = {e} + s from rfl, sigPolyVal_add, sigPolyVal_add,
      sigPolyVal_singleton, sigPolyVal_singleton]
    exact Nat.mul_le_mul (Nat.choose_le_choose e (by omega)) (ih hs)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPolyVal_two_ge {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0) :
    2 ≤ sigPolyVal sig 2 := by
  obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem he
  have he1 : 1 ≤ e := hpos e (Multiset.mem_cons_self e s)
  rw [show e ::ₘ s = {e} + s from rfl, sigPolyVal_add, sigPolyVal_singleton]
  have h1 : 2 ≤ (e + 2 - 1).choose e := by
    rw [show e + 2 - 1 = e + 1 by omega, Nat.choose_succ_self_right]
    omega
  have h2 : 1 ≤ sigPolyVal s 2 := sigPolyVal_pos (by omega)
  exact le_trans (by omega : 2 ≤ (e + 2 - 1).choose e * 1) (Nat.mul_le_mul_left _ h2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma choose_le_pow_clean (e j : ℕ) : (e + j - 1).choose e ≤ (j + e) ^ e := by
  have h1 : (e + j - 1).choose e ≤ (e + j - 1) ^ e := by
    have hmul := Nat.descFactorial_eq_factorial_mul_choose (e + j - 1) e
    have hle : (e + j - 1).descFactorial e ≤ (e + j - 1) ^ e := Nat.descFactorial_le_pow _ _
    have hfac : 1 ≤ e.factorial := Nat.factorial_pos e
    nlinarith
  exact le_trans h1 (Nat.pow_le_pow_left (by omega) e)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPolyVal_le_pow (sig : Multiset ℕ) (j : ℕ) :
    sigPolyVal sig j ≤ (j + sig.sum) ^ sig.sum := by
  induction sig using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    rw [show e ::ₘ s = {e} + s from rfl, sigPolyVal_add, sigPolyVal_singleton,
      Multiset.sum_add, Multiset.sum_singleton, pow_add]
    have h1 : (e + j - 1).choose e ≤ (j + (e + s.sum)) ^ e :=
      le_trans (choose_le_pow_clean e j) (Nat.pow_le_pow_left (by omega) e)
    have h2 : sigPolyVal s j ≤ (j + (e + s.sum)) ^ s.sum :=
      le_trans ih (Nat.pow_le_pow_left (by omega) s.sum)
    exact Nat.mul_le_mul h1 h2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sum_choose_hockey (e j : ℕ) :
    ∑ a ∈ Finset.range (e + 1), (a + j - 1).choose a = (e + j).choose e := by
  cases j with
  | zero =>
    rw [Finset.sum_eq_single 0]
    · simp
    · intro a _ ha0
      exact Nat.choose_eq_zero_of_lt (by omega)
    · intro h0
      exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos e)))
  | succ j =>
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : e + 1 + (j + 1) - 1 = e + (j + 1) := by omega
      have h2 : e + 1 + (j + 1) = (e + (j + 1)) + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sum_divisors_sigPolyVal {n : ℕ} (hn : 0 < n) (j : ℕ) :
    ∑ d ∈ n.divisors, sigPolyVal (signature d) j = sigPolyVal (signature n) (j + 1) := by
  suffices h : ∀ k : ℕ, ∀ n : ℕ, 0 < n → n.primeFactors.card = k →
      ∑ d ∈ n.divisors, sigPolyVal (signature d) j = sigPolyVal (signature n) (j + 1) by
    exact h n.primeFactors.card n hn rfl
  intro k
  induction k with
  | zero =>
    intro n hn hk
    have hpf : n.primeFactors = ∅ := Finset.card_eq_zero.mp hk
    have hn1 : n = 1 := (signature_eq_zero_iff hn).mp (by simp [signature, hpf])
    subst hn1
    simp [signature_one, sigPolyVal_empty]
  | succ k ih =>
    intro n hn hk
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < n.primeFactors.card)
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    let e := n.factorization p
    have he1 : 1 ≤ e :=
      (hpp.dvd_iff_one_le_factorization hn.ne').mp (Nat.dvd_of_mem_primeFactors hp)
    let m := n / p ^ e
    have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
    have hmul : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hmul; exact hn.ne' hmul.symm
    have hnot_pm : ¬ p ∣ m := by
      intro hpm
      have hpe1 : p ^ (e + 1) ∣ n := by
        rw [← hmul, pow_succ]
        exact Nat.mul_dvd_mul_left (p ^ e) hpm
      have hle := (hpp.pow_dvd_iff_le_factorization hn.ne').mp hpe1
      dsimp [e] at hle
      omega
    have hcop : Nat.Coprime (p ^ e) m := (hpp.coprime_iff_not_dvd.mpr hnot_pm).pow_left e
    have hm_card : m.primeFactors.card = k := by
      have hpf_eq : n.primeFactors = insert p m.primeFactors := by
        rw [← hmul, Nat.primeFactors_mul (pow_ne_zero e hpp.ne_zero) hm_pos.ne',
          Nat.primeFactors_pow p (by omega), hpp.primeFactors]
        ext x; simp
      have hpnot : p ∉ m.primeFactors := fun hmem =>
        hnot_pm (Nat.dvd_of_mem_primeFactors hmem)
      rw [hpf_eq, Finset.card_insert_of_notMem hpnot] at hk
      omega
    have hdiv_eq :
        n.divisors = ((Finset.range (e + 1)) ×ˢ m.divisors).image (fun x => p ^ x.1 * x.2) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Finset.mem_range]
      constructor
      · rintro ⟨hdn, _⟩
        have hd0 : d ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hdn; exact hn.ne' hdn
        let a := d.factorization p
        have ha_le : a ≤ e := Nat.factorization_le_iff_dvd hd0 hn.ne' |>.mpr hdn p
        let d2 := d / p ^ a
        have hda_mul : p ^ a * d2 = d := Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
        have hd2_dvd : d2 ∣ m := by
          have hcop_d2 : Nat.Coprime d2 (p ^ e) := by
            have hnot : ¬ p ∣ d2 := by
              intro hpd2
              have hpa1 : p ^ (a + 1) ∣ d := by
                rw [← hda_mul, pow_succ]
                exact Nat.mul_dvd_mul_left (p ^ a) hpd2
              have hle := (hpp.pow_dvd_iff_le_factorization hd0).mp hpa1
              dsimp [a] at hle; omega
            exact ((hpp.coprime_iff_not_dvd.mpr hnot).pow_left e).symm
          have hd2_n : d2 ∣ p ^ e * m := by
            rw [hmul]
            exact dvd_trans (by rw [← hda_mul]; exact dvd_mul_left d2 (p ^ a)) hdn
          exact hcop_d2.dvd_of_dvd_mul_left hd2_n
        exact ⟨(a, d2), ⟨by omega, hd2_dvd, hm_pos.ne'⟩, hda_mul⟩
      · rintro ⟨⟨a, d2⟩, ⟨ha, hd2m, _⟩, rfl⟩
        refine ⟨?_, hn.ne'⟩
        rw [← hmul]
        exact mul_dvd_mul (pow_dvd_pow p (by omega)) hd2m
    have hinj : Set.InjOn (fun x : ℕ × ℕ => p ^ x.1 * x.2)
        (((Finset.range (e + 1)) ×ˢ m.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro ⟨a₁, d₁⟩ h₁ ⟨a₂, d₂⟩ h₂ heq
      dsimp only at heq
      have hd1m : d₁ ∣ m := (Nat.mem_divisors.mp (Finset.mem_product.mp h₁).2).1
      have hd2m : d₂ ∣ m := (Nat.mem_divisors.mp (Finset.mem_product.mp h₂).2).1
      have hd1_0 : d₁ ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd1m; exact hm_pos.ne' hd1m
      have hd2_0 : d₂ ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd2m; exact hm_pos.ne' hd2m
      have hnp1 : ¬ p ∣ d₁ := fun hp1 => hnot_pm (dvd_trans hp1 hd1m)
      have hnp2 : ¬ p ∣ d₂ := fun hp2 => hnot_pm (dvd_trans hp2 hd2m)
      have ha_eq : a₁ = a₂ := by
        have hfac := congrArg (fun x => x.factorization p) heq
        rw [Nat.factorization_mul (pow_ne_zero a₁ hpp.ne_zero) hd1_0,
          Nat.factorization_mul (pow_ne_zero a₂ hpp.ne_zero) hd2_0,
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.Prime.factorization_pow hpp, Nat.Prime.factorization_pow hpp,
          Finsupp.single_eq_same, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hnp1,
          Nat.factorization_eq_zero_of_not_dvd hnp2, add_zero, add_zero] at hfac
        exact hfac
      subst ha_eq
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (pow_pos hpp.pos a₁) heq)
    rw [hdiv_eq, Finset.sum_image (f := fun d => sigPolyVal (signature d) j) hinj,
      Finset.sum_product]
    have hsplit :
        (∑ a ∈ Finset.range (e + 1), ∑ d2 ∈ m.divisors, sigPolyVal (signature (p ^ a * d2)) j) =
        (∑ a ∈ Finset.range (e + 1), (a + j - 1).choose a) *
          (∑ d2 ∈ m.divisors, sigPolyVal (signature d2) j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d2 hd2 => ?_
      have hd2m : d2 ∣ m := (Nat.mem_divisors.mp hd2).1
      have hd2_0 : d2 ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd2m; exact hm_pos.ne' hd2m
      have hcop_ad2 : Nat.Coprime (p ^ a) d2 :=
        (hcop.coprime_dvd_left (pow_dvd_pow p (by have := Finset.mem_range.mp ha; omega))).coprime_dvd_right hd2m
      rw [signature_mul_of_coprime (pow_ne_zero a hpp.ne_zero) hd2_0 hcop_ad2, sigPolyVal_add]
      congr 1
      cases a with
      | zero => simp [signature_one, sigPolyVal_empty]
      | succ a =>
        rw [signature_prime_pow hpp (Nat.succ_pos a), sigPolyVal_singleton]
    rw [hsplit, sum_choose_hockey e j, ih m hm_pos hm_card, ← hmul,
      signature_mul_of_coprime (pow_ne_zero e hpp.ne_zero) hm_pos.ne' hcop,
      sigPolyVal_add, signature_prime_pow hpp he1, sigPolyVal_singleton]
    simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma summable_add_pow_mul_geom (S K : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ => ((j + S : ℕ) : ℝ) ^ K * r ^ j) := by
  have hbase0 : Summable (fun j : ℕ => (j : ℝ) ^ K * r ^ j) :=
    summable_pow_mul_geometric_of_norm_lt_one K (by rwa [Real.norm_of_nonneg hr0])
  have hbase : Summable (fun j : ℕ => ((j + S : ℕ) : ℝ) ^ K * r ^ (j + S)) :=
    (summable_nat_add_iff S).mpr hbase0
  by_cases hr_eq : r = 0
  · subst hr_eq
    refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
    have hj0 : j ≠ 0 := by simpa using hj
    simp [zero_pow hj0]
  · have hmul := hbase.mul_right ((r ^ S)⁻¹)
    refine hmul.congr fun j => ?_
    rw [pow_add]
    have hne : r ^ S ≠ 0 := pow_ne_zero S hr_eq
    field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma summable_sigPolyVal_norm (sig : Multiset ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ => (sigPolyVal sig j : ℝ) * r ^ j) := by
  have hbound := summable_add_pow_mul_geom sig.sum sig.sum hr0 hr1
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hbound
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 j)
  exact_mod_cast sigPolyVal_le_pow sig j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma summable_sigPolyVal_complex (sig : Multiset ℕ) {u : ℂ} (hu : ‖u‖ < 1) :
    Summable (fun j : ℕ => (sigPolyVal sig j : ℂ) * u ^ j) := by
  refine Summable.of_norm ?_
  have h := summable_sigPolyVal_norm sig (norm_nonneg u) hu
  refine h.congr fun j => ?_
  simp [norm_pow]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private noncomputable def FC (sig : Multiset ℕ) (u : ℂ) : ℂ :=
  (1 - u) * ∑' j : ℕ, (sigPolyVal sig j : ℂ) * u ^ j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma FC_empty {u : ℂ} (hu : ‖u‖ < 1) : FC 0 u = 1 := by
  unfold FC
  simp only [sigPolyVal_empty, Nat.cast_one, one_mul]
  rw [tsum_geometric_of_norm_lt_one hu]
  have hne : (1 : ℂ) - u ≠ 0 := by
    intro h
    have : u = 1 := sub_eq_zero.mp h |>.symm
    rw [this, norm_one] at hu
    linarith
  field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sum_divisors_FC {n : ℕ} (hn : 2 ≤ n) {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    ∑ d ∈ n.divisors, FC (signature d) u = u⁻¹ * FC (signature n) u := by
  have hn_pos : 0 < n := by omega
  have hs : ∀ d ∈ n.divisors, Summable (fun j : ℕ => (sigPolyVal (signature d) j : ℂ) * u ^ j) :=
    fun d _ => summable_sigPolyVal_complex (signature d) hu1
  unfold FC
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum hs]
  have hinner :
      (∑' j : ℕ, ∑ d ∈ n.divisors, (sigPolyVal (signature d) j : ℂ) * u ^ j) =
        ∑' j : ℕ, (sigPolyVal (signature n) (j + 1) : ℂ) * u ^ j := by
    refine tsum_congr fun j => ?_
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast sum_divisors_sigPolyVal hn_pos j
  rw [hinner]
  have hshift :
      (∑' j : ℕ, (sigPolyVal (signature n) j : ℂ) * u ^ j) =
        u * ∑' j : ℕ, (sigPolyVal (signature n) (j + 1) : ℂ) * u ^ j := by
    have hsum := summable_sigPolyVal_complex (signature n) hu1
    rw [hsum.tsum_eq_zero_add]
    have hne : signature n ≠ 0 := by
      intro h0
      have := (signature_eq_zero_iff hn_pos).mp h0
      omega
    have h0 : sigPolyVal (signature n) 0 = 0 := sigPolyVal_zero_of_ne_zero (fun _ => signature_pos) hne
    simp only [h0, Nat.cast_zero, zero_mul, zero_add]
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [pow_succ']
    ring
  rw [hshift]
  field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private def sigDiff (sig : Multiset ℕ) (j : ℕ) : ℕ :=
  sigPolyVal sig (j + 1) - sigPolyVal sig j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigDiff_le (sig : Multiset ℕ) (j : ℕ) : sigDiff sig j ≤ sigPolyVal sig (j + 1) :=
  Nat.sub_le _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigDiff_zero {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0) :
    sigDiff sig 0 = 1 := by
  unfold sigDiff
  rw [sigPolyVal_one, sigPolyVal_zero_of_ne_zero hpos hne]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigDiff_one_ge {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0) :
    1 ≤ sigDiff sig 1 := by
  change 1 ≤ sigPolyVal sig 2 - sigPolyVal sig 1
  have h2 := sigPolyVal_two_ge hpos hne
  rw [sigPolyVal_one]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private noncomputable def HR (sig : Multiset ℕ) (t : ℝ) : ℝ :=
  ∑' j : ℕ, (sigDiff sig j : ℝ) * t ^ (j + 2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private noncomputable def HC (sig : Multiset ℕ) (u : ℂ) : ℂ :=
  ∑' j : ℕ, (sigDiff sig j : ℂ) * u ^ (j + 2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma summable_sigDiff_real (sig : Multiset ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ => (sigDiff sig j : ℝ) * r ^ (j + 2)) := by
  have h1 := (summable_nat_add_iff 1).mpr (summable_sigPolyVal_norm sig hr0 hr1)
  have h2 : Summable (fun j : ℕ => (sigPolyVal sig (j + 1) : ℝ) * r ^ (j + 2)) := by
    have := h1.mul_right r
    refine this.congr fun j => ?_
    rw [pow_succ (a := r) (n := j + 1)]
    ring
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) h2
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 _)
  exact_mod_cast sigDiff_le sig j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma summable_sigDiff_complex (sig : Multiset ℕ) {u : ℂ} (hu : ‖u‖ < 1) :
    Summable (fun j : ℕ => (sigDiff sig j : ℂ) * u ^ (j + 2)) := by
  refine Summable.of_norm ?_
  have h := summable_sigDiff_real sig (norm_nonneg u) hu
  refine h.congr fun j => ?_
  simp [norm_pow]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma HC_eq_mul_FC {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0)
    {u : ℂ} (hu : ‖u‖ < 1) :
    HC sig u = u * FC sig u := by
  have hsum := summable_sigPolyVal_complex sig hu
  have hsum1 : Summable (fun j : ℕ => (sigPolyVal sig (j + 1) : ℂ) * u ^ (j + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsum2 : Summable (fun j : ℕ => (sigPolyVal sig j : ℂ) * u ^ (j + 1)) := by
    have := hsum.mul_right u
    refine this.congr fun j => ?_
    rw [pow_succ]; ring
  have hP0 : sigPolyVal sig 0 = 0 := sigPolyVal_zero_of_ne_zero hpos hne
  have hFC_diff :
      FC sig u = ∑' j : ℕ, (sigDiff sig j : ℂ) * u ^ (j + 1) := by
    unfold FC
    rw [sub_mul, one_mul, ← tsum_mul_left]
    have hmul : (∑' j : ℕ, u * ((sigPolyVal sig j : ℂ) * u ^ j)) =
        ∑' j : ℕ, (sigPolyVal sig j : ℂ) * u ^ (j + 1) := by
      refine tsum_congr fun j => ?_; rw [pow_succ]; ring
    rw [hmul, hsum.tsum_eq_zero_add]
    simp only [hP0, Nat.cast_zero, zero_mul, zero_add]
    rw [← hsum1.tsum_sub hsum2]
    refine tsum_congr fun j => ?_
    have hmono : sigPolyVal sig j ≤ sigPolyVal sig (j + 1) := sigPolyVal_mono hpos (Nat.le_succ j)
    have hcast : (sigDiff sig j : ℂ) = (sigPolyVal sig (j + 1) : ℂ) - (sigPolyVal sig j : ℂ) := by
      unfold sigDiff
      exact Nat.cast_sub hmono
    rw [hcast]
    ring
  rw [hFC_diff, ← tsum_mul_left]
  unfold HC
  refine tsum_congr fun j => ?_
  rw [pow_succ]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma HC_ofReal (sig : Multiset ℕ) (t : ℝ) : HC sig (t : ℂ) = (HR sig t : ℂ) := by
  unfold HC HR
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun j => ?_
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma norm_HC_le_HR (sig : Multiset ℕ) {u : ℂ} (hu : ‖u‖ < 1) :
    ‖HC sig u‖ ≤ HR sig ‖u‖ := by
  unfold HC HR
  have h := norm_tsum_le_tsum_norm (summable_sigDiff_complex sig hu).norm
  refine le_trans h (le_of_eq (tsum_congr fun j => ?_))
  simp [norm_pow]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma HR_zero (sig : Multiset ℕ) : HR sig 0 = 0 := by
  unfold HR
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma HR_strictMono {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0)
    {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (hlt : t₁ < t₂) (h2 : t₂ < 1) :
    HR sig t₁ < HR sig t₂ := by
  have hs1 := summable_sigDiff_real sig h0 (lt_trans hlt h2)
  have hs2 := summable_sigDiff_real sig (le_trans h0 (le_of_lt hlt)) h2
  unfold HR
  refine Summable.tsum_lt_tsum (i := 0) (fun j => ?_) ?_ hs1 hs2
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact pow_le_pow_left₀ h0 (le_of_lt hlt) (j + 2)
  · rw [sigDiff_zero hpos hne]
    simp only [Nat.cast_one, one_mul, zero_add]
    exact pow_lt_pow_left₀ hlt h0 (by norm_num)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma HR_four_fifths_gt_one {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0) :
    1 < HR sig (4 / 5) := by
  have hs := summable_sigDiff_real sig (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1)
  have hge :
      (∑ j ∈ Finset.range 2, (sigDiff sig j : ℝ) * (4 / 5 : ℝ) ^ (j + 2)) ≤ HR sig (4 / 5) :=
    hs.sum_le_tsum (Finset.range 2) fun j _ => by positivity
  have h0 : sigDiff sig 0 = 1 := sigDiff_zero hpos hne
  have h1 : (1 : ℝ) ≤ (sigDiff sig 1 : ℝ) := by exact_mod_cast sigDiff_one_ge hpos hne
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h0] at hge
  norm_num at hge ⊢
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma HR_continuousOn (sig : Multiset ℕ) :
    ContinuousOn (HR sig) (Set.Icc (0 : ℝ) (4 / 5)) := by
  have hbound : Summable (fun j : ℕ => (sigDiff sig j : ℝ) * (4 / 5 : ℝ) ^ (j + 2)) :=
    summable_sigDiff_real sig (by norm_num) (by norm_num)
  have hcont : Continuous (fun x : Set.Icc (0 : ℝ) (4 / 5) => HR sig x.val) := by
    unfold HR
    refine continuous_tsum (fun j => ?_) hbound (fun j x => ?_)
    · exact continuous_const.mul (continuous_subtype_val.pow (j + 2))
    · rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg x.property.1 _))]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ x.property.1 x.property.2 (j + 2)
  exact continuousOn_iff_continuous_domRestrict.mpr hcont

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma exists_unique_HR_root {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0) :
    ∃! u : ℝ, 0 < u ∧ u < 1 ∧ HR sig u = 1 := by
  have hmem : (1 : ℝ) ∈ Set.Icc (HR sig 0) (HR sig (4 / 5)) := by
    rw [HR_zero]
    exact ⟨by norm_num, le_of_lt (HR_four_fifths_gt_one hpos hne)⟩
  obtain ⟨u, huIcc, huEq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 4 / 5) (HR_continuousOn sig) hmem
  have hu_pos : 0 < u := by
    rcases eq_or_lt_of_le huIcc.1 with rfl | hlt
    · rw [HR_zero] at huEq; norm_num at huEq
    · exact hlt
  have hu_lt1 : u < 1 := lt_of_le_of_lt huIcc.2 (by norm_num)
  refine ⟨u, ⟨hu_pos, hu_lt1, huEq⟩, ?_⟩
  rintro v ⟨hv0, hv1, hvEq⟩
  rcases lt_trichotomy v u with hlt | heq | hgt
  · have := HR_strictMono hpos hne (le_of_lt hv0) hlt hu_lt1
    linarith
  · exact heq
  · have := HR_strictMono hpos hne (le_of_lt hu_pos) hgt hv1
    linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma tsum_sigPolyVal_of_HR_eq_one {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e)
    (hne : sig ≠ 0) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hHR : HR sig u = 1) :
    (∑' j : ℕ, (sigPolyVal sig j : ℝ) * u ^ j) = (u * (1 - u))⁻¹ := by
  have hunorm : ‖(u : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu0)]
    exact hu1
  have hC := HC_eq_mul_FC hpos hne hunorm
  rw [HC_ofReal, hHR] at hC
  unfold FC at hC
  have htsum_cast :
      (∑' j : ℕ, (sigPolyVal sig j : ℂ) * (u : ℂ) ^ j) =
        ((∑' j : ℕ, (sigPolyVal sig j : ℝ) * u ^ j : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun j => ?_
    simp
  rw [htsum_cast] at hC
  have hR : (1 : ℝ) = u * ((1 - u) * ∑' j : ℕ, (sigPolyVal sig j : ℝ) * u ^ j) := by
    exact_mod_cast hC
  have hu_ne : u ≠ 0 := ne_of_gt hu0
  have h1u_ne : 1 - u ≠ 0 := by linarith
  field_simp at hR ⊢
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma mem_spectrum_matrix_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ A ↔ ∃ v : Fin N → ℂ, v ≠ 0 ∧ A.mulVec v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  constructor <;> rintro ⟨v, hv, hmul⟩ <;> refine ⟨v, hv, ?_⟩
  · have h1 : (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) μ - A).mulVec v = μ • v - A.mulVec v := by
      rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h1, sub_eq_zero] at hmul
    exact hmul.symm
  · rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      hmul, sub_self]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma B_mulVec_zero {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℂ) :
    (B N).mulVec v ⟨0, by omega⟩ = v ⟨0, by omega⟩ + v ⟨N - 1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  have h1 :
      ∑ j : Fin N, B N ⟨0, by omega⟩ j * v j =
        ∑ j : Fin N,
          if j = ⟨0, by omega⟩ then v ⟨0, by omega⟩
          else if j = ⟨N - 1, by omega⟩ then v ⟨N - 1, by omega⟩
          else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold B
    by_cases hjN : j.val + 1 = N
    · have hj_eq : j = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hj_ne0 : j ≠ ⟨0, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      rw [if_pos hjN, if_pos rfl, one_mul, if_neg hj_ne0, if_pos hj_eq, hj_eq]
    · by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        have hdvd1 : j.val + 1 ∣ 1 := by rw [hj0]
        rw [if_neg hjN, if_pos hdvd1, one_mul, if_pos hj_eq, hj_eq]
      · have hj_ne0 : j ≠ ⟨0, by omega⟩ := fun h => hj0 (congrArg Fin.val h)
        have hj_neN : j ≠ ⟨N - 1, by omega⟩ := fun h => hjN (by
          have hv := congrArg Fin.val h; dsimp at hv; omega)
        have hndvd : ¬ (j.val + 1 ∣ 1) := by
          intro h; have := Nat.le_of_dvd (by omega) h; omega
        rw [if_neg hjN, if_neg hndvd, zero_mul, if_neg hj_ne0, if_neg hj_neN]
  rw [h1]
  have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
  simp only [ite_true]
  congr 1
  rw [Finset.sum_eq_single_of_mem ⟨N - 1, by omega⟩
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
  · simp [hne.symm]
  · intro j hj hneN
    have hne0 : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
    simp [hne0, hneN]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private def vNat {N : ℕ} (v : Fin N → ℂ) (d : ℕ) : ℂ :=
  if h : 1 ≤ d ∧ d ≤ N then v ⟨d - 1, by omega⟩ else 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma vNat_of_fin {N : ℕ} (v : Fin N → ℂ) (j : Fin N) : vNat v (j.val + 1) = v j := by
  unfold vNat
  rw [dif_pos ⟨Nat.succ_pos _, j.isLt⟩]
  congr 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma B_mulVec_pos {N : ℕ} (v : Fin N → ℂ) (i : Fin N) (hi : 0 < i.val) :
    (B N).mulVec v i = ∑ d ∈ (i.val + 1).divisors.erase N, vNat v d := by
  rw [Matrix.mulVec, dotProduct]
  have h1 :
      ∑ j : Fin N, B N i j * v j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val + 1 ≠ N ∧ j.val + 1 ∣ i.val + 1), v j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold B
    by_cases hjN : j.val + 1 = N
    · have hi0 : i.val ≠ 0 := by omega
      simp [hjN, hi0]
    · by_cases hdvd : j.val + 1 ∣ i.val + 1
      · simp [hjN, hdvd]
      · simp [hjN, hdvd]
  rw [h1]
  have hbij :
      (Finset.univ.filter (fun j : Fin N => j.val + 1 ≠ N ∧ j.val + 1 ∣ i.val + 1)).image
        (fun j : Fin N => j.val + 1) = (i.val + 1).divisors.erase N := by
    ext d
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, Nat.mem_divisors]
    constructor
    · rintro ⟨j, ⟨hjN, hdvd⟩, rfl⟩
      exact ⟨hjN, hdvd, Nat.succ_ne_zero _⟩
    · rintro ⟨hdN, hdvd, _⟩
      have hdpos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, zero_dvd_iff] at hdvd; exact Nat.succ_ne_zero _ hdvd
      have hdle : d ≤ i.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
      have hdlt : d - 1 < N := by omega
      have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel hdpos
      exact ⟨⟨d - 1, hdlt⟩, ⟨by dsimp; omega, by dsimp; rwa [hd_sub]⟩, by dsimp; exact hd_sub⟩
  have hinj : Set.InjOn (fun j : Fin N => j.val + 1)
      ((Finset.univ.filter (fun j : Fin N => j.val + 1 ≠ N ∧ j.val + 1 ∣ i.val + 1) : Finset (Fin N)) :
        Set (Fin N)) := by
    intro j₁ _ j₂ _ heq
    dsimp only at heq
    exact Fin.ext (by omega)
  rw [← hbij, Finset.sum_image (f := vNat v) hinj]
  refine Finset.sum_congr rfl fun j _ => (vNat_of_fin v j).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma b_one : OMA.S_oeis_a275345.b 1 = 1 := by
  have hB1 : B 1 = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [B]
  have hspec : spectrum ℂ (B 1) = {1} := by
    ext μ
    rw [mem_spectrum_matrix_iff, Set.mem_singleton_iff, hB1]
    constructor
    · rintro ⟨v, hv, hmul⟩
      rw [Matrix.one_mulVec] at hmul
      have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i; exact h0)
      have h0 := congrFun hmul 0
      simp only [Pi.smul_apply, smul_eq_mul] at h0
      exact (mul_right_cancel₀ hv0 (by rw [one_mul]; exact h0)).symm
    · rintro rfl
      refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), ?_⟩
      rw [Matrix.one_mulVec, one_smul]
  unfold OMA.S_oeis_a275345.b spectralRadius
  rw [hspec]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma b_eq_inv_of_HR_eq_one {N : ℕ} (hN : 2 ≤ N) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hHR : HR (signature N) u = 1) :
    OMA.S_oeis_a275345.b N = u⁻¹ := by
  have hN_pos : 0 < N := by omega
  have hsig_ne : signature N ≠ 0 := by
    intro h0; have := (signature_eq_zero_iff hN_pos).mp h0; omega
  have hsig_pos : ∀ e ∈ signature N, 1 ≤ e := fun _ => signature_pos
  have huC_norm : ‖(u : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu0)]
    exact hu1
  have huC_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu0)

  have hmem : ((u⁻¹ : ℝ) : ℂ) ∈ spectrum ℂ (B N) := by
    rw [mem_spectrum_matrix_iff]
    let v : Fin N → ℂ := fun i =>
      if i.val + 1 = N then ((u⁻¹ - 1 : ℝ) : ℂ) else FC (signature (i.val + 1)) (u : ℂ)
    have hv0 : v ⟨0, by omega⟩ = 1 := by
      dsimp [v]
      have h0N : (0 : ℕ) + 1 ≠ N := by omega
      rw [if_neg h0N, signature_one, FC_empty huC_norm]
    refine ⟨v, fun h0 => one_ne_zero (hv0.symm.trans (congrFun h0 ⟨0, by omega⟩)), ?_⟩
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      subst hi_eq
      rw [B_mulVec_zero hN v, hv0]
      have hvN : v ⟨N - 1, by omega⟩ = ((u⁻¹ - 1 : ℝ) : ℂ) := by
        dsimp [v]; rw [if_pos (by omega)]
      rw [hvN]
      push_cast; ring
    · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
      rw [B_mulVec_pos v i hi_pos]
      have hvNat_eq : ∀ d ∈ (i.val + 1).divisors.erase N,
          vNat v d = FC (signature d) (u : ℂ) := by
        intro d hd
        have hdN : d ≠ N := (Finset.mem_erase.mp hd).1
        have hddvd : d ∣ i.val + 1 := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
        have hdpos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, zero_dvd_iff] at hddvd; exact Nat.succ_ne_zero _ hddvd
        have hdle : d ≤ i.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hddvd
        have hdleN : d ≤ N := le_trans hdle i.isLt
        unfold vNat
        rw [dif_pos ⟨hdpos, hdleN⟩]
        dsimp [v]
        have hsub : d - 1 + 1 = d := Nat.sub_add_cancel hdpos
        rw [hsub, if_neg hdN]
      rw [Finset.sum_congr rfl hvNat_eq]
      by_cases hiN : i.val + 1 = N
      · have hNmem : N ∈ N.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hN_pos.ne'⟩
        rw [hiN]
        have hsum_all := sum_divisors_FC hN huC_ne huC_norm
        have hsum_erase :
            ∑ d ∈ N.divisors.erase N, FC (signature d) (u : ℂ) =
              ((u : ℂ)⁻¹ - 1) * FC (signature N) (u : ℂ) := by
          have hadd := Finset.add_sum_erase N.divisors (fun d => FC (signature d) (u : ℂ)) hNmem
          rw [hsum_all] at hadd
          linear_combination hadd
        have hFC_N : FC (signature N) (u : ℂ) = (u : ℂ)⁻¹ := by
          have hHC := HC_eq_mul_FC hsig_pos hsig_ne huC_norm
          rw [HC_ofReal, hHR] at hHC
          have h1 : (1 : ℂ) = (u : ℂ) * FC (signature N) (u : ℂ) := by simpa using hHC
          field_simp [huC_ne]
          rw [mul_comm]
          exact h1.symm
        rw [hsum_erase, hFC_N]
        dsimp [v]
        rw [if_pos hiN]
        push_cast; ring
      · have hNnot : N ∉ (i.val + 1).divisors := by
          intro hmemN
          have := Nat.le_of_dvd (Nat.succ_pos _) (Nat.mem_divisors.mp hmemN).1
          omega
        rw [Finset.erase_eq_of_notMem hNnot, sum_divisors_FC (by omega) huC_ne huC_norm]
        dsimp [v]
        rw [if_neg hiN]
        push_cast; rfl

  have hub : ∀ μ ∈ spectrum ℂ (B N), ‖μ‖ ≤ u⁻¹ := by
    intro μ hμ
    by_cases hle1 : ‖μ‖ ≤ 1
    · have h1u : (1 : ℝ) ≤ u⁻¹ := (one_le_inv₀ hu0).mpr (le_of_lt hu1)
      exact le_trans hle1 h1u
    · push Not at hle1
      have hμ_ne0 : μ ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hle1; linarith
      have hμ_ne1 : μ ≠ 1 := by
        intro h1; rw [h1, norm_one] at hle1; linarith
      let w : ℂ := μ⁻¹
      have hw_ne0 : w ≠ 0 := inv_ne_zero hμ_ne0
      have hw_lt1 : ‖w‖ < 1 := by
        dsimp [w]
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ hle1
      obtain ⟨v, hv_ne, hmul⟩ := (mem_spectrum_matrix_iff (B N) μ).mp hμ

      have hind : ∀ k : ℕ, (hk : k + 1 < N) →
          v ⟨k, by omega⟩ = v ⟨0, by omega⟩ * FC (signature (k + 1)) w := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro hk
          cases k with
          | zero =>
            rw [show (0 : ℕ) + 1 = 1 from rfl, signature_one, FC_empty hw_lt1, mul_one]
          | succ k =>
            have hrow := congrFun hmul ⟨k + 1, by omega⟩
            simp only [Pi.smul_apply, smul_eq_mul] at hrow
            rw [B_mulVec_pos v ⟨k + 1, by omega⟩ (Nat.succ_pos k)] at hrow
            have hNnot : N ∉ (k + 2).divisors := by
              intro hmemN
              have := Nat.le_of_dvd (Nat.succ_pos _) (Nat.mem_divisors.mp hmemN).1
              omega
            rw [Finset.erase_eq_of_notMem hNnot] at hrow
            have hself_mem : k + 2 ∈ (k + 2).divisors :=
              Nat.mem_divisors.mpr ⟨dvd_rfl, Nat.succ_ne_zero _⟩
            rw [← Finset.add_sum_erase _ _ hself_mem] at hrow
            have hv_self : vNat v (k + 2) = v ⟨k + 1, by omega⟩ := vNat_of_fin v ⟨k + 1, by omega⟩
            rw [hv_self] at hrow
            have hproper :
                ∑ d ∈ (k + 2).divisors.erase (k + 2), vNat v d =
                  v ⟨0, by omega⟩ * ∑ d ∈ (k + 2).divisors.erase (k + 2), FC (signature d) w := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d hd => ?_
              have hd_ne : d ≠ k + 2 := (Finset.mem_erase.mp hd).1
              have hddvd : d ∣ k + 2 := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
              have hdpos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by
                rw [h0, zero_dvd_iff] at hddvd; exact Nat.succ_ne_zero _ hddvd
              have hdlt : d < k + 2 := lt_of_le_of_ne (Nat.le_of_dvd (Nat.succ_pos _) hddvd) hd_ne
              unfold vNat
              rw [dif_pos ⟨hdpos, by omega⟩]
              have hih := ih (d - 1) (by omega) (by omega)
              simpa [Nat.sub_add_cancel hdpos] using hih
            rw [hproper] at hrow
            have hsum_all := sum_divisors_FC (n := k + 2) (by omega) hw_ne0 hw_lt1
            have hw_inv : w⁻¹ = μ := inv_inv μ
            rw [hw_inv] at hsum_all
            have hsum_er :
                ∑ d ∈ (k + 2).divisors.erase (k + 2), FC (signature d) w =
                  (μ - 1) * FC (signature (k + 2)) w := by
              have hadd := Finset.add_sum_erase (k + 2).divisors (fun d => FC (signature d) w) hself_mem
              rw [hsum_all] at hadd
              linear_combination hadd
            rw [hsum_er] at hrow
            have hdiff : (μ - 1) * v ⟨k + 1, by omega⟩ =
                (μ - 1) * (v ⟨0, by omega⟩ * FC (signature (k + 2)) w) := by
              linear_combination -hrow
            exact mul_left_cancel₀ (sub_ne_zero.mpr hμ_ne1) hdiff

      have hrow0 := congrFun hmul ⟨0, by omega⟩
      simp only [Pi.smul_apply, smul_eq_mul] at hrow0
      rw [B_mulVec_zero hN v] at hrow0
      have hvN_eq : v ⟨N - 1, by omega⟩ = (μ - 1) * v ⟨0, by omega⟩ := by
        linear_combination hrow0
      have hv0_ne : v ⟨0, by omega⟩ ≠ 0 := by
        intro hv0
        apply hv_ne
        funext i
        by_cases hiN : i.val + 1 = N
        · have hi_eq : i = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi_eq, hvN_eq, hv0, mul_zero]; rfl
        · have hi_lt : i.val + 1 < N := by omega
          have := hind i.val hi_lt
          simpa [hv0] using this

      have hrowN := congrFun hmul ⟨N - 1, by omega⟩
      simp only [Pi.smul_apply, smul_eq_mul] at hrowN
      rw [B_mulVec_pos v ⟨N - 1, by omega⟩ (by dsimp; omega)] at hrowN
      have hN1 : N - 1 + 1 = N := by omega
      rw [hN1] at hrowN
      have hproperN :
          ∑ d ∈ N.divisors.erase N, vNat v d =
            v ⟨0, by omega⟩ * ∑ d ∈ N.divisors.erase N, FC (signature d) w := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdN : d ≠ N := (Finset.mem_erase.mp hd).1
        have hddvd : d ∣ N := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
        have hdpos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, zero_dvd_iff] at hddvd; exact hN_pos.ne' hddvd
        have hdlt : d < N := lt_of_le_of_ne (Nat.le_of_dvd hN_pos hddvd) hdN
        unfold vNat
        rw [dif_pos ⟨hdpos, by omega⟩]
        have hih := hind (d - 1) (by omega)
        simpa [Nat.sub_add_cancel hdpos] using hih
      rw [hproperN] at hrowN
      have hNmem : N ∈ N.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hN_pos.ne'⟩
      have hsum_allN := sum_divisors_FC hN hw_ne0 hw_lt1
      have hw_inv : w⁻¹ = μ := inv_inv μ
      rw [hw_inv] at hsum_allN
      have hsum_erN :
          ∑ d ∈ N.divisors.erase N, FC (signature d) w = (μ - 1) * FC (signature N) w := by
        have hadd := Finset.add_sum_erase N.divisors (fun d => FC (signature d) w) hNmem
        rw [hsum_allN] at hadd
        linear_combination hadd
      rw [hsum_erN, hvN_eq] at hrowN
      have hFC_eq : FC (signature N) w = μ := by
        have hmul_cancel : (v ⟨0, by omega⟩ * (μ - 1)) * FC (signature N) w =
            (v ⟨0, by omega⟩ * (μ - 1)) * μ := by
          linear_combination hrowN
        exact mul_left_cancel₀ (mul_ne_zero hv0_ne (sub_ne_zero.mpr hμ_ne1)) hmul_cancel
      have hHC_one : HC (signature N) w = 1 := by
        rw [HC_eq_mul_FC hsig_pos hsig_ne hw_lt1, hFC_eq]
        dsimp [w]
        exact inv_mul_cancel₀ hμ_ne0
      have hHR_ge : 1 ≤ HR (signature N) ‖w‖ := by
        calc
          (1 : ℝ) = ‖HC (signature N) w‖ := by rw [hHC_one, norm_one]
          _ ≤ HR (signature N) ‖w‖ := norm_HC_le_HR (signature N) hw_lt1
      have hu_le_w : u ≤ ‖w‖ := by
        by_contra hlt
        push Not at hlt
        have := HR_strictMono hsig_pos hsig_ne (norm_nonneg w) hlt hu1
        linarith
      have hnorm_w : ‖w‖ = ‖μ‖⁻¹ := norm_inv μ
      rw [hnorm_w] at hu_le_w
      have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ_ne0
      calc
        ‖μ‖ = (‖μ‖⁻¹)⁻¹ := (inv_inv _).symm
        _ ≤ u⁻¹ := inv_anti₀ hu0 hu_le_w

  have hsr : spectralRadius ℂ (B N) = ENNReal.ofReal (u⁻¹) := by
    unfold spectralRadius
    apply le_antisymm
    · refine iSup₂_le fun μ hμ => ?_
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
      exact ENNReal.ofReal_le_ofReal (hub μ hμ)
    · have hle := le_iSup₂ (f := fun μ (_ : μ ∈ spectrum ℂ (B N)) => (‖μ‖₊ : ENNReal))
        ((u⁻¹ : ℝ) : ℂ) hmem
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu0))] at hle
      exact hle
  unfold OMA.S_oeis_a275345.b
  rw [hsr, ENNReal.toReal_ofReal (inv_nonneg.mpr (le_of_lt hu0))]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private noncomputable def sigPoly (sig : Multiset ℕ) : Polynomial ℚ :=
  (sig.map fun e =>
    Polynomial.C ((e.factorial : ℚ)⁻¹) *
      ∏ i ∈ Finset.range e, (Polynomial.X + Polynomial.C (i : ℚ))).prod

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma eval_prod_range_add (e j : ℕ) (hj : 1 ≤ j) :
    (∏ i ∈ Finset.range e, ((j : ℚ) + (i : ℚ))) =
      (e.factorial : ℚ) * ((e + j - 1).choose e : ℚ) := by
  have hnat :
      ∏ i ∈ Finset.range e, (j + i) = (e + j - 1).descFactorial e := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.prod_range_succ, ih]
      have h1 : (e + 1 + j - 1).descFactorial (e + 1) =
          (e + j - 1).descFactorial e * (j + e) := by
        have hstep := Nat.descFactorial_succ (e + j) e

        rw [show e + 1 + j - 1 = e + j by omega]
        have hsucc := Nat.succ_descFactorial_succ (e + j - 1) e
        rw [show e + j - 1 + 1 = e + j by omega] at hsucc

        rw [hsucc, mul_comm]
        congr 1; omega
      exact h1.symm
  have hchoose := Nat.descFactorial_eq_factorial_mul_choose (e + j - 1) e
  rw [hchoose] at hnat
  have hq : ((∏ i ∈ Finset.range e, (j + i) : ℕ) : ℚ) =
      ((e.factorial * (e + j - 1).choose e : ℕ) : ℚ) := by
    exact_mod_cast hnat
  simpa [Nat.cast_prod, Nat.cast_add, Nat.cast_mul] using hq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPoly_eval_nat (sig : Multiset ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (sigPoly sig).eval (j : ℚ) = (sigPolyVal sig j : ℚ) := by
  induction sig using Multiset.induction_on with
  | empty => simp [sigPoly, sigPolyVal]
  | cons e s ih =>
    rw [show e ::ₘ s = {e} + s from rfl, sigPolyVal_add, sigPolyVal_singleton]
    unfold sigPoly
    rw [Multiset.map_add, Multiset.prod_add, Polynomial.eval_mul]
    have hih : (sigPoly s).eval (j : ℚ) = (sigPolyVal s j : ℚ) := ih
    rw [show (Multiset.map (fun e => C (↑e.factorial)⁻¹ * ∏ i ∈ Finset.range e, (X + C ↑i)) s).prod =
        sigPoly s from rfl, hih]
    simp only [Multiset.map_singleton, Multiset.prod_singleton, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
    rw [eval_prod_range_add e j hj]
    have hfac0 : (e.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero e)
    push_cast
    field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPoly_eq_of_eval_eq {s₁ s₂ : Multiset ℕ}
    (h : ∀ j : ℕ, 1 ≤ j → sigPolyVal s₁ j = sigPolyVal s₂ j) :
    sigPoly s₁ = sigPoly s₂ := by
  by_contra hne
  let P : Polynomial ℚ := sigPoly s₁ - sigPoly s₂
  have hPne : P ≠ 0 := sub_ne_zero.mpr hne
  let R : Finset ℚ := (Finset.Icc 1 (P.natDegree + 1)).image (fun j : ℕ => (j : ℚ))
  have hinj : Set.InjOn (fun j : ℕ => (j : ℚ)) (Finset.Icc 1 (P.natDegree + 1) : Set ℕ) :=
    fun _ _ _ _ heq => Nat.cast_injective heq
  have hRcard : R.card = P.natDegree + 1 := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have hsub : R.val ⊆ P.roots := by
    intro r hr
    rcases Finset.mem_image.mp (Finset.mem_def.mpr hr) with ⟨j, hj, rfl⟩
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [Polynomial.mem_roots hPne, Polynomial.IsRoot, Polynomial.eval_sub,
      sigPoly_eval_nat s₁ hj1, sigPoly_eval_nat s₂ hj1, h j hj1, sub_self]
  have hle : R.val ≤ P.roots := (Multiset.le_iff_subset R.nodup).mpr hsub
  have hc1 : R.card ≤ P.roots.card := Multiset.card_le_card hle
  have hc2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma factor_ne_zero (e : ℕ) :
    Polynomial.C ((e.factorial : ℚ)⁻¹) *
      ∏ i ∈ Finset.range e, (Polynomial.X + Polynomial.C (i : ℚ)) ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · rw [Polynomial.C_ne_zero]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero e))
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    have h := Polynomial.X_sub_C_ne_zero (-(i : ℚ))
    simpa [sub_neg_eq_add] using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPoly_ne_zero (sig : Multiset ℕ) : sigPoly sig ≠ 0 := by
  induction sig using Multiset.induction_on with
  | empty => simp [sigPoly]
  | cons e s ih =>
    unfold sigPoly at ih ⊢
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact mul_ne_zero (factor_ne_zero e) ih

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma rootMultiplicity_X_add_C_neg (i r : ℕ) :
    Polynomial.rootMultiplicity (-(r : ℚ)) (Polynomial.X + Polynomial.C (i : ℚ)) =
      if i = r then 1 else 0 := by
  have heq : Polynomial.X + Polynomial.C (i : ℚ) = Polynomial.X - Polynomial.C (-(i : ℚ)) := by
    simp [sub_neg_eq_add]
  rw [heq]
  by_cases hir : i = r
  · subst hir
    rw [if_pos rfl, Polynomial.rootMultiplicity_X_sub_C_self]
  · rw [if_neg hir, Polynomial.rootMultiplicity_X_sub_C]
    have hne : -(r : ℚ) ≠ -(i : ℚ) := by
      intro h
      have h1 : (r : ℚ) = (i : ℚ) := neg_inj.mp h
      exact hir (Nat.cast_injective h1).symm
    simp [hne]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma rootMultiplicity_factor (e r : ℕ) :
    Polynomial.rootMultiplicity (-(r : ℚ))
      (Polynomial.C ((e.factorial : ℚ)⁻¹) *
        ∏ i ∈ Finset.range e, (Polynomial.X + Polynomial.C (i : ℚ))) =
      if r < e then 1 else 0 := by
  have hc_ne : Polynomial.C ((e.factorial : ℚ)⁻¹) ≠ 0 := by
    rw [Polynomial.C_ne_zero]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero e))
  have hprod_ne : (∏ i ∈ Finset.range e, (Polynomial.X + Polynomial.C (i : ℚ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    have h := Polynomial.X_sub_C_ne_zero (-(i : ℚ))
    simpa [sub_neg_eq_add] using h
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hc_ne hprod_ne),
    Polynomial.rootMultiplicity_C, zero_add]
  have hsum : ∀ n : ℕ,
      Polynomial.rootMultiplicity (-(r : ℚ))
        (∏ i ∈ Finset.range n, (Polynomial.X + Polynomial.C (i : ℚ))) =
      ∑ i ∈ Finset.range n,
        Polynomial.rootMultiplicity (-(r : ℚ)) (Polynomial.X + Polynomial.C (i : ℚ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      have h1 : (∏ i ∈ Finset.range n, (Polynomial.X + Polynomial.C (i : ℚ))) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro i _
        have h := Polynomial.X_sub_C_ne_zero (-(i : ℚ))
        simpa [sub_neg_eq_add] using h
      have h2 : (Polynomial.X + Polynomial.C (n : ℚ)) ≠ 0 := by
        have h := Polynomial.X_sub_C_ne_zero (-(n : ℚ))
        simpa [sub_neg_eq_add] using h
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero h1 h2), ih]
  rw [hsum e]
  have hcongr :
      ∑ i ∈ Finset.range e,
        Polynomial.rootMultiplicity (-(r : ℚ)) (Polynomial.X + Polynomial.C (i : ℚ)) =
      ∑ i ∈ Finset.range e, if i = r then 1 else 0 :=
    Finset.sum_congr rfl fun i _ => rootMultiplicity_X_add_C_neg i r
  rw [hcongr]
  simp [Finset.sum_ite_eq']

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma rootMultiplicity_sigPoly (sig : Multiset ℕ) (r : ℕ) :
    Polynomial.rootMultiplicity (-(r : ℚ)) (sigPoly sig) =
      (sig.filter (fun e => r < e)).card := by
  induction sig using Multiset.induction_on with
  | empty => simp [sigPoly]
  | cons e s ih =>
    have hcons : sigPoly (e ::ₘ s) =
        (Polynomial.C ((e.factorial : ℚ)⁻¹) *
          ∏ i ∈ Finset.range e, (Polynomial.X + Polynomial.C (i : ℚ))) * sigPoly s := by
      unfold sigPoly
      rw [Multiset.map_cons, Multiset.prod_cons]
    rw [hcons, Polynomial.rootMultiplicity_mul (mul_ne_zero (factor_ne_zero e) (sigPoly_ne_zero s)),
      rootMultiplicity_factor e r, ih, Multiset.filter_cons]
    by_cases hre : r < e
    · simp [hre, add_comm]
    · simp [hre]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma signature_eq_of_sigPolyVal_eq {s₁ s₂ : Multiset ℕ}
    (hp₁ : ∀ e ∈ s₁, 1 ≤ e) (hp₂ : ∀ e ∈ s₂, 1 ≤ e)
    (heval : ∀ j : ℕ, 1 ≤ j → sigPolyVal s₁ j = sigPolyVal s₂ j) :
    s₁ = s₂ := by
  have hpoly : sigPoly s₁ = sigPoly s₂ := sigPoly_eq_of_eval_eq heval
  have htail : ∀ r : ℕ, (s₁.filter (fun e => r < e)).card = (s₂.filter (fun e => r < e)).card := by
    intro r
    rw [← rootMultiplicity_sigPoly s₁ r, ← rootMultiplicity_sigPoly s₂ r, hpoly]
  ext e
  cases e with
  | zero =>
    have h1 : 0 ∉ s₁ := fun h => by have := hp₁ 0 h; omega
    have h2 : 0 ∉ s₂ := fun h => by have := hp₂ 0 h; omega
    rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]
  | succ e =>
    have hsplit : ∀ s : Multiset ℕ,
        (s.filter (fun x => e < x)).card = s.count (e + 1) + (s.filter (fun x => e + 1 < x)).card := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons x t ih =>
        rw [Multiset.filter_cons, Multiset.filter_cons, Multiset.count_cons]
        by_cases hx1 : e + 1 < x
        · have hx0 : e < x := by omega
          have hne : e + 1 ≠ x := by omega
          simp [hx1, hx0, hne, ih]; omega
        · by_cases hx0 : e < x
          · have heq : e + 1 = x := by omega
            simp [← heq, ih]; omega
          · have hne : e + 1 ≠ x := by omega
            simp [hx1, hx0, hne, ih]
    have h1 := hsplit s₁
    have h2 := hsplit s₂
    have ht0 := htail e
    have ht1 := htail (e + 1)
    omega
end Granvik

namespace Granvik
open Polynomial
noncomputable section

def counts (s : Multiset ℕ) (i : ℕ) : ℤ := sigPolyVal s (i+1)

def gen : ℕ → (ℕ → ℤ) → ℤ[X]
  | 0, f => C (f 0)
  | d+1, f => (1-X)^(d+1) * C (f 0) + X * gen d (fwdDiff 1 f)

lemma gen_bound (d : ℕ) (f : ℕ → ℤ) : (gen d f).natDegree ≤ d := by
  induction d generalizing f with
  | zero => simp [gen]
  | succ d ih =>
    rw [gen]
    apply natDegree_add_le_of_degree_le
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_pow, natDegree_C, add_zero]
      exact (Nat.mul_le_mul_left _ (natDegree_sub_le 1 (X : ℤ[X]) |>.trans
        (by simp : max (1 : ℤ[X]).natDegree X.natDegree ≤ 1))).trans (by simp)
    · exact natDegree_mul_le.trans (by rw [natDegree_X, add_comm]; exact Nat.succ_le_succ (ih _))

lemma count_degree (s : Multiset ℕ) : (sigPoly s).natDegree ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPoly]
  | cons a s ih =>
    simp only [sigPoly, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons] at *
    refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans ?_) ih)
    rw [natDegree_C, zero_add]
    apply (natDegree_prod_le _ _).trans
    simp only [natDegree_X_add_C]; simp

lemma interp_diff {s : Multiset ℕ} {f : ℕ → ℤ} {a : ℚ}
    (h : ∀ i : ℕ, (f i : ℚ) = (sigPoly s).eval (a+i)) :
    (fwdDiff 1)^[s.sum+1] f = 0 := by
  have step (k i : ℕ) : (((fwdDiff 1)^[k] f i : ℤ) : ℚ) =
      (fwdDiff 1)^[k] (sigPoly s).eval (a+i) := by
    induction k generalizing i with
    | zero => exact h i
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [fwdDiff, Int.cast_sub, ih, Nat.cast_add, Nat.cast_one, add_assoc]
  ext i
  have hi := step (s.sum+1) i
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le (count_degree s))] at hi
  simpa using hi

lemma counts_diff (s : Multiset ℕ) : (fwdDiff 1)^[s.sum+1] (counts s) = 0 := by
  refine interp_diff (a := 1) fun i => ?_
  rw [add_comm, ← Nat.cast_succ, sigPoly_eval_nat s (by omega)]
  simp [counts]


lemma gen_tail (d : ℕ) (f : ℕ → ℤ) (hf : (fwdDiff 1)^[d+1] f = 0) :
    gen d f = (1-X)^(d+1) * C (f 0) + X * gen d (fun i => f (i+1)) := by
  induction d generalizing f with
  | zero =>
    have ha : f 1 - f 0 = 0 := congrFun hf 0
    simp only [gen, zero_add, sub_eq_zero.mp ha]
    ring
  | succ d ih =>
    rw [Function.iterate_succ_apply] at hf
    simp only [gen]
    rw [ih _ hf]
    unfold fwdDiff
    simp only [zero_add, map_sub]
    ring

lemma gen_sum {d : ℕ} {f : ℕ → ℤ} {u w z : ℝ}
    (hf : (fwdDiff 1)^[d+1] f = 0)
    (hs : HasSum (fun i : ℕ => w * (f i : ℝ) * u^i) z) :
    w * aeval u (gen d f) = (1-u)^(d+1) * z := by
  induction d generalizing f w z <;> have tail : HasSum (fun i : ℕ => (w*u) * ((fwdDiff 1 f i : ℤ) : ℝ) * u^i)
      (z - w * (f 0 : ℝ) - u*z) := by
    have h := ((hasSum_nat_add_iff' 1).mpr hs).sub (hs.mul_left u)
    simp only [Finset.sum_range_one, pow_zero, mul_one] at h
    refine h.congr_fun fun i => ?_
    simp only [fwdDiff, Int.cast_sub, pow_succ]
    ring
  case zero =>
    change fwdDiff 1 f = 0 at hf
    simp only [hf, Pi.zero_apply, Int.cast_zero, mul_zero, zero_mul] at tail
    have ht := tail.unique hasSum_zero
    simp [gen]
    linarith
  case succ d ih =>
    rw [Function.iterate_succ_apply] at hf
    have h := ih hf tail
    simp only [gen, map_add, map_mul, map_pow, map_sub, map_one, aeval_X, aeval_C,
      algebraMap_int_eq, Int.coe_castRingHom]
    linear_combination h


def radix (s : Multiset ℕ) : ℤ[X] := (1-X)^s.sum - X^2 * gen s.sum (counts s)

lemma radix_eval {s : Multiset ℕ} {u : ℝ} (hp : ∀ e ∈ s, 1 ≤ e) (hn : s ≠ 0)
    (hu : 0 < u) (hv : u < 1) (he : HR s u = 1) : aeval u (radix s) = 0 := by
  have h := (summable_sigPolyVal_norm s hu.le hv).hasSum
  rw [tsum_sigPolyVal_of_HR_eq_one hp hn hu hv he] at h
  have ht := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.sum_range_one, sigPolyVal_zero_of_ne_zero hp hn, Nat.cast_zero,
    zero_mul, sub_zero] at ht
  have hs : HasSum (fun i : ℕ => u * (counts s i : ℝ) * u^i) (u * (1-u))⁻¹ := by
    refine ht.congr_fun fun i => ?_
    simp [counts, pow_succ]
    ring
  have hh := gen_sum (counts_diff s) hs
  rw [pow_succ] at hh
  have : 1-u ≠ 0 := by linarith
  field_simp at hh
  simp only [radix, map_sub, map_pow, map_one, aeval_X, map_mul]
  linear_combination -hh

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def padded (s : Multiset ℕ) (k : ℕ) (i : ℕ) : ℤ :=
  if i < k then 0 else counts s (i-k)

lemma padded_interp {s : Multiset ℕ} {k e : ℕ} (he : e ∈ s) (hk : k ≤ e) (i : ℕ) :
    (padded s k i : ℚ) = (sigPoly s).eval (1-(k : ℚ)+i) := by
  unfold padded
  split_ifs with hi
  · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem he
    rw [Int.cast_zero, sigPoly, Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_mul,
      eval_prod, Finset.prod_eq_zero (Finset.mem_range.mpr (show k-i-1 < e by omega)) ?_,
      mul_zero, zero_mul]
    rw [eval_add, eval_X, eval_C, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  · rw [show 1 - (k : ℚ) + i = ((i-k+1 : ℕ) : ℚ) by
          rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]; ring,
        sigPoly_eval_nat s (by omega)]
    simp [counts]

lemma padded_gen {s : Multiset ℕ} {k e : ℕ} (he : e ∈ s) (hk : k ≤ e) :
    gen s.sum (padded s k) = X^k * gen s.sum (counts s) := by
  induction k with
  | zero => simp [show padded s 0 = counts s by ext i; simp [padded]]
  | succ k ih =>
    have ht : (fun i => padded s (k+1) (i+1)) = padded s k := by
      ext i
      simp [padded]
    rw [gen_tail _ _ (interp_diff (padded_interp he hk)), ht, ih (by omega),
        show padded s (k+1) 0 = 0 by simp [padded], map_zero, mul_zero, zero_add,
        pow_succ', mul_assoc]

lemma gen_const (s : Multiset ℕ) : (gen s.sum (counts s)).eval 0 = 1 := by
  have h (d : ℕ) : (gen d (counts s)).eval 0 = 1 := by
    cases d <;> simp [gen, counts, sigPolyVal_one]
  exact h _

lemma gen_short {s : Multiset ℕ} {e : ℕ} (he : e ∈ s) :
    e + (gen s.sum (counts s)).natDegree ≤ s.sum := by
  have h := gen_bound s.sum (padded s e)
  have hne : gen s.sum (counts s) ≠ 0 := by
    intro hz
    have := gen_const s
    simp [hz] at this
  rw [padded_gen he le_rfl, natDegree_mul (pow_ne_zero _ X_ne_zero) hne, natDegree_X_pow] at h
  exact h

lemma integral_reciprocal {s : Multiset ℕ} {e : ℕ} {u : ℝ}
    (he : e ∈ s) (he3 : 3 ≤ e) (hz : aeval u (radix s) = 0) : IsIntegral ℤ u := by
  let q : ℤ[X] := (-1)^s.sum * (X^2 * gen s.sum (counts s))
  have hlt : q.natDegree < ((X - C 1 : ℤ[X])^s.sum).natDegree := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    have hb := gen_short he
    unfold q
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_pow, natDegree_neg, natDegree_one, mul_zero, zero_add]
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_X_pow]
    omega
  refine ⟨_, ((monic_X_sub_C (1 : ℤ)).pow s.sum).sub_of_left (degree_lt_degree hlt), ?_⟩
  change aeval u ((X-C 1 : ℤ[X])^s.sum - q) = 0
  rw [show (X-C 1 : ℤ[X])^s.sum - q = (-1)^s.sum * radix s by
        rw [radix, mul_sub, ← mul_pow, C_1]; simp [q], map_mul, hz, mul_zero]


lemma min_degree {u : ℝ} (hu : 0 < u) (hv : u < 1) (hi : IsIntegral ℤ u) :
    2 ≤ (minpoly ℤ u).natDegree := by
  have hp := minpoly.natDegree_pos hi
  by_contra! h
  obtain ⟨z, hz⟩ := minpoly.natDegree_eq_one_iff.mp
    (show (minpoly ℤ u).natDegree = 1 by omega)
  change (z : ℝ) = u at hz
  rw [← hz] at hu hv
  have h1 : 0 < z := by exact_mod_cast hu
  have h2 : z < 1 := by exact_mod_cast hv
  omega

lemma common_mod {s t : Multiset ℕ} {u : ℝ} (hu : 0 < u) (hv : u < 1)
    (hi : IsIntegral ℤ u) (hs : aeval u (radix s) = 0) (ht : aeval u (radix t) = 0)
    (p : ℕ) [Fact p.Prime] :
    ∃ q : (ZMod p)[X], q.Monic ∧ 2 ≤ q.natDegree ∧
      q ∣ (radix s).map (Int.castRingHom (ZMod p)) ∧
      q ∣ (radix t).map (Int.castRingHom (ZMod p)) := by
  let φ := Int.castRingHom (ZMod p)
  have hm := minpoly.monic hi
  exact ⟨_, hm.map φ, (hm.natDegree_map φ).symm ▸ min_degree hu hv hi,
    Polynomial.map_dvd φ (minpoly.isIntegrallyClosed_dvd hi hs),
    Polynomial.map_dvd φ (minpoly.isIntegrallyClosed_dvd hi ht)⟩

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma low_and (a b : ℕ) :
    a &&& b = 0 ↔ (a % 2 = 0 ∨ b % 2 = 0) ∧ a / 2 &&& b / 2 = 0 := by
  have h : (a &&& b) % 2 = 1 ↔ a % 2 = 1 ∧ b % 2 = 1 := by
    simpa [Nat.testBit_zero] using congrArg (fun x : Bool => x = true) (Nat.testBit_and a b 0)
  rw [← Nat.and_div_two]
  omega

lemma choose_binary (a j : ℕ) :
    ((a+j).choose a : ZMod 2) = if a &&& j = 0 then 1 else 0 := by
  induction a using Nat.strong_induction_on generalizing j with
  | h a ih =>
    by_cases h0 : a = 0
    · simp [h0]
    have h := (ZMod.natCast_eq_natCast_iff _ _ 2).mpr
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := a+j) (k := a) (p := 2))
    rw [h, Nat.cast_mul]
    simp only [low_and a j]
    by_cases ha : a % 2 = 0
    · rw [ha, Nat.choose_zero_right, show (a+j)/2 = a/2+j/2 by omega, ih _ (by omega)]
      simp
    · rw [show a % 2 = 1 by omega]
      by_cases hj : j % 2 = 0
      · rw [show (a+j)%2 = 1 by omega, show (a+j)/2 = a/2+j/2 by omega, ih _ (by omega)]
        simp [hj]
      · rw [show (a+j)%2 = 0 by omega]
        simp [hj]

local instance : Std.Commutative (fun x y : ℕ => x ||| y) := ⟨Nat.or_comm⟩
local instance : Std.Associative (fun x y : ℕ => x ||| y) := ⟨Nat.or_assoc⟩

def bits (s : Multiset ℕ) : ℕ := s.fold (fun x y => x ||| y) 0

lemma bits_cons (a : ℕ) (s : Multiset ℕ) : bits (a ::ₘ s) = a ||| bits s :=
  Multiset.fold_cons_left _ _ _ _

lemma or_zero (a b : ℕ) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h' (i : ℕ) := congrArg (fun n : ℕ => n.testBit i) h
    simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at h'
    exact ⟨Nat.eq_of_testBit_eq (fun i => by simpa using (h' i).1),
      Nat.eq_of_testBit_eq (fun i => by simpa using (h' i).2)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

lemma counts_bits (s : Multiset ℕ) (j : ℕ) :
    (counts s j : ZMod 2) = if bits s &&& j = 0 then 1 else 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [bits, counts, sigPolyVal]
  | cons a s ih =>
    have hc : counts (a ::ₘ s) j = ((a+j).choose a : ℤ) * counts s j := by
      simp [counts, sigPolyVal, ← Nat.add_assoc]
    rw [hc, Int.cast_mul, Int.cast_natCast, ih, choose_binary, bits_cons,
        Nat.and_comm (a ||| _), Nat.and_or_distrib_left]
    simp only [or_zero, Nat.and_comm j a,
        Nat.and_comm j (bits s)]
    split_ifs <;> simp_all


lemma or_bound (a b : ℕ) : a ||| b ≤ a+b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · simp [ha]
    have h := ih (a/2) (by omega) (b/2)
    rw [← Nat.or_div_two] at h
    have h' : (a ||| b) % 2 = 1 ↔ a % 2 = 1 ∨ b % 2 = 1 := by
      simpa [Nat.testBit_zero] using congrArg (fun x : Bool => x = true) (Nat.testBit_or a b 0)
    omega

lemma bits_le (s : Multiset ℕ) : bits s ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [bits]
  | cons a s ih =>
    rw [bits_cons, Multiset.sum_cons]
    exact (or_bound _ _).trans (Nat.add_le_add_left ih _)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma flat_diff (a d : ℕ) (ha : a ≤ d) :
    (fwdDiff 1)^[d+1] (counts {a}) = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ha
  have h := counts_diff {a}
  rw [Multiset.sum_singleton] at h
  rw [show a+k+1 = k+(a+1) by omega, Function.iterate_add_apply, h]
  exact Function.iterate_fixed (show fwdDiff 1 (0 : ℕ → ℤ) = 0 by ext; simp [fwdDiff]) _

lemma single_gen (a d : ℕ) (ha : a ≤ d) :
    gen d (counts {a}) = (1-X)^(d-a) := by
  induction d generalizing a with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp [gen, counts, sigPolyVal_one]
  | succ d ih =>
    cases a with
    | zero =>
      have hz (m : ℕ) : gen m (fun _ => 0) = 0 := by
        induction m with
        | zero => simp [gen]
        | succ m h =>
          rw [gen, show fwdDiff 1 (fun _ : ℕ => (0 : ℤ)) = (fun _ => 0) by ext; simp [fwdDiff], h]
          simp
      rw [gen, show fwdDiff 1 (counts {0}) = (fun _ => 0) by
            ext; simp [fwdDiff, counts, sigPolyVal], hz]
      simp [counts, sigPolyVal_one]
    | succ a =>
      have h : fwdDiff 1 (counts {a+1}) = fun i => counts {a} (i+1) := by
        ext i
        have hh := Nat.choose_succ_succ (a+1+i) a
        simp only [fwdDiff, counts, sigPolyVal_singleton,
          show ∀ a b : ℕ, a+(b+1)-1 = a+b by intros; omega]
        rw [← Nat.add_assoc, hh, show a+(i+1) = a+1+i by omega]
        simp [Nat.succ_eq_add_one]
      rw [gen, h, Nat.succ_sub_succ, ← ih a (by omega),
        gen_tail d (counts {a}) (flat_diff _ _ (by omega))]
      simp [counts, sigPolyVal_one]

lemma gen_mod {p : ℕ} {f g : ℕ → ℤ} (h : ∀ i, (f i : ZMod p) = (g i : ZMod p)) (d : ℕ) :
    (gen d f).map (Int.castRingHom (ZMod p)) = (gen d g).map (Int.castRingHom (ZMod p)) := by
  induction d generalizing f g with
  | zero => simp only [gen, map_C, Int.coe_castRingHom, h]
  | succ d ih =>
    have he : ∀ i, ((fwdDiff 1 f i : ℤ) : ZMod p) = ((fwdDiff 1 g i : ℤ) : ZMod p) := by
      simp [fwdDiff, h]
    simp only [gen, Polynomial.map_add, Polynomial.map_mul, map_C, Int.coe_castRingHom,
      h, ih he]

lemma radix_mod_two (s : Multiset ℕ) :
    (radix s).map (Int.castRingHom (ZMod 2)) =
      (1-X)^(s.sum-bits s) * ((1-X)^bits s - X^2) := by
  have hc (i : ℕ) : (counts s i : ZMod 2) = (counts {bits s} i : ZMod 2) := by
    rw [counts_bits, counts_bits]
    rw [show bits {bits s} = bits s by rw [show ({bits s} : Multiset ℕ) = bits s ::ₘ 0 from rfl, bits_cons]; simp [bits]]
  rw [radix, Polynomial.map_sub, Polynomial.map_mul, gen_mod hc, single_gen _ _ (bits_le s)]
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, map_X, mul_sub,
    ← pow_add, Nat.sub_add_cancel (bits_le s), mul_comm (X^2)]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma prime_to_X {s : Multiset ℕ} {p : ℕ} {q : (ZMod p)[X]}
    (h : q ∣ (radix s).map (Int.castRingHom (ZMod p))) : IsCoprime q X := by
  obtain ⟨g,hg⟩ := h
  have hx : X ∣ (1 - q*g) := by
    rw [← hg, X_dvd_iff, coeff_zero_eq_eval_zero]
    simp [radix]
  obtain ⟨r,hr⟩ := hx
  exact ⟨g, r, by rw [mul_comm, mul_comm r, ← hr]; ring⟩

lemma two_bound {s t : Multiset ℕ} {k : ℕ} (hd : s.sum = t.sum)
    (hk : bits s = bits t + 2^k) {q : (ZMod 2)[X]}
    (hs : q ∣ (radix s).map (Int.castRingHom (ZMod 2)))
    (ht : q ∣ (radix t).map (Int.castRingHom (ZMod 2))) :
    q ∣ (1-X)^(s.sum - bits s) := by
  have hc := prime_to_X hs
  have h1 := bits_le s
  have h2 := bits_le t
  rw [radix_mod_two, mul_sub, ← pow_add, Nat.sub_add_cancel h1] at hs
  rw [radix_mod_two, mul_sub, ← pow_add, Nat.sub_add_cancel h2,
    ← hd, show s.sum - bits t = s.sum - bits s + 2^k by omega, pow_add,
    sub_pow_char_pow (p := 2) _ _ k, one_pow] at ht
  apply (show IsCoprime q (X^(2+2^k)) from hc.pow_right).dvd_of_dvd_mul_right
  convert dvd_sub ht hs using 1
  rw [pow_add]
  ring

lemma exclude_two {s t : Multiset ℕ} {u : ℝ} {k : ℕ}
    (hd : s.sum = t.sum) (hk : bits s = bits t + 2^k) (hmax : s.sum ≤ bits s + 1)
    (hu : 0 < u) (hv : u < 1) (hi : IsIntegral ℤ u)
    (hs : aeval u (radix s) = 0) (ht : aeval u (radix t) = 0) : False := by
  obtain ⟨q, _, hq, h1, h2⟩ := common_mod hu hv hi hs ht 2
  have hx : (1-X : (ZMod 2)[X]) ≠ 0 := by
    rw [← neg_sub, neg_ne_zero, ← C_1]
    exact X_sub_C_ne_zero _
  have hb := natDegree_le_of_dvd (two_bound hd hk h1 h2) (pow_ne_zero _ hx)
  rw [natDegree_pow, ← neg_sub, natDegree_neg, ← C_1, natDegree_X_sub_C, mul_one] at hb
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma pair_formula {s : Multiset ℕ} (hp : ∀ e ∈ s, 1 ≤ e) (hb : ∀ e ∈ s, e ≤ 2)
    {j : ℕ} (hj : 1 ≤ j) :
    (sigPolyVal s j : ℝ) = (j : ℝ)^s.sum * (((j : ℝ)+1)/(2*j))^(s.count 2) := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons a s ih =>
    have ha := hp a (Multiset.mem_cons_self _ _)
    have hu := hb a (Multiset.mem_cons_self _ _)
    have ht := ih (fun e he => hp e (Multiset.mem_cons_of_mem he))
      (fun e he => hb e (Multiset.mem_cons_of_mem he))
    have hc : sigPolyVal (a ::ₘ s) j = (a+j-1).choose a * sigPolyVal s j := by
      simp [sigPolyVal]
    rw [hc, Nat.cast_mul, ht, Multiset.sum_cons, pow_add, Multiset.count_cons]
    rcases show a = 1 ∨ a = 2 by omega with rfl | rfl
    · simp [show 1+j-1 = j by omega, mul_assoc]
    · rw [show 2+j-1 = j+1 by omega]
      have he : (((j+1).choose 2 : ℕ) : ℝ) * 2 = (j+1 : ℝ)*j := by
        have h := (Nat.add_one_mul_choose_eq j 1).symm
        rw [Nat.choose_one_right] at h
        exact_mod_cast h
      have hj' : (j : ℝ) ≠ 0 := by positivity
      simp only [if_true, pow_succ]
      field_simp
      linear_combination he

structure MatchAt (s t : Multiset ℕ) (u : ℝ) : Prop where
  hs : ∀ e ∈ s, 1 ≤ e
  ht : ∀ e ∈ t, 1 ≤ e
  sn : s ≠ 0
  tn : t ≠ 0
  hd : s.sum = t.sum
  ne : s ≠ t
  hu : 0 < u
  hv : u < 1
  es : HR s u = 1
  et : HR t u = 1

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.flip (h : MatchAt s t u) : MatchAt t s u :=
  ⟨h.ht, h.hs, h.tn, h.sn, h.hd.symm, h.ne.symm, h.hu, h.hv, h.et, h.es⟩

lemma MatchAt.above (h : MatchAt s t u) :
    ∃ j : ℕ, 1 ≤ j ∧ sigPolyVal t j < sigPolyVal s j := by
  by_contra! hle
  have ho (i : ℕ) : sigPolyVal s i ≤ sigPolyVal t i := by
    cases i with
    | zero => simp [sigPolyVal_zero_of_ne_zero h.hs h.sn, sigPolyVal_zero_of_ne_zero h.ht h.tn]
    | succ i => exact hle _ (by omega)
  apply h.ne
  apply signature_eq_of_sigPolyVal_eq h.hs h.ht
  intro j _
  refine (ho j).eq_of_not_lt (fun hj => ?_)
  have hs := summable_sigPolyVal_norm s h.hu.le h.hv
  have ht := summable_sigPolyVal_norm t h.hu.le h.hv
  have he := Summable.tsum_lt_tsum (i := j)
    (fun i => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ho i)) (pow_nonneg h.hu.le i))
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hj) (pow_pos h.hu j)) hs ht
  rw [tsum_sigPolyVal_of_HR_eq_one h.hs h.sn h.hu h.hv h.es,
    tsum_sigPolyVal_of_HR_eq_one h.ht h.tn h.hu h.hv h.et] at he
  exact lt_irrefl _ he

lemma MatchAt.fewer (h : MatchAt s t u) (hs : ∀ e ∈ s, e ≤ 2) (ht : ∀ e ∈ t, e ≤ 2) :
    s.count 2 < t.count 2 := by
  obtain ⟨j,hj,hlt⟩ := h.above
  have hx : (sigPolyVal t j : ℝ) < sigPolyVal s j := by exact_mod_cast hlt
  rw [pair_formula h.hs hs hj, pair_formula h.ht ht hj, h.hd] at hx
  by_contra! hc
  apply hx.not_ge
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_of_le_one (by positivity) _ hc
  rw [div_le_iff₀ (by positivity)]
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  linarith

lemma MatchAt.integral (h : MatchAt s t u) : IsIntegral ℤ u := by
  by_cases hs : ∀ e ∈ s, e ≤ 2
  · by_cases ht : ∀ e ∈ t, e ≤ 2
    · exact ((h.fewer hs ht).not_ge (h.flip.fewer ht hs).le).elim
    push Not at ht
    obtain ⟨e,he,hl⟩ := ht
    exact integral_reciprocal he hl (radix_eval h.ht h.tn h.hu h.hv h.et)
  push Not at hs
  obtain ⟨e,he,hl⟩ := hs
  exact integral_reciprocal he hl (radix_eval h.hs h.sn h.hu h.hv h.es)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.common (h : MatchAt s t u) (p : ℕ) [Fact p.Prime] :
    ∃ q : (ZMod p)[X], q.Monic ∧ 2 ≤ q.natDegree ∧
      q ∣ (radix s).map (Int.castRingHom (ZMod p)) ∧
      q ∣ (radix t).map (Int.castRingHom (ZMod p)) :=
  common_mod h.hu h.hv h.integral (radix_eval h.hs h.sn h.hu h.hv h.es)
    (radix_eval h.ht h.tn h.hu h.hv h.et) p

lemma MatchAt.deficit (h : MatchAt s t u) {k : ℕ} (hk : bits s = bits t + 2^k) :
    bits s + 2 ≤ s.sum := by
  by_contra! hmax
  exact exclude_two h.hd hk (by omega) h.hu h.hv h.integral
    (radix_eval h.hs h.sn h.hu h.hv h.es) (radix_eval h.ht h.tn h.hu h.hv h.et)

lemma sig_total (n : ℕ) (hn : 0 < n) : (signature n).sum = 0 ↔ n = 1 := by
  rw [← signature_eq_zero_iff hn]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  by_contra hne
  obtain ⟨e,he⟩ := Multiset.exists_mem_of_ne_zero hne
  have hh := Multiset.sum_eq_zero_iff.mp h e he
  have h1 := signature_pos he
  omega

lemma at_radius {n : ℕ} (hn : 2 ≤ n) : ∃ u : ℝ, 0 < u ∧ u < 1 ∧
    HR (signature n) u = 1 ∧ b n = u⁻¹ := by
  have hne : signature n ≠ 0 := by rw [Ne, signature_eq_zero_iff (by omega)]; omega
  obtain ⟨u,⟨hu,hv,he⟩,_⟩ := exists_unique_HR_root (fun _ => signature_pos) hne
  exact ⟨u,hu,hv,he,b_eq_inv_of_HR_eq_one hn hu hv he⟩

lemma possible_match {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hd : (signature m).sum = (signature n).sum) (hr : b m = b n)
    (hne : signature m ≠ signature n) : ∃ u, MatchAt (signature m) (signature n) u := by
  have he : m = 1 ↔ n = 1 := by rw [← sig_total _ hm, hd, sig_total _ hn]
  have hm' : 2 ≤ m := by
    by_contra! h
    exact hne (congrArg signature (by omega))
  have hn' : 2 ≤ n := by omega
  obtain ⟨u, hu, hv, hs, h1⟩ := at_radius hm'
  obtain ⟨v, _, _, ht, h2⟩ := at_radius hn'
  rw [h1,h2,inv_inj] at hr
  subst v
  refine ⟨u, fun _ => signature_pos, fun _ => signature_pos, ?_, ?_, hd, hne, hu, hv, hs, ht⟩
  · rw [Ne, signature_eq_zero_iff hm]; omega
  · rw [Ne, signature_eq_zero_iff hn]; omega

lemma sufficient (h : ∀ s t u, MatchAt s t u → False) : OMA.R_oeis_a275345_R1.H2 := by
  intro m n hm hn hd B' r hr
  have he : b m = b n := by
    rw [radius_normalized hm, radius_normalized hn]
    exact congrArg (fun x : NNReal => (x : ℝ)) hr
  by_contra hne
  obtain ⟨u,hu⟩ := possible_match hm hn hd he hne
  exact h _ _ _ hu

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ}

lemma offset_diff (s : Multiset ℕ) (r : ℕ) :
    (fwdDiff 1)^[s.sum+1] (fun i => counts s (r+i)) = 0 := by
  refine interp_diff (a := (r : ℚ)+1) fun i => ?_
  rw [show (r : ℚ) + 1 + i = ((r+i+1 : ℕ) : ℚ) by push_cast; ring,
      sigPoly_eval_nat s (by omega)]
  simp [counts]

def offsetGen (s : Multiset ℕ) (r : ℕ) := gen s.sum (fun i => counts s (r+i))

lemma offset_step (s : Multiset ℕ) (r : ℕ) :
    offsetGen s r = (1-X)^(s.sum+1) * C (counts s r) + X * offsetGen s (r+1) := by
  unfold offsetGen
  rw [gen_tail _ _ (offset_diff s r)]
  simp only [add_zero, add_assoc, add_comm 1]

lemma offset_zero (s : Multiset ℕ) (r : ℕ) :
    (offsetGen s r).eval 0 = counts s r := by
  rw [offset_step]
  simp

lemma offset_base (s : Multiset ℕ) : offsetGen s 0 = gen s.sum (counts s) := by
  simp [offsetGen]

lemma MatchAt.gen_ne (h : MatchAt s t u) : gen s.sum (counts s) ≠ gen t.sum (counts t) := by
  intro he
  have hall (r : ℕ) : offsetGen s r = offsetGen t r := by
    induction r with
    | zero => rwa [offset_base, offset_base]
    | succ r ih =>
      have hh := congrArg (eval 0) ih
      rw [offset_zero, offset_zero] at hh
      rw [offset_step s r, offset_step t r, h.hd, hh] at ih
      exact mul_left_cancel₀ X_ne_zero (add_left_cancel ih)
  apply h.ne
  apply signature_eq_of_sigPolyVal_eq h.hs h.ht
  rintro (_|r) hr
  · omega
  have hh := congrArg (eval 0) (hall r)
  rw [offset_zero, offset_zero] at hh
  simpa [counts] using hh

lemma offset_gap (hd : s.sum = t.sum) {r : ℕ}
    (hr : ∀ i < r, counts s i = counts t i) :
    gen s.sum (counts s) - gen t.sum (counts t) =
      X^r * (offsetGen s r - offsetGen t r) := by
  induction r with
  | zero => simp [offset_base]
  | succ r ih =>
    rw [ih (fun i hi => hr i (by omega)), offset_step s r, offset_step t r, hd,
      hr r (by omega), add_sub_add_left_eq_sub, ← mul_sub, pow_succ, mul_assoc]

lemma MatchAt.gen_eval (h : MatchAt s t u) :
    aeval u (gen s.sum (counts s)) = aeval u (gen t.sum (counts t)) := by
  have hs := radix_eval h.hs h.sn h.hu h.hv h.es
  have ht := radix_eval h.ht h.tn h.hu h.hv h.et
  unfold radix at hs ht
  rw [show (1-X : ℤ[X])^s.sum = (1-X)^t.sum by rw [h.hd]] at hs
  simp only [map_sub, sub_eq_zero, map_mul, map_pow, aeval_X] at hs ht
  exact mul_left_cancel₀ (pow_ne_zero _ h.hu.ne') (hs.symm.trans ht)

lemma MatchAt.upper (h : MatchAt s t u) {a b r : ℕ} (ha : a ∈ s) (hb : b ∈ t)
    (hr : ∀ i < r, counts s i = counts t i) :
    (minpoly ℤ u).natDegree + r + min a b ≤ s.sum := by
  have he := offset_gap h.hd hr
  have hn : offsetGen s r - offsetGen t r ≠ 0 := by
    intro hz
    exact h.gen_ne (sub_eq_zero.mp (he.trans (by rw [hz, mul_zero])))
  have hv := congrArg (aeval u) he
  rw [map_sub, h.gen_eval, sub_self, map_mul, map_pow, aeval_X] at hv
  have hz := (mul_eq_zero.mp hv.symm).resolve_left (pow_ne_zero _ h.hu.ne')
  have hdeg := natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd h.integral hz) hn
  have hd := natDegree_sub_le (gen s.sum (counts s)) (gen t.sum (counts t))
  rw [he, natDegree_mul (pow_ne_zero _ X_ne_zero) hn, natDegree_X_pow] at hd
  have h1 := gen_short ha
  have h2 := gen_short hb
  have ht := h.hd
  omega


lemma MatchAt.shorter (h : MatchAt s t u) {a b : ℕ} (ha : a ∈ s) (hb : b ∈ t) :
    (minpoly ℤ u).natDegree + min a b < s.sum := by
  have h1 : ∀ i < 1, counts s i = counts t i := by
    intro i hi
    obtain rfl : i = 0 := by omega
    simp [counts, sigPolyVal_one]
  have := h.upper ha hb h1
  omega

lemma MatchAt.reducible (h : MatchAt s t u) {a : ℕ} (ha : a ∈ s) (h3 : 3 ≤ a) :
    ¬ Irreducible (radix s) := by
  intro hi
  have hh := minpoly.isIntegrallyClosed_dvd h.integral (radix_eval h.hs h.sn h.hu h.hv h.es)
  have hm := min_degree h.hu h.hv h.integral
  have hne := minpoly.ne_zero h.integral
  have hdeg : (radix s).natDegree = s.sum := by
    have hy : ((1-X : ℤ[X]) ^ s.sum).natDegree = s.sum := by
      rw [natDegree_pow, ← neg_sub, natDegree_neg, ← C_1, natDegree_X_sub_C, mul_one]
    have hl : (X^2 * gen s.sum (counts s)).natDegree < ((1-X : ℤ[X])^s.sum).natDegree := by
      rw [hy]
      refine lt_of_le_of_lt natDegree_mul_le ?_
      rw [natDegree_X_pow]
      have := gen_short ha
      omega
    rw [radix, natDegree_sub_eq_left_of_natDegree_lt hl, hy]
  obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero h.tn
  have hb' := h.shorter ha hb
  rcases hi.dvd_iff.mp hh with hunit | hassoc
  · have := natDegree_eq_zero_of_isUnit hunit
    omega
  · have := natDegree_le_of_dvd hassoc.dvd hne
    omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def denominator (s : Multiset ℕ) := (s.map Nat.factorial).prod

lemma count_exact (s : Multiset ℕ) : (sigPoly s).natDegree = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPoly]
  | cons a s ih =>
    have h (i : ℕ) (_ : i ∈ Finset.range a) : (X + C (i : ℚ)) ≠ 0 := by
      simpa using X_sub_C_ne_zero (-(i : ℚ))
    have hn := sigPoly_ne_zero s
    unfold sigPoly at ih hn ⊢
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      natDegree_mul (factor_ne_zero a) hn, ih,
      natDegree_mul (C_ne_zero.mpr (inv_ne_zero (by positivity))) (Finset.prod_ne_zero_iff.mpr h),
      natDegree_C, zero_add, natDegree_prod _ _ h]
    simp only [natDegree_X_add_C]
    simp

lemma leading_count (s : Multiset ℕ) : (sigPoly s).leadingCoeff * (denominator s : ℚ) = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPoly, denominator]
  | cons a s ih =>
    unfold sigPoly denominator at ih ⊢
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Nat.cast_mul, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_prod]
    simp only [leadingCoeff_X_add_C, Finset.prod_const_one, mul_one]
    rw [mul_mul_mul_comm, inv_mul_cancel₀ (by positivity), one_mul, ih]

lemma gen_at_one (d : ℕ) (f : ℕ → ℤ) :
    (gen d f).eval 1 = (fwdDiff 1)^[d] f 0 := by
  induction d generalizing f with
  | zero => simp [gen]
  | succ d ih => simp [gen, Function.iterate_succ_apply, ih]

lemma count_discrete (s : Multiset ℕ) (k i : ℕ) :
    (((fwdDiff 1)^[k] (counts s) i : ℤ) : ℚ) =
      (fwdDiff 1)^[k] (sigPoly s).eval ((i : ℚ)+1) := by
  induction k generalizing i with
  | zero =>
    simp only [Function.iterate_zero_apply, ← Nat.cast_succ, sigPoly_eval_nat s (Nat.succ_pos i)]
    simp [counts]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [fwdDiff, Int.cast_sub, ih, Nat.cast_add, Nat.cast_one]

lemma top_count (s : Multiset ℕ) :
    (gen s.sum (counts s)).eval 1 * (denominator s : ℤ) = s.sum.factorial := by
  rw [gen_at_one]
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, count_discrete, ← count_exact s,
    Polynomial.fwdDiff_iter_degree_eq_factorial, Pi.smul_apply, smul_eq_mul,
    count_exact, Int.cast_natCast, Int.cast_natCast]
  rw [mul_right_comm, leading_count, one_mul]
  simp


lemma radix_at_one {s : Multiset ℕ} (hd : 0 < s.sum) :
    (radix s).eval 1 * (denominator s : ℤ) = -(s.sum.factorial : ℤ) := by
  simp [radix, zero_pow hd.ne', top_count]

lemma radix_at_zero (s : Multiset ℕ) : (radix s).eval 0 = 1 := by
  simp [radix]

lemma factor_unit {s : Multiset ℕ} {q : ℤ[X]} (hq : q ∣ radix s) :
    IsUnit (q.eval 0) := by
  obtain ⟨g,hg⟩ := hq
  have h := radix_at_zero s
  rw [hg, eval_mul] at h
  exact isUnit_iff_dvd_one.mpr ⟨_,h.symm⟩

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def red (p : ℕ) (q : ℤ[X]) := q.map (Int.castRingHom (ZMod p))

lemma red_one (p : ℕ) (q : ℤ[X]) : (red p q).eval 1 = 0 ↔ (p : ℤ) ∣ q.eval 1 := by
  have h := eval_map_apply (p := q) (Int.castRingHom (ZMod p)) 1
  rw [map_one, Int.coe_castRingHom] at h
  rw [red, h, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma avoid_one {q : (ZMod p)[X]} (h : q.eval 1 ≠ 0) : IsCoprime (1-X) q := by
  have hc := (irreducible_X_sub_C (1 : ZMod p)).coprime_iff_not_dvd.mpr
    (mt dvd_iff_isRoot.mp h)
  rw [C_1] at hc
  rw [← neg_sub]
  exact hc.neg_left

lemma ramified_factor {F Q : ℤ[X]} (hd : Q ∣ F) (hp : ¬ (p : ℤ)^2 ∣ F.eval 1)
    (hq : (p : ℤ) ∣ Q.eval 1) {k : ℕ} (hk : (1-X)^k ∣ red p F) :
    (1-X)^k ∣ red p Q := by
  obtain ⟨R,rfl⟩ := hd
  have hn : ¬ (p : ℤ) ∣ R.eval 1 := by
    intro hr
    apply hp
    rw [eval_mul, sq]
    exact mul_dvd_mul hq hr
  have hc := avoid_one (mt (red_one p R).mp hn)
  rw [show red p (Q*R) = red p Q * red p R from Polynomial.map_mul _] at hk
  exact hc.pow_left.dvd_of_dvd_mul_right hk

lemma vanishes_one {Q : ℤ[X]} (hm : Q.Monic) (hdeg : 0 < Q.natDegree) {k : ℕ}
    (hk : red p Q ∣ (1-X)^k) : (p : ℤ) ∣ Q.eval 1 := by
  by_contra h
  have hc := avoid_one (mt (red_one p Q).mp h)
  have hunit : IsUnit (red p Q) := by
    rw [isUnit_iff_dvd_one]
    exact hc.symm.pow_right.dvd_of_dvd_mul_left (by rw [mul_one]; exact hk)
  have hd := natDegree_eq_zero_of_isUnit hunit
  rw [red, hm.natDegree_map] at hd
  omega

lemma degree_at_one {F Q : ℤ[X]} (hd : Q ∣ F) (hm : Q.Monic) (hdeg : 0 < Q.natDegree)
    (hp : ¬ (p : ℤ)^2 ∣ F.eval 1) {k : ℕ}
    (hf : (1-X)^k ∣ red p F) (hq : red p Q ∣ (1-X)^k) : Q.natDegree = k := by
  have hv := vanishes_one hm hdeg hq
  have hr := ramified_factor hd hp hv hf
  have hx : (1-X : (ZMod p)[X]) ≠ 0 := by
    rw [← neg_sub, neg_ne_zero, ← C_1]
    exact X_sub_C_ne_zero _
  have he := le_antisymm (natDegree_le_of_dvd hq (pow_ne_zero _ hx))
    (natDegree_le_of_dvd hr (hm.map _).ne_zero)
  rw [red, hm.natDegree_map, natDegree_pow, ← neg_sub, natDegree_neg, ← C_1,
    natDegree_X_sub_C, mul_one] at he
  exact he


variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.left_dvd (h : MatchAt s t u) : minpoly ℤ u ∣ radix s :=
  minpoly.isIntegrallyClosed_dvd h.integral (radix_eval h.hs h.sn h.hu h.hv h.es)

lemma MatchAt.red_dvd (h : MatchAt s t u) (p : ℕ) :
    red p (minpoly ℤ u) ∣ red p (radix s) :=
  Polynomial.map_dvd _ h.left_dvd

lemma MatchAt.bits_pow (h : MatchAt s t u) {k : ℕ} (hk : bits s = bits t + 2^k) :
    red 2 (minpoly ℤ u) ∣ (1-X)^(s.sum - bits s) :=
  two_bound h.hd hk (h.red_dvd 2) (h.flip.red_dvd 2)

lemma MatchAt.two_degree (h : MatchAt s t u) {k : ℕ} (hk : bits s = bits t + 2^k)
    (hv : ¬ (2:ℤ)^2 ∣ (radix s).eval 1) :
    (minpoly ℤ u).natDegree = s.sum - bits s := by
  refine degree_at_one h.left_dvd (minpoly.monic h.integral)
    (minpoly.natDegree_pos h.integral) (p := 2) (by simpa using hv) ?_ (h.bits_pow hk)
  rw [red, radix_mod_two]
  exact dvd_mul_right _ _

lemma MatchAt.four_dvd (h : MatchAt s t u) {k : ℕ} (hk : bits s = bits t + 2^k) :
    (2:ℤ)^2 ∣ (radix t).eval 1 := by
  by_contra hn
  have hp := h.bits_pow hk
  have hl := bits_le s
  have hd := h.hd
  have hlt : bits t < bits s := by rw [hk]; exact Nat.lt_add_of_pos_right (by positivity)
  have hv := vanishes_one (minpoly.monic h.integral) (minpoly.natDegree_pos h.integral) hp
  have hf : (1-X)^(t.sum - bits t) ∣ red 2 (radix t) := by
    rw [red, radix_mod_two]
    exact dvd_mul_right _ _
  have hh := ramified_factor h.flip.left_dvd (by simpa using hn) hv hf
  have hx : (1-X : (ZMod 2)[X]) ≠ 0 := by
    rw [← neg_sub, neg_ne_zero, ← C_1]
    exact X_sub_C_ne_zero _
  have hle := natDegree_le_of_dvd (hh.trans hp) (pow_ne_zero _ hx)
  rw [natDegree_pow, natDegree_pow, ← neg_sub, natDegree_neg, ← C_1, natDegree_X_sub_C,
    mul_one, mul_one] at hle
  have : 0 < 2^k := by positivity
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s : Multiset ℕ} {p : ℕ} [Fact p.Prime]

lemma counts_cons (a : ℕ) (s : Multiset ℕ) (j : ℕ) :
    counts (a ::ₘ s) j = ((a+j).choose a : ℤ) * counts s j := by
  simp [counts, sigPolyVal, ← Nat.add_assoc]

lemma lucas_low {a : ℕ} (ha : a < p) (n : ℕ) :
    (n.choose a : ZMod p) = ((n%p).choose a : ZMod p) := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := a) (p := p))
  simpa [Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha] using h

lemma periodic_counts (hp : ∀ e ∈ s, e < p) (i : ℕ) :
    (counts s (p+i) : ZMod p) = (counts s i : ZMod p) := by
  induction s using Multiset.induction_on with
  | empty => simp [counts,sigPolyVal]
  | cons a s ih =>
    have ha := hp a (Multiset.mem_cons_self _ _)
    rw [counts_cons, counts_cons, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, ih (fun e he => hp e (Multiset.mem_cons_of_mem he)),
      lucas_low ha, lucas_low ha (a+i), show a+(p+i) = p+(a+i) by omega, Nat.add_mod_left]

def chunk (s : Multiset ℕ) (r : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range r, C (counts s i) * X^i

lemma chunk_sum (s : Multiset ℕ) (r : ℕ) :
    gen s.sum (counts s) = (1-X)^(s.sum+1) * chunk s r + X^r * offsetGen s r := by
  induction r with
  | zero => simp [chunk,offset_base]
  | succ r ih =>
    rw [ih, offset_step]
    unfold chunk
    rw [Finset.sum_range_succ]
    ring

lemma chunk_red (hp : ∀ e ∈ s, e < p) (hd : p ≤ s.sum + 1) :
    red p (gen s.sum (counts s)) = (1-X)^(s.sum+1-p) * red p (chunk s p) := by
  have ht : red p (offsetGen s p) = red p (gen s.sum (counts s)) :=
    gen_mod (periodic_counts hp) _
  have hc := congrArg (red p) (chunk_sum s p)
  unfold red at hc ht
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    map_X, Polynomial.map_one, ht] at hc
  have hx : (1-X : (ZMod p)[X]) ≠ 0 := by
    rw [← neg_sub, neg_ne_zero, ← C_1]
    exact X_sub_C_ne_zero _
  apply mul_left_cancel₀ (pow_ne_zero p hx)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hd, sub_pow_char (p := p) _ _, one_pow, sub_mul, one_mul]
  exact sub_eq_of_eq_add hc

lemma radix_chunk (hp : ∀ e ∈ s, e < p) (hd : p ≤ s.sum + 1) :
    red p (radix s) = (1-X)^(s.sum+1-p) *
      ((1-X)^(p-1) - X^2 * red p (chunk s p)) := by
  have he := chunk_red hp hd
  have hpos := (Fact.out : p.Prime).pos
  unfold red at he ⊢
  simp only [radix, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_one,
    map_X, he]
  rw [mul_sub, ← pow_add, show s.sum+1-p+(p-1) = s.sum by omega, mul_left_comm (X^2)]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s : Multiset ℕ} {p : ℕ} [Fact p.Prime]

lemma counts_no_zero {j : ℕ} (h : ∀ e ∈ s, e+j < p) : (counts s j : ZMod p) ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [counts,sigPolyVal]
  | cons e s ih =>
    rw [counts_cons, Int.cast_mul, Int.cast_natCast]
    refine mul_ne_zero ?_ (ih (fun a ha => h a (Multiset.mem_cons_of_mem ha)))
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have h' := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd e.factorial) j.factorial
    rw [Nat.choose_symm_add, Nat.add_choose_mul_factorial_mul_factorial] at h'
    exact (h e (Multiset.mem_cons_self _ _)).not_ge
      ((Fact.out : p.Prime).dvd_factorial.mp h')

lemma chunk_coeff (s : Multiset ℕ) (p i : ℕ) : (red p (chunk s p)).coeff i =
    if i < p then (counts s i : ZMod p) else 0 := by
  by_cases h : i < p <;> simp [red, chunk, coeff_map, finsetSum_coeff, h]

lemma chunk_degree {a : ℕ} (ha : a ∈ s) (hm : ∀ e ∈ s, e ≤ a) (hp : a < p) :
    (red p (chunk s p)).natDegree = p - 1 - a := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [chunk_coeff]
    split_ifs with h
    · obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem ha
      rw [counts_cons, Int.cast_mul, Int.cast_natCast]
      have hd := (Fact.out : p.Prime).dvd_choose_add hp h (by omega)
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul]
    · rfl
  · apply le_natDegree_of_ne_zero
    rw [chunk_coeff, if_pos (by omega)]
    exact counts_no_zero (fun e he => by have := hm e he; omega)

lemma large_prime_once {d : ℕ} (hd : d < 2*p) : ¬ p^2 ∣ d.factorial := by
  have hp := (Fact.out : p.Prime)
  have hh : d < p^2 := hd.trans_le (by have := hp.two_le; nlinarith)
  rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),
    Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow' (by decide : 2 ≠ 0) hh)]
  rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, pow_one]
  exact not_le.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr hd)

lemma once_radix (hd : 0 < s.sum) (h : s.sum < 2*p) : ¬ (p : ℤ)^2 ∣ (radix s).eval 1 := by
  intro hv
  have hh := dvd_mul_of_dvd_left hv (denominator s : ℤ)
  rw [radix_at_one hd, Int.dvd_neg] at hh
  apply large_prime_once h
  exact_mod_cast hh

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

lemma MatchAt.small_avoid (h : MatchAt s t u) (hp : ∀ e ∈ s, e < p)
    (hd : s.sum < 2*p) (hg : (minpoly ℤ u).natDegree < s.sum+1-p) :
    IsCoprime (red p (minpoly ℤ u)) (1-X) := by
  apply IsCoprime.symm
  apply avoid_one
  intro hz
  have hq := (red_one p _).mp hz
  have hpos := (Fact.out : p.Prime).pos
  have hf : (1-X)^(s.sum+1-p) ∣ red p (radix s) := by
    rw [radix_chunk hp (by omega)]
    exact dvd_mul_right _ _
  have hdiv := ramified_factor h.left_dvd (once_radix (by omega) hd) hq hf
  have hm := minpoly.monic h.integral
  have hdeg := natDegree_le_of_dvd hdiv (hm.map _).ne_zero
  rw [red, hm.natDegree_map, natDegree_pow, ← neg_sub, natDegree_neg, ← C_1,
    natDegree_X_sub_C, mul_one] at hdeg
  omega

lemma MatchAt.block_dvd (h : MatchAt s t u) (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p)
    (hd : s.sum < 2*p) (hg : (minpoly ℤ u).natDegree < s.sum+1-p) :
    red p (minpoly ℤ u) ∣ red p (chunk s p) - red p (chunk t p) := by
  have hc := h.small_avoid hs hd hg
  have hx : IsCoprime (red p (minpoly ℤ u)) X := prime_to_X (h.red_dvd p)
  have l := h.red_dvd p
  have r := h.flip.red_dvd p
  rw [radix_chunk hs (by omega)] at l
  rw [radix_chunk ht (by rw [← h.hd]; omega), ← h.hd] at r
  have hm := dvd_sub (hc.pow_right.dvd_of_dvd_mul_left r) (hc.pow_right.dvd_of_dvd_mul_left l)
  rw [sub_sub_sub_cancel_left, ← mul_sub] at hm
  exact hx.pow_right.dvd_of_dvd_mul_left hm

lemma MatchAt.gap (h : MatchAt s t u) {a b : ℕ}
    (ha : a ∈ s) (hb : b ∈ t) (hsa : ∀ e ∈ s, e ≤ a) (htb : ∀ e ∈ t, e ≤ b)
    (hpa : a < p) (hpb : b < p) (hd : s.sum < 2*p)
    (hne : red p (chunk s p) ≠ red p (chunk t p)) :
    s.sum+1-p ≤ (minpoly ℤ u).natDegree ∨
      (minpoly ℤ u).natDegree + min a b + 2 ≤ p := by
  by_cases hg : s.sum+1-p ≤ (minpoly ℤ u).natDegree
  · exact Or.inl hg
  right
  have hdiv := h.block_dvd (fun e he => lt_of_le_of_lt (hsa e he) hpa)
    (fun e he => lt_of_le_of_lt (htb e he) hpb) hd (lt_of_not_ge hg)
  have hx : X ∣ red p (chunk s p) - red p (chunk t p) := by
    rw [X_dvd_iff, coeff_sub, chunk_coeff, chunk_coeff]
    simp [counts,sigPolyVal_one]
  have hc : IsCoprime (red p (minpoly ℤ u)) X := prime_to_X (h.red_dvd p)
  have hle := natDegree_le_of_dvd (hc.mul_dvd hdiv hx) (sub_ne_zero.mpr hne)
  have hm := minpoly.monic h.integral
  rw [natDegree_mul (show red p (minpoly ℤ u) ≠ 0 from (hm.map _).ne_zero) X_ne_zero, natDegree_X, red, hm.natDegree_map] at hle
  have hle' := hle.trans (natDegree_sub_le _ _)
  rw [chunk_degree ha hsa hpa, chunk_degree hb htb hpb] at hle'
  omega


lemma MatchAt.gap_of_ne (h : MatchAt s t u) {a b : ℕ}
    (ha : a ∈ s) (hb : b ∈ t) (hsa : ∀ e ∈ s, e ≤ a) (htb : ∀ e ∈ t, e ≤ b)
    (hpa : a < p) (hpb : b < p) (hd : s.sum < 2*p) (hne : a ≠ b) :
    s.sum+1-p ≤ (minpoly ℤ u).natDegree ∨
      (minpoly ℤ u).natDegree + min a b + 2 ≤ p := by
  apply h.gap ha hb hsa htb hpa hpb hd
  intro he
  have hh := congrArg natDegree he
  rw [chunk_degree ha hsa hpa, chunk_degree hb htb hpb] at hh
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

lemma red_value (p : ℕ) (q : ℤ[X]) : (red p q).eval 1 = ((q.eval 1 : ℤ) : ZMod p) := by
  simpa [red] using eval_map_apply (p := q) (Int.castRingHom (ZMod p)) 1

lemma red_split {Q R : ℤ[X]} {H : (ZMod p)[X]}
    (hp : ∀ e ∈ s, e < p) (hd : p ≤ s.sum+1)
    (hq : radix s = Q*R) (hH : red p Q = (1-X)^(s.sum+1-p) * H) :
    -(red p (chunk s p)).eval 1 = H.eval 1 * ((R.eval 1 : ℤ) : ZMod p) := by
  have h := radix_chunk hp hd
  rw [hq, show red p (Q*R) = red p Q * red p R from Polynomial.map_mul _,
    hH, mul_assoc] at h
  have hx : (1-X : (ZMod p)[X]) ≠ 0 := by
    rw [← neg_sub, neg_ne_zero, ← C_1]
    exact X_sub_C_ne_zero _
  have he := congrArg (eval 1) (mul_left_cancel₀ (pow_ne_zero _ hx) h)
  have hp' : p-1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
  rw [eval_mul, red_value, eval_sub, eval_pow, eval_sub, eval_one, eval_X, sub_self,
    zero_pow hp', eval_mul, eval_pow, eval_X, one_pow, one_mul, zero_sub] at he
  exact he.symm

def weighted (s : Multiset ℕ) (p : ℕ) : ZMod p :=
  (red p (chunk s p)).eval 1 * (denominator s : ZMod p)

lemma MatchAt.weights (h : MatchAt s t u) (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p)
    (hd : s.sum < 2*p) (hp : p ≤ s.sum+1) (hv : (p : ℤ) ∣ (minpoly ℤ u).eval 1) :
    weighted s p = weighted t p := by
  have hpos : 0 < s.sum := by have := (Fact.out : p.Prime).two_le; omega
  have hf : (1-X)^(s.sum+1-p) ∣ red p (radix s) := by
    rw [radix_chunk hs hp]
    exact dvd_mul_right _ _
  obtain ⟨H,hH⟩ := ramified_factor h.left_dvd (once_radix hpos hd) hv hf
  obtain ⟨R,hR⟩ := h.left_dvd
  obtain ⟨S,hS⟩ := h.flip.left_dvd
  have he := red_split hs hp hR hH
  rw [h.hd] at hH hp
  have he' := red_split ht hp hS hH
  have hr := radix_at_one hpos
  have ht' := radix_at_one (show 0 < t.sum by rwa [← h.hd])
  rw [hR, eval_mul, mul_assoc, h.hd] at hr
  rw [hS, eval_mul, mul_assoc] at ht'
  have hn : (minpoly ℤ u).eval 1 ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hr
    have : (0 : ℤ) < t.sum.factorial := by positivity
    omega
  have hev := mul_left_cancel₀ hn (hr.trans ht'.symm)
  have hc := congrArg (Int.castRingHom (ZMod p)) hev
  simp only [map_mul, Int.coe_castRingHom, Int.cast_natCast] at hc
  unfold weighted
  apply neg_injective
  rw [← neg_mul, ← neg_mul, he, he', mul_assoc, mul_assoc, hc]


lemma MatchAt.mismatch (h : MatchAt s t u) (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p)
    (hd : s.sum < 2*p) (hp : p ≤ s.sum+1) (hw : weighted s p ≠ weighted t p) :
    red p (minpoly ℤ u) ∣ red p (chunk s p) - red p (chunk t p) := by
  have hc : IsCoprime (red p (minpoly ℤ u)) (1-X) := by
    apply IsCoprime.symm
    apply avoid_one
    exact fun hz => hw (h.weights hs ht hd hp ((red_one p _).mp hz))
  have hx : IsCoprime (red p (minpoly ℤ u)) X := prime_to_X (h.red_dvd p)
  have l := h.red_dvd p
  have r := h.flip.red_dvd p
  rw [radix_chunk hs hp] at l
  rw [radix_chunk ht (by rwa [← h.hd]), ← h.hd] at r
  have hm := dvd_sub (hc.pow_right.dvd_of_dvd_mul_left r) (hc.pow_right.dvd_of_dvd_mul_left l)
  rw [sub_sub_sub_cancel_left, ← mul_sub] at hm
  exact hx.pow_right.dvd_of_dvd_mul_left hm

lemma MatchAt.mismatch_bound (h : MatchAt s t u) {a b : ℕ}
    (ha : a ∈ s) (hb : b ∈ t) (hsa : ∀ e ∈ s, e ≤ a) (htb : ∀ e ∈ t, e ≤ b)
    (hpa : a < p) (hpb : b < p) (hd : s.sum < 2*p) (hp : p ≤ s.sum+1)
    (hw : weighted s p ≠ weighted t p) (hne : red p (chunk s p) ≠ red p (chunk t p)) :
    (minpoly ℤ u).natDegree + min a b + 2 ≤ p := by
  have hdiv := h.mismatch (fun e he => lt_of_le_of_lt (hsa e he) hpa)
    (fun e he => lt_of_le_of_lt (htb e he) hpb) hd hp hw
  have hx : X ∣ red p (chunk s p) - red p (chunk t p) := by
    rw [X_dvd_iff, coeff_sub, chunk_coeff, chunk_coeff]
    simp [counts,sigPolyVal_one]
  have hc : IsCoprime (red p (minpoly ℤ u)) X := prime_to_X (h.red_dvd p)
  have hle := natDegree_le_of_dvd (hc.mul_dvd hdiv hx) (sub_ne_zero.mpr hne)
  have hm := minpoly.monic h.integral
  rw [natDegree_mul (show red p (minpoly ℤ u) ≠ 0 from (hm.map _).ne_zero) X_ne_zero,
    natDegree_X, red, hm.natDegree_map] at hle
  have hle' := hle.trans (natDegree_sub_le _ _)
  rw [chunk_degree ha hsa hpa, chunk_degree hb htb hpb] at hle'
  omega

lemma MatchAt.near_prime (h : MatchAt s t u) {a b : ℕ}
    (ha : a ∈ s) (hb : b ∈ t) (hsa : ∀ e ∈ s, e ≤ a) (htb : ∀ e ∈ t, e ≤ b)
    (hpa : a < p) (hpb : b < p) (hd : s.sum < 2*p) (hp : p ≤ s.sum+1)
    (hnear : p ≤ min a b + 3) (hne : a ≠ b) : weighted s p = weighted t p := by
  by_contra hw
  have hdiff : red p (chunk s p) ≠ red p (chunk t p) := by
    intro he
    have hh := congrArg natDegree he
    rw [chunk_degree ha hsa hpa, chunk_degree hb htb hpb] at hh
    omega
  have hg := h.mismatch_bound ha hb hsa htb hpa hpb hd hp hw hdiff
  have hm := min_degree h.hu h.hv h.integral
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def growth (s : Multiset ℕ) (j : ℕ) : ℝ :=
  (s.map (fun e : ℕ => 1+(e : ℝ)/j)).prod

lemma ratio_one (a j : ℕ) (hj : 1 ≤ j) :
    (((a+j).choose a : ℕ) : ℝ) = ((a+j-1).choose a : ℝ) * (1+(a : ℝ)/j) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hh := Nat.add_one_mul_choose_eq (a+i) i
  rw [show a+(1+i) = a+i+1 by omega, Nat.add_sub_cancel, Nat.choose_symm_add,
    show a+i+1 = a+(i+1) by omega, Nat.choose_symm_add]
  rw [show a+i+1 = a+(i+1) by omega] at hh
  have he : ((a : ℝ)+(i+1)) * ((a+i).choose i : ℝ) =
      ((a+(i+1)).choose (i+1) : ℝ) * (i+1) := by exact_mod_cast hh
  push_cast
  field_simp
  linarith

lemma growth_step (s : Multiset ℕ) (j : ℕ) (hj : 1 ≤ j) :
    (sigPolyVal s (j+1) : ℝ) = (sigPolyVal s j : ℝ) * growth s j := by
  induction s using Multiset.induction_on with
  | empty => simp [growth, sigPolyVal]
  | cons a s ih =>
    unfold sigPolyVal growth at ih ⊢
    simp only [Multiset.map_cons, Multiset.prod_cons, Nat.cast_mul, ih,
      show a+(j+1)-1 = a+j by omega, ratio_one a j hj]
    ring

lemma growth_min (s : Multiset ℕ) (j : ℕ) :
    1+(s.sum : ℝ)/j ≤ growth s j := by
  induction s using Multiset.induction_on with
  | empty => simp [growth]
  | cons a s ih =>
    rw [Multiset.sum_cons, Nat.cast_add, add_div]
    have he : growth (a ::ₘ s) j = (1+(a : ℝ)/j)*growth s j := by simp [growth]
    rw [he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
    nlinarith [show 0 ≤ ((a : ℝ)/j)*((s.sum : ℝ)/j) by positivity]

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.growth_cross (h : MatchAt s t u) :
    ∃ j : ℕ, 1 ≤ j ∧ growth t j < growth s j := by
  by_contra! hg
  obtain ⟨j,hj,hlt⟩ := h.above
  suffices (sigPolyVal s j : ℝ) ≤ sigPolyVal t j by exact hlt.not_ge (by exact_mod_cast this)
  clear hlt
  induction j, hj using Nat.le_induction with
  | base => simp [sigPolyVal_one]
  | succ j hj ih =>
    rw [growth_step s j hj, growth_step t j hj]
    apply mul_le_mul ih (hg j hj) _ (by positivity)
    exact le_trans (by positivity) (growth_min s j)

lemma MatchAt.multi (h : MatchAt s t u) : 2 ≤ s.card := by
  by_contra! hd
  have hp := Multiset.card_pos.mpr h.sn
  obtain ⟨a,rfl⟩ := Multiset.card_eq_one.mp (show s.card = 1 by omega)
  obtain ⟨j,_,hj⟩ := h.growth_cross
  have he := growth_min t j
  rw [← h.hd, Multiset.sum_singleton] at he
  exact hj.not_ge (by simpa [growth] using he)

lemma MatchAt.large_part (h : MatchAt s t u) :
    (∃ a ∈ s, 3 ≤ a) ∨ (∃ a ∈ t, 3 ≤ a) := by
  by_contra! hn
  have hs : ∀ a ∈ s, a ≤ 2 := fun a ha => by have := hn.1 a ha; omega
  have ht : ∀ a ∈ t, a ≤ 2 := fun a ha => by have := hn.2 a ha; omega
  exact (h.fewer hs ht).not_ge (h.flip.fewer ht hs).le

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma growth_max (s : Multiset ℕ) (j : ℕ) :
    growth s j ≤ (1+1/(j : ℝ))^s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [growth]
  | cons a s ih =>
    have h : 1+(a : ℝ)/j ≤ (1+1/(j : ℝ))^a := by
      have hx : -2 ≤ 1/(j : ℝ) := le_trans (by norm_num : (-2 : ℝ) ≤ 0) (by positivity)
      simpa only [mul_one_div] using one_add_mul_le_pow hx a
    rw [Multiset.sum_cons, pow_add, show growth (a ::ₘ s) j =
      (1+(a : ℝ)/j)*growth s j by simp [growth]]
    exact mul_le_mul h ih ((show (0 : ℝ) ≤ 1+(s.sum : ℝ)/j by positivity).trans
      (growth_min s j)) (by positivity)

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.repeated (h : MatchAt s t u) : ∃ a ∈ s, 2 ≤ a := by
  by_contra! he
  have hh : ∀ a ∈ s, a = 1 := fun a ha => by have := h.hs a ha; have := he a ha; omega
  obtain ⟨j,_,hj⟩ := h.flip.growth_cross
  have hu := growth_max t j
  rw [← h.hd, Multiset.eq_replicate_card.mpr hh] at hu
  rw [Multiset.eq_replicate_card.mpr hh] at hj
  exact hj.not_ge (by simpa [growth] using hu)

lemma MatchAt.degree_bounds (h : MatchAt s t u) :
    2 ≤ (minpoly ℤ u).natDegree ∧ (minpoly ℤ u).natDegree + 3 ≤ s.sum := by
  obtain ⟨a,ha,ha'⟩ := h.repeated
  obtain ⟨b,hb,hb'⟩ := h.flip.repeated
  have := h.shorter ha hb
  exact ⟨min_degree h.hu h.hv h.integral, by omega⟩

lemma MatchAt.consistent_degree (h : MatchAt s t u) :
    ∃ g : ℕ, 2 ≤ g ∧ g+3 ≤ s.sum ∧ ∀ p : ℕ, p.Prime →
      ∃ q : (ZMod p)[X], q.Monic ∧ q.natDegree = g ∧
        q ∣ red p (radix s) ∧ q ∣ red p (radix t) := by
  refine ⟨_, h.degree_bounds.1,h.degree_bounds.2, ?_⟩
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  have hm := minpoly.monic h.integral
  exact ⟨_, hm.map (Int.castRingHom (ZMod p)), hm.natDegree_map _, h.red_dvd p,
    h.flip.red_dvd p⟩

lemma MatchAt.proper_factor (h : MatchAt s t u) :
    ∃ q : ℤ[X], q.Monic ∧ Irreducible q ∧ IsUnit (q.eval 0) ∧
      2 ≤ q.natDegree ∧ q.natDegree + 3 ≤ s.sum ∧
      q ∣ radix s ∧ q ∣ radix t ∧ aeval u q = 0 :=
  ⟨minpoly ℤ u, minpoly.monic h.integral, minpoly.irreducible h.integral,
    factor_unit h.left_dvd, h.degree_bounds.1, h.degree_bounds.2, h.left_dvd,
    h.flip.left_dvd, minpoly.aeval _ _⟩

lemma reduce_to_large (excl : ∀ (s t : Multiset ℕ) (u : ℝ), MatchAt s t u →
    2 ≤ s.card → 2 ≤ t.card → (∃ a ∈ s, 3 ≤ a) → ¬ Irreducible (radix s) →
    5 ≤ s.sum → False) : OMA.R_oeis_a275345_R1.H2 := by
  apply sufficient
  intro s t u h
  have he := h.degree_bounds
  have htot := h.hd
  rcases h.large_part with ⟨a,ha,h3⟩ | ⟨a,ha,h3⟩
  · exact excl s t u h h.multi h.flip.multi ⟨a,ha,h3⟩ (h.reducible ha h3) (by omega)
  · exact excl t s u h.flip h.flip.multi h.multi ⟨a,ha,h3⟩
      (h.flip.reducible ha h3) (by omega)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def residual (s : Multiset ℕ) (p : ℕ) : (ZMod p)[X] :=
  (1-X)^(p-1) - X^2 * red p (chunk s p)

lemma residual_ne (s : Multiset ℕ) (p : ℕ) [Fact p.Prime] : residual s p ≠ 0 := by
  intro h
  have h0 := congrArg (eval 0) h
  simp [residual] at h0

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

lemma MatchAt.gcd_bound (h : MatchAt s t u) :
    (minpoly ℤ u).natDegree ≤ (gcd (red p (radix s)) (red p (radix t))).natDegree := by
  have hn : red p (radix s) ≠ 0 := by
    intro h0
    have := congrArg (eval 0) h0
    simp [red, radix] at this
  have hd := natDegree_le_of_dvd (dvd_gcd (h.red_dvd p) (h.flip.red_dvd p))
    (ne_zero_of_dvd_ne_zero hn (gcd_dvd_left _ _))
  rwa [red, (minpoly.monic h.integral).natDegree_map] at hd

lemma MatchAt.residual_bound (h : MatchAt s t u) (hs : ∀ e ∈ s, e < p)
    (ht : ∀ e ∈ t, e < p) (hp : p ≤ s.sum+1)
    (hc : IsCoprime (red p (minpoly ℤ u)) (1-X)) :
    (minpoly ℤ u).natDegree ≤ (gcd (residual s p) (residual t p)).natDegree := by
  have l := h.red_dvd p
  have r := h.flip.red_dvd p
  rw [radix_chunk hs hp] at l
  rw [radix_chunk ht (by rwa [← h.hd])] at r
  have hv : red p (minpoly ℤ u) ∣ gcd (residual s p) (residual t p) :=
    dvd_gcd (hc.pow_right.dvd_of_dvd_mul_left l) (hc.pow_right.dvd_of_dvd_mul_left r)
  have hd := natDegree_le_of_dvd hv
    (ne_zero_of_dvd_ne_zero (residual_ne s p) (gcd_dvd_left _ _))
  rwa [red, (minpoly.monic h.integral).natDegree_map] at hd

lemma MatchAt.residual_test (h : MatchAt s t u) (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p)
    (hd : s.sum < 2*p) (hp : p ≤ s.sum+1) :
    (minpoly ℤ u).natDegree ≤ (gcd (residual s p) (residual t p)).natDegree ∨
    (weighted s p = weighted t p ∧ s.sum+1-p ≤ (minpoly ℤ u).natDegree) := by
  by_cases hc : IsCoprime (red p (minpoly ℤ u)) (1-X)
  · exact Or.inl (h.residual_bound hs ht hp hc)
  have hz : (red p (minpoly ℤ u)).eval 1 = 0 :=
    by_contra fun hn => hc (avoid_one hn).symm
  exact Or.inr ⟨h.weights hs ht hd hp ((red_one p _).mp hz),
    le_of_not_gt (fun hg => hc (h.small_avoid hs hd hg))⟩


lemma MatchAt.straddle (h : MatchAt s t u) {a : ℕ} (ha : a ∈ s) (ha' : p ≤ a)
    (ht : ∀ e ∈ t, e < p) (hd : s.sum < 2*p) :
    (minpoly ℤ u).natDegree ≤ (gcd (red p (radix s)) (residual t p)).natDegree := by
  have hp := (Fact.out : p.Prime)
  have hle := Multiset.le_sum_of_mem ha
  have hpos : 0 < s.sum := hp.pos.trans_le (ha'.trans hle)
  have hden : (p : ℤ) ∣ (denominator s : ℤ) := by
    obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ha
    have hv : p ∣ denominator (a ::ₘ r) := by
      rw [denominator, Multiset.map_cons, Multiset.prod_cons]
      exact dvd_mul_of_dvd_left (hp.dvd_factorial.mpr ha') _
    exact_mod_cast hv
  have hc : IsCoprime (red p (minpoly ℤ u)) (1-X) := by
    apply IsCoprime.symm
    apply avoid_one
    intro hz
    have hq := (red_one p _).mp hz
    obtain ⟨r,hr⟩ := h.left_dvd
    have hv : (p : ℤ) ∣ (radix s).eval 1 := by
      rw [hr, eval_mul]
      exact dvd_mul_of_dvd_left hq _
    have hbad := mul_dvd_mul hv hden
    rw [radix_at_one hpos, Int.dvd_neg, ← sq] at hbad
    exact large_prime_once hd (by exact_mod_cast hbad)
  have hr := h.flip.red_dvd p
  rw [radix_chunk ht (by rw [← h.hd]; omega)] at hr
  have hv : red p (minpoly ℤ u) ∣ gcd (red p (radix s)) (residual t p) :=
    dvd_gcd (h.red_dvd p) (hc.pow_right.dvd_of_dvd_mul_left hr)
  have hg := natDegree_le_of_dvd hv
    (ne_zero_of_dvd_ne_zero (residual_ne t p) (gcd_dvd_right _ _))
  rwa [red, (minpoly.monic h.integral).natDegree_map] at hg

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

lemma MatchAt.lift_dvd (h : MatchAt s t u) {A B J : ℤ[X]}
    (he : radix s * B - radix t * A = C (p : ℤ) * J) :
    minpoly ℤ u ∣ J := by
  apply minpoly.isIntegrallyClosed_dvd h.integral
  have hz := congrArg (aeval u) he
  rw [map_sub, map_mul, map_mul, map_mul, radix_eval h.hs h.sn h.hu h.hv h.es,
    radix_eval h.ht h.tn h.hu h.hv h.et, zero_mul, zero_mul, sub_zero, aeval_C] at hz
  apply (mul_eq_zero.mp hz.symm).resolve_left
  have hp := (Fact.out : p.Prime).pos
  simp [hp.ne']

lemma MatchAt.lift_test (h : MatchAt s t u) {A B J : ℤ[X]}
    (he : radix s * B - radix t * A = C (p : ℤ) * J)
    (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p) (hd : s.sum < 2*p)
    (hp : p ≤ s.sum+1) :
    (minpoly ℤ u).natDegree ≤ (gcd (residual s p) (residual t p)).natDegree ∨
      (1-X)^(s.sum+1-p) ∣ red p J := by
  by_cases hz : (red p (minpoly ℤ u)).eval 1 = 0
  · have hv := (red_one p _).mp hz
    have hpos : 0 < s.sum := by have := (Fact.out : p.Prime).two_le; omega
    have hf : (1-X)^(s.sum+1-p) ∣ red p (radix s) := by
      rw [radix_chunk hs hp]
      exact dvd_mul_right _ _
    have hh := ramified_factor h.left_dvd (once_radix hpos hd) hv hf
    exact Or.inr (hh.trans (Polynomial.map_dvd _ (h.lift_dvd he)))
  exact Or.inl (h.residual_bound hs ht hp (avoid_one hz).symm)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def blockLift (s : Multiset ℕ) (p : ℕ) : ℤ[X] :=
  (1-X)^(p-1) - X^2 * chunk s p

lemma blockLift_red (s : Multiset ℕ) (p : ℕ) :
    red p (blockLift s p) = residual s p := by
  simp [red, blockLift, residual]

lemma p_dvd_red {p : ℕ} {J : ℤ[X]} (h : red p J = 0) : C (p : ℤ) ∣ J := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  have hi := congrArg (fun f => coeff f i) h
  simpa [red, coeff_map, ZMod.intCast_zmod_eq_zero_iff_dvd] using hi

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

lemma first_lift (he : s.sum = t.sum) (hs : ∀ e ∈ s, e < p)
    (ht : ∀ e ∈ t, e < p) (hp : p ≤ s.sum+1) :
    ∃ J : ℤ[X], radix s * blockLift t p - radix t * blockLift s p = C (p : ℤ) * J := by
  apply p_dvd_red
  change (radix s * _ - radix t * _).map (Int.castRingHom (ZMod p)) = 0
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul]
  change red p (radix s) * red p (blockLift t p) - red p (radix t) * red p (blockLift s p) = 0
  rw [radix_chunk hs hp, radix_chunk ht (by rwa [← he]), ← he,
    blockLift_red, blockLift_red]
  unfold residual
  ring


lemma MatchAt.lift_bound (h : MatchAt s t u) {A B J : ℤ[X]}
    (he : radix s * B - radix t * A = C (p : ℤ) * J) :
    (minpoly ℤ u).natDegree ≤
      (gcd (gcd (red p (radix s)) (red p (radix t))) (red p J)).natDegree := by
  have hn : red p (radix s) ≠ 0 := by
    intro h0
    have := congrArg (eval 0) h0
    simp [red, radix] at this
  have hd := dvd_gcd (dvd_gcd (h.red_dvd p) (h.flip.red_dvd p))
    (show red p (minpoly ℤ u) ∣ red p J from Polynomial.map_dvd _ (h.lift_dvd he))
  have hle := natDegree_le_of_dvd hd
    (ne_zero_of_dvd_ne_zero (ne_zero_of_dvd_ne_zero hn (gcd_dvd_left _ _)) (gcd_dvd_left _ _))
  rwa [red, (minpoly.monic h.integral).natDegree_map] at hle

lemma MatchAt.block_test (h : MatchAt s t u) (hs : ∀ e ∈ s, e < p)
    (ht : ∀ e ∈ t, e < p) (hd : s.sum < 2*p) (hp : p ≤ s.sum+1) :
    ∃ J : ℤ[X], radix s * blockLift t p - radix t * blockLift s p = C (p : ℤ) * J ∧
      (minpoly ℤ u).natDegree ≤
        (gcd (gcd (red p (radix s)) (red p (radix t))) (red p J)).natDegree ∧
      ((minpoly ℤ u).natDegree ≤ (gcd (residual s p) (residual t p)).natDegree ∨
        (1-X)^(s.sum+1-p) ∣ red p J) := by
  obtain ⟨J,hJ⟩ := first_lift h.hd hs ht hp
  exact ⟨J,hJ,h.lift_bound hJ,h.lift_test hJ hs ht hd hp⟩

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma prod_small {s : Multiset ℂ} (hs : s ≠ 0)
    (h : ∀ z ∈ s, ‖z‖ < 1) : ‖s.prod‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    rw [Multiset.prod_cons, norm_mul]
    by_cases hn : s = 0
    · simpa [hn]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ha
      (ih hn (fun z hz => h z (Multiset.mem_cons_of_mem hz))).le

lemma unit_outside {q : ℤ[X]} (hm : q.Monic) (hd : 0 < q.natDegree)
    (hq : IsUnit (q.eval 0)) :
    ∃ w : ℂ, 1 ≤ ‖w‖ ∧ aeval w q = 0 := by
  let f := q.map (Int.castRingHom ℂ)
  have hs := IsAlgClosed.splits f
  have hf : f.Monic := hm.map _
  have hn : f.roots ≠ 0 := by
    have hc := hs.natDegree_eq_card_roots
    unfold f at hc
    rw [hm.natDegree_map] at hc
    intro hz
    rw [show (q.map (Int.castRingHom ℂ)).roots = 0 from hz, Multiset.card_zero] at hc
    omega
  by_contra! h
  have hsm := prod_small hn (fun z hz => lt_of_not_ge fun he =>
    h z he (by
      rw [aeval_def, ← eval_map]
      exact (mem_roots hf.ne_zero).mp hz))
  have hc := congrArg (fun z : ℂ => ‖z‖) (hs.coeff_zero_eq_prod_roots_of_monic hf)
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hc
  have h0 : ‖f.coeff 0‖ = 1 := by
    rcases Int.isUnit_iff.mp hq with h|h <;>
      simp [f, coeff_map, coeff_zero_eq_eval_zero (p := q), h]
  exact hsm.ne (hc.symm.trans h0)


variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.outside (h : MatchAt s t u) :
    ∃ w : ℂ, 1 ≤ ‖w‖ ∧ w ≠ 1 ∧
      aeval w (gen s.sum (counts s)) = aeval w (gen t.sum (counts t)) := by
  obtain ⟨w,hw,hz⟩ := unit_outside (minpoly.monic h.integral)
    (minpoly.natDegree_pos h.integral) (factor_unit h.left_dvd)
  have transfer (P : ℤ[X]) (hp : aeval u P = 0) : aeval w P = 0 := by
    obtain ⟨R,rfl⟩ := minpoly.isIntegrallyClosed_dvd h.integral hp
    rw [map_mul,hz,zero_mul]
  refine ⟨w,hw,?_,sub_eq_zero.mp ?_⟩
  · rintro rfl
    have hr := transfer (radix s) (radix_eval h.hs h.sn h.hu h.hv h.es)
    have h1 : (radix s).eval 1 = 0 := by
      apply Int.cast_injective (α := ℂ)
      rw [Int.cast_zero]
      simpa [aeval_def, eval₂_at_apply] using hr
    have hd := h.degree_bounds
    have hh := radix_at_one (s := s) (by omega)
    rw [h1,zero_mul] at hh
    have : (0 : ℤ) < (s.sum.factorial : ℤ) := by positivity
    omega
  · rw [← map_sub]
    exact transfer _ (by rw [map_sub,h.gen_eval, sub_self])

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def ladder (s : Multiset ℕ) (k : ℕ) : ℤ := (fwdDiff 1)^[k] (counts s) 0

lemma ladder_top (s : Multiset ℕ) : ladder s s.sum ≠ 0 := by
  have h := top_count s
  rw [gen_at_one] at h
  intro hz
  change (fwdDiff 1)^[s.sum] (counts s) 0 = 0 at hz
  rw [hz, zero_mul] at h
  exact (show (s.sum.factorial : ℤ) ≠ 0 by positivity) h.symm

lemma ladder_end (s : Multiset ℕ) {k : ℕ} (h : s.sum < k) : ladder s k = 0 := by
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le h
  rw [ladder, hl, add_comm, Function.iterate_add_apply, counts_diff]
  rw [Function.iterate_fixed (show fwdDiff 1 (0 : ℕ → ℤ) = 0 by ext; simp [fwdDiff])]
  rfl

lemma newton_counts (s : Multiset ℕ) (i : ℕ) :
    counts s i = ∑ k ∈ Finset.range (s.sum+1), (i.choose k : ℤ) * ladder s k := by
  have h := shift_eq_sum_fwdDiff_iter 1 (counts s) i 0
  simp only [smul_eq_mul, nsmul_eq_mul, mul_one, zero_add] at h
  rw [h]
  rcases le_total i s.sum with hi|hi
  · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi))
    intro k hk hnk
    simp only [Finset.mem_range] at hnk
    simp [Nat.choose_eq_zero_of_lt (show i < k by omega)]
  · symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi))
    intro k hk hnk
    simp only [Finset.mem_range] at hnk
    exact mul_eq_zero_of_right _ (ladder_end s (by omega))


lemma choose_head (i a k : ℕ) :
    (((a+i).choose a : ℤ) * i.choose k) =
    ((a+k).choose k : ℤ) * padded {a+k} k i := by
  by_cases h : i < k
  · simp [padded,h,Nat.choose_eq_zero_of_lt h]
  rw [padded, if_neg h, show counts {a+k} (i-k) = ((a+i).choose (a+k) : ℤ) by
    simp [counts,sigPolyVal_singleton, show a+k+(i-k+1)-1 = a+i by omega]]
  rw [mul_comm (((a+k).choose k : ℤ)), ← Nat.cast_mul, ← Nat.cast_mul,
    ← Nat.choose_symm_add (a := a) (b := k), Nat.choose_mul (n := a+i) (k := a+k) (s := a) (by omega)]
  simp

lemma newton_head (s : Multiset ℕ) (a : ℕ) :
    counts (a ::ₘ s) =
      ∑ k ∈ Finset.range (s.sum+1), (ladder s k * ((a+k).choose k : ℤ)) •
        padded {a+k} k := by
  ext i
  rw [counts_cons, newton_counts s, Finset.mul_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, choose_head]
  ring

lemma gen_linear (d : ℕ) (I : Finset ℕ) (c : ℕ → ℤ) (f : ℕ → ℕ → ℤ) :
    gen d (∑ k ∈ I, (c k) • f k) = ∑ k ∈ I, C (c k) * gen d (f k) := by
  induction d generalizing f with
  | zero => simp [gen,Finset.sum_apply]
  | succ d ih =>
    have eq : fwdDiff 1 (∑ k ∈ I, c k • f k) = ∑ k ∈ I, c k • fwdDiff 1 (f k) := by
      ext i
      simp [fwdDiff, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib]
    simp only [gen,eq,ih,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,
      Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring


lemma gen_pad_flat {d b k : ℕ} (hk : k ≤ b) (hd : b ≤ d) :
    gen d (padded {b} k) = X^k * (1-X)^(d-b) := by
  induction k with
  | zero =>
    rw [show padded {b} 0 = counts {b} by ext i; simp [padded], single_gen b d hd,
        pow_zero,one_mul]
  | succ k ih =>
    have ht : (fun i => padded {b} (k+1) (i+1)) = padded {b} k := by
      ext i
      simp [padded]
    have hz := interp_diff (padded_interp (Multiset.mem_singleton_self b) hk)
    rw [Multiset.sum_singleton] at hz
    have hh : (fwdDiff 1)^[d+1] (padded {b} (k+1)) = 0 := by
      rw [show d+1 = (d-b)+(b+1) by omega, Function.iterate_add_apply,hz,
        Function.iterate_fixed (show fwdDiff 1 (0 : ℕ → ℤ) = 0 by ext; simp [fwdDiff])]
    rw [gen_tail _ _ hh, ht, ih (by omega),
        show padded {b} (k+1) 0 = 0 by simp [padded], map_zero, mul_zero, zero_add,
        pow_succ', mul_assoc]

lemma head_formula (s : Multiset ℕ) (a : ℕ) :
    gen (a ::ₘ s).sum (counts (a ::ₘ s)) =
    ∑ k ∈ Finset.range (s.sum+1), C (ladder s k * ((a+k).choose k : ℤ)) *
      (X^k * (1-X)^(s.sum-k)) := by
  rw [newton_head,gen_linear, Multiset.sum_cons]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hk
  rw [gen_pad_flat (by omega) (by omega), Nat.add_sub_add_left]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def tower (c : ℕ → ℤ) (a r : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (r+1),
    (c k : ℂ) * ((a+k).choose k : ℂ) * z^(r-k)

lemma head_eval (s : Multiset ℕ) (a : ℕ) (w : ℂ) (hw : w ≠ 0) :
    aeval w (gen (a ::ₘ s).sum (counts (a ::ₘ s))) =
    w^s.sum * tower (ladder s) a s.sum ((1-w)/w) := by
  rw [head_formula, map_sum, tower, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  simp only [map_mul, map_pow, map_sub, map_one, aeval_X, aeval_C,
    algebraMap_int_eq, Int.coe_castRingHom, Int.cast_natCast, div_pow]
  have h : w^s.sum = w^k * w^(s.sum-k) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [h]
  field_simp

lemma MatchAt.equation {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}
    (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hl : t.sum ≤ s.sum) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ ≤ 2 ∧ ‖1+z‖ ≤ 1 ∧
      tower (ladder s) a s.sum z = (1+z)^(s.sum-t.sum) * tower (ladder t) b t.sum z := by
  obtain ⟨w,hw,hw1,he⟩ := h.outside
  have hw0 : w ≠ 0 := by intro hz; norm_num [hz] at hw
  have ht : 1+(1-w)/w = w⁻¹ := by field_simp; ring
  have h1 : ‖1+(1-w)/w‖ ≤ 1 := by rw [ht,norm_inv]; exact inv_le_one_of_one_le₀ hw
  refine ⟨_,div_ne_zero (sub_ne_zero.mpr (Ne.symm hw1)) hw0,?_,h1,?_⟩
  · have hnorm := norm_sub_le (1+(1-w)/w) 1
    rw [add_sub_cancel_left, norm_one] at hnorm
    linarith
  rw [head_eval s a w hw0, head_eval t b w hw0] at he
  apply mul_left_cancel₀ (pow_ne_zero s.sum hw0)
  rw [he,ht,← mul_assoc,inv_pow,← div_eq_mul_inv,
    show w^s.sum / w^(s.sum-t.sum) = w^t.sum by
      rw [div_eq_iff (pow_ne_zero _ hw0), ← pow_add, Nat.add_sub_of_le hl]]



lemma tower_cut {c : ℕ → ℤ} {r m : ℕ} (a : ℕ) (z : ℂ) (hm : m ≤ r)
    (hv : ∀ k, m < k → k ≤ r → c k = 0) :
    tower c a r z = z^(r-m) * tower c a m z := by
  rw [tower, tower, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm))
    (f := fun k => (c k : ℂ) * ((a+k).choose k : ℂ) * z^(r-k)) (by
      intro k hk hn
      simp only [Finset.mem_range] at hk hn
      simp [hv k (by omega) (by omega)])]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.mp hk
  rw [show r-k = (r-m)+(m-k) by omega, pow_add]
  ring

lemma tower_sub (c d : ℕ → ℤ) (a r : ℕ) (z : ℂ) :
    tower (c-d) a r z = tower c a r z - tower d a r z := by
  simp [tower,sub_mul,Finset.sum_sub_distrib]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma small_choose {k j d : ℕ} (h : k ≤ j) (hb : 2*j ≤ d) :
    d.choose k ≤ d.choose j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

def weightSum (c : ℕ → ℤ) (r : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (r+1), ‖(c k : ℂ)‖ * 2^(r-k)

lemma weightSum_pos (c : ℕ → ℤ) (r : ℕ) : 0 ≤ weightSum c r :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma tower_low (c : ℕ → ℤ) {a r j d m : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 2)
    (ha : a+r ≤ d) (hj : 2*j ≤ d) (hm : m ≤ j+1) (hr : m ≤ r+1) :
    ‖∑ k ∈ Finset.range m, (c k : ℂ) * ((a+k).choose k : ℂ) * z^(r-k)‖ ≤
      (d.choose j : ℝ) * weightSum c r := by
  rw [weightSum, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (g := fun k =>
    (d.choose j : ℝ) * (‖(c k : ℂ)‖ * 2^(r-k))) ?_).trans ?_
  · intro k hk
    have := Finset.mem_range.mp hk
    have hch : (a+k).choose k ≤ d.choose j :=
      (Nat.choose_le_choose _ (show a+k ≤ d by omega)).trans (small_choose (by omega) hj)
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, mul_comm ‖(c k : ℂ)‖, mul_assoc]
    exact mul_le_mul (by exact_mod_cast hch)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity))
      (by positivity) (by positivity)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr) (by intros; positivity)


lemma tower_bound (c : ℕ → ℤ) {a r : ℕ} {z : ℂ} {B : ℝ} (hz : ‖z‖ ≤ 2)
    (hr : 0 < r) (ha : r ≤ a) (hc : c r ≠ 0)
    (h : ‖tower c a r z‖ ≤ ((a+r).choose (r-1) : ℝ) * B) :
    (a : ℝ)+1 ≤ r * (B + weightSum c r) := by
  have hlo := tower_low c (a := a) (r := r) (d := a+r) (j := r-1) (m := r) hz
    le_rfl (by omega) (by omega) (by omega)
  let P := ∑ k ∈ Finset.range r, (c k : ℂ) * ((a+k).choose k : ℂ) * z^(r-k)
  have hlast : tower c a r z - P = (c r : ℂ) * ((a+r).choose r : ℂ) := by
    simp [tower, Finset.sum_range_succ, P]
  have htop : 1 ≤ ‖(c r : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hc
  have hle : ((a+r).choose r : ℝ) ≤ ((a+r).choose (r-1) : ℝ) * (B+weightSum c r) := by
    rw [mul_add]
    refine le_trans ?_ ((norm_sub_le (tower c a r z) P).trans (add_le_add h hlo))
    rw [hlast, norm_mul, Complex.norm_natCast]
    exact le_mul_of_one_le_left (by positivity) htop
  have hc1 : ((a+r).choose r : ℝ)*r = ((a+r).choose (r-1) : ℝ)*((a : ℝ)+1) := by
    have he := Nat.choose_succ_right_eq (a+r) (r-1)
    rw [Nat.sub_add_cancel hr, show a+r-(r-1) = a+1 by omega] at he
    exact_mod_cast he
  have hpos : (0 : ℝ) < (a+r).choose (r-1) := by exact_mod_cast Nat.choose_pos (by omega : r-1 ≤ a+r)
  apply le_of_mul_le_mul_left _ hpos
  rw [← hc1, mul_comm (r : ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hle (by positivity)


lemma MatchAt.diff_bound {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}
    (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hl : t.sum < s.sum) (ha : s.sum ≤ a) :
    (a : ℝ)+1 ≤ s.sum * (weightSum (ladder t) t.sum + weightSum (ladder s) s.sum) := by
  obtain ⟨z,_,hz,h1,he⟩ := h.equation hl.le
  have hd := h.hd
  rw [Multiset.sum_cons, Multiset.sum_cons] at hd
  apply tower_bound _ hz (by omega) ha (ladder_top s)
  rw [he, norm_mul, norm_pow]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h1))
  exact tower_low (ladder t) (a := b) (r := t.sum) hz hd.ge (by omega) (by omega) le_rfl

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}

lemma MatchAt.last_ladder (h : MatchAt (a ::ₘ s) (a ::ₘ t) u) :
    ∃ k, 0 < k ∧ k ≤ s.sum ∧ (ladder s - ladder t) k ≠ 0 ∧
      ∀ j, k < j → j ≤ s.sum → (ladder s - ladder t) j = 0 := by
  have hd := h.hd
  simp only [Multiset.sum_cons, add_right_inj] at hd
  let I := (Finset.range (s.sum+1)).filter fun j => (ladder s - ladder t) j ≠ 0
  have hi : I.Nonempty := by
    by_contra hn
    apply h.gen_ne
    rw [head_formula, head_formula, ← hd]
    refine Finset.sum_congr rfl fun i hi => ?_
    have he : ladder s i = ladder t i := by
      by_contra hn'
      exact hn ⟨i,Finset.mem_filter.mpr ⟨hi, sub_ne_zero.mpr hn'⟩⟩
    rw [he]
  obtain ⟨hm,hv⟩ := Finset.mem_filter.mp (I.max'_mem hi)
  have hpos : 0 < I.max' hi := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at hv
    simp [ladder, counts, sigPolyVal_one] at hv
  refine ⟨_, hpos, Nat.le_of_lt_succ (Finset.mem_range.mp hm),hv,?_⟩
  intro j hj hj'
  by_contra h0
  exact hj.not_ge (Finset.le_max' I j
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0⟩))

lemma MatchAt.same_bound (h : MatchAt (a ::ₘ s) (a ::ₘ t) u) (ha : s.sum ≤ a) :
    ∃ k, 0 < k ∧ k ≤ s.sum ∧ (a : ℝ)+1 ≤ k * weightSum (ladder s - ladder t) k := by
  have hd := h.hd
  simp only [Multiset.sum_cons, add_right_inj] at hd
  obtain ⟨z,hn,hz,_,he⟩ := h.equation hd.ge
  rw [← hd,Nat.sub_self,pow_zero,one_mul] at he
  obtain ⟨k,hk,hk',hnz,hv⟩ := h.last_ladder
  have h0 := tower_cut a z hk' hv
  rw [tower_sub,he,sub_self,eq_comm] at h0
  have hh := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hn)
  refine ⟨k,hk,hk',?_⟩
  have ht := tower_bound _ (B := 0) hz hk (hk'.trans ha) hnz (by rw [hh,norm_zero,mul_zero])
  simpa using ht


def tailCap (s t : Multiset ℕ) : ℝ :=
  max (s.sum : ℝ) (max (s.sum * (weightSum (ladder t) t.sum + weightSum (ladder s) s.sum))
    (∑ k ∈ Finset.range (s.sum+1), k * weightSum (ladder s - ladder t) k)) + s.sum

lemma MatchAt.oriented_cap (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hl : t.sum ≤ s.sum) :
    ((a ::ₘ s).sum : ℝ) ≤ tailCap s t := by
  rw [tailCap, Multiset.sum_cons, Nat.cast_add]
  apply add_le_add_left
  by_cases ha : s.sum ≤ a
  · apply le_max_of_le_right
    rcases hl.eq_or_lt with he|he
    · have hd := h.hd
      rw [Multiset.sum_cons, Multiset.sum_cons, he] at hd
      obtain rfl : b = a := by omega
      obtain ⟨k,hk,hk',hb⟩ := h.same_bound ha
      apply le_max_of_le_right
      apply le_trans (le_trans (le_add_of_nonneg_right zero_le_one) hb)
      exact Finset.single_le_sum (f := fun j : ℕ => (j : ℝ) * weightSum (ladder s - ladder t) j)
        (fun j _ => mul_nonneg (by positivity) (weightSum_pos _ _)) (Finset.mem_range.mpr (by omega))
    · apply le_max_of_le_left
      exact le_trans (le_add_of_nonneg_right zero_le_one) (h.diff_bound he ha)
  · apply le_max_of_le_left
    exact_mod_cast le_of_not_ge ha

lemma MatchAt.tail_cap (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) :
    ((a ::ₘ s).sum : ℝ) ≤ max (tailCap s t) (tailCap t s) := by
  rcases le_total t.sum s.sum with hl|hl
  · exact le_max_of_le_left (h.oriented_cap hl)
  · rw [h.hd]
    exact le_max_of_le_right (h.flip.oriented_cap hl)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma growth_cons (e j : ℕ) (s : Multiset ℕ) :
    growth (e ::ₘ s) j = (1+(e : ℝ)/j) * growth s j := by simp [growth]

lemma growth_lower (s : Multiset ℕ) (j b : ℕ) (hb : ∀ e ∈ s, e ≤ b) :
    1+(s.sum : ℝ)/j + (s.sum : ℝ)*((s.sum : ℝ)-b)/(2*j^2) ≤ growth s j := by
  induction s using Multiset.induction_on with
  | empty => simp [growth]
  | cons e s ih =>
    have he : (e : ℝ) ≤ b := by exact_mod_cast hb e (Multiset.mem_cons_self _ _)
    have h := ih fun i hi => hb i (Multiset.mem_cons_of_mem hi)
    have h' := mul_le_mul_of_nonneg_left (growth_min s j) (show 0 ≤ (e : ℝ)/j by positivity)
    have hl := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ e by positivity) (sub_nonpos.mpr he))
      (show (0 : ℝ) ≤ 2*j^2 by positivity)
    rw [growth_cons,add_mul,one_mul,Multiset.sum_cons,Nat.cast_add]
    refine le_trans ?_ (add_le_add h h')
    calc
      _ = (1+(s.sum : ℝ)/j + (s.sum : ℝ)*(s.sum-b)/(2*j^2)) +
          (e : ℝ)/j * (1+(s.sum : ℝ)/j) + (e : ℝ)*(e-b)/(2*j^2) := by ring
      _ ≤ _ := add_le_of_nonpos_right hl

lemma growth_upper (s : Multiset ℕ) (j : ℕ) (hj : 1 ≤ j) :
    growth s j ≤ 1+(s.sum : ℝ)/j + (growth s 1 - 1 - s.sum)/j^2 := by
  induction s using Multiset.induction_on with
  | empty => simp [growth]
  | cons e s ih =>
    have hh := growth_min s 1
    simp only [Nat.cast_one, div_one] at hh
    have hr : 1 ≤ (j : ℝ) := by exact_mod_cast hj
    have hj' : (0 : ℝ) < j := by positivity
    have hle := mul_nonneg (sub_nonneg.mpr hr)
      (mul_nonneg (show 0 ≤ (e : ℝ) by positivity)
        (show 0 ≤ growth s 1 - 1 - s.sum by linarith))
    rw [growth_cons,growth_cons,Multiset.sum_cons,Nat.cast_add,Nat.cast_one,div_one]
    refine le_trans (mul_le_mul_of_nonneg_left ih (by positivity)) ?_
    field_simp
    linarith


lemma MatchAt.tail_weight {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}
    (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hb : ∀ e ∈ t, e ≤ b) :
    (t.sum : ℝ) < 2 * (growth s 1 - 1) := by
  obtain ⟨j,hj,hlt⟩ := h.growth_cross
  have hl := growth_lower (b ::ₘ t) j b (by simpa using hb)
  have hr := growth_upper (a ::ₘ s) j hj
  rw [← h.hd] at hl
  have hx := lt_of_le_of_lt hl (lt_of_lt_of_le hlt hr)
  rw [add_lt_add_iff_left] at hx
  have hj' : (0 : ℝ) < j := by positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hx
  rw [← mul_assoc] at hx
  have hv := lt_of_mul_lt_mul_right hx (by positivity)
  have hs : 1 ≤ s.sum := by
    have hs1 := h.multi
    rw [Multiset.card_cons] at hs1
    obtain ⟨e,he⟩ := Multiset.exists_mem_of_ne_zero
      (Multiset.card_pos.mp (show 0 < s.card by omega))
    exact (h.hs e (Multiset.mem_cons_of_mem he)).trans (Multiset.le_sum_of_mem he)
  have hs1 : 1 ≤ (s.sum : ℝ) := by exact_mod_cast hs
  have hd : (a : ℝ) + s.sum = b + (t.sum : ℝ) := by
    exact_mod_cast (show a+s.sum=b+t.sum by simpa using h.hd)
  rw [growth_cons, Nat.cast_one, div_one,Multiset.sum_cons,Nat.cast_add,
    show (a : ℝ)+s.sum-b=t.sum by linarith] at hv
  have h1 := growth_min s 1
  rw [Nat.cast_one, div_one] at h1
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (a : ℝ)+s.sum by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (show 0 ≤ growth s 1 by linarith)]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def tails (n : ℕ) : Set (Multiset ℕ) := {s | (∀ e ∈ s, 1 ≤ e) ∧ s.sum ≤ n}

lemma tails_finite (n : ℕ) : (tails n).Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton 0).subset
    intro s hs
    change s = 0
    by_contra hn
    obtain ⟨e,he⟩ := Multiset.exists_mem_of_ne_zero hn
    exact (Nat.not_succ_le_zero 0) ((hs.1 e he).trans
      ((Multiset.le_sum_of_mem he).trans hs.2))
  | succ n ih =>
    have hf := (Set.finite_Iic (n+1)).prod ih
    apply ((Set.finite_singleton 0).union (hf.image
      (fun x : ℕ × Multiset ℕ => x.1 ::ₘ x.2))).subset
    intro s hs
    by_cases hn : s = 0
    · exact Or.inl hn
    obtain ⟨e,he⟩ := Multiset.exists_mem_of_ne_zero hn
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem he
    have hh := hs.1 e (Multiset.mem_cons_self _ _)
    have ht := hs.2
    rw [Multiset.sum_cons] at ht
    exact Or.inr ⟨(e,t),⟨show e ≤ n+1 by omega,
      fun j hj => hs.1 j (Multiset.mem_cons_of_mem hj),show t.sum ≤ n by omega⟩,rfl⟩

lemma MatchAt.max_tail {a : ℕ} {s t : Multiset ℕ} {u : ℝ}
    (h : MatchAt (a ::ₘ s) t u) :
    ∃ b r, t = b ::ₘ r ∧ (r.sum : ℝ) < 2 * (growth s 1 - 1) := by
  obtain ⟨b,hb,hle⟩ := t.toFinset.exists_max_image id
    (by simpa using h.tn)
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_toFinset.mp hb)
  exact ⟨b,r,rfl,h.tail_weight fun e he =>
    hle e (Multiset.mem_toFinset.mpr (Multiset.mem_cons_of_mem he))⟩


lemma bounded_collisions (n : ℕ) : ∃ N : ℕ, ∀ (a : ℕ) (s t : Multiset ℕ) (u : ℝ),
    s.sum ≤ n → MatchAt (a ::ₘ s) t u → (a ::ₘ s).sum < N := by
  let f := fun x : Multiset ℕ × Multiset ℕ => max (tailCap x.1 x.2) (tailCap x.2 x.1)
  obtain ⟨M,hM⟩ := (((tails_finite n).prod (tails_finite (2*2^n))).image f).bddAbove
  obtain ⟨N,hN⟩ := exists_nat_gt M
  refine ⟨N,?_⟩
  intro a s t u hs h
  obtain ⟨b,r,rfl,hr⟩ := h.max_tail
  have hs' : s ∈ tails n := ⟨fun e he => h.hs e (Multiset.mem_cons_of_mem he),hs⟩
  have hr' : r ∈ tails (2*2^n) := by
    refine ⟨fun e he => h.ht e (Multiset.mem_cons_of_mem he),?_⟩
    have hg : growth s 1 ≤ (2 : ℝ)^s.sum := by
      simpa [one_add_one_eq_two] using growth_max s 1
    have hg' : (2 : ℝ)^s.sum ≤ (2 : ℝ)^n := pow_le_pow_right₀ (by norm_num) hs
    exact_mod_cast (show (r.sum : ℝ) ≤ 2*2^n by linarith)
  have he : f (s,r) ≤ M := hM (Set.mem_image_of_mem _ (show (s,r) ∈
    (tails n) ×ˢ (tails (2*2^n)) from ⟨hs',hr'⟩))
  exact_mod_cast (h.tail_cap.trans he).trans_lt hN

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma compact_two {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) {j : ℕ} (hj : 1 ≤ j) :
    (1+((x+y-1 : ℕ) : ℝ)/j)*(1+1/(j : ℝ)) ≤ (1+(x : ℝ)/j)*(1+(y : ℝ)/j) := by
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have hy' : 1 ≤ (y : ℝ) := by exact_mod_cast hy
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')]

lemma uncons_positive {s : Multiset ℕ} (hs : ∀ e ∈ s, 1 ≤ e) (hc : 1 ≤ s.card) :
    ∃ e r, s = e ::ₘ r ∧ 1 ≤ e ∧ ∀ i ∈ r, 1 ≤ i := by
  obtain ⟨e,he⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hc)
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem he
  exact ⟨e,r,rfl,hs e he,fun i hi => hs i (Multiset.mem_cons_of_mem hi)⟩

lemma sum_pos {s : Multiset ℕ} (hs : ∀ e ∈ s, 1 ≤ e) (hc : 1 ≤ s.card) :
    1 ≤ s.sum := by
  obtain ⟨e,he⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hc)
  exact (hs e he).trans (Multiset.le_sum_of_mem he)

lemma three_lower {s : Multiset ℕ} (hs : ∀ e ∈ s, 1 ≤ e) (hc : 3 ≤ s.card)
    {j : ℕ} (hj : 1 ≤ j) :
    (1+((s.sum-2 : ℕ) : ℝ)/j)*(1+1/(j : ℝ))^2 ≤ growth s j := by
  obtain ⟨x,s,rfl,hx,hxs⟩ := uncons_positive hs (by omega)
  rw [Multiset.card_cons] at hc
  obtain ⟨y,s,rfl,hy,hys⟩ := uncons_positive hxs (by omega)
  rw [Multiset.card_cons] at hc
  have hz := sum_pos hys (by omega)
  rw [Multiset.sum_cons, Multiset.sum_cons, growth_cons,growth_cons,
    show x+(y+s.sum)-2 = x+(y+s.sum-1)-1 by omega, sq, ← mul_assoc]
  have h1 := compact_two hx (show 1 ≤ y+s.sum-1 by omega) hj
  refine le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (compact_two hy hz hj).trans (mul_le_mul_of_nonneg_left (growth_min _ _) (by positivity))


variable {s t : Multiset ℕ} {a b k l : ℕ} {u : ℝ}

lemma MatchAt.two_parts (h : MatchAt (a ::ₘ s) t u) (hs : s.sum ≤ 2) :
    t.card = 2 := by
  have ht := h.flip.multi
  by_contra he
  obtain ⟨j,hj,hgt⟩ := h.growth_cross
  have hlow := three_lower h.ht (by omega) hj
  rw [← h.hd,Multiset.sum_cons] at hlow
  have hm := h.multi
  rw [Multiset.card_cons] at hm
  have hx := h.hs a (Multiset.mem_cons_self _ _)
  have hs' := sum_pos (s := s) (fun i hi => h.hs i (Multiset.mem_cons_of_mem hi)) (by omega)
  apply hgt.not_ge
  rw [growth_cons]
  refine (mul_le_mul_of_nonneg_left (growth_max s j) (by positivity)).trans (le_trans ?_ hlow)
  rcases show s.sum = 1 ∨ s.sum = 2 by omega with hr|hr
  · rw [hr,pow_one,show a+1-2 = a-1 by omega, Nat.cast_sub hx,Nat.cast_one]
    have ha : 1 ≤ (a : ℝ) := by exact_mod_cast hx
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ (j : ℝ) by positivity)]
  · rw [hr,Nat.add_sub_cancel]

lemma growth_pair_compare (h : MatchAt ({a,k} : Multiset ℕ) {b,l} u) : b*l < a*k := by
  obtain ⟨j,hj,hgt⟩ := h.growth_cross
  have he : a+k = b+l := by simpa using h.hd
  have he' : (a : ℝ)+k = b+l := by exact_mod_cast he
  simp [growth] at hgt
  field_simp at hgt
  exact_mod_cast (show (b : ℝ)*l < a*k by linarith [congrArg (fun z : ℝ => z*j) he'])

lemma MatchAt.no_pairs (h : MatchAt s t u) (hs : s.card = 2) (ht : t.card = 2) : False := by
  obtain ⟨a,k,rfl⟩ := Multiset.card_eq_two.mp hs
  obtain ⟨b,l,rfl⟩ := Multiset.card_eq_two.mp ht
  exact (growth_pair_compare h).asymm (growth_pair_compare h.flip)

lemma MatchAt.two_tail (h : MatchAt (a ::ₘ s) t u) (hs : s.sum ≤ 2) :
    s = {1,1} ∧ ∃ b k, t = {b,k} ∧ k ≤ b := by
  have ht := h.two_parts hs
  have hm := h.multi
  have hn : (a ::ₘ s).card ≠ 2 := fun hc => h.no_pairs hc ht
  rw [Multiset.card_cons] at hm hn
  have hp : ∀ i ∈ s, 1 ≤ i := fun i hi => h.hs i (Multiset.mem_cons_of_mem hi)
  obtain ⟨x,s,rfl,hx,hxs⟩ := uncons_positive hp (by omega)
  rw [Multiset.card_cons] at hm hn
  obtain ⟨y,s,rfl,hy,hys⟩ := uncons_positive hxs (by omega)
  rw [Multiset.sum_cons, Multiset.sum_cons] at hs
  have h0 : s = 0 := by
    by_contra hn
    have := sum_pos hys (Multiset.card_pos.mpr hn)
    omega
  obtain rfl : x = 1 := by omega
  obtain rfl : y = 1 := by omega
  refine ⟨by rw [h0]; rfl,?_⟩
  obtain ⟨b,k,rfl⟩ := Multiset.card_eq_two.mp ht
  rcases le_total k b with hl|hl
  · exact ⟨b,k,rfl,hl⟩
  · exact ⟨k,b,Multiset.pair_comm _ _,hl⟩


lemma MatchAt.crossing_pair (h : MatchAt ({a,1,1} : Multiset ℕ) {b,k} u) (hk : k ≤ b) :
    a+2=b+k ∧ 3 ≤ k ∧ (k=3 ∨ k=4 ∧ b ≤ 6) := by
  have he : a+2 = b+k := by simpa using h.hd
  have he' : (a : ℝ)+2 = b+k := by exact_mod_cast he
  have hlow : 2*a+1 < b*k := by
    obtain ⟨j,hj,hgt⟩ := h.flip.growth_cross
    simp [growth] at hgt
    field_simp at hgt
    have ha : 0 ≤ (a : ℝ) := by positivity
    have hj' : 0 < (j : ℝ) := by positivity
    have ht : (2*(a : ℝ)+1)*j < (b : ℝ)*k*j := by
      linarith [congrArg (fun z : ℝ => z*j^2) he']
    exact_mod_cast (lt_of_mul_lt_mul_right ht hj'.le)
  have hhigh : b*k < 3*a+1 := by
    obtain ⟨j,hj,hgt⟩ := h.growth_cross
    simp [growth] at hgt
    field_simp at hgt
    have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
    have ht : (b : ℝ)*k*j < (3*(a : ℝ)+1)*j := by
      linarith [congrArg (fun z : ℝ => z*j^2) he',
        mul_le_mul_of_nonneg_left hj' (show 0 ≤ (a : ℝ) by positivity)]
    exact_mod_cast (lt_of_mul_lt_mul_right ht (by positivity))
  have hk' := h.ht k (by simp)
  have h3 : 3 ≤ k := by
    by_contra! hg
    interval_cases k <;> omega
  refine ⟨he,h3,?_⟩
  rcases h3.eq_or_lt with h3|h3
  · exact Or.inl h3.symm
  right
  have hl : k ≤ 4 := by
    by_contra! h5
    nlinarith [Nat.mul_le_mul (show 5 ≤ b by omega) h5,
      Nat.mul_le_mul (show 5 ≤ b by omega) (show 0 ≤ k-5 by omega),
      Nat.sub_add_cancel h5]
  obtain rfl : k = 4 := by omega
  exact ⟨rfl,by omega⟩

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

lemma choose_three (a : ℕ) :
    (a.choose 3 : K) = a * (a-1 : K) * (a-2) / 6 := by
  by_cases h : 2 ≤ a
  · have ha := congrArg (fun i : ℕ => (i : K)) (Nat.choose_succ_right_eq a 2)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h,Nat.cast_choose_two] at ha
    norm_num at ha
    linear_combination ha / 3
  · interval_cases a <;> norm_num [Nat.choose]

lemma first_poly (a : ℕ) (w : K) :
    aeval w (gen ({a,1,1} : Multiset ℕ).sum (counts {a,1,1})) =
      1+(3*a+1)*w+(a : K)^2*w^2 := by
  rw [show ({a,1,1} : Multiset ℕ) = a ::ₘ {1,1} from rfl,head_formula]
  have h0 : ladder {1,1} 0 = 1 := by decide
  have h1 : ladder {1,1} 1 = 3 := by decide
  have h2 : ladder {1,1} 2 = 2 := by decide
  rw [show ({1,1} : Multiset ℕ).sum = 2 by decide]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,h0,h1,h2,
    Nat.choose_one_right,Nat.choose_zero_right,map_add,map_zero,map_mul, map_pow,
    map_sub, map_one, aeval_X, aeval_C,algebraMap_int_eq, Int.coe_castRingHom,
    Int.cast_natCast, Nat.cast_choose_two, Nat.cast_add]
  norm_num
  ring


lemma second_poly (b : ℕ) (w : K) :
    aeval w (gen ({b,3} : Multiset ℕ).sum (counts {b,3})) =
      1+3*b*w+3*b*((b : K)-1)/2*w^2 + (b : K)*(b-1)*(b-2)/6*w^3 := by
  rw [show ({b,3} : Multiset ℕ) = b ::ₘ {3} from rfl,head_formula]
  have h0 : ladder {3} 0 = 1 := by decide
  have h1 : ladder {3} 1 = 3 := by decide
  have h2 : ladder {3} 2 = 3 := by decide
  have h3 : ladder {3} 3 = 1 := by decide
  rw [Multiset.sum_singleton]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,h0,h1,h2,h3,
    Nat.choose_one_right,Nat.choose_zero_right,map_add,map_zero,map_mul, map_pow,
    map_sub, map_one, aeval_X, aeval_C,algebraMap_int_eq, Int.coe_castRingHom,
    Int.cast_natCast, Nat.cast_choose_two, choose_three, Nat.cast_add]
  norm_num
  ring

lemma fourth_poly (b : ℕ) (hb : 4 ≤ b) (hb' : b ≤ 6) (w : ℝ) :
    aeval w (gen ({b,4} : Multiset ℕ).sum (counts {b,4})) =
      1+4*b*w+3*b*((b : ℝ)-1)*w^2 + 2*b*(b-1)*(b-2)/3*w^3 +
      (b : ℝ)*(b-1)*(b-2)*(b-3)/24*w^4 := by
  rw [show ({b,4} : Multiset ℕ) = b ::ₘ {4} from rfl,head_formula]
  have h0 : ladder {4} 0 = 1 := by decide
  have h1 : ladder {4} 1 = 4 := by decide
  have h2 : ladder {4} 2 = 6 := by decide
  have h3 : ladder {4} 3 = 4 := by decide
  have h4 : ladder {4} 4 = 1 := by decide
  rw [Multiset.sum_singleton]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,h0,h1,h2,h3,h4,
    Nat.choose_one_right,Nat.choose_zero_right,map_add,map_zero,map_mul, map_pow,
    map_sub, map_one, aeval_X, aeval_C,algebraMap_int_eq, Int.coe_castRingHom,
    Int.cast_natCast]
  interval_cases b <;> norm_num [Nat.choose] <;> ring

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma tri_relation {K : Type*} [Field K] [CharZero K] {w : K} (hw : w ≠ 0) {b : ℕ}
    (he : aeval w (gen ({b+1,1,1} : Multiset ℕ).sum (counts {b+1,1,1})) =
      aeval w (gen ({b,3} : Multiset ℕ).sum (counts {b,3}))) :
    4 + (((b : K)+1)^2-3*b*(b-1)/2)*w - (b : K)*(b-1)*(b-2)/6*w^2 = 0 := by
  rw [first_poly,second_poly,Nat.cast_add,Nat.cast_one] at he
  apply mul_left_cancel₀ hw
  rw [mul_zero]
  linear_combination he

lemma tri_small {u : ℝ} {b : ℕ} (hb : 3 ≤ b) (hb' : b ≤ 5)
    (h : MatchAt ({b+1,1,1} : Multiset ℕ) {b,3} u) : False := by
  have hr := tri_relation h.hu.ne' h.gen_eval
  have h1 := h.hu
  have h2 := h.hv
  interval_cases b <;> norm_num at hr <;> nlinarith

lemma tri_large_ineq (x : ℝ) (hx : 6 ≤ x) :
    4 + |(x+1)^2-3*x*(x-1)/2| < x*(x-1)*(x-2)/6 := by
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  rw [← lt_sub_iff_add_lt', abs_lt]
  constructor <;> nlinarith [sq_nonneg y,show 0 ≤ y^3 by positivity]

lemma tri_large {u : ℝ} {b : ℕ} (hb : 6 ≤ b)
    (h : MatchAt ({b+1,1,1} : Multiset ℕ) {b,3} u) : False := by
  obtain ⟨w,hw,_,he⟩ := h.outside
  have hw0 : w ≠ 0 := by intro hw0; norm_num [hw0] at hw
  have hr := tri_relation hw0 he
  let L : ℝ := ((b : ℝ)+1)^2-3*b*(b-1)/2
  let M : ℝ := (b : ℝ)*(b-1)*(b-2)/6
  have hM : 4 + |L| < M := tri_large_ineq _ (by exact_mod_cast hb)
  have hm : (M : ℂ) = 4 * (w⁻¹)^2 + (L : ℂ) * w⁻¹ := by
    unfold M L
    push_cast
    apply mul_right_cancel₀ (pow_ne_zero 2 hw0)
    rw [add_mul, mul_assoc (4 : ℂ), inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hw0), mul_one,
      mul_assoc _ w⁻¹, pow_two w, ← mul_assoc w⁻¹ w w, inv_mul_cancel₀ hw0,one_mul]
    linear_combination -hr
  have hi : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw
  have hle := norm_add_le (4 * (w⁻¹)^2) ((L : ℂ) * w⁻¹)
  rw [← hm, norm_mul,norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs] at hle
  rw [show ‖(4 : ℂ)‖ = 4 by norm_num] at hle
  exact hM.not_ge ((le_abs_self M).trans (hle.trans
    (add_le_add (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (norm_nonneg _) hi))
      (mul_le_of_le_one_right (abs_nonneg _) hi))))


end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def valueSide (a : ℕ) (x : ℝ) : ℝ :=
  x^2 * (1+(3*a+1)*x+(a : ℝ)^2*x^2)

lemma side_mono (a : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    valueSide a x ≤ valueSide a y := by
  unfold valueSide
  have hy := hx.trans h
  gcongr

lemma four_exclude {u : ℝ} {b : ℕ} (hb : 4 ≤ b) (hb' : b ≤ 6)
    (h : MatchAt ({b+2,1,1} : Multiset ℕ) {b,4} u) : False := by
  have hr := h.gen_eval
  rw [first_poly, fourth_poly b hb hb'] at hr
  have h1 := h.hu
  have h2 := h.hv
  have hF : (1-u)^(b+4) = valueSide (b+2) u := by
    have hz := radix_eval h.hs h.sn h.hu h.hv h.es
    rw [radix,map_sub,map_pow,map_sub,map_one,aeval_X,map_mul,map_pow,aeval_X,first_poly,
      sub_eq_zero] at hz
    simpa [valueSide, Nat.add_assoc] using hz
  rcases hb.eq_or_lt with he|he
  · subst b
    have hh : u < 1/4 := by
      by_contra! hx
      have hl : (1-u)^(4+4) ≤ (1-1/4 : ℝ)^(4+4) := by gcongr
      have hm := side_mono (4+2) (by norm_num) hx
      have hf : (1-1/4 : ℝ)^(4+4) < valueSide (4+2) (1/4) := by norm_num [valueSide]
      exact hf.not_ge (hm.trans (hF.ge.trans hl))
    have hc : u^3 < (1/4 : ℝ)^3 := by gcongr
    have hd : u^4 < (1/4 : ℝ)^4 := by gcongr
    norm_num at hr
    have hpoly : 3-16*u^2-u^3=0 := by
      apply mul_left_cancel₀ h1.ne'
      linear_combination hr
    nlinarith
  · have hh : 1/7 < u := by
      by_contra! hx
      have hl : (1-1/7 : ℝ)^(b+4) ≤ (1-u)^(b+4) := by gcongr
      have hm := side_mono (b+2) h1.le hx
      have hf : valueSide (b+2) (1/7) < (1-1/7 : ℝ)^(b+4) := by
        interval_cases b <;> norm_num [valueSide]
      exact hf.not_ge (hl.trans (hF.le.trans hm))
    have hi := mul_pos h1 (sub_pos.mpr hh)
    interval_cases b <;> norm_num at hr <;>
      nlinarith [show 0 < u^3 by positivity,show 0 < u^4 by positivity]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}

lemma MatchAt.deep (h : MatchAt s t u) (ha : a ∈ s) : a+3 ≤ s.sum := by
  obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.sum_cons]
  by_contra! hlt
  obtain ⟨rfl, b, k, rfl, hkb⟩ := h.two_tail (by omega)
  change MatchAt ({a,1,1} : Multiset ℕ) {b,k} u at h
  obtain ⟨hd,h3,he⟩ := h.crossing_pair hkb
  rcases he with rfl | ⟨rfl,h6⟩
  · obtain rfl : a=b+1 := by omega
    rcases le_or_gt 6 b with hb|hb
    · exact tri_large hb h
    · exact tri_small hkb (by omega) h
  · obtain rfl : a=b+2 := by omega
    exact four_exclude hkb h6 h

lemma MatchAt.weight_six (h : MatchAt s t u) : 6 ≤ s.sum := by
  rcases h.large_part with ⟨a,ha,h3⟩ | ⟨a,ha,h3⟩
  · have := h.deep ha; omega
  · rw [h.hd]
    have := h.flip.deep ha; omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def slope (s : Multiset ℕ) (p i : ℕ) : ℤ :=
  (counts s (p+i)-counts s i) / p

variable {p a i : ℕ} {s : Multiset ℕ} [Fact p.Prime]

lemma slope_mul (hs : ∀ e ∈ s, e < p) (j : ℕ) :
    (p : ℤ) * slope s p j = counts s (p+j) - counts s j := by
  apply Int.mul_ediv_cancel'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,periodic_counts hs,sub_self]

lemma fraction_step (s : Multiset ℕ) (a i : ℕ) :
    ((a : ℤ)+1) * counts ((a+1) ::ₘ s) i = (a+i+1 : ℤ) * counts (a ::ₘ s) i := by
  rw [counts_cons, counts_cons, show a+1+i = a+i+1 by omega,
      ← mul_assoc, ← mul_assoc]
  have h := Nat.add_one_mul_choose_eq (a+i) a
  rw [mul_comm _ (a+1)] at h
  congr 1
  exact_mod_cast h.symm

lemma slope_step (hs : ∀ e ∈ s, e < p) (ha : a+1 < p) (i : ℕ) :
    ((a : ZMod p)+1) * (slope ((a+1) ::ₘ s) p i : ZMod p) =
    ((a : ZMod p)+i+1) * (slope (a ::ₘ s) p i : ZMod p) + counts (a ::ₘ s) i := by
  have hs' : ∀ e ∈ a ::ₘ s, e < p := by simp [show a < p by omega]; exact hs
  have he : ((a : ℤ)+1) * slope ((a+1) ::ₘ s) p i =
      ((a : ℤ)+i+1) * slope (a ::ₘ s) p i + counts (a ::ₘ s) (p+i) := by
    have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    apply mul_left_cancel₀ hp
    rw [mul_left_comm, slope_mul (by simp [ha]; exact hs), mul_add (p : ℤ), mul_left_comm (p : ℤ),
      slope_mul hs', mul_sub, fraction_step, fraction_step]
    push_cast
    ring
  have hv := congrArg (Int.castRingHom (ZMod p)) he
  simpa only [Int.coe_castRingHom, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast,
    periodic_counts hs'] using hv


lemma small_succ_ne (ha : a+1 < p) : (a : ZMod p)+1 ≠ 0 := by
  rw [← Nat.cast_add_one,Ne,ZMod.natCast_eq_zero_iff]
  exact fun h => ha.not_ge (Nat.le_of_dvd (by omega) h)

lemma slope_period (hs : ∀ e ∈ s, e < p) (i : ℕ) :
    (slope s p (p+i) : ZMod p) = (slope s p i : ZMod p) := by
  induction s using Multiset.induction_on with
  | empty => simp [slope,counts,sigPolyVal]
  | cons a s ih =>
    rw [Multiset.forall_mem_cons] at hs
    specialize ih hs.2
    obtain ⟨ha,hs⟩ := hs
    induction a with
    | zero => simpa [slope,counts_cons] using ih
    | succ a hi =>
      apply mul_left_cancel₀ (small_succ_ne ha)
      have hs' : ∀ e ∈ a ::ₘ s, e < p := Multiset.forall_mem_cons.mpr ⟨by omega,hs⟩
      rw [slope_step hs ha, slope_step hs ha, hi (by omega), periodic_counts hs']
      simp

lemma slope_gen (hs : ∀ e ∈ s, e < p) :
    C (p : ℤ) * gen s.sum (slope s p) = offsetGen s p - gen s.sum (counts s) := by
  suffices hl : ∀ (d : ℕ) (f g l : ℕ → ℤ), (∀ i, (p : ℤ) * l i = f i - g i) →
      C (p : ℤ) * gen d l = gen d f - gen d g from hl _ _ _ _ (slope_mul hs)
  intro d
  induction d with
  | zero =>
    intro f g l h
    rw [gen,gen,gen,← map_mul,h, map_sub]
  | succ d ih =>
    intro f g l h
    have h1 := ih (fwdDiff 1 f) (fwdDiff 1 g) (fwdDiff 1 l) (by
      intro i
      simp only [fwdDiff,mul_sub,h]
      ring)
    have h2 := congrArg (C : ℤ →+* ℤ[X]) (h 0)
    rw [map_mul,map_sub] at h2
    simp only [gen]
    linear_combination (1-X)^(d+1) * h2 + X*h1


lemma slope_diff (hs : ∀ e ∈ s, e < p) :
    (fwdDiff 1)^[s.sum+1] (slope s p) = 0 := by
  have hf : (p : ℤ) • slope s p = (fun i => counts s (p+i)) - counts s :=
    funext (slope_mul hs)
  have he := congrArg ((fwdDiff 1)^[s.sum+1]) hf
  have hh (f g : ℕ → ℤ) (n : ℕ) : (fwdDiff 1)^[n] (f-g) =
      (fwdDiff 1)^[n] f - (fwdDiff 1)^[n] g := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      ext
      simp [fwdDiff]
      ring
  rw [hh, counts_diff, offset_diff, sub_zero, fwdDiff_iter_const_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

def secondBlock (s : Multiset ℕ) (p : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range p, C (slope s p i) * X^i

lemma slope_block (hs : ∀ e ∈ s, e < p) (hd : p ≤ s.sum+1) :
    red p (gen s.sum (slope s p)) = (1-X)^(s.sum+1-p) * red p (secondBlock s p) := by
  have he (r : ℕ) : gen s.sum (slope s p) =
      (1-X)^(s.sum+1) * (∑ i ∈ Finset.range r, C (slope s p i) * X^i) +
       X^r * gen s.sum (fun i => slope s p (r+i)) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hh : (fwdDiff 1)^[s.sum+1] (fun i => slope s p (r+i)) = 0 := by
        rw [show (fun i => slope s p (r+i)) = (fun i => slope s p (i+r)) by ext;rw [add_comm r]]
        ext i
        rw [fwdDiff_iter_comp_add,slope_diff hs]; rfl
      rw [ih, gen_tail _ _ hh, Finset.sum_range_succ]
      rw [show (fun i : ℕ => slope s p (r+(i+1))) = (fun i => slope s p (r+1+i)) by
        ext i; rw [show r+(i+1)=r+1+i by omega],add_zero]
      ring
  have ht : red p (gen s.sum (fun i => slope s p (p+i))) = red p (gen s.sum (slope s p)) :=
    gen_mod (slope_period hs) _
  have hc := congrArg (red p) (he p)
  unfold secondBlock red at *
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    map_X,Polynomial.map_one,ht] at hc
  have hx : (1-X : (ZMod p)[X]) ≠ 0 := by
    rw [← neg_sub, neg_ne_zero, ← C_1]
    exact X_sub_C_ne_zero _
  apply mul_left_cancel₀ (pow_ne_zero p hx)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hd, sub_pow_char (p := p) _ _, one_pow,
    sub_mul, one_mul]
  exact sub_eq_of_eq_add hc

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b i : ℕ} {s : Multiset ℕ} [Fact p.Prime]

lemma big_zero (ha : a < p) (hi : i < p) (hai : p ≤ a+i) (s : Multiset ℕ) :
    (counts (a ::ₘ s) i : ZMod p) = 0 := by
  rw [counts_cons,Int.cast_mul,Int.cast_natCast,
    (ZMod.natCast_eq_zero_iff _ _).mpr ((Fact.out : p.Prime).dvd_choose_add ha hi hai),zero_mul]

lemma slope_zero (hs : ∀ e ∈ s, e < p) (ha : a < p) (hb : b < p)
    (hi : i < p) (hai : p ≤ a+i) (hbi : p ≤ b+i) :
    (slope (a ::ₘ b ::ₘ s) p i : ZMod p) = 0 := by
  have hbase : ∀ e ∈ b ::ₘ s, e < p := Multiset.forall_mem_cons.mpr ⟨hb,hs⟩
  induction a with
  | zero => omega
  | succ a ih =>
    apply mul_left_cancel₀ (small_succ_ne ha)
    rw [slope_step hbase ha, counts_cons, Int.cast_mul,big_zero hb hi hbi, mul_zero,add_zero,mul_zero]
    by_cases h : p ≤ a+i
    · rw [ih (by omega) h, mul_zero]
    · rw [← Nat.cast_add, ← Nat.cast_add_one, show a+i+1=p by omega, ZMod.natCast_self, zero_mul]

lemma slope_not_zero (hs : ∀ e ∈ s, e+i < p) (ha : a < p) (hi : i < p) (hai : p ≤ a+i) :
    (slope (a ::ₘ s) p i : ZMod p) ≠ 0 := by
  have hx : ∀ e ∈ s, e < p := fun e he => by have := hs e he; omega
  induction a with
  | zero => omega
  | succ a ih =>
    intro hz
    have he := slope_step hx ha i
    rw [hz,mul_zero] at he
    by_cases h : p ≤ a+i
    · rw [big_zero (by omega : a < p) hi h, add_zero] at he
      have hn : (a : ZMod p)+i+1 ≠ 0 := by
        rw [← Nat.cast_add,← Nat.cast_add_one,Ne,ZMod.natCast_eq_zero_iff]
        intro hd
        have hl := Nat.le_of_dvd (by omega : 0 < a+i+1-p) (Nat.dvd_sub hd (dvd_refl p))
        omega
      exact mul_ne_zero hn (ih (by omega) h) he.symm
    · rw [← Nat.cast_add, ← Nat.cast_add_one, show a+i+1=p by omega, ZMod.natCast_self,
        zero_mul,zero_add] at he
      exact counts_no_zero (s := a ::ₘ s) (j := i) (p := p)
        (Multiset.forall_mem_cons.mpr ⟨by omega,hs⟩) he.symm


lemma second_coeff (s : Multiset ℕ) (p i : ℕ) : (red p (secondBlock s p)).coeff i =
    if i < p then (slope s p i : ZMod p) else 0 := by
  by_cases h : i < p <;> simp [red, secondBlock, coeff_map, finsetSum_coeff, h]

lemma second_le (hs : ∀ e ∈ s, e ≤ b) (ha : a < p) (hb : b ≤ a) :
    (red p (secondBlock (a ::ₘ b ::ₘ s) p)).natDegree ≤ p-1-b := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [second_coeff]
  split_ifs with h
  · apply slope_zero _ ha (by omega) h (by omega) (by omega)
    intro e he
    have := hs e he
    omega
  · rfl

lemma second_deg (hs : ∀ e ∈ s, e ≤ b) (ha : a < p) (hb : b < a) :
    (red p (secondBlock (a ::ₘ b ::ₘ s) p)).natDegree = p-1-b := by
  apply le_antisymm (second_le hs ha hb.le)
  apply le_natDegree_of_ne_zero
  rw [second_coeff,if_pos (by omega)]
  apply slope_not_zero _ ha (by omega) (by omega)
  rw [Multiset.forall_mem_cons]
  exact ⟨by omega,fun e he => by have := hs e he; omega⟩

lemma topDegree (hs : ∀ e ∈ s, e ≤ b) (ha : a < p) (hb : b ≤ a) :
    (red p (chunk (a ::ₘ b ::ₘ s) p)).natDegree = p-1-a := by
  apply chunk_degree (Multiset.mem_cons_self _ _) _ ha
  exact Multiset.forall_mem_cons.mpr ⟨le_rfl,Multiset.forall_mem_cons.mpr
    ⟨hb, fun e he => (hs e he).trans hb⟩⟩

lemma chunk_ne (s : Multiset ℕ) (p : ℕ) [Fact p.Prime] : red p (chunk s p) ≠ 0 := by
  intro hz
  have hh := congrArg (fun f => coeff f 0) hz
  change (red p (chunk s p)).coeff 0 = (0 : (ZMod p)[X]).coeff 0 at hh
  rw [chunk_coeff, if_pos (Fact.out : p.Prime).pos] at hh
  simp [counts,sigPolyVal_one] at hh

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def geomLift (s : Multiset ℕ) (p : ℕ) : ℤ[X] :=
  (∑ i ∈ Finset.range p, X^i) - X^2 * chunk s p

variable {p : ℕ} {s t : Multiset ℕ} [Fact p.Prime]

lemma one_X_ne (p : ℕ) [Fact p.Prime] : (1-X : (ZMod p)[X]) ≠ 0 := by
  rw [← neg_sub, neg_ne_zero, ← C_1]
  exact X_sub_C_ne_zero _

lemma geomLift_red (s : Multiset ℕ) :
    red p (geomLift s p) = residual s p := by
  unfold geomLift red residual
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_X,Polynomial.map_sum]
  congr 1
  apply mul_right_cancel₀ (one_X_ne p)
  rw [geom_sum_mul_neg,← pow_succ,Nat.sub_add_cancel (Fact.out : p.Prime).pos,
      sub_pow_char (p := p) _ _,one_pow]

lemma split_lift (hs : ∀ e ∈ s, e < p) :
    (1-X^p) * radix s = (1-X)^(s.sum+1) * geomLift s p -
       C (p : ℤ) * X^(p+2) * gen s.sum (slope s p) := by
  have h := slope_gen hs
  rw [radix,geomLift,pow_succ (1-X : ℤ[X])]
  rw [show (1-X : ℤ[X])^s.sum * (1-X) * ((∑ i ∈ Finset.range p, X^i)-X^2*chunk s p) =
        (1-X)^s.sum * (1-X^p) - (1-X)^(s.sum+1) * X^2 * chunk s p by
       rw [mul_sub, mul_assoc _ _ (∑ i ∈ Finset.range p, (X : ℤ[X])^i),
         mul_comm (1-X : ℤ[X]) (∑ i ∈ Finset.range p, X^i),geom_sum_mul_neg,pow_succ]; ring]
  linear_combination X^(p+2) * h - X^2 * chunk_sum s p

lemma second_lift (hd : s.sum = t.sum) (hs : ∀ e ∈ s, e < p)
    (ht : ∀ e ∈ t, e < p) (hp : p ≤ s.sum+1) :
    ∃ J : ℤ[X], radix s * geomLift t p - radix t * geomLift s p = C (p : ℤ) * J := by
  apply p_dvd_red
  unfold red
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul]
  change red p (radix s) * red p (geomLift t p) - red p (radix t) * red p (geomLift s p) = 0
  rw [radix_chunk hs hp, radix_chunk ht (by rwa [← hd]), ← hd,
    geomLift_red, geomLift_red]
  unfold residual
  ring


lemma divided_identity {J : ℤ[X]} (hd : s.sum = t.sum) (hs : ∀ e ∈ s, e < p)
    (ht : ∀ e ∈ t, e < p)
    (hJ : radix s * geomLift t p - radix t * geomLift s p = C (p : ℤ) * J) :
    (1-X^p) * J = X^(p+2) *
      (gen t.sum (slope t p) * geomLift s p - gen s.sum (slope s p) * geomLift t p) := by
  have hh := split_lift hs
  rw [show (1-X : ℤ[X])^(s.sum+1) = (1-X)^(t.sum+1) by rw [hd]] at hh
  apply mul_left_cancel₀ (C_ne_zero.mpr (show (p : ℤ) ≠ 0 by
    exact_mod_cast (Fact.out : p.Prime).ne_zero))
  linear_combination geomLift t p * hh - geomLift s p * split_lift ht - (1-X^p) * hJ

lemma div_identity_red {J : ℤ[X]} (hd : s.sum = t.sum) (hs : ∀ e ∈ s, e < p)
    (ht : ∀ e ∈ t, e < p) (hp : p ≤ s.sum+1)
    (hJ : radix s * geomLift t p - radix t * geomLift s p = C (p : ℤ) * J) :
    (1-X)^p * red p J = (1-X)^(s.sum+1-p) * (X^(p+2) *
      (red p (secondBlock t p) * residual s p - red p (secondBlock s p) * residual t p)) := by
  have hh := congrArg (red p) (divided_identity hd hs ht hJ)
  have h1 := slope_block hs hp
  have h2 := slope_block ht (by rwa [← hd])
  have h3 := geomLift_red (p := p) s
  have h4 := geomLift_red (p := p) t
  rw [← hd] at h2 hh
  rw [sub_pow_char (p := p) _ _,one_pow]
  unfold red at hh h1 h2 h3 h4 ⊢
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_one,
    map_X,h1,h2,h3,h4] at hh
  rw [hh]; ring


lemma block_cancel {p : ℕ} [Fact p.Prime] {J : ℤ[X]} {H : (ZMod p)[X]} {k : ℕ}
    (he : (1-X)^p * red p J = (1-X)^k * (X^(p+2) * H))
    (hj : (1-X)^k ∣ red p J) : (1-X)^p ∣ H := by
  obtain ⟨K,hK⟩ := hj
  rw [hK,mul_left_comm] at he
  have hc : IsCoprime (1-X : (ZMod p)[X]) X := ⟨1,1,by ring⟩
  apply (hc.pow_left.pow_right (n := p+2)).dvd_of_dvd_mul_left
  exact ⟨K,(mul_left_cancel₀ (pow_ne_zero k (one_X_ne p)) he).symm⟩

lemma block_cross {p : ℕ} [Fact p.Prime] {A B C D : (ZMod p)[X]}
    (he : (1-X)^p ∣ B * ((1-X)^(p-1)-X^2*C) - A * ((1-X)^(p-1)-X^2*D)) :
    (1-X)^(p-1) ∣ A * D - B * C := by
  have hc : IsCoprime (1-X : (ZMod p)[X]) X := ⟨1,1,by ring⟩
  apply (hc.pow_left.pow_right (n := 2)).dvd_of_dvd_mul_left
  obtain ⟨H,hH⟩ := (pow_dvd_pow (1-X) (Nat.sub_le p 1)).trans he
  refine ⟨H - B + A,?_⟩
  linear_combination hH

lemma MatchAt.second_test {u : ℝ} (h : MatchAt s t u)
    (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p)
    (hd : s.sum < 2*p) (hp : p ≤ s.sum+1) (hq : (p : ℤ) ∣ (minpoly ℤ u).eval 1) :
    (1-X)^(p-1) ∣ red p (secondBlock s p) * red p (chunk t p) -
      red p (secondBlock t p) * red p (chunk s p) := by
  obtain ⟨J,hJ⟩ := second_lift h.hd hs ht hp
  have hpos : 0 < s.sum := by have := (Fact.out : p.Prime).two_le; omega
  have hf : (1-X)^(s.sum+1-p) ∣ red p (radix s) := by
    rw [radix_chunk hs hp]; exact dvd_mul_right _ _
  have hh := ramified_factor h.left_dvd (once_radix hpos hd) hq hf
  have hj : (1-X)^(s.sum+1-p) ∣ red p J :=
    hh.trans (Polynomial.map_dvd _ (h.lift_dvd hJ))
  exact block_cross (block_cancel (div_identity_red h.hd hs ht hp hJ) hj)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b c e : ℕ} {s t : Multiset ℕ} {u : ℝ} [Fact p.Prime]

lemma block_obstruction (hs : ∀ i ∈ s, i ≤ b) (ht : ∀ i ∈ t, i ≤ e)
    (hba : b ≤ a) (hec : e ≤ c) (ha : a < p) (hc : c < p)
    (hgap : b+c < a+e) (hwide : p ≤ b+c) :
    ¬ (1-X)^(p-1) ∣
      red p (secondBlock (a ::ₘ b ::ₘ s) p) * red p (chunk (c ::ₘ e ::ₘ t) p) -
      red p (secondBlock (c ::ₘ e ::ₘ t) p) * red p (chunk (a ::ₘ b ::ₘ s) p) := by
  intro hd
  have hm := second_deg hs ha (by omega)
  have hn : red p (secondBlock (a ::ₘ b ::ₘ s) p) ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hm
    omega
  have hl : (red p (secondBlock (a ::ₘ b ::ₘ s) p) * red p (chunk (c ::ₘ e ::ₘ t) p)).natDegree =
      p-1-b + (p-1-c) := by
    rw [natDegree_mul hn (chunk_ne _ _),hm,topDegree ht hc hec]
  have hr : (red p (secondBlock (c ::ₘ e ::ₘ t) p) * red p (chunk (a ::ₘ b ::ₘ s) p)).natDegree <
      p-1-b + (p-1-c) := by
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [topDegree hs ha hba]
    have := second_le ht hc hec
    omega
  have hind := hr.trans_eq hl.symm
  have hh := natDegree_le_of_dvd hd (sub_ne_zero.mpr (fun h => hind.ne (congrArg natDegree h.symm)))
  rw [natDegree_sub_eq_left_of_natDegree_lt hind,hl,natDegree_pow,← neg_sub,
    natDegree_neg,← C_1, natDegree_X_sub_C, mul_one] at hh
  omega

omit [Fact p.Prime] in
lemma under_prime (hs : ∀ i ∈ s, i ≤ b) (hba : b ≤ a) (ha : a < p) :
    ∀ i ∈ a ::ₘ b ::ₘ s, i < p :=
  Multiset.forall_mem_cons.mpr ⟨ha, Multiset.forall_mem_cons.mpr ⟨by omega,
    fun i hi => by have := hs i hi; omega⟩⟩

lemma MatchAt.avoid_peak (h : MatchAt (a ::ₘ b ::ₘ s) (c ::ₘ e ::ₘ t) u)
    (hs : ∀ i ∈ s, i ≤ b) (ht : ∀ i ∈ t, i ≤ e)
    (hba : b ≤ a) (hec : e ≤ c) (ha : a < p) (hc : c < p)
    (hgap : b+c < a+e) (hwide : p ≤ b+c) (hd : (a ::ₘ b ::ₘ s).sum < 2*p)
    (hp : p ≤ (a ::ₘ b ::ₘ s).sum+1) :
    IsCoprime (red p (minpoly ℤ u)) (1-X) := by
  apply IsCoprime.symm
  apply avoid_one
  intro hz
  exact block_obstruction hs ht hba hec ha hc hgap hwide (h.second_test
    (under_prime hs hba ha) (under_prime ht hec hc) hd hp ((red_one p _).mp hz))


lemma MatchAt.avoid_bound (h : MatchAt s t u)
    (hs : ∀ i ∈ s, i < p) (ht : ∀ i ∈ t, i < p) (hp : p ≤ s.sum+1)
    (hcop : IsCoprime (red p (minpoly ℤ u)) (1-X))
    (hne : red p (chunk s p) ≠ red p (chunk t p)) :
    (minpoly ℤ u).natDegree + 1 ≤
      (red p (chunk s p) - red p (chunk t p)).natDegree := by
  have hx : IsCoprime (red p (minpoly ℤ u)) X := prime_to_X (h.red_dvd p)
  have l := h.red_dvd p
  have r := h.flip.red_dvd p
  rw [radix_chunk hs hp] at l
  rw [radix_chunk ht (by rwa [← h.hd]), ← h.hd] at r
  have hm := dvd_sub (hcop.pow_right.dvd_of_dvd_mul_left r) (hcop.pow_right.dvd_of_dvd_mul_left l)
  rw [sub_sub_sub_cancel_left, ← mul_sub] at hm
  have hdiv := hx.pow_right.dvd_of_dvd_mul_left hm
  have hx' : X ∣ red p (chunk s p) - red p (chunk t p) := by
    rw [X_dvd_iff, coeff_sub, chunk_coeff, chunk_coeff]
    simp [counts,sigPolyVal_one]
  have hle := natDegree_le_of_dvd (hx.mul_dvd hdiv hx') (sub_ne_zero.mpr hne)
  have hn := minpoly.monic h.integral
  rw [natDegree_mul (show red p (minpoly ℤ u) ≠ 0 from (hn.map _).ne_zero) X_ne_zero,
    natDegree_X, red, hn.natDegree_map] at hle
  exact hle

lemma MatchAt.peak_bound (h : MatchAt (a ::ₘ b ::ₘ s) (c ::ₘ e ::ₘ t) u)
    (hs : ∀ i ∈ s, i ≤ b) (ht : ∀ i ∈ t, i ≤ e)
    (hba : b ≤ a) (hec : e ≤ c) (ha : a < p) (hc : c < p)
    (hgap : b+c < a+e) (hwide : p ≤ b+c) (hd : (a ::ₘ b ::ₘ s).sum < 2*p)
    (hp : p ≤ (a ::ₘ b ::ₘ s).sum+1) (hneq : a ≠ c) :
    (minpoly ℤ u).natDegree + min a c + 2 ≤ p := by
  have hcop := h.avoid_peak hs ht hba hec ha hc hgap hwide hd hp
  have hn : red p (chunk (a ::ₘ b ::ₘ s) p) ≠ red p (chunk (c ::ₘ e ::ₘ t) p) := by
    intro he
    have hh := congrArg natDegree he
    rw [topDegree hs ha hba,topDegree ht hc hec] at hh
    omega
  have hle := (h.avoid_bound (under_prime hs hba ha) (under_prime ht hec hc) hp hcop hn).trans
    (natDegree_sub_le _ _)
  rw [topDegree hs ha hba,topDegree ht hc hec] at hle
  omega

lemma MatchAt.peak_separation (h : MatchAt (a ::ₘ b ::ₘ s) (c ::ₘ e ::ₘ t) u)
    (hs : ∀ i ∈ s, i ≤ b) (ht : ∀ i ∈ t, i ≤ e)
    (hba : b ≤ a) (hec : e ≤ c) (ha : a < p) (hc : c < p)
    (hgap : b+c < a+e) (hwide : p ≤ b+c) (hd : (a ::ₘ b ::ₘ s).sum < 2*p)
    (hp : p ≤ (a ::ₘ b ::ₘ s).sum+1) (hneq : a ≠ c) :
    min a c + 4 ≤ p := by
  have := h.peak_bound hs ht hba hec ha hc hgap hwide hd hp hneq
  have := h.degree_bounds
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def loss (s : Multiset ℕ) := (s.map fun e => e-1).sum
def cost (s : Multiset ℕ) := (s.map fun e => e.choose 2).sum
def unitRatio (j : ℕ) : ℝ := 1+1/(j : ℝ)
def penalty (j : ℕ) : ℝ := 1+1/((j : ℝ)*(j+2))

variable {j e : ℕ}

lemma penalty_one (hj : 1 ≤ j) : 1 ≤ penalty j := by
  unfold penalty
  exact le_add_of_nonneg_right (by positivity)

lemma penalty_step (j e : ℕ) (hj : 1 ≤ j) :
    (1+(e : ℝ)/j)*unitRatio j =
    (1+((e+1 : ℕ) : ℝ)/j) * (1+e/((j : ℝ)*(j+e+1))) := by
  unfold unitRatio
  push_cast
  field_simp
  ring

lemma penalty_sandwich (he : 1 ≤ e) (hj : 1 ≤ j) :
    penalty j ≤ 1+e/((j : ℝ)*(j+e+1)) ∧
    1+e/((j : ℝ)*(j+e+1)) ≤ penalty j ^ e := by
  have he' : 1 ≤ (e : ℝ) := by exact_mod_cast he
  unfold penalty
  constructor
  · apply add_le_add_right
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr he') (show 0 ≤ (j : ℝ)^2 by positivity),
      mul_nonneg (sub_nonneg.mpr he') (show 0 ≤ (j : ℝ) by positivity)]
  · refine le_trans ?_ (one_add_mul_le_pow
      (show -2 ≤ 1/((j : ℝ)*(j+2)) from le_trans (by norm_num : (-2 : ℝ) ≤ 0) (by positivity)) e)
    rw [mul_one_div]
    gcongr 1 + (e : ℝ) / ((j : ℝ) * ?_)
    linarith

lemma factor_penalty (e : ℕ) (hj : 1 ≤ j) :
    (1+(e : ℝ)/j) * penalty j ^ (e-1) ≤ unitRatio j ^ e ∧
    unitRatio j ^ e ≤ (1+(e : ℝ)/j) * penalty j ^ (e.choose 2) := by
  have hp := penalty_one hj
  induction e with
  | zero => simp
  | succ e ih =>
    by_cases he : e = 0
    · subst e; simp [unitRatio]
    obtain ⟨hl,hh⟩ := penalty_sandwich (show 1 ≤ e by omega) hj
    have hv : 0 ≤ unitRatio j := by unfold unitRatio; positivity
    have hpos : 0 ≤ (1+((e+1 : ℕ) : ℝ)/j) := by positivity
    rw [pow_succ (unitRatio j), Nat.choose_succ_succ e 1, Nat.choose_one_right, pow_add]
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right ih.1 hv)
      rw [mul_right_comm, penalty_step j e hj,
        show e+1-1=1+(e-1) by omega,pow_add,pow_one,← mul_assoc]
      gcongr
    · refine le_trans (mul_le_mul_of_nonneg_right ih.2 hv) ?_
      rw [mul_right_comm, penalty_step j e hj, ← mul_assoc]
      gcongr


lemma growth_pos (s : Multiset ℕ) (j : ℕ) : 0 < growth s j :=
  lt_of_lt_of_le (by positivity) (growth_min s j)

lemma growth_penalty (s : Multiset ℕ) (hj : 1 ≤ j) :
    growth s j * penalty j ^ loss s ≤ unitRatio j ^ s.sum ∧
    unitRatio j ^ s.sum ≤ growth s j * penalty j ^ cost s := by
  induction s using Multiset.induction_on with
  | empty => simp [growth,loss,cost]
  | cons a s ih =>
    have hp := penalty_one hj
    have hu : 0 ≤ unitRatio j := by unfold unitRatio; positivity
    have hg := growth_pos s j
    have hx := factor_penalty a hj
    rw [growth_cons, Multiset.sum_cons, show loss (a ::ₘ s) = a-1 + loss s by simp [loss],
      show cost (a ::ₘ s) = a.choose 2 + cost s by simp [cost], pow_add,pow_add,pow_add,
      mul_mul_mul_comm _ _ (penalty j ^ (a-1)),mul_mul_mul_comm _ _ (penalty j ^ (a.choose 2))]
    exact ⟨mul_le_mul hx.1 ih.1 (by positivity) (by positivity),
           mul_le_mul hx.2 ih.2 (by positivity) (by positivity)⟩

lemma growth_compare_loss {s t : Multiset ℕ} (hd : s.sum = t.sum) (hj : 1 ≤ j)
    (h : growth t j < growth s j) : loss s < cost t := by
  by_contra! hn
  have hw := (growth_penalty s hj).1
  rw [hd] at hw
  have hh := hw.trans (growth_penalty t hj).2
  have hp := penalty_one hj
  exact hh.not_gt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h
    (pow_le_pow_right₀ hp hn) (growth_pos _ _).le (by positivity))

lemma shifted_loss {s t w : Multiset ℕ} {u : ℝ} (h : MatchAt (s+w) (t+w) u) :
    loss s < cost t := by
  obtain ⟨j,hj,hgt⟩ := h.growth_cross
  have hd := h.hd
  rw [Multiset.sum_add,Multiset.sum_add] at hd
  refine growth_compare_loss (Nat.add_right_cancel hd) hj ?_
  simp only [growth,Multiset.map_add,Multiset.prod_add] at hgt
  exact lt_of_mul_lt_mul_right hgt (growth_pos w j).le

lemma MatchAt.loss_bound {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u) :
    loss s < cost t := by
  obtain ⟨j,hj,hgt⟩ := h.growth_cross
  exact growth_compare_loss h.hd hj hgt

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def rate (j : ℕ) : ℝ := (j : ℝ)^5 / 4^(j+1)

lemma rate_nn (j : ℕ) : 0 ≤ rate j := by unfold rate; positivity

lemma rate_pos {j : ℕ} (hj : 0 < j) : 0 < rate j := by unfold rate; positivity

lemma rate_step {j : ℕ} {C : ℝ} (h : ((j : ℝ)+1)^5 ≤ 4*C*j^5) :
    rate (j+1) ≤ C * rate j := by
  unfold rate
  rw [Nat.cast_add_one, pow_succ (4 : ℝ) (j+1)]
  field_simp
  linarith

lemma rate_drop {j : ℕ} (hj : 4 ≤ j) :
    rate (j+1) ≤ 19/20 * rate j := by
  apply rate_step
  have h : (j : ℝ)+1 ≤ 5/4*j := by
    have : 4 ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  apply le_trans (pow_le_pow_left₀ (by positivity) h 5)
  rw [mul_pow]
  gcongr
  norm_num

lemma rate_dec {i j : ℕ} (hi : 4 ≤ i) (h : i ≤ j) : rate j ≤ rate i := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ m h ih =>
    exact (rate_drop (hi.trans h)).trans
      ((mul_le_of_le_one_left (rate_nn _) (by norm_num)).trans ih)

lemma rate_le_one (j : ℕ) : rate j ≤ 1 := by
  by_cases h : 4 ≤ j
  · exact (rate_dec le_rfl h).trans (by norm_num [rate])
  interval_cases j <;> norm_num [rate]

lemma rate_decay (j : ℕ) : rate j ≤ 2^8 * (1/2)^j := by
  by_cases hj : j < 7
  · interval_cases j <;> norm_num [rate]
  push Not at hj
  induction j,hj using Nat.le_induction with
  | base => norm_num [rate]
  | succ j hj ih =>
    have h : (j : ℝ)+1 ≤ 8/7*j := by
      have : 7 ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    have he : rate (j+1) ≤ 1/2 * rate j := by
      apply rate_step
      apply le_trans (pow_le_pow_left₀ (by positivity) h 5)
      rw [mul_pow]
      gcongr
      norm_num
    rw [pow_succ (1/2 : ℝ), ← mul_assoc, mul_comm _ (1/2 : ℝ)]
    exact he.trans (mul_le_mul_of_nonneg_left ih (by norm_num))


lemma rate_spaced {i j : ℕ} (hi : 2 ≤ i) (h : i < j) :
    rate j ≤ 19/20 * rate i ∨ rate i ≤ 19/20 * rate j := by
  by_cases hi4 : 4 ≤ i
  · exact Or.inl ((rate_dec (i := i+1) (by omega) h).trans (rate_drop hi4))
  by_cases hj : j ≤ 5
  · interval_cases i <;> interval_cases j <;> norm_num [rate]
  left
  exact (rate_dec (i := 6) (by omega) (by omega : 6 ≤ j)).trans
    (by interval_cases i <;> norm_num [rate])

lemma rate_gap {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hne : i ≠ j)
    (hle : rate i ≤ rate j) : rate i ≤ 19/20 * rate j := by
  have hpos := rate_pos (show 0 < j by omega)
  rcases lt_or_gt_of_ne hne with h|h
  · exact (rate_spaced hi h).resolve_left (by linarith)
  · exact (rate_spaced hj h).resolve_right (by linarith)

lemma rate_min {m r : ℕ} (hm : 2 ≤ m) (hr : m ≤ r+6) :
    (1/2 : ℝ)^(2*(r+7)) ≤ rate m := by
  have h1 : 1 ≤ (m : ℝ)^5 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ m by omega))
  rw [rate,pow_mul,show (1/2 : ℝ)^2 = 1/4 by norm_num,div_pow,one_pow]
  gcongr ?_ / (4 : ℝ)^?_ <;> first | exact h1 | omega | norm_num

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {n : ℕ}

lemma ladder_congr (hd : s.sum = t.sum)
    (he : ∀ i ≤ s.sum, counts s i = counts t i) (j : ℕ) :
    counts s j = counts t j := by
  rw [newton_counts s,newton_counts t,← hd]
  apply Finset.sum_congr rfl
  intro k hk
  apply congrArg ((j.choose k : ℤ) * ·)
  rw [ladder,ladder,fwdDiff_iter_eq_sum_shift,fwdDiff_iter_eq_sum_shift]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hk hi
  simp only [smul_eq_mul,mul_one,zero_add,he i (by omega)]

lemma first_mismatch (hs : ∀ e ∈ s, 1 ≤ e) (ht : ∀ e ∈ t, 1 ≤ e)
    (hd : s.sum = t.sum) (hne : s ≠ t) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ s.sum+1 ∧ sigPolyVal s j ≠ sigPolyVal t j := by
  by_contra! h
  apply hne
  apply signature_eq_of_sigPolyVal_eq hs ht
  rintro (_|j) hj
  · omega
  have hh := ladder_congr hd (fun i hi => by
    by_cases hi' : i = 0
    · simp [counts,hi',sigPolyVal_one]
    · simp [counts,h (i+1) (by omega) (by omega)]) j
  simpa [counts] using hh

lemma pick_rate (hs : ∀ e ∈ s, 1 ≤ e) (ht : ∀ e ∈ t, 1 ≤ e)
    (hd : s.sum = t.sum) (hne : s ≠ t) :
    ∃ m, 2 ≤ m ∧ m ≤ s.sum+6 ∧ sigPolyVal s m ≠ sigPolyVal t m ∧
      ∀ j, 2 ≤ j → j ≠ m → sigPolyVal s j ≠ sigPolyVal t j → rate j ≤ 19/20 * rate m := by
  let I := (Finset.Icc 2 (s.sum+6)).filter fun j => sigPolyVal s j ≠ sigPolyVal t j
  obtain ⟨k,hk,hk',he⟩ := first_mismatch hs ht hd hne
  have hkI : k ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk,by omega⟩,he⟩
  obtain ⟨m,hm,hmax⟩ := I.exists_max_image rate ⟨k,hkI⟩
  obtain ⟨hm,hne'⟩ := Finset.mem_filter.mp hm
  obtain ⟨hm,hm'⟩ := Finset.mem_Icc.mp hm
  refine ⟨m,hm,hm',hne',?_⟩
  intro j hj hne hdif
  apply rate_gap hj hm hne
  by_cases hj' : j ≤ s.sum+6
  · exact hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj,hj'⟩,hdif⟩)
  apply le_trans _ (hmax k hkI)
  by_cases hk4 : 4 ≤ k
  · exact rate_dec hk4 (by omega)
  exact (rate_dec (i := 6) (by omega) (by omega : 6 ≤ j)).trans
    (by interval_cases k <;> norm_num [rate])

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def enlarged (s : Multiset ℕ) (n : ℕ) := s + Multiset.replicate (5*n) 1

lemma count_exp (s : Multiset ℕ) (j : ℕ) :
    (sigPolyVal s j : ℝ) ≤ 2^(s.sum*j) := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    have he : (e+j-1).choose e ≤ 2^(e*j) := by
      by_cases he : e=0
      · simp [he]
      by_cases hj : j=0
      · simp [hj, Nat.choose_eq_zero_of_lt (by omega : e-1 < e)]
      refine (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by omega) ?_)
      obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ e by omega)
      obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
      rw [show 1+x+(1+y)-1=1+x+y by omega]
      nlinarith
    rw [Multiset.sum_cons, add_mul, pow_add,
      show sigPolyVal (e ::ₘ s) j = (e+j-1).choose e * sigPolyVal s j by simp [sigPolyVal],
      Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast he) ih (by positivity) (by positivity)

lemma enlarged_value (s : Multiset ℕ) (j n : ℕ) :
    sigPolyVal (enlarged s n) j = sigPolyVal s j * j^(5*n) := by
  simp [enlarged, sigPolyVal, Multiset.map_replicate,
    Multiset.prod_replicate,show 1+j-1=j by omega]

def scaled (s : Multiset ℕ) (n : ℕ) (v : ℝ) (j : ℕ) :=
  (sigPolyVal s j : ℝ) * v^(j+1) * (rate j)^n

variable {s t : Multiset ℕ} {u v : ℝ} {n : ℕ}

lemma scaled_sum (hs : ∀ e ∈ enlarged s n, 1 ≤ e) (hn : enlarged s n ≠ 0)
    (hu : 0 < u) (hv : u < 1) (he : HR (enlarged s n) u = 1) :
    HasSum (scaled s n (u*4^n)) (1-u)⁻¹ := by
  have hh := (summable_sigPolyVal_norm (enlarged s n) hu.le hv).hasSum.mul_left u
  rw [tsum_sigPolyVal_of_HR_eq_one hs hn hu hv he,
    show u * (u * (1-u))⁻¹ = (1-u)⁻¹ by rw [mul_inv,← mul_assoc,mul_inv_cancel₀ hu.ne',one_mul]] at hh
  apply hh.congr_fun
  intro j
  rw [enlarged_value,scaled,rate,Nat.cast_mul,Nat.cast_pow,div_pow,mul_pow,
    ← pow_mul,← pow_mul,← pow_mul,mul_comm (j+1) n]
  field_simp
  ring

lemma MatchAt.scaled_upper (h : MatchAt (enlarged s n) t u) :
    u * 4^n ≤ 2 := by
  have hsum := scaled_sum h.hs h.sn h.hu h.hv h.es
  have h4 := hsum.summable.le_tsum 4 (fun j _ => by
    have := rate_nn j; have := h.hu; unfold scaled; positivity)
  rw [hsum.tsum_eq,scaled,show rate 4 = 1 by norm_num [rate],one_pow,mul_one] at h4
  have hs : 1 ≤ (sigPolyVal s 4 : ℝ) := by exact_mod_cast sigPolyVal_pos (by decide : 1 ≤ 4)
  have hu : u ≤ 4/5 := by
    by_contra! hh
    have hl := HR_strictMono h.hs h.sn (by norm_num : (0:ℝ) ≤ 4/5) hh h.hv
    exact (HR_four_fifths_gt_one h.hs h.sn).not_ge (hl.le.trans h.es.le)
  have hz : (1-u)⁻¹ ≤ 5 := by rw [inv_le_iff_one_le_mul₀ (by linarith)];linarith
  by_contra! ht
  have hp := pow_lt_pow_left₀ ht (by norm_num) (by decide : 4+1 ≠ 0)
  exact (show (5 : ℝ) < 2^(4+1) by norm_num).not_ge
    (hp.le.trans ((le_mul_of_one_le_left (by positivity) hs).trans (h4.trans hz)))


lemma half_sum : HasSum (fun j : ℕ => (1/2 : ℝ)^j) 2 := by
  convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) using 1
  norm_num

lemma MatchAt.scaled_lower (h : MatchAt (enlarged s n) t u) :
    (1/2 : ℝ)^(s.sum+1) < u * 4^n := by
  have hsum := scaled_sum h.hs h.sn h.hu h.hv h.es
  have h1 := h.hu
  have h2 := h.hv
  by_contra! hv
  have hle : (1-u)⁻¹ ≤ (1/2 : ℝ) * 2 := by
    refine hasSum_le (fun j => ?_) hsum (half_sum.mul_left _)
    have hr := pow_le_one₀ (rate_nn j) (rate_le_one j) (n := n)
    rw [scaled]
    refine (mul_le_of_le_one_right (by positivity) hr).trans ?_
    refine (mul_le_mul (count_exp s j) (pow_le_pow_left₀ (by positivity) hv _) (by positivity)
      (by positivity)).trans ?_
    rw [← pow_mul,show (s.sum+1)*(j+1)=s.sum*j+(s.sum+(j+1)) by ring, pow_add (1/2 : ℝ),
      ← mul_assoc,← mul_pow, show (2 : ℝ)*(1/2)=1 by norm_num,one_pow,one_mul,
      pow_add, pow_succ (1/2 : ℝ) j, mul_comm _ (1/2 : ℝ)]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  rw [inv_le_iff_one_le_mul₀ (by linarith)] at hle
  linarith

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {n j m r : ℕ} {v u : ℝ}

lemma scaled_bound (s : Multiset ℕ) (hv : 0 ≤ v) (h2 : v ≤ 2) (j : ℕ) :
    scaled s (s.sum+2) v j ≤ 2^(8*(s.sum+2)+1) * (1/2)^j := by
  have hn := rate_nn j
  rw [scaled]
  apply le_trans (mul_le_mul (mul_le_mul (count_exp s j)
    (pow_le_pow_left₀ hv h2 _) (by positivity) (by positivity))
    (pow_le_pow_left₀ hn (rate_decay j) _) (by positivity) (by positivity))
  rw [mul_pow,← pow_mul (1/2 : ℝ),
    show j*(s.sum+2)=s.sum*j+(j+j) by ring,pow_add (1/2 : ℝ),pow_add (1/2 : ℝ)]
  rw [pow_succ (2 : ℝ) j,pow_succ (2 : ℝ) (8*(s.sum+2))]
  rw [← pow_mul (2 : ℝ) 8]
  have hc (k : ℕ) : (2 : ℝ)^k * (1/2)^k = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = ((2 : ℝ)^(s.sum*j) * (1/2)^(s.sum*j)) * (2^j*(1/2)^j) *
        (2^(8*(s.sum+2))*2*(1/2)^j) := by ring
    _ ≤ _ := by rw [hc,hc,one_mul,one_mul]

lemma scaled_nonneg (s : Multiset ℕ) (n : ℕ) (hv : 0 ≤ v) (j : ℕ) :
    0 ≤ scaled s n v j := by
  have := rate_nn j; unfold scaled; positivity

lemma error_term (hd : s.sum = t.sum) (hv : 0 ≤ v) (h2 : v ≤ 2) (hn : s.sum+2 ≤ n)
    (hj : rate j ≤ 19/20 * rate m) :
    |scaled s n v j - scaled t n v j| ≤
      (2^(8*(s.sum+2)+2) * (19/20*rate m)^(n-(s.sum+2))) * (1/2)^j := by
  have h (a : Multiset ℕ) (ha : a.sum = s.sum) : scaled a n v j ≤
      2^(8*(s.sum+2)+1) * (1/2)^j * (19/20*rate m)^(n-(s.sum+2)) := by
    rw [scaled, show (rate j)^n = (rate j)^(s.sum+2) * (rate j)^(n-(s.sum+2))
      by rw [← pow_add,Nat.add_sub_of_le hn], ← mul_assoc]
    have hh := scaled_bound a hv h2 j
    rw [ha] at hh
    exact mul_le_mul hh (pow_le_pow_left₀ (rate_nn _) hj _) (by have := rate_nn j; positivity)
      (by positivity)
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (scaled_nonneg _ _ hv _),abs_of_nonneg (scaled_nonneg _ _ hv _)]
  apply (add_le_add (h s rfl) (h t hd.symm)).trans
  exact le_of_eq (by ring)


lemma MatchAt.error_sum (h : MatchAt (enlarged s n) (enlarged t n) u)
    (hd : s.sum = t.sum) (hn : s.sum+2 ≤ n)
    (hm : ∀ j, 2 ≤ j → j ≠ m → sigPolyVal s j ≠ sigPolyVal t j →
      rate j ≤ 19/20 * rate m) :
    |scaled s n (u*4^n) m - scaled t n (u*4^n) m| ≤
      2^(8*(s.sum+2)+3) * (19/20*rate m)^(n-(s.sum+2)) := by
  let v := u * 4^n
  let f := fun j => scaled s n v j - scaled t n v j
  have hv : 0 ≤ v := by have := h.hu; unfold v; positivity
  have h1 : HasSum f 0 := by
    simpa only [sub_self] using (scaled_sum h.hs h.sn h.hu h.hv h.es).sub
      (scaled_sum h.ht h.tn h.hu h.hv h.et)
  let K := 2^(8*(s.sum+2)+2) * (19/20*rate m)^(n-(s.sum+2))
  have h2 := h1.sub (hasSum_ite_eq m (f m))
  have hm0 := rate_nn m
  have h3 : ‖0-f m‖ ≤ K * 2 := by
    apply h2.norm_le_of_bounded (half_sum.mul_left K)
    intro j
    change ‖f j - (if j=m then f m else 0)‖ ≤ K * (1/2)^j
    have hk : 0 ≤ K * (1/2)^j := by unfold K; positivity
    split_ifs with hne
    · subst j; rw [sub_self,norm_zero]; exact hk
    rw [sub_zero,Real.norm_eq_abs]
    by_cases he : sigPolyVal s j = sigPolyVal t j
    · simpa [f,scaled,he] using hk
    apply error_term hd hv h.scaled_upper hn
    by_cases hj : 2 ≤ j
    · exact hm _ hj hne he
    interval_cases j
    · norm_num [rate] at *
      positivity
    · exact (he ((sigPolyVal_one s).trans (sigPolyVal_one t).symm)).elim
  rw [zero_sub,norm_neg,Real.norm_eq_abs] at h3
  apply h3.trans
  unfold K
  exact le_of_eq (by ring)

lemma gap_nat {a b : ℕ} (hne : a ≠ b) : 1 ≤ |(a : ℝ)-b| := by
  rcases lt_or_gt_of_ne hne with h|h
  · have hh : (a : ℝ)+1 ≤ b := by exact_mod_cast h
    exact le_trans (by linarith : 1 ≤ -((a : ℝ)-b)) (neg_le_abs _)
  · have hh : (b : ℝ)+1 ≤ a := by exact_mod_cast h
    exact le_trans (by linarith : 1 ≤ (a : ℝ)-b) (le_abs_self _)

lemma main_term (hne : sigPolyVal s m ≠ sigPolyVal t m)
    (hm : m ≤ s.sum+6) (hv : (1/2 : ℝ)^(s.sum+1) ≤ v) (n : ℕ) :
    (1/2 : ℝ)^((s.sum+1)*(s.sum+7)) * (rate m)^n ≤ |scaled s n v m - scaled t n v m| := by
  have hv' : 0 ≤ v := le_trans (by positivity) hv
  have hm0 := rate_nn m
  rw [scaled,scaled, ← sub_mul, ← sub_mul, abs_mul,abs_mul,
    abs_of_nonneg (pow_nonneg hv' _), abs_of_nonneg (pow_nonneg hm0 _),pow_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (gap_nat hne))
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hv _)
  exact pow_le_pow_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by omega)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma shrink_gap {a b c k n : ℕ} {x : ℝ} (hx : (1/2 : ℝ)^b ≤ x)
    (hn : k+15*(c+(a+b*k)+1) ≤ n) :
    2^c * (19/20*x)^(n-k) < (1/2 : ℝ)^a * x^n := by
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hg : (19/20 : ℝ)^(n-k) < (1/2 : ℝ)^(c+(a+b*k)) := by
    calc
      _ ≤ (19/20 : ℝ)^(15*(c+(a+b*k)+1)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ (1/2 : ℝ)^(c+(a+b*k)+1) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ < _ := by rw [pow_succ]; linarith [show (0 : ℝ) < (1/2 : ℝ)^(c+(a+b*k)) by positivity]
  have hle : (2 : ℝ)^c * (19/20 : ℝ)^(n-k) < (1/2 : ℝ)^a * x^k := by
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_left hg (by positivity))
    rw [pow_add (1/2 : ℝ) c, ← mul_assoc,← mul_pow,
      show (2 : ℝ)*(1/2) = 1 by norm_num,one_pow,one_mul,pow_add,pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx _) (by positivity)
  rw [mul_pow,← mul_assoc,show x^n=x^k*x^(n-k) by rw [← pow_add,Nat.add_sub_of_le (by omega)],
    ← mul_assoc]
  exact mul_lt_mul_of_pos_right hle (by positivity)

def threshold (r : ℕ) :=
  (r+2) + 15 * (8*(r+2)+3 + ((r+1)*(r+7) + 2*(r+7)*(r+2)) + 1)

lemma MatchAt.repetitions {s t : Multiset ℕ} {n : ℕ} {u : ℝ}
    (h : MatchAt (enlarged s n) (enlarged t n) u) : n < threshold s.sum := by
  have he := h.hd
  simp only [enlarged,Multiset.sum_add,add_left_inj] at he
  have hs : ∀ e ∈ s, 1 ≤ e := fun e hh => h.hs e (Multiset.mem_add.mpr (.inl hh))
  have ht : ∀ e ∈ t, 1 ≤ e := fun e hh => h.ht e (Multiset.mem_add.mpr (.inl hh))
  have hn : s ≠ t := fun hst => h.ne (by rw [hst])
  obtain ⟨m,hm,hm',hd,hle⟩ := pick_rate hs ht he hn
  by_contra! hv
  unfold threshold at hv
  have h1 := h.error_sum he (by omega) hle
  have h2 := main_term hd hm' h.scaled_lower.le n
  exact (shrink_gap (rate_min hm hm') hv).not_ge (h2.trans h1)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma split_ones {s : Multiset ℕ} {n : ℕ} (h : 5*n ≤ s.count 1) :
    ∃ r, s = enlarged r n ∧ s.sum = r.sum + 5*n := by
  have hle : Multiset.replicate (5*n) 1 ≤ s := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_replicate]
    split_ifs with ha
    · subst a; exact h
    · omega
  obtain ⟨r,he⟩ := exists_add_of_le hle
  refine ⟨r,by rw [he,enlarged,add_comm],?_⟩
  rw [he, Multiset.sum_add, Multiset.sum_replicate]
  simp [add_comm]

lemma ones_weight (s : Multiset ℕ) : s.sum ≤ 2*loss s+s.count 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons e s ih =>
    rw [show loss (e ::ₘ s) = e-1 + loss s by simp [loss],Multiset.sum_cons,
      Multiset.count_cons]
    split <;> omega

lemma cost_square (s : Multiset ℕ) : cost s ≤ (loss s)^2 := by
  induction s using Multiset.induction_on with
  | empty => simp [cost]
  | cons e s ih =>
    rw [show loss (e ::ₘ s) = e-1 + loss s by simp [loss],
      show cost (e ::ₘ s) = e.choose 2 + cost s by simp [cost]]
    have hl : e.choose 2 ≤ (e-1)^2 := by
      rcases e with _|e
      · decide
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have he : e ≤ e^2 := by nlinarith
      rw [Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 2)]
      nlinarith
    apply (Nat.add_le_add hl ih).trans
    generalize e-1 = x
    nlinarith [Nat.zero_le (x*loss s)]

lemma threshold_mono : Monotone threshold := by
  intro a b h
  unfold threshold
  gcongr

def oneCap (d : ℕ) : ℕ := 2*d^2+4+5*threshold (2*d^2+4)

lemma MatchAt.one_cap {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u) :
    s.sum < oneCap (loss s) := by
  let n := min (s.count 1) (t.count 1) / 5
  obtain ⟨r,hr,hr'⟩ := split_ones (s := s) (n := n) (by unfold n; omega)
  obtain ⟨v,hv,hv'⟩ := split_ones (s := t) (n := n) (by unfold n; omega)
  have hmn : MatchAt (enlarged r n) (enlarged v n) u := by rwa [← hr,← hv]
  have hle : r.sum ≤ 2*(loss s)^2 + 4 := by
    have hs := ones_weight s
    have ht := ones_weight t
    have hw := h.flip.loss_bound.trans_le (cost_square s)
    have ha : loss s ≤ (loss s)^2 := by nlinarith
    have hd := h.hd
    unfold n at *
    omega
  have hgt := hmn.repetitions.trans_le (threshold_mono hle)
  unfold oneCap
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma linear_diff {c a : ℤ} {f g : ℕ → ℤ}
    (h : ∀ i, c * f i = (a+i) * g i) (k i : ℕ) :
    c * (fwdDiff 1)^[k+1] f i =
      (a+i+(k+1 : ℕ)) * (fwdDiff 1)^[k+1] g i + (k+1 : ℕ) * (fwdDiff 1)^[k] g i := by
  induction k generalizing i with
  | zero =>
    simp only [zero_add,Function.iterate_one,Function.iterate_zero_apply,
      fwdDiff,mul_sub,h,Nat.cast_add,Nat.cast_one]
    ring
  | succ k ih =>
    rw [Function.iterate_succ_apply' (fwdDiff 1) (k+1) f,
      Function.iterate_succ_apply' (fwdDiff 1) (k+1) g]
    simp only [fwdDiff,mul_sub]
    have hx : (fwdDiff 1)^[k+1] g i =
        (fwdDiff 1)^[k] g (i+1) - (fwdDiff 1)^[k] g i := by
      rw [Function.iterate_succ_apply']; rfl
    rw [ih (i+1), ih i]
    push_cast
    rw [hx]
    ring

lemma ladder_fact (s : Multiset ℕ) (k : ℕ) :
    (k.factorial : ℤ) ∣ (denominator s : ℤ) * ladder s k := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k => rw [ladder_end _ (by simp),mul_zero]; exact dvd_zero _
  | cons a s ih =>
    induction a generalizing k with
    | zero =>
      have h : counts (0 ::ₘ s) = counts s := by ext i; simp [counts_cons]
      simpa [ladder,denominator,h] using ih k
    | succ a hi =>
      cases k with
      | zero => simp
      | succ k =>
        have he : ((a : ℤ)+1) * ladder ((a+1) ::ₘ s) (k+1) =
            ((a : ℤ)+1+(k+1 : ℕ)) * ladder (a ::ₘ s) (k+1) +
              (k+1 : ℕ) * ladder (a ::ₘ s) k := by
          simpa [ladder] using linear_diff (c := (a : ℤ)+1) (a := (a : ℤ)+1)
            (f := counts ((a+1) ::ₘ s)) (g := counts (a ::ₘ s))
            (fun i => by rw [fraction_step]; ring) k 0
        have hd : (denominator ((a+1) ::ₘ s) : ℤ) =
            (denominator (a ::ₘ s) : ℤ) * ((a : ℤ)+1) := by
          simp [denominator,Nat.factorial_succ]
          ring
        rw [hd, mul_assoc, he, mul_add]
        apply dvd_add
        · rw [mul_left_comm]
          exact dvd_mul_of_dvd_right (hi (k+1)) _
        · rw [Nat.factorial_succ, Nat.cast_mul, mul_left_comm]
          exact mul_dvd_mul (dvd_refl _) (hi k)


lemma gen_closed (d : ℕ) (f : ℕ → ℤ) :
    gen d f = ∑ k ∈ Finset.range (d+1),
      C ((fwdDiff 1)^[k] f 0) * X^k * (1-X)^(d-k) := by
  induction d generalizing f with
  | zero => simp [gen]
  | succ d ih =>
    rw [gen,Finset.sum_range_succ',ih,Finset.mul_sum, add_comm]
    simp only [pow_zero,Function.iterate_zero_apply,mul_one,Nat.sub_zero, Nat.succ_sub_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Function.iterate_succ_apply,pow_succ]
      ring
    · ring

def shifted (s : Multiset ℕ) : ℤ[X] :=
  C (denominator s : ℤ) * (radix s).comp (X+1)

lemma shifted_zero {s : Multiset ℕ} (hs : 0 < s.sum) :
    (shifted s).coeff 0 = -(s.sum.factorial : ℤ) := by
  rw [shifted, coeff_zero_eq_eval_zero,eval_mul,eval_C,eval_comp,eval_add,eval_X,
    eval_one,zero_add,mul_comm,radix_at_one hs]

lemma shifted_formula (s : Multiset ℕ) :
    shifted s = C (denominator s : ℤ)*(-X)^s.sum -
      ∑ k ∈ Finset.range (s.sum+1),
        (C ((denominator s : ℤ) * ladder s k) *
          ((X+1)^2 * (X+1)^k * (-1)^(s.sum-k))) * X^(s.sum-k) := by
  rw [shifted,radix,gen_closed]
  simp only [sub_comp,mul_comp,pow_comp,one_comp,X_comp,sum_comp,C_comp,
    show (1 : ℤ[X])-(X+1) = -X by ring, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, ladder,show (-X : ℤ[X])^(s.sum-k) = (-1)^(s.sum-k)* X^(s.sum-k) by
    rw [← mul_pow]; simp]
  ring

lemma shifted_dvd (s : Multiset ℕ) (i : ℕ) :
    ((s.sum-i).factorial : ℤ) ∣ (shifted s).coeff i := by
  rw [shifted_formula, coeff_sub,finsetSum_coeff]
  apply dvd_sub
  · by_cases hi : s.sum ≤ i
    · simp [Nat.sub_eq_zero_of_le hi]
    rw [show (-X : ℤ[X])^s.sum = (-1)^s.sum * X^s.sum by rw [← mul_pow];simp,
      ← mul_assoc, coeff_mul_X_pow',if_neg hi]
    exact dvd_zero _
  apply Finset.dvd_sum
  intro k hk
  rw [coeff_mul_X_pow']
  split_ifs with h
  · rw [coeff_C_mul]
    have hdiv := Nat.factorial_dvd_factorial (by omega : s.sum-i ≤ k)
    exact dvd_mul_of_dvd_left (dvd_trans (by exact_mod_cast hdiv) (ladder_fact s k)) _
  · exact dvd_zero _

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p K : ℕ} [Fact p.Prime]

def rawNorm (p K : ℕ) (z : ℤ) : ℝ := (padicNorm p (z : ℚ) : ℝ)^K

lemma raw_nonneg (p K : ℕ) (z : ℤ) : 0 ≤ rawNorm p K z :=
  pow_nonneg (by exact_mod_cast padicNorm.nonneg (p := p) (z : ℚ)) K

lemma raw_ultra (K : ℕ) : IsNonarchimedean (rawNorm p K) := by
  intro x y
  unfold rawNorm
  rw [Int.cast_add]
  have h := padicNorm.nonarchimedean (p := p) (q := (x : ℚ)) (r := (y : ℚ))
  rcases le_max_iff.mp h with ht|ht
  · exact le_max_of_le_left (pow_le_pow_left₀
      (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast ht) _)
  · exact le_max_of_le_right (pow_le_pow_left₀
      (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast ht) _)

def localNorm (p K : ℕ) [Fact p.Prime] (hK : 0 < K) : AbsoluteValue ℤ ℝ where
  toFun := rawNorm p K
  map_mul' x y := by simp [rawNorm,padicNorm.mul,mul_pow]
  nonneg' := raw_nonneg p K
  eq_zero' x := by
    simp only [rawNorm,pow_eq_zero_iff hK.ne',Rat.cast_eq_zero]
    exact ⟨fun h => Int.cast_eq_zero.mp (padicNorm.zero_of_padicNorm_eq_zero h),
      fun h => by rw [h,Int.cast_zero,padicNorm.zero]⟩
  add_le' x y := (raw_ultra K x y).trans
    (max_le (le_add_of_nonneg_right (raw_nonneg _ _ _)) (le_add_of_nonneg_left (raw_nonneg _ _ _)))

lemma local_ultra (hK : 0 < K) : IsNonarchimedean (localNorm p K hK) := raw_ultra K

lemma local_le_one (hK : 0 < K) (x : ℤ) : localNorm p K hK x ≤ 1 := by
  change (padicNorm p (x : ℚ) : ℝ)^K ≤ 1
  exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg _)
    (by exact_mod_cast padicNorm.of_int (p := p) x)

lemma local_formula (hK : 0 < K) {x : ℤ} (hx : x ≠ 0) :
    localNorm p K hK x = (1/(p : ℝ))^(K*padicValInt p x) := by
  change (padicNorm p (x : ℚ) : ℝ)^K = _
  rw [padicNorm.eq_zpow_of_nonzero (Int.cast_ne_zero.mpr hx), padicValRat.of_int,
    zpow_neg,zpow_natCast,Rat.cast_inv,Rat.cast_pow,Rat.cast_natCast,one_div,inv_pow,
    inv_pow,← pow_mul,mul_comm]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma coeff_mul_zero_idx (Q R : ℤ[X]) : (Q*R).coeff 0 = Q.coeff 0 * R.coeff 0 := by
  simp only [coeff_zero_eq_eval_zero,eval_mul]

lemma choose_weighted {c : ℝ} {v : AbsoluteValue ℤ ℝ} (hv : IsNonarchimedean v)
    (hc : 0 < c) {P Q : ℤ[X]} (hm : Q.Monic) (hd : Q ∣ P) :
    ∃ i : ℕ, c^Q.natDegree * v (P.coeff 0) ≤ v (P.coeff i) * c^i * v (Q.coeff 0) := by
  obtain ⟨R,rfl⟩ := hd
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm v c (Q*R)
  refine ⟨i,?_⟩
  rw [← hi,gaussNorm_mul hv hc,coeff_mul_zero_idx,map_mul,mul_left_comm _ (v (Q.coeff 0)),
    mul_comm (v (Q.coeff 0))]
  have hq := le_gaussNorm v Q hc.le Q.natDegree
  rw [hm.coeff_natDegree,map_one,one_mul] at hq
  have hr := le_gaussNorm v R hc.le 0
  rw [pow_zero,mul_one] at hr
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hq hr (v.nonneg _) (gaussNorm_nonneg _ _ hc.le)) (v.nonneg _)

variable {p K d : ℕ} [Fact p.Prime]

lemma local_dvd (hK : 0 < K) {z y : ℤ} (h : z ∣ y) :
    localNorm p K hK y ≤ localNorm p K hK z := by
  obtain ⟨l,rfl⟩ := h
  rw [map_mul]
  exact mul_le_of_le_one_right ((localNorm p K hK).nonneg _) (local_le_one hK _)

lemma select_factor {P Q : ℤ[X]} (hm : Q.Monic) (hd : Q ∣ P)
    (h0 : P.coeff 0 = -(d.factorial : ℤ))
    (hf : ∀ i, ((d-i).factorial : ℤ) ∣ P.coeff i)
    (hK : 0 < K) :
    ∃ i ≤ d, K*padicValInt p (Q.coeff 0) + i ≤
      Q.natDegree + K*padicValNat p (d.descFactorial i) := by
  let v := localNorm p K hK
  let c := 1/(p : ℝ)
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : 0 < c := by unfold c; positivity
  have hc' : c < 1 := by unfold c; rw [one_div];exact inv_lt_one_of_one_lt₀ hp
  obtain ⟨i,hi⟩ := choose_weighted (local_ultra (p := p) hK) hc hm hd
  let j := min i d
  have hj : j ≤ d := min_le_right _ _
  refine ⟨j,hj,?_⟩
  have ha : ((d-j).factorial : ℤ) ∣ P.coeff i := by
    rw [show d-j = d-i by unfold j;omega]
    exact hf i
  have he : v (P.coeff 0) = v ((d-j).factorial : ℤ) * v (d.descFactorial j : ℤ) := by
    rw [h0,map_neg_eq_map,← map_mul,← Nat.cast_mul,Nat.factorial_mul_descFactorial hj]
  have hn : Q.coeff 0 ≠ 0 := by
    obtain ⟨R,rfl⟩ := hd
    rw [coeff_mul_zero_idx] at h0
    intro hz
    rw [hz,zero_mul] at h0
    exact (show (d.factorial : ℤ) ≠ 0 by positivity) (neg_eq_zero.mp h0.symm)
  have hle : c^Q.natDegree * v (d.descFactorial j : ℤ) ≤ c^j * v (Q.coeff 0) := by
    apply le_of_mul_le_mul_left _ (v.pos (show ((d-j).factorial : ℤ) ≠ 0 by positivity))
    rw [mul_left_comm, ← he,← mul_assoc]
    refine hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul (local_dvd hK ha)
      (pow_le_pow_of_le_one hc.le hc'.le (min_le_left _ _)) (by positivity) (v.nonneg _)) (v.nonneg _))
  have hd0 : (d.descFactorial j : ℤ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hj).ne'
  unfold v at hle
  rw [local_formula hK hd0,local_formula hK hn,
    show padicValInt p (d.descFactorial j : ℤ) = padicValNat p (d.descFactorial j) by
      simp [padicValInt],← pow_add,← pow_add,add_comm j] at hle
  by_contra! h
  exact (pow_right_strictAnti₀ hc hc' h).not_ge hle

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p i d K : ℕ} [Fact p.Prime]

lemma falling_v (hi : i ≤ d) :
    padicValNat p (d.descFactorial i) ≤ i / (p-1) + Nat.log p d := by
  have hp := (Fact.out : p.Prime)
  rw [Nat.descFactorial_eq_factorial_mul_choose, padicValNat.mul
    (Nat.factorial_ne_zero _) (Nat.choose_pos hi).ne',
    ← Nat.factorization_def _ hp,← Nat.factorization_def _ hp]
  exact Nat.add_le_add (Nat.factorization_factorial_le_div_pred hp _) Nat.factorization_choose_le_log

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.norm_index (h : MatchAt s t u) (hK : 0 < K) :
    ∃ i ≤ s.sum, K*padicValInt p ((minpoly ℤ u).eval 1) + i ≤
      (minpoly ℤ u).natDegree + K*padicValNat p (s.sum.descFactorial i) := by
  have hm : (X+1 : ℤ[X]).Monic := by simpa using monic_X_add_C (1 : ℤ)
  have hd : (X+1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℤ)
  have hq : (minpoly ℤ u).comp (X+1) ∣ shifted s := by
    obtain ⟨r,hr⟩ := h.left_dvd
    rw [shifted,hr,mul_comp]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hdeg := h.degree_bounds
  have hv := select_factor (p := p)
    ((minpoly.monic h.integral).comp hm (by omega)) hq
    (shifted_zero (by omega)) (shifted_dvd s) hK
  rwa [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_one,zero_add,
    natDegree_comp,hd,mul_one] at hv

lemma MatchAt.norm_eval_bound (h : MatchAt s t u) :
    padicValInt p ((minpoly ℤ u).eval 1) ≤
      (minpoly ℤ u).natDegree / (p-1) + Nat.log p s.sum := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨i,hi,he⟩ := h.norm_index (p := p) (show 0 < p-1 by omega)
  have hle := Nat.mul_le_mul_left (p-1) (falling_v (p := p) hi)
  rw [Nat.mul_add] at hle
  have hl := Nat.mul_div_le i (p-1)
  have hineq : (p-1) * (padicValInt p ((minpoly ℤ u).eval 1) - Nat.log p s.sum) ≤
      (minpoly ℤ u).natDegree := by
    rw [Nat.mul_sub]
    omega
  have := (Nat.le_div_iff_mul_le (by omega : 0 < p-1)).mpr
    (by rwa [mul_comm] : (padicValInt p ((minpoly ℤ u).eval 1) - Nat.log p s.sum) *
      (p-1) ≤ (minpoly ℤ u).natDegree)
  omega


lemma falling_mono {i j d : ℕ} (hi : i ≤ j) (hj : j ≤ d) :
    padicValNat p (d.descFactorial i) ≤ padicValNat p (d.descFactorial j) := by
  have hv := Nat.factorial_dvd_factorial (Nat.sub_le_sub_left hi d)
  have h1 : d.descFactorial i ∣ d.descFactorial j := by
    apply (mul_dvd_mul_iff_left (Nat.factorial_ne_zero (d-j))).mp
    rw [Nat.factorial_mul_descFactorial hj, ← Nat.factorial_mul_descFactorial (hi.trans hj)]
    exact mul_dvd_mul_right hv _
  rw [← Nat.factorization_def _ (Fact.out : p.Prime),
      ← Nat.factorization_def _ (Fact.out : p.Prime)]
  exact Nat.factorization_le_iff_dvd (Nat.descFactorial_pos.mpr (hi.trans hj)).ne'
    (Nat.descFactorial_pos.mpr hj).ne' |>.mpr h1 |> fun hh => hh p

def backLength (d g : ℕ) : ℕ := min d (4*g*Nat.log 2 d)

lemma MatchAt.norm_large_prime (h : MatchAt s t u) (hp : 4*(minpoly ℤ u).natDegree < p) :
    padicValInt p ((minpoly ℤ u).eval 1) ≤
    padicValNat p (s.sum.descFactorial (backLength s.sum (minpoly ℤ u).natDegree)) := by
  let g := (minpoly ℤ u).natDegree
  let d := s.sum
  have hg : 2 ≤ g := h.degree_bounds.1
  let w := padicValInt p ((minpoly ℤ u).eval 1)
  by_cases hz : w = 0
  · rw [show padicValInt p ((minpoly ℤ u).eval 1) = 0 from hz]
    exact Nat.zero_le _
  obtain ⟨i,hi,he⟩ := h.norm_index (p := p) (show 0 < 2*g by omega)
  change 2*g*w+i ≤ g+2*g*padicValNat p (d.descFactorial i) at he
  have hw : w ≤ padicValNat p (d.descFactorial i) := by
    by_contra! hh
    have hh' := Nat.mul_le_mul_left (2*g) (show padicValNat p (d.descFactorial i)+1 ≤ w from hh)
    rw [Nat.mul_add,Nat.mul_one] at hh'
    omega
  have hlow := Nat.mul_le_mul_left (2*g) (show 1 ≤ w by omega)
  rw [Nat.mul_one] at hlow
  have hbig := Nat.mul_le_mul_left (4*g) (falling_v (p := p) hi)
  rw [Nat.mul_add] at hbig
  have ht := (Nat.mul_le_mul_right (i/(p-1)) (show 4*g ≤ p-1 by omega)).trans
    (Nat.mul_div_le i (p-1))
  have hii : i ≤ 4*g*Nat.log p d := by
    change 4*g*padicValNat p (d.descFactorial i) ≤ 4*g*(i/(p-1))+4*g*Nat.log p d at hbig
    linarith
  apply hw.trans
  apply falling_mono _ (min_le_left _ _)
  exact le_min hi (hii.trans (Nat.mul_le_mul_left _
    (Nat.log_anti_left (by decide : 1 < 2) (Fact.out : p.Prime).two_le)))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

lemma fact_ge_div (n : ℕ) : n/p ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial (Fact.out : p.Prime)
    (show Nat.log p n < Nat.log p n + 2 by omega)]
  have h := Finset.single_le_sum (s := Finset.Ico 1 (Nat.log p n + 2))
    (f := fun k => n / p^k) (fun i _ => Nat.zero_le _)
    (show 1 ∈ Finset.Ico 1 (Nat.log p n + 2) by simp)
  simpa only [pow_one] using h

lemma MatchAt.norm_small_prime (h : MatchAt s t u) (hp : p ≤ 4*(minpoly ℤ u).natDegree) :
    padicValInt p ((minpoly ℤ u).eval 1) ≤
      (Nat.log 2 s.sum+1) * (4*(minpoly ℤ u).natDegree).factorial.factorization p := by
  let g := (minpoly ℤ u).natDegree
  have hp2 := (Fact.out : p.Prime).two_le
  have hl : g/(p-1) ≤ (4*g).factorial.factorization p := by
    apply le_trans _ (fact_ge_div _)
    rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
    have := Nat.div_mul_le_self g (p-1)
    have hw := Nat.mul_le_mul_left (g/(p-1)) (show p ≤ 4*(p-1) by omega)
    linarith
  have hu : 1 ≤ (4*g).factorial.factorization p :=
    le_trans ((Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by simpa using hp)) (fact_ge_div _)
  apply h.norm_eval_bound.trans
  rw [add_mul,one_mul,add_comm (Nat.log 2 s.sum * _)]
  apply Nat.add_le_add hl
  exact (Nat.log_anti_left (by decide : 1 < 2) hp2).trans (Nat.le_mul_of_pos_right _ hu)

def normBound (d g : ℕ) :=
  (4*g).factorial^(Nat.log 2 d+1) * d.descFactorial (backLength d g)

lemma normBound_pos (d g : ℕ) : 0 < normBound d g :=
  Nat.mul_pos (pow_pos (Nat.factorial_pos _) _) (Nat.descFactorial_pos.mpr (min_le_left _ _))

lemma MatchAt.eval_one_ne (h : MatchAt s t u) :
    (minpoly ℤ u).eval 1 ≠ 0 := by
  have hd := h.degree_bounds
  have ht := radix_at_one (s := s) (by omega)
  obtain ⟨R,hr⟩ := h.left_dvd
  intro hz
  rw [hr,eval_mul,hz,zero_mul,zero_mul] at ht
  exact (show (s.sum.factorial : ℤ) ≠ 0 by positivity) (neg_eq_zero.mp ht.symm)

lemma MatchAt.norm_divides (h : MatchAt s t u) :
    ((minpoly ℤ u).eval 1).natAbs ∣ normBound s.sum (minpoly ℤ u).natDegree := by
  rw [← Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr h.eval_one_ne) (normBound_pos _ _).ne']
  intro q
  by_cases hq : q.Prime
  · let _ : Fact q.Prime := ⟨hq⟩
    rw [normBound, Nat.factorization_mul (by positivity)
      (Nat.descFactorial_pos.mpr (show backLength s.sum (minpoly ℤ u).natDegree ≤ s.sum from min_le_left _ _)).ne', Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply,smul_eq_mul,Nat.factorization_def _ hq]
    rcases le_or_gt q (4*(minpoly ℤ u).natDegree) with hl|hl
    · exact (h.norm_small_prime hl).trans (Nat.le_add_right _ _)
    · rw [Nat.factorization_def (s.sum.descFactorial _) hq]
      exact (h.norm_large_prime hl).trans (Nat.le_add_left _ _)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
    exact Nat.zero_le _

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma ladder_zero (s : Multiset ℕ) : ladder s 0 = 1 := by
  simp [ladder,counts,sigPolyVal_one]

lemma ladder_step (a : ℕ) (s : Multiset ℕ) (k : ℕ) :
    ((a : ℤ)+1) * ladder ((a+1) ::ₘ s) (k+1) =
      ((a : ℤ)+1+(k+1 : ℕ)) * ladder (a ::ₘ s) (k+1) +
        (k+1 : ℕ) * ladder (a ::ₘ s) k := by
  simpa [ladder] using linear_diff (c := (a : ℤ)+1) (a := (a : ℤ)+1)
    (f := counts ((a+1) ::ₘ s)) (g := counts (a ::ₘ s))
    (fun i => by rw [fraction_step]; ring) k 0

lemma ladder_nn (s : Multiset ℕ) (k : ℕ) : 0 ≤ ladder s k := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => rw [ladder_zero]; decide
    | succ k => rw [ladder_end _ (by simp)]
  | cons a s ih =>
    induction a generalizing k with
    | zero =>
      have hh : counts (0 ::ₘ s) = counts s := by ext i; simp [counts_cons]
      simpa [ladder,hh] using ih k
    | succ a hi =>
      cases k with
      | zero => rw [ladder_zero]; decide
      | succ k =>
        apply nonneg_of_mul_nonneg_right _ (show 0 < (a : ℤ)+1 by positivity)
        rw [ladder_step]
        exact add_nonneg (mul_nonneg (by positivity) (hi _)) (mul_nonneg (by positivity) (hi _))

lemma ladder_ratio (s : Multiset ℕ) (k : ℕ) (hk : k < s.sum) :
    ladder s k ≤ (s.sum : ℤ) * ladder s (k+1) := by
  induction s using Multiset.induction_on generalizing k with
  | empty => simp at hk
  | cons a s ih =>
    induction a generalizing k with
    | zero =>
      have hh : counts (0 ::ₘ s) = counts s := by ext i; simp [counts_cons]
      simp at hk
      simpa [ladder,hh] using ih k hk
    | succ a hi =>
      have hd : ((a+1) ::ₘ s).sum = (a ::ₘ s).sum + 1 := by simp;omega
      have hnn := ladder_nn (a ::ₘ s) (k+1)
      have hlow : ((k : ℤ)+1)*ladder (a ::ₘ s) k ≤
          ((a : ℤ)+1)*ladder ((a+1) ::ₘ s) (k+1) := by
        rw [ladder_step,Nat.cast_add_one]
        exact le_add_of_nonneg_left (by positivity)
      have hup : ((a : ℤ)+1) * ladder ((a+1) ::ₘ s) k ≤
          ((k : ℤ)+1)*((a ::ₘ s).sum+1 : ℤ)*ladder (a ::ₘ s) k := by
        have hle : (a : ℤ) ≤ (a ::ₘ s).sum := by
          exact_mod_cast Multiset.le_sum_of_mem (Multiset.mem_cons_self a s)
        cases k with
        | zero => simp only [ladder_zero,Nat.cast_zero,zero_add,one_mul,mul_one];omega
        | succ k =>
          rw [ladder_step,Nat.cast_add_one]
          rw [hd] at hk
          have hl := hi k (by omega)
          have hn := ladder_nn (a ::ₘ s) (k+1)
          linarith [mul_le_mul_of_nonneg_right hle hn,
            mul_le_mul_of_nonneg_left hl (show 0 ≤ (k : ℤ)+1 by positivity)]
      apply le_of_mul_le_mul_left _ (show 0 < (a : ℤ)+1 by positivity)
      rw [hd,Nat.cast_add_one]
      refine hup.trans ?_
      linarith [mul_le_mul_of_nonneg_left hlow (show 0 ≤ ((a ::ₘ s).sum : ℤ)+1 by positivity)]


lemma ladder_estimate (s : Multiset ℕ) {k : ℕ} (hk : k ≤ s.sum) :
    (ladder s k : ℝ) ≤ (s.sum : ℝ)^(s.sum-k) * (ladder s s.sum : ℝ) := by
  induction hk using Nat.decreasingInduction with
  | self => simp
  | of_succ k hk ih =>
    have he : (ladder s k : ℝ) ≤ (s.sum : ℝ) * (ladder s (k+1) : ℝ) := by
      rw [← Int.cast_natCast (R := ℝ) s.sum,← Int.cast_mul,Int.cast_le]
      exact ladder_ratio s k hk
    apply he.trans
    rw [show s.sum-k = (s.sum-(k+1))+1 by omega,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by positivity)

lemma ladder_big (s : Multiset ℕ) : 1 ≤ (ladder s s.sum : ℝ) := by
  have he : 1 ≤ ladder s s.sum := by
    have := ladder_top s
    have := ladder_nn s s.sum
    omega
  exact_mod_cast he

lemma root_series {s : Multiset ℕ} {w : ℂ} (hw : w ≠ 0)
    (he : aeval w (radix s) = 0) :
    let z := (1-w)/w
    z^s.sum * (1+z)^2 =
      ∑ k ∈ Finset.range (s.sum+1), (ladder s k : ℂ) * z^(s.sum-k) := by
  dsimp only
  rw [show 1+(1-w)/w = w⁻¹ by field_simp;ring]
  rw [radix,gen_closed,map_sub,map_mul,map_pow,map_pow,map_sub,map_one,aeval_X,
    map_sum,sub_eq_zero] at he
  rw [div_pow,he,Finset.mul_sum,Finset.sum_div,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle := Finset.mem_range.mp hk
  simp only [map_mul, map_pow, map_sub, map_one, aeval_X,aeval_C,algebraMap_int_eq,
    Int.coe_castRingHom,ladder,div_pow]
  rw [show w^s.sum = w^k*w^(s.sum-k) by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
  field_simp

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma reverse_quarter (d : ℕ) :
    ∑ k ∈ Finset.range d, (1/4 : ℝ)^(d-k) ≤ 1/3 := by
  have he : ∑ k ∈ Finset.range d, (1/4 : ℝ)^(d-k) =
      (∑ k ∈ Finset.range d, (1/4 : ℝ)^k) * (1/4) := by
    rw [← Finset.sum_range_reflect (fun k => (1/4 : ℝ)^k) d,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have := Finset.mem_range.mp hk
    rw [← pow_succ]
    congr 1
    omega
  rw [he]
  linarith [geom_sum_mul_neg (1/4 : ℝ) d, show 0 ≤ (1/4 : ℝ)^d by positivity]

lemma ladder_norm (s : Multiset ℕ) (k : ℕ) : ‖(ladder s k : ℂ)‖ = (ladder s k : ℝ) := by
  rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast ladder_nn s k : 0 ≤ (ladder s k : ℝ))]

lemma ladder_rem {s : Multiset ℕ} {z : ℂ} (hz : (s.sum : ℝ) * ‖z‖ ≤ 1/4) :
    ‖∑ k ∈ Finset.range s.sum, (ladder s k : ℂ) * z^(s.sum-k)‖ ≤
      (ladder s s.sum : ℝ) * (1/3) := by
  have hpos := ladder_big s
  refine le_trans (norm_sum_le _ _) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (reverse_quarter s.sum) (by linarith))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [norm_mul, norm_pow,ladder_norm]
  apply le_trans (mul_le_mul_of_nonneg_right (ladder_estimate s (Nat.le_of_lt
    (Finset.mem_range.mp hk))) (by positivity))
  rw [mul_comm _ (ladder s s.sum : ℝ),mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz _) (by linarith)

lemma disk_bound {s : Multiset ℕ} {w : ℂ} (hd : 2 ≤ s.sum)
    (he : aeval w (radix s) = 0) : ‖w‖ ≤ 4*s.sum*‖1-w‖ := by
  by_contra! h
  have hw : 0 < ‖w‖ := lt_of_le_of_lt (by positivity) h
  let z := (1-w)/w
  have hz : (s.sum : ℝ) * ‖z‖ ≤ 1/4 := by
    rw [show z = (1-w)/w from rfl, norm_div, ← mul_div_assoc, div_le_iff₀ hw]
    linarith
  have hz1 : ‖z‖ ≤ 1/4 := le_trans
    (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast (show 1 ≤ s.sum by omega))) hz
  have hz2 : ‖1+z‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hv : ‖z^s.sum*(1+z)^2‖ ≤ 1/4 := by
    rw [norm_mul,norm_pow,norm_pow]
    refine (mul_le_mul ((pow_le_pow_of_le_one (norm_nonneg _) (by linarith) hd).trans
      (pow_le_pow_left₀ (norm_nonneg _) hz1 _)) (pow_le_pow_left₀ (norm_nonneg _) hz2 _)
        (by positivity) (by positivity)).trans (by norm_num)
  have hseries := root_series (norm_pos_iff.mp hw) he
  dsimp only at hseries
  rw [Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one,← sub_eq_iff_eq_add'] at hseries
  have hh := norm_sub_le (z^s.sum*(1+z)^2)
    (∑ k ∈ Finset.range s.sum, (ladder s k : ℂ) * z^(s.sum-k))
  rw [hseries,ladder_norm] at hh
  linarith [ladder_rem hz,ladder_big s]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma endpoints_bound {P : ℂ[X]} {C₀ : ℝ} (hc : 0 ≤ C₀)
    (h : ∀ w : ℂ, P.eval w = 0 → ‖w‖ ≤ C₀ * ‖1-w‖) :
    ‖P.eval 0‖ ≤ C₀^P.natDegree * ‖P.eval 1‖ := by
  by_cases hd : P.natDegree = 0
  · rw [hd,pow_zero,one_mul]
    have he : P.eval 0 = P.eval 1 := by rw [eq_C_of_natDegree_eq_zero hd]; simp
    exact he ▸ le_rfl
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_root P (fun hz => hd (by simp [natDegree,hz]))
  have hle := h w hw
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr hw
  have hn : Q ≠ 0 := by intro hz; simp [hQ,hz] at hd
  have hd' : P.natDegree = 1 + Q.natDegree := by
    rw [hQ,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C]
  have hr : ∀ z : ℂ, Q.eval z = 0 → ‖z‖ ≤ C₀ * ‖1-z‖ := by
    intro z hz
    apply h
    rw [hQ,eval_mul,hz,mul_zero]
  have hq := endpoints_bound hc hr
  rw [hd',pow_add,pow_one,hQ,eval_mul,eval_mul,eval_sub,eval_sub,eval_X,eval_X,eval_C,
    eval_C,norm_mul,norm_mul,zero_sub,norm_neg]
  apply le_trans (mul_le_mul hle hq (norm_nonneg _) (by positivity))
  exact le_of_eq (by ring)
termination_by P.natDegree
decreasing_by omega

lemma shift_bound {P : ℂ[X]} {C₀ : ℝ} (hc : 0 ≤ C₀)
    (h : ∀ w : ℂ, P.eval w = 0 → ‖w‖ ≤ C₀ * ‖1-w‖) {u : ℂ}
    (hn : P ≠ 0) (hu : P.eval u = 0) :
    ‖1-u‖ * ‖P.eval 0‖ ≤ ‖u‖ * (C₀^(P.natDegree-1) * ‖P.eval 1‖) := by
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show IsRoot P u from hu)
  have hn' : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hn)
  have hd' : P.natDegree = 1 + Q.natDegree := by
    rw [hQ,natDegree_mul (X_sub_C_ne_zero _) hn',natDegree_X_sub_C]
  have hr : ∀ z : ℂ, Q.eval z = 0 → ‖z‖ ≤ C₀ * ‖1-z‖ := by
    intro z hz
    apply h
    rw [hQ,eval_mul,hz,mul_zero]
  rw [hd',Nat.add_sub_cancel_left,hQ,eval_mul,eval_mul,eval_sub,eval_sub,eval_X,eval_X,
    eval_C,eval_C,norm_mul,norm_mul,zero_sub,norm_neg]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (endpoints_bound hc hr) (norm_nonneg _)) (norm_nonneg _))
  exact le_of_eq (by ring)


lemma MatchAt.radius_norm {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u) :
    1-u ≤ u*((4*(s.sum : ℝ))^((minpoly ℤ u).natDegree-1) *
      ((minpoly ℤ u).eval 1).natAbs) := by
  let q := minpoly ℤ u
  let P := q.map (Int.castRingHom ℂ)
  have hm : q.Monic := minpoly.monic h.integral
  have hm' : P.Monic := hm.map _
  have hP : P.eval (u : ℂ) = 0 := by
    have hv := congrArg (Complex.ofRealHom) (minpoly.aeval ℤ u)
    simp only [map_zero, aeval_def, ← eval_map, ← eval_map_apply, map_map] at hv
    exact hv
  have hbound : ∀ w : ℂ, P.eval w = 0 → ‖w‖ ≤ 4*(s.sum : ℝ)*‖1-w‖ := by
    intro w hw
    have he : aeval w q = 0 := by rw [aeval_def, ← eval_map]; exact hw
    apply disk_bound (by have := h.degree_bounds; omega)
    obtain ⟨R,hR⟩ := h.left_dvd
    rw [hR,map_mul,show aeval w (minpoly ℤ u) = 0 from he,zero_mul]
  have h0 : ‖P.eval 0‖ = 1 := by
    rw [← coeff_zero_eq_eval_zero,show P = q.map _ from rfl,coeff_map,coeff_zero_eq_eval_zero]
    rcases Int.isUnit_iff.mp (show IsUnit (q.eval 0) from factor_unit h.left_dvd) with he|he <;>
      simp [he]
  have h1 : ‖P.eval 1‖ = ((q.eval 1).natAbs : ℝ) := by
    have he : P.eval 1 = ((q.eval 1 : ℤ) : ℂ) := by
      simpa [P] using (eval_map_apply (p := q) (Int.castRingHom ℂ) 1)
    rw [he,Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  have hb := shift_bound (by positivity) hbound hm'.ne_zero hP
  rw [h0,h1,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos h.hu,abs_of_pos
      (sub_pos.mpr h.hv),show P.natDegree = q.natDegree from hm.natDegree_map _] at hb
  exact hb

def radiusBound (d g : ℕ) := 1 + (4*d)^(g-1)*normBound d g

lemma MatchAt.radius_bound {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u) :
    1 ≤ u * radiusBound s.sum (minpoly ℤ u).natDegree := by
  have hh := Nat.le_of_dvd (normBound_pos _ _) h.norm_divides
  rw [radiusBound]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_add,mul_one,← sub_le_iff_le_add']
  exact h.radius_norm.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by positivity)) h.hu.le)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


variable {s t : Multiset ℕ} {u : ℝ}

lemma divisor_card (hs : ∀ e ∈ s, 1 ≤ e) : 2^s.card ≤ sigPolyVal s 2 := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons a s ih =>
    have ha := hs _ (Multiset.mem_cons_self _ _)
    rw [Multiset.card_cons,pow_succ,mul_comm]
    refine Nat.mul_le_mul (show 2 ≤ a+1 by omega) (ih (fun e he => hs _ (Multiset.mem_cons_of_mem he))) |>.trans ?_
    · simp [sigPolyVal,Nat.choose_succ_self_right]

lemma MatchAt.card_radius (h : MatchAt s t u) :
    2^s.card ≤ 5 * radiusBound s.sum (minpoly ℤ u).natDegree ^ 3 := by
  have hu := h.hu
  have hv : u ≤ 4/5 := by
    by_contra! hh
    have he := HR_strictMono h.hs h.sn (by norm_num : (0:ℝ) ≤ 4/5) hh h.hv
    exact (HR_four_fifths_gt_one h.hs h.sn).not_ge (he.le.trans h.es.le)
  have hs := (summable_sigPolyVal_norm s hu.le h.hv).le_tsum 2 (fun j _ => by positivity)
  rw [tsum_sigPolyVal_of_HR_eq_one h.hs h.sn hu h.hv h.es,
    ← one_div, le_div_iff₀ (mul_pos hu (sub_pos.mpr h.hv))] at hs
  have hlt : (sigPolyVal s 2 : ℝ) * u^3 ≤ 5 := by
    nlinarith [mul_nonneg (show 0 ≤ (sigPolyVal s 2 : ℝ)*u^3 by positivity)
      (show 0 ≤ 4-5*u by linarith)]
  have hh := pow_le_pow_left₀ zero_le_one h.radius_bound 3
  rw [one_pow,mul_pow] at hh
  have he := (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (sigPolyVal s 2)) hh)
  rw [← mul_assoc] at he
  have hz := he.trans (mul_le_mul_of_nonneg_right hlt (by positivity))
  exact (divisor_card h.hs).trans (by exact_mod_cast hz)

lemma radius_pow {d g : ℕ} (hd : 1 ≤ d) (hg : g ≤ d) :
    radiusBound d g ≤ 2^(1+27*g*(Nat.log 2 d+1)^2) := by
  let L := Nat.log 2 d+1
  have hl : 1 ≤ L := Nat.succ_pos _
  have hl' : 1 ≤ 4*d := by omega
  have h4 : 4*d ≤ 2^(3*L) := by
    calc
      4*d ≤ 2^2*2^L := Nat.mul_le_mul_left 4 (Nat.lt_pow_succ_log_self (by decide) d).le
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : (4*g).factorial^L ≤ (4*d)^(4*g*L) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((Nat.factorial_le_pow _).trans
      (Nat.pow_le_pow_left (by omega) _)) _
  have h2 : d.descFactorial (backLength d g) ≤ (4*d)^(4*g*L) := by
    apply (Nat.descFactorial_le_pow _ _).trans
    apply (Nat.pow_le_pow_left (by omega : d ≤ 4*d) _).trans
    exact Nat.pow_le_pow_right hl' ((min_le_right _ _).trans
      (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  have h3 : (4*d)^(g-1) ≤ (4*d)^(g*L) :=
    Nat.pow_le_pow_right hl' ((Nat.sub_le _ _).trans (Nat.le_mul_of_pos_right _ hl))
  have hh := Nat.mul_le_mul h3 (Nat.mul_le_mul h1 h2)
  rw [← pow_add,← pow_add] at hh
  have hh' := hh.trans (Nat.pow_le_pow_left h4 _)
  rw [← pow_mul, show 3*L*(g*L+(4*g*L+4*g*L)) = 27*g*L^2 by ring] at hh'
  rw [radiusBound,normBound,pow_add (2 : ℕ) 1,pow_one,two_mul]
  exact Nat.add_le_add (Nat.one_le_pow _ _ (by decide)) hh'

lemma MatchAt.card_limit (h : MatchAt s t u) :
    s.card ≤ 6 + 81*(minpoly ℤ u).natDegree*(Nat.log 2 s.sum+1)^2 := by
  have hd := h.degree_bounds
  have hg := radius_pow (d := s.sum) (g := (minpoly ℤ u).natDegree) (by omega) (by omega)
  have he := h.card_radius.trans (Nat.mul_le_mul (by decide : 5 ≤ 2^3)
    (Nat.pow_le_pow_left hg _))
  rw [← pow_mul,← pow_add,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at he
  exact he.trans (le_of_eq (by ring))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


variable {p : ℕ} [Fact p.Prime] {Q R : ℤ[X]} {a b : ℕ}

def Weighs (p : ℕ) (Q : ℤ[X]) (n : ℕ) :=
  (∀ i, Q.coeff i ≠ 0 → n ≤ p*padicValInt p (Q.coeff i)+i) ∧
  ∃ i, Q.coeff i ≠ 0 ∧ p*padicValInt p (Q.coeff i)+i = n

lemma weigh_exists (p : ℕ) (h : Q.coeff 0 ≠ 0) : ∃ n, Weighs p Q n := by
  let B := fun n => ∃ i, Q.coeff i ≠ 0 ∧ p*padicValInt p (Q.coeff i)+i = n
  have hex : ∃ n, B n := ⟨_,0,h,rfl⟩
  classical
  exact ⟨Nat.find hex,fun i hi => Nat.find_min' hex ⟨i,hi,rfl⟩,Nat.find_spec hex⟩

lemma Weighs.norm_eq (h : Weighs p Q a) :
    gaussNorm (localNorm p p (Fact.out : p.Prime).pos) (1/(p : ℝ)) Q =
      (1/(p : ℝ))^a := by
  have hp := (Fact.out : p.Prime).pos
  have h1 : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : 0 < 1/(p : ℝ) := by positivity
  have hcl : 1/(p : ℝ) ≤ 1 := by rw [one_div]; exact (inv_lt_one_of_one_lt₀ h1).le
  apply le_antisymm
  · obtain ⟨i,hi⟩ := exists_eq_gaussNorm (localNorm p p hp) (1/(p : ℝ)) Q
    rw [hi]
    by_cases hz : Q.coeff i = 0
    · rw [hz,map_zero,zero_mul]; positivity
    rw [local_formula hp hz,← pow_add]
    exact pow_le_pow_of_le_one hc.le hcl (h.1 i hz)
  · obtain ⟨j,hj,hj'⟩ := h.2
    have hh := le_gaussNorm (localNorm p p hp) Q hc.le j
    rwa [local_formula hp hj,← pow_add,hj'] at hh

lemma Weighs.mul (h : Weighs p Q a) (k : Weighs p R b)
    (hq : Q.coeff 0 ≠ 0) (hr : R.coeff 0 ≠ 0) : Weighs p (Q*R) (a+b) := by
  obtain ⟨n,hn⟩ := weigh_exists p (Q := Q*R) (by rw [coeff_mul_zero_idx]; exact mul_ne_zero hq hr)
  have hp := (Fact.out : p.Prime).pos
  have h1 : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : 0 < 1/(p : ℝ) := by positivity
  have hcl : 1/(p : ℝ) < 1 := by rw [one_div]; exact inv_lt_one_of_one_lt₀ h1
  have he := hn.norm_eq
  rw [gaussNorm_mul (local_ultra hp) hc,h.norm_eq,k.norm_eq,← pow_add] at he
  exact (pow_right_strictAnti₀ hc hcl).injective he ▸ hn

lemma Weighs.top (h : Weighs p Q a) (hm : Q.Monic) : a ≤ Q.natDegree := by
  have he := h.1 Q.natDegree (by rw [hm.coeff_natDegree]; decide)
  rw [hm.coeff_natDegree,padicValInt.eq_zero_of_not_dvd (by
    exact_mod_cast (Fact.out : p.Prime).not_dvd_one),mul_zero,zero_add] at he
  exact he


lemma ord_power {x : ℤ} (hx : x ≠ 0) {k : ℕ} :
    (p : ℤ)^k ∣ x ↔ k ≤ padicValInt p x := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast,
    padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hx)]
  rfl

lemma Weighs.low (h : Weighs p Q a) {k i : ℕ} (hl : p*k+i < a+p) :
    (p : ℤ)^k ∣ Q.coeff i := by
  by_cases hn : Q.coeff i = 0
  · rw [hn]; exact dvd_zero _
  rw [ord_power hn]
  by_contra! he
  have hv := Nat.mul_le_mul_left p (show padicValInt p (Q.coeff i)+1 ≤ k from he)
  rw [mul_add,mul_one] at hv
  have := h.1 i hn
  omega

lemma Weighs.red_dvd (h : Weighs p Q a) : X^a ∣ red p Q := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [red,coeff_map,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using h.low (k := 1) (i := i) (by omega)

lemma Weighs.shift_floor {s : Multiset ℕ} (h : Weighs p (shifted s) a) :
    s.sum+1 ≤ a+p := by
  obtain ⟨i,hi,he⟩ := h.2
  have hl : (s.sum-i)/p ≤ padicValInt p ((shifted s).coeff i) := by
    rw [← ord_power hi]
    apply dvd_trans _ (shifted_dvd s i)
    exact_mod_cast ((Fact.out : p.Prime).pow_dvd_iff_le_factorization
      (Nat.factorial_ne_zero (s.sum-i))).mpr (fact_ge_div (s.sum-i))
  have hl' := Nat.mul_le_mul_left p hl
  have hlt := Nat.lt_mul_div_succ (s.sum-i) (Fact.out : p.Prime).pos
  rw [mul_add,mul_one] at hlt
  omega

lemma val_neg_factorial {d : ℕ} (hd : d < p^2) :
    padicValInt p (-(d.factorial : ℤ)) = d/p := by
  rw [padicValInt,Int.natAbs_neg,Int.natAbs_natCast,
    ← Nat.factorization_def _ (Fact.out : p.Prime),
    Nat.factorization_factorial (Fact.out : p.Prime)
      (Nat.log_lt_of_lt_pow' (by decide : 2 ≠ 0) hd)]
  rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, pow_one]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


variable {p a b c d : ℕ} [Fact p.Prime] {Q R S : ℤ[X]} {s t : Multiset ℕ}

lemma Weighs.bottom (h : Weighs p Q a) (hn : Q.coeff 0 ≠ 0) :
    a ≤ p * padicValInt p (Q.coeff 0) := by simpa only [add_zero] using h.1 0 hn

lemma Weighs.side (h : Weighs p Q a) (hd : 0 < s.sum) (hp : s.sum < p^2)
    (he : shifted s = Q*R) :
    ∃ b, Weighs p R b ∧ R.coeff 0 ≠ 0 ∧
      padicValInt p (Q.coeff 0)+padicValInt p (R.coeff 0) = s.sum/p ∧ s.sum+1 ≤ a+b+p := by
  have hz := shifted_zero hd
  rw [he,coeff_mul_zero_idx] at hz
  have hn : Q.coeff 0 * R.coeff 0 ≠ 0 := by rw [hz]; exact neg_ne_zero.mpr (by positivity)
  have hq := left_ne_zero_of_mul hn
  have hr := right_ne_zero_of_mul hn
  obtain ⟨b,hb⟩ := weigh_exists p hr
  refine ⟨b,hb,hr,?_,?_⟩
  · rw [← padicValInt.mul hq hr,hz,val_neg_factorial hp]
  · have hw := h.mul hb hq hr
    rw [← he] at hw
    exact hw.shift_floor

lemma Weighs.first_drop (h : Weighs p Q a) (hn : Q.coeff 0 ≠ 0)
    (hd : 0 < s.sum) (hp : s.sum < p^2) (ht : s.sum=t.sum)
    (he : shifted s = Q*R) (hf : shifted t = Q*S)
    (hdiff : ¬ (p:ℤ)^(s.sum/p) ∣
      (shifted s).coeff (s.sum%p+1) - (shifted t).coeff (s.sum%p+1)) :
    a = p * padicValInt p (Q.coeff 0) := by
  obtain ⟨b,hb,hr,he1,hl⟩ := h.side hd hp he
  obtain ⟨c,hc,hs,hf1,hm⟩ := h.side (ht ▸ hd) (ht ▸ hp) hf
  rw [← ht] at hf1 hm
  have hd0 := shifted_zero hd
  have ht0 := shifted_zero (show 0 < t.sum by omega)
  rw [he,coeff_mul_zero_idx] at hd0
  rw [hf,coeff_mul_zero_idx,← ht,← hd0] at ht0
  have hz := mul_left_cancel₀ hn ht0
  apply le_antisymm (h.bottom hn)
  by_contra! hh
  apply hdiff
  rw [he,hf,← coeff_sub,← mul_sub,coeff_mul]
  apply Finset.dvd_sum
  rintro ⟨i,j⟩ hij
  have hij' : i + j = s.sum%p+1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  change (p : ℤ)^(s.sum/p) ∣ Q.coeff i * (R-S).coeff j
  by_cases hj : j = 0
  · simp [hj,hz]
  have he2 := Nat.div_add_mod s.sum p
  rw [← he1,mul_add] at he2
  have he3 := hb.bottom hr
  have hval : padicValInt p (R.coeff 0) = padicValInt p (S.coeff 0) := by omega
  rw [← he1,pow_add,coeff_sub]
  exact mul_dvd_mul (h.low (by omega)) (dvd_sub (hb.low (by omega)) (hc.low (by omega)))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


variable {p a b : ℕ} [Fact p.Prime] {Q R : ℤ[X]} {s t : Multiset ℕ} {u : ℝ}

lemma Weighs.exact_red (h : Weighs p Q a) (hd : 0 < s.sum) (hp : s.sum < p^2)
    (he : shifted s = Q*R) (hl : p ≤ s.sum+1)
    (hv : ¬ (p:ℤ) ∣ (shifted s).coeff (s.sum+1-p)) :
    ∃ T : (ZMod p)[X], red p Q = X^a*T ∧ T.eval 0 ≠ 0 := by
  obtain ⟨b,hb,_,_,hdeg⟩ := h.side hd hp he
  obtain ⟨T,hT⟩ := h.red_dvd
  refine ⟨T,hT,?_⟩
  intro hz
  have hx : X ∣ T := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero,hz])
  have hh : X^(a+1+b) ∣ red p (shifted s) := by
    rw [he,show red p (Q*R) = red p Q * red p R from Polynomial.map_mul _,hT,pow_add,
      pow_succ]
    exact mul_dvd_mul (mul_dvd_mul_left _ hx) hb.red_dvd
  have hn := (X_pow_dvd_iff.mp hh) (s.sum+1-p) (by omega)
  rw [red,coeff_map,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd] at hn
  exact hv hn

lemma unshift {T : (ZMod p)[X]} (hm : Q.Monic)
    (hT : red p (Q.comp (X+1)) = X^a*T) (h0 : T.eval 0 ≠ 0) :
    ∃ H : (ZMod p)[X], H ∣ red p Q ∧ IsCoprime H (1-X) ∧
      Q.natDegree = a+H.natDegree := by
  have h1 : red p Q = (X-1)^a * T.comp (X-1) := by
    have hh := congrArg (fun P => Polynomial.comp P (X-1)) hT
    rw [red,map_comp,Polynomial.map_add,map_X,Polynomial.map_one,comp_assoc,
      add_comp,X_comp,one_comp,sub_add_cancel,comp_X,mul_comp,pow_comp,X_comp] at hh
    exact hh
  have hn : (T.comp (X-1)).eval 1 ≠ 0 := by
    rw [eval_comp,eval_sub,eval_X,eval_one,sub_self]; exact h0
  refine ⟨T.comp (X-1),⟨_,h1.trans (mul_comm _ _)⟩,(avoid_one hn).symm,?_⟩
  have hd := congrArg natDegree h1
  have hne : T.comp (X-1) ≠ 0 := by intro h; simp [h] at hn
  rw [red,hm.natDegree_map,natDegree_mul (pow_ne_zero a (by
    rw [← C_1];exact X_sub_C_ne_zero _)) hne,natDegree_pow,← C_1,natDegree_X_sub_C,
    mul_one] at hd
  exact hd

lemma MatchAt.shifted_dvd_mp (h : MatchAt s t u) :
    (minpoly ℤ u).comp (X+1) ∣ shifted s := by
  obtain ⟨R,hR⟩ := h.left_dvd
  rw [shifted,hR,mul_comp]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

lemma MatchAt.mp_weight (h : MatchAt s t u) (p : ℕ) :
    ∃ a, Weighs p ((minpoly ℤ u).comp (X+1)) a := by
  apply weigh_exists
  rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_one,zero_add]
  exact h.eval_one_ne

lemma MatchAt.prime_square (h : MatchAt s t u) (hp : s.sum < p^2) :
    p*padicValInt p ((minpoly ℤ u).eval 1)+s.sum%p+1 ≤ (minpoly ℤ u).natDegree+p := by
  have hd := h.degree_bounds
  obtain ⟨a,ha⟩ := h.mp_weight p
  obtain ⟨R,hR⟩ := h.shifted_dvd_mp
  obtain ⟨b,hb,hr,hk,hl⟩ := ha.side (by omega) hp hR
  have hv := hb.bottom hr
  have hi := Nat.div_add_mod s.sum p
  rw [← hk,mul_add,coeff_zero_eq_eval_zero (p := (minpoly ℤ u).comp _),eval_comp,
    eval_add,eval_X,eval_one,zero_add] at hi
  have hm : (X+1 : ℤ[X]).Monic := by simpa using monic_X_add_C (1:ℤ)
  have hx : (X+1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1:ℤ)
  have hh := ha.top ((minpoly.monic h.integral).comp hm (by omega))
  rw [natDegree_comp,hx,mul_one] at hh
  omega


lemma MatchAt.residual_part (h : MatchAt s t u)
    (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p) (hp : p ≤ s.sum+1)
    {H : (ZMod p)[X]} (hh : H ∣ red p (minpoly ℤ u)) (hc : IsCoprime H (1-X)) :
    H.natDegree ≤ (gcd (residual s p) (residual t p)).natDegree := by
  have l := hh.trans (h.red_dvd p)
  have r := hh.trans (h.flip.red_dvd p)
  rw [radix_chunk hs hp] at l
  rw [radix_chunk ht (by rwa [← h.hd])] at r
  have hv : H ∣ gcd (residual s p) (residual t p) :=
    dvd_gcd (hc.pow_right.dvd_of_dvd_mul_left l) (hc.pow_right.dvd_of_dvd_mul_left r)
  exact natDegree_le_of_dvd hv
    (ne_zero_of_dvd_ne_zero (residual_ne s p) (gcd_dvd_left _ _))

def firstMismatch (s t : Multiset ℕ) (p : ℕ) : Prop :=
  ¬ (p:ℤ)^(s.sum/p) ∣
    (shifted s).coeff (s.sum%p+1) - (shifted t).coeff (s.sum%p+1)

lemma MatchAt.degree_split (h : MatchAt s t u) (hp : s.sum < p^2) (hl : p ≤ s.sum+1)
    (hdiff : firstMismatch s t p) (hv : ¬ (p:ℤ) ∣ (shifted s).coeff (s.sum+1-p)) :
    ∃ H : (ZMod p)[X], H ∣ red p (minpoly ℤ u) ∧ IsCoprime H (1-X) ∧
      (minpoly ℤ u).natDegree = p*padicValInt p ((minpoly ℤ u).eval 1) + H.natDegree := by
  have hd := h.degree_bounds
  obtain ⟨a,ha⟩ := h.mp_weight p
  obtain ⟨R,hR⟩ := h.shifted_dvd_mp
  obtain ⟨S,hS⟩ := h.flip.shifted_dvd_mp
  have he := ha.first_drop (by
      rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_one,zero_add]
      exact h.eval_one_ne) (by omega) hp h.hd hR hS hdiff
  rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_one,zero_add] at he
  obtain ⟨T,hT,h0⟩ := ha.exact_red (by omega) hp hR hl hv
  rw [← he]
  exact unshift (minpoly.monic h.integral) hT h0

lemma MatchAt.degree_mod (h : MatchAt s t u) (hp : s.sum < p^2) (hl : p ≤ s.sum+1)
    (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p)
    (hdiff : firstMismatch s t p) (hv : ¬ (p:ℤ) ∣ (shifted s).coeff (s.sum+1-p)) :
    (minpoly ℤ u).natDegree % p ≤ (gcd (residual s p) (residual t p)).natDegree := by
  obtain ⟨H,hh,hc,he⟩ := h.degree_split hp hl hdiff hv
  rw [he,Nat.mul_add_mod]
  exact (Nat.mod_le _ _).trans (h.residual_part hs ht hl hh hc)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


variable {p a b i j : ℕ} [Fact p.Prime] {Q R : ℤ[X]}

lemma weigh_poly (p : ℕ) (h : Q ≠ 0) : ∃ n, Weighs p Q n := by
  let B := fun n => ∃ i, Q.coeff i ≠ 0 ∧ p*padicValInt p (Q.coeff i)+i = n
  have hex : ∃ n, B n := ⟨_,Q.natDegree,leadingCoeff_ne_zero.mpr h,rfl⟩
  classical
  exact ⟨Nat.find hex,fun i hi => Nat.find_min' hex ⟨i,hi,rfl⟩,Nat.find_spec hex⟩

lemma Weighs.unique (h : Weighs p Q a) (k : Weighs p Q b) : a=b := by
  obtain ⟨i,hi,he⟩ := h.2
  obtain ⟨j,hj,hf⟩ := k.2
  exact le_antisymm ((h.1 j hj).trans hf.le) ((k.1 i hi).trans he.le)

lemma Weighs.product (h : Weighs p Q a) (k : Weighs p R b) : Weighs p (Q*R) (a+b) := by
  obtain ⟨i,hi,_⟩ := h.2
  obtain ⟨j,hj,_⟩ := k.2
  have hq : Q ≠ 0 := by intro he; simp [he] at hi
  have hr : R ≠ 0 := by intro he; simp [he] at hj
  obtain ⟨n,hn⟩ := weigh_poly p (mul_ne_zero hq hr)
  have hp := (Fact.out : p.Prime).pos
  have h1 : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : 0 < 1/(p : ℝ) := by positivity
  have hcl : 1/(p : ℝ) < 1 := by rw [one_div]; exact inv_lt_one_of_one_lt₀ h1
  have he := hn.norm_eq
  rw [gaussNorm_mul (local_ultra hp) hc,h.norm_eq,k.norm_eq,← pow_add] at he
  exact (pow_right_strictAnti₀ hc hcl).injective he ▸ hn

lemma Weighs.rightmost (h : Weighs p Q a) :
    ∃ i, Q.coeff i ≠ 0 ∧ p*padicValInt p (Q.coeff i)+i = a ∧
      ∀ k, i < k → Q.coeff k ≠ 0 → a < p*padicValInt p (Q.coeff k)+k := by
  let T := (Finset.range (a+1)).filter fun i =>
    Q.coeff i ≠ 0 ∧ p*padicValInt p (Q.coeff i)+i = a
  have mem (i : ℕ) : i ∈ T ↔ Q.coeff i ≠ 0 ∧ p*padicValInt p (Q.coeff i)+i = a := by
    rw [show T = _ from rfl, Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun hh => ⟨by omega,hh⟩⟩
  obtain ⟨j,hj,he⟩ := h.2
  have ht : T.Nonempty := ⟨j,(mem j).mpr ⟨hj,he⟩⟩
  obtain ⟨hi,hv⟩ := (mem _).mp (T.max'_mem ht)
  refine ⟨_,hi,hv,fun k hk hn => lt_of_le_of_ne (h.1 _ hn) fun hz => ?_⟩
  exact hk.not_ge (T.le_max' k ((mem _).mpr ⟨hn,hz.symm⟩))

lemma Weighs.off_term (h : Weighs p Q a) (k : Weighs p R b)
    (hj : p*padicValInt p (R.coeff j)+j = b)
    (hmax : ∀ l, j < l → R.coeff l ≠ 0 → b < p*padicValInt p (R.coeff l)+l)
    {x y : ℕ} (he : x+y = a+j) (hne : (x,y) ≠ (a,j)) :
    (p:ℤ)^(padicValInt p (R.coeff j)+1) ∣ Q.coeff x * R.coeff y := by
  by_cases hx : Q.coeff x = 0
  · simp [hx]
  by_cases hy : R.coeff y = 0
  · simp [hy]
  rw [ord_power (mul_ne_zero hx hy),padicValInt.mul hx hy]
  have ht : p*padicValInt p (R.coeff j) < p*(padicValInt p (Q.coeff x)+padicValInt p (R.coeff y)) := by
    rw [mul_add]
    have h1 := h.1 _ hx
    have h2 := k.1 _ hy
    rcases lt_trichotomy j y with hl|hl|hl
    · have := hmax y hl hy; omega
    · exfalso; exact hne (Prod.ext (by simp;omega) hl.symm)
    · omega
  exact Nat.lt_of_mul_lt_mul_left ht


lemma Weighs.last_term (h : Weighs p Q a) (k : Weighs p R b)
    (hl : ¬ (p : ℤ) ∣ Q.coeff a) :
    ∃ i, a ≤ i ∧ (Q*R).coeff i ≠ 0 ∧ p*padicValInt p ((Q*R).coeff i)+i = a+b := by
  obtain ⟨j,hj,he,hm⟩ := k.rightmost
  have hv : ¬ (p:ℤ)^(padicValInt p (R.coeff j)+1) ∣ (Q*R).coeff (a+j) := by
    have hmem : (a,j) ∈ Finset.HasAntidiagonal.antidiagonal (a+j) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hq : Q.coeff a ≠ 0 := by intro hz; exact hl (hz ▸ dvd_zero _)
    rw [dvd_add_left (by
      refine Finset.dvd_sum ?_
      rintro ⟨x,y⟩ hxy
      obtain ⟨hne,hin⟩ := Finset.mem_erase.mp hxy
      exact h.off_term k he hm (Finset.HasAntidiagonal.mem_antidiagonal.mp hin) hne)]
    change ¬ (p : ℤ)^(padicValInt p (R.coeff j)+1) ∣ Q.coeff a * R.coeff j
    rw [ord_power (mul_ne_zero hq hj),padicValInt.mul hq hj,padicValInt.eq_zero_of_not_dvd hl]
    omega
  have hn : (Q*R).coeff (a+j) ≠ 0 := by
    intro hz; rw [hz] at hv; exact hv (dvd_zero _)
  rw [ord_power hn] at hv
  refine ⟨a+j,Nat.le_add_right _ _,hn, le_antisymm ?_ ((h.product k).1 _ hn)⟩
  have hh := Nat.mul_le_mul_left p
    (show padicValInt p ((Q*R).coeff (a+j)) ≤ padicValInt p (R.coeff j) by omega)
  omega

def LowTerms (p : ℕ) (A : ℤ[X]) :=
  ∃ n, Weighs p A n ∧ ∀ i, p ≤ i → A.coeff i ≠ 0 → n < p*padicValInt p (A.coeff i)+i

lemma Weighs.low_factor (h : Weighs p Q a) (hl : ¬ (p : ℤ) ∣ Q.coeff a)
    (hd : Q ∣ R) (hk : LowTerms p R) : a < p := by
  obtain ⟨U,rfl⟩ := hd
  obtain ⟨n,hn,hm⟩ := hk
  have hu : U ≠ 0 := by
    obtain ⟨j,hj,_⟩ := hn.2
    intro hz; simp [hz] at hj
  obtain ⟨b,hb⟩ := weigh_poly p hu
  obtain ⟨i,hi,hne,he⟩ := h.last_term hb hl
  have := hn.unique (h.product hb)
  by_contra! ha
  have := hm i (by omega) hne
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


variable {p a b : ℕ} [Fact p.Prime] {Q R : ℤ[X]} {s t : Multiset ℕ} {u : ℝ}

lemma Weighs.endpoint (h : Weighs p Q a) (hd : 0 < s.sum) (hp : s.sum < p^2)
    (he : shifted s = Q*R) (hl : p ≤ s.sum+1)
    (hv : ¬ (p:ℤ) ∣ (shifted s).coeff (s.sum+1-p)) :
    ¬ (p : ℤ) ∣ Q.coeff a := by
  obtain ⟨T,hT,h0⟩ := h.exact_red hd hp he hl hv
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (Int.castRingHom (ZMod p)) (Q.coeff a) ≠ 0
  rw [← coeff_map]
  change (red p Q).coeff a ≠ 0
  rw [hT]
  have hco := coeff_X_pow_mul T a 0
  rw [zero_add, coeff_zero_eq_eval_zero] at hco
  rw [hco]
  exact h0

lemma MatchAt.low_avoid (h : MatchAt s t u) (hp : s.sum < p^2) (hl : p ≤ s.sum+1)
    (hdiff : firstMismatch s t p) (hv : ¬ (p:ℤ) ∣ (shifted s).coeff (s.sum+1-p))
    {A B : ℤ[X]} (hc : LowTerms p (A * shifted s + B * shifted t)) :
    IsCoprime (red p (minpoly ℤ u)) (1-X) := by
  have hd := h.degree_bounds
  obtain ⟨a,ha⟩ := h.mp_weight p
  obtain ⟨R,hR⟩ := h.shifted_dvd_mp
  obtain ⟨S,hS⟩ := h.flip.shifted_dvd_mp
  have he := ha.first_drop (by
      rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_one,zero_add]
      exact h.eval_one_ne) (by omega) hp h.hd hR hS hdiff
  rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_one,zero_add] at he
  have ha' := ha.low_factor (ha.endpoint (by omega) hp hR hl hv)
    (dvd_add (dvd_mul_of_dvd_right h.shifted_dvd_mp A)
      (dvd_mul_of_dvd_right h.flip.shifted_dvd_mp B)) hc
  apply IsCoprime.symm
  apply avoid_one
  intro hz
  have ho := (red_one p _).mp hz
  have hw : 1 ≤ padicValInt p ((minpoly ℤ u).eval 1) :=
    (ord_power h.eval_one_ne).mp (by simpa using ho)
  exact ha'.not_ge (he.symm ▸ Nat.le_mul_of_pos_right _ hw)

lemma MatchAt.linear_test (h : MatchAt s t u) (hp : s.sum < p^2) (hl : p ≤ s.sum+1)
    (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p)
    (hdiff : firstMismatch s t p) (hv : ¬ (p:ℤ) ∣ (shifted s).coeff (s.sum+1-p))
    {A B : ℤ[X]} (hc : LowTerms p (A * shifted s + B * shifted t)) :
    (minpoly ℤ u).natDegree ≤ (gcd (residual s p) (residual t p)).natDegree :=
  h.residual_bound hs ht hl (h.low_avoid hp hl hdiff hv hc)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


def pickN : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, n+1 => pickN l n

def raiseN (a : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | k, z, [] => [k*z]
  | k, z, x :: l => ((a+k)*x + k*z) :: raiseN a (k+1) x l

def newPart : ℕ → List ℕ → List ℕ
  | 0, l => l
  | a+1, l => raiseN (a+1) 0 0 (newPart a l)

def codeList : List ℕ → List ℕ
  | [] => [1]
  | a :: l => newPart a (codeList l)

lemma raise_length (a k z : ℕ) (l : List ℕ) :
    (raiseN a k z l).length = l.length+1 := by
  induction l generalizing k z with
  | nil => rfl
  | cons x xs ih => simp [raiseN,ih]

lemma new_length (a : ℕ) (l : List ℕ) : (newPart a l).length = l.length+a := by
  induction a <;> simp [newPart,raise_length, Nat.add_assoc, *]

lemma code_length (l : List ℕ) : (codeList l).length = (l : Multiset ℕ).sum+1 := by
  induction l <;> simp [codeList,new_length, *] <;> omega

lemma raise_zero (a k z : ℕ) (l : List ℕ) :
    pickN (raiseN a k z l) 0 = (a+k)*pickN l 0 + k*z := by
  cases l <;> simp [raiseN,pickN]

lemma raise_succ (a k z i : ℕ) (l : List ℕ) :
    pickN (raiseN a k z l) (i+1) = (a+(k+i+1))*pickN l (i+1)+(k+i+1)*pickN l i := by
  induction l generalizing k z i with
  | nil => simp [raiseN,pickN]
  | cons x xs ih =>
    cases i with
    | zero => simp [raiseN,pickN,raise_zero]
    | succ i =>
      rw [raiseN,pickN,ih,pickN,pickN]
      rw [show k+1+i+1 = k+(i+1)+1 by omega]

def Codes (s : Multiset ℕ) (l : List ℕ) : Prop :=
  ∀ k, (pickN l k : ℤ) = (denominator s : ℤ) * ladder s k

lemma Codes.grow {s : Multiset ℕ} {l : List ℕ} (h : Codes s l) (a : ℕ) :
    Codes (a ::ₘ s) (newPart a l) := by
  induction a with
  | zero =>
    have hh : counts (0 ::ₘ s) = counts s := by ext i; simp [counts_cons]
    intro k
    simpa [ladder,hh,denominator,newPart] using h k
  | succ a ih =>
    have hd : (denominator ((a+1) ::ₘ s) : ℤ) =
        (denominator (a ::ₘ s) : ℤ) * ((a : ℤ)+1) := by
      simp [denominator,Nat.factorial_succ];ring
    intro k
    rw [hd,mul_assoc,newPart]
    cases k with
    | zero =>
      rw [raise_zero,Nat.cast_add,Nat.cast_mul,ih,ladder_zero,ladder_zero]
      push_cast
      ring
    | succ k =>
      rw [raise_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,ih,ih,ladder_step]
      push_cast
      ring

lemma code_correct (l : List ℕ) : Codes l (codeList l) := by
  induction l with
  | nil =>
    intro k
    cases k with
    | zero => simp [pickN,codeList,ladder_zero,denominator]
    | succ k => rw [ladder_end _ (by simp)];simp [pickN,codeList]
  | cons a l ih => exact ih.grow a

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


def evalN (n m : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x*m^(xs.length+1) + n * evalN n m xs

def realSum (l : List ℕ) (z : ℝ) :=
  ∑ k ∈ Finset.range l.length, (pickN l k : ℝ) * z^k

def score (l : List ℕ) (z : ℝ) := (z/(1+z))^2 * realSum l z

lemma realSum_cons (x : ℕ) (xs : List ℕ) (z : ℝ) :
    realSum (x::xs) z = x + z * realSum xs z := by
  rw [realSum,List.length_cons,Finset.sum_range_succ',realSum,Finset.mul_sum,add_comm]
  simp only [pickN,pow_zero,mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ];ring

lemma realSum_rat {m : ℕ} (hm : 0 < m) (n : ℕ) (l : List ℕ) :
    (evalN n m l : ℝ) = (m : ℝ)^l.length * realSum l (n/(m:ℝ)) := by
  induction l with
  | nil => simp [evalN,realSum]
  | cons x xs ih =>
    rw [evalN,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,ih,realSum_cons,List.length_cons,Nat.cast_pow,
      pow_succ]
    field_simp

lemma score_mono (l : List ℕ) {y z : ℝ} (hy : 0 ≤ y) (h : y ≤ z) :
    score l y ≤ score l z := by
  have hz := hy.trans h
  have hv : y/(1+y) ≤ z/(1+z) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  unfold score realSum
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) hv _) ?_ (by positivity) (by positivity)
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hy h _) (by positivity))

lemma MatchAt.raw_score {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u) :
    u^2 * (∑ k ∈ Finset.range (s.sum+1), (ladder s k : ℝ) * (u/(1-u))^k) = 1 := by
  have h0 := h.hu
  have h1 := h.hv
  have hne : 1-u ≠ 0 := by linarith
  have hn : 0 < 1-u := by linarith
  have he := radix_eval h.hs h.sn h.hu h.hv h.es
  rw [radix,gen_closed,map_sub,map_pow,map_sub,map_one,aeval_X,map_mul,map_pow,aeval_X,
    map_sum,sub_eq_zero] at he
  apply mul_right_cancel₀ (pow_ne_zero s.sum hn.ne')
  rw [one_mul]
  nth_rw 2 [he]
  rw [mul_assoc,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hh := Finset.mem_range.mp hk
  simp only [map_mul,map_pow,map_sub,map_one,aeval_X,aeval_C,algebraMap_int_eq,
    Int.coe_castRingHom,ladder,div_pow]
  rw [show (1-u)^s.sum = (1-u)^k*(1-u)^(s.sum-k) by
    rw [← pow_add,Nat.add_sub_of_le (by omega)]]
  field_simp

lemma MatchAt.score_eq {l : List ℕ} {t : Multiset ℕ} {u : ℝ}
    (h : MatchAt l t u) :
    score (codeList l) (u/(1-u)) = pickN (codeList l) 0 := by
  let s : Multiset ℕ := l
  have h0 := h.hu
  have h1 := h.hv
  have hne : 1-u ≠ 0 := by linarith
  have hc (i : ℕ) : (pickN (codeList l) i : ℝ) = (denominator s : ℝ) * ladder s i := by
    exact_mod_cast code_correct l i
  rw [score,show u/(1-u)/(1+u/(1-u)) = u by rw [show 1+u/(1-u) = (1-u)⁻¹ by field_simp; ring]; field_simp,realSum,code_length,hc,ladder_zero]
  simp only [hc,mul_assoc,← Finset.mul_sum,Int.cast_one,mul_one]
  rw [mul_left_comm,h.raw_score,mul_one]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


def lhsScore (l : List ℕ) (m n : ℕ) := n^2 * evalN n m l
def rhsScore (l : List ℕ) (m n : ℕ) := (m+n)^2 * m^l.length * pickN l 0

def bracket (l : List ℕ) (m n : ℕ) : Bool :=
  let c := codeList l
  decide (lhsScore c m n < rhsScore c m n) &&
  decide (rhsScore c m (n+1) < lhsScore c m (n+1))

lemma lhs_real (l : List ℕ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (lhsScore l m n : ℝ) = ((m:ℝ)+n)^2*m^l.length * score l ((n:ℝ)/m) := by
  have hh : (m:ℝ) ≠ 0 := by positivity
  have he : (n:ℝ)/m / (1+(n:ℝ)/m) = n/((m:ℝ)+n) := by
    rw [show 1+(n:ℝ)/m = ((m:ℝ)+n)/m by field_simp]
    field_simp
  rw [score,he,lhsScore,Nat.cast_mul,Nat.cast_pow,realSum_rat hm]
  field_simp

lemma rhs_real (l : List ℕ) (m n : ℕ) :
    (rhsScore l m n : ℝ) = ((m:ℝ)+n)^2*m^l.length * pickN l 0 := by
  simp [rhsScore]

lemma MatchAt.bracket_bound {l : List ℕ} {t : Multiset ℕ} {u : ℝ} {m n : ℕ}
    (h : MatchAt l t u) (hm : 0 < m) (hc : bracket l m n = true) :
    n < u/(1-u)*(m:ℝ) ∧ u/(1-u)*(m:ℝ) < (n:ℝ)+1 := by
  simp only [bracket,Bool.and_eq_true,decide_eq_true_eq] at hc
  have h0 := h.hu
  have h1 := h.hv
  have hz : 0 ≤ u/(1-u) := div_nonneg h0.le (by linarith)
  have hp : 0 < (m:ℝ) := by positivity
  have hlo := Nat.cast_lt (α := ℝ) |>.mpr hc.1
  have hhi := Nat.cast_lt (α := ℝ) |>.mpr hc.2
  rw [lhs_real _ hm,rhs_real] at hlo hhi
  have hle := lt_of_mul_lt_mul_left hlo (by positivity)
  have hge := lt_of_mul_lt_mul_left hhi (by positivity)
  rw [← h.score_eq] at hle hge
  rw [Nat.cast_add_one] at hge
  rw [← div_lt_iff₀ hp,← lt_div_iff₀ hp]
  constructor
  · exact lt_of_not_ge fun hh => hle.not_ge (score_mono _ hz hh)
  · exact lt_of_not_ge fun hh => hge.not_ge (score_mono _ (by positivity) hh)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


def partLists : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, d, _ => if d = 0 then [[]] else []
  | f+1, d, n => if d = 0 then [[]] else
    (List.range (min d n)).flatMap fun i =>
      (partLists f (d-(i+1)) (i+1)).map fun l => (i+1)::l

lemma partLists_cover {s : Multiset ℕ} {f n : ℕ} (hf : s.sum ≤ f)
    (hn : ∀ i ∈ s, i ≤ n) (hs : ∀ i ∈ s, 1 ≤ i) :
    ∃ l ∈ partLists f s.sum n, (l : Multiset ℕ) = s := by
  induction f generalizing s n with
  | zero =>
    have hz : s = 0 := by
      by_contra hh
      obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero hh
      have := hs _ hi
      have := Multiset.le_sum_of_mem hi
      omega
    simp [hz,partLists]
  | succ f ih =>
    by_cases hh : s = 0
    · simp [hh,partLists]
    obtain ⟨b,hb,hle⟩ := s.toFinset.exists_max_image id (by simpa using hh)
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_toFinset.mp hb)
    have h1 := hs b (Multiset.mem_cons_self _ _)
    have h2 := hn b (Multiset.mem_cons_self _ _)
    rw [Multiset.sum_cons] at hf
    obtain ⟨l,hl,he⟩ := ih (s := t) (n := b) (by omega)
      (fun i hi => hle i (Multiset.mem_toFinset.mpr (Multiset.mem_cons_of_mem hi)))
      (fun i hi => hs _ (Multiset.mem_cons_of_mem hi))
    refine ⟨b::l,?_,by rw [← he]; rfl⟩
    rw [Multiset.sum_cons,partLists,if_neg (by omega),List.mem_flatMap]
    refine ⟨b-1,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel h1,Nat.add_sub_cancel_left,List.mem_map]
    exact ⟨l,hl,rfl⟩

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


def validRows (m : ℕ) : List (List ℕ) → List ℕ → Bool
  | [], [] => true
  | l::ls, n::ns => bracket l m n && !(ns.contains n) && validRows m ls ns
  | _, _ => false

def certifies (d m : ℕ) (ns : List ℕ) := validRows m (partLists d d d) ns

variable {m n : ℕ} {l k : List ℕ} {ls : List (List ℕ)} {ns : List ℕ} {u : ℝ}

lemma find_row (h : validRows m ls ns = true) (hl : l ∈ ls) :
    ∃ n ∈ ns, bracket l m n = true := by
  induction ls generalizing ns with
  | nil => contradiction
  | cons head tail ih =>
    cases ns with
    | nil => simp [validRows] at h
    | cons n ns =>
      simp only [validRows,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hl with rfl | he
      · exact ⟨n,List.mem_cons_self,h.1.1⟩
      obtain ⟨i,hi,hg⟩ := ih h.2 he
      exact ⟨i,List.mem_cons_of_mem _ hi,hg⟩

lemma MatchAt.same_row (h : MatchAt l k u) {j : ℕ} (hm : 0 < m)
    (hi : bracket l m n = true) (hj : bracket k m j = true) : n=j := by
  obtain ⟨a,b⟩ := h.bracket_bound hm hi
  obtain ⟨c,d⟩ := h.flip.bracket_bound hm hj
  have hn : n < j+1 := by exact_mod_cast a.trans d
  have hj : j < n+1 := by exact_mod_cast c.trans b
  omega

lemma MatchAt.no_row (h : MatchAt l k u) (hm : 0 < m)
    (hc : validRows m ls ns = true) (hl : l ∈ ls) (hk : k ∈ ls) : False := by
  induction ls generalizing ns with
  | nil => contradiction
  | cons head tail ih =>
    cases ns with
    | nil => simp [validRows] at hc
    | cons n ns =>
      simp only [validRows,Bool.and_eq_true,Bool.not_eq_true'] at hc
      have hn : n ∉ ns := by simpa using hc.1.2
      rcases List.mem_cons.mp hl with he | he <;>
        rcases List.mem_cons.mp hk with hf | hf
      · exact h.ne (by rw [he,hf])
      · obtain ⟨i,hi,hg⟩ := find_row hc.2 hf
        exact hn ((h.same_row hm (he.symm ▸ hc.1.1) hg).symm ▸ hi)
      · obtain ⟨i,hi,hg⟩ := find_row hc.2 he
        exact hn ((h.same_row hm hg (hf.symm ▸ hc.1.1)) ▸ hi)
      · exact ih hc.2 he hf

lemma MatchAt.cert_exclude {s t : Multiset ℕ} (h : MatchAt s t u) (hm : 0 < m)
    (hc : certifies s.sum m ns = true) : False := by
  obtain ⟨l,hl,rfl⟩ := partLists_cover (le_refl s.sum)
    (fun i hi => Multiset.le_sum_of_mem hi) h.hs
  obtain ⟨k,hk,rfl⟩ := partLists_cover (le_refl t.sum)
    (fun i hi => Multiset.le_sum_of_mem hi) h.ht
  rw [← h.hd] at hk
  exact h.no_row hm hc hl hk

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

set_option maxHeartbeats 2500000 in
theorem rows6 : certifies 6 1000000000000 [174777854263, 195287067982, 218506975211, 244863991007,
    230486832601, 258542614633, 307292492163, 282361387981, 317934307651, 356933182441, 465571231876] = true := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem rows7 : certifies 7 1000000000000 [127753445068, 142073049412, 158135361112, 176181780398,
    166348377109, 185451172052, 206976486756, 218108165400, 201445386653, 225117383909, 265883346175,
    250540733372, 280932958214, 319368364059, 417796750806] = true := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem rows8 : certifies 8 1000000000000 [94454271006, 104696968387, 116112742627, 128848989365,
    143073966577, 121914483486, 135345327259, 150357988216, 158056120022, 175811709901, 146485819116,
    162875317310, 181246043075, 190730065199, 231090290450, 180238611713, 200843609994, 236098084405,
    226396055283, 253038417490, 290195222799, 380277569097] = true := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem rows9 : certifies 9 1000000000000 [70397757393, 77850011038, 86118154480, 95297273408, 105494543037,
    90302464588, 99956516576, 110687168753, 122623307458, 116157252127, 128729405893, 149934405291,
    107912205126, 119567685907, 132546486484, 139197929917, 154453284255, 167254565921, 131799389454,
    146243482964, 162367902920, 170685438644, 205848120069, 163917440033, 182240127076, 213433672833,
    207317827717, 231107625239, 266760980167, 349900197201] = true := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem rows10 : certifies 10 1000000000000 [52769718500, 58258405581, 64328240047, 71043139688,
    78474471879, 86701964780, 67390876528, 74439817915, 82243667928, 90886930308, 86205132537, 95287441308,
    105355407211, 110502779009, 80221771699, 88667687202, 98029014789, 108410005847, 102801641975,
    113719881905, 132067553673, 122809390666, 135975724505, 97471574954, 107832675843, 119335709708,
    125230626973, 138686291842, 149972655894, 183766536270, 120390915042, 133360499798, 147791451915,
    155232982463, 186523000094, 150879495482, 167428494150, 195490346087, 191783358862, 213322667473,
    247445933985, 324717957244] = true := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem rows11 : certifies 11 1000000000000 [39719191896, 43797755488, 48297613596, 53263099282,
    58743363437, 64792910896, 50563266055, 55768630162, 61515023713, 67859969752, 74867296663, 64423240682,
    71079173159, 78432033591, 82175694655, 90705259667, 60024068886, 66227109481, 73079747605, 80651840916,
    76560242097, 84508434976, 93296071617, 97789317124, 91087316866, 100598319785, 116530982004,
    72661450124, 80216085499, 88570658098, 97812545486, 92831872675, 102540995492, 118811369942,
    110626452684, 122277714101, 134662996872, 89309859628, 98677331000, 109051798500, 114369621539,
    126457658933, 136597252375, 166786688711, 111211080505, 123018098344, 136119647955, 142875348695,
    171152977358, 140170317374, 155295806802, 180859822066, 178838066439, 198551757936, 231199977121,
    303445961292] = true := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem rows12 : certifies 12 1000000000000 [29985166785, 33035644802, 36395558567, 40096403814,
    44172914727, 48663396724, 53610090214, 38084681604, 41960463489, 46230319288, 50934544296, 56117587534,
    48386495932, 53315235656, 58746626734, 64732283308, 61503523081, 67778081131, 78226505015, 45121204645,
    49721693304, 54791914122, 60380223843, 66539988764, 57359996267, 63217485101, 69675285672, 72964871932,
    80432344059, 68045207982, 75015664819, 82704475417, 86636803360, 102974784314, 54476521090, 60050190114,
    66196842025, 72976057025, 69321027412, 76430907542, 84275070513, 88287542010, 82320400763, 90797123084,
    104963191967, 99740061254, 110075210259, 66725319909, 73589535887, 81166385625, 89530965546,
    85033169048, 93812469555, 108492193530, 101127762895, 111621264875, 122779630511, 151559247596,
    82709784412, 91285869061, 100764294372, 105624682783, 116632454857, 125868614843, 153237192567,
    103626561912, 114489519265, 126515451590, 132717314992, 158575581815, 131181816594, 145136099128,
    168655533267, 167849951072, 186049788170, 217309658501, 285199033245] = true := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem rows13 : certifies 13 1000000000000 [22685142079, 24977577286, 27499517668, 30273754095,
    33325322648, 36681720687, 40373141367, 28765984704, 31669273402, 34863078050, 38376253210, 42240488436,
    46490574823, 36473252604, 40150830802, 44196328348, 48646274622, 46245074006, 50904738385, 56030522415,
    58639745748, 34032675566, 37469084442, 41249953714, 45409601376, 49985721125, 43161053434, 47516552861,
    52308725904, 57581044854, 54742987398, 60265560373, 69445930172, 51094874483, 56257310132, 61938643314,
    64834341280, 71385484134, 76831418855, 41011230611, 45158884560, 49723796719, 54747769510, 60276727120,
    52038025590, 57300590772, 63092965793, 66045596412, 72726378334, 61642494712, 67887434892, 74763009652,
    78281158308, 92850695540, 74438489043, 82005733954, 94625255213, 50107257460, 55190180770, 60787458796,
    66951045587, 63634659593, 70094347458, 77208600682, 80849709673, 75450040147, 83128248394, 95935393426,
    91235469116, 100560677991, 112030249913, 61908274200, 68218591487, 75172937108, 82837070170,
    78724318855, 86762160226, 100177788523, 93464302102, 103039367765, 113226874260, 139377362703,
    77234575677, 85162655559, 93909327523, 98396565378, 108525950619, 117028847118, 142120798945,
    97229611432, 107308181789, 118443196020, 124186963976, 148053543993, 123506101334, 136477528549,
    158288626760, 158382207865, 175304194899, 205271691969, 269345818649] = true := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem rows14 : certifies 14 1000000000000 [17188639600, 18917423603, 20817670283, 22906104713,
    25201047441, 27722560203, 30492603193, 33535204229, 21771188938, 23955646742, 26356209185, 28993889267,
    31891690596, 35074784562, 27565009233, 30324357160, 33355984928, 36686265773, 40344044261, 34888636754,
    38373137480, 42200538604, 44144251373, 48543127605, 25731519959, 28311875248, 31147479228, 34263157109,
    37686080864, 41445974230, 32578584789, 35838524734, 39420165005, 43354659238, 41235644783, 45353157499,
    49875900813, 52179746195, 38510282793, 42363149895, 46596345326, 51246679464, 48748339615, 53616097334,
    61695874192, 57646556483, 63404270225, 30966241955, 34072227154, 37485835725, 41237047774, 45358674222,
    39213035286, 43138913527, 47452791651, 52192295281, 49645960496, 54607367002, 62843931232, 46368168563,
    51011245014, 56113485111, 58715905168, 64585792286, 69469221862, 55860808747, 61462017107, 67618351625,
    70770199310, 83783910689, 37767108048, 41559972004, 45729570282, 50312767616, 55349906556, 47845326240,
    52643598232, 57917621244, 60608037986, 66677861851, 56606758143, 62287384690, 68531788413, 71728918680,
    84932121830, 68253192402, 75116168587, 86541911251, 83495510234, 91921234787, 46552980067, 51240110511,
    56395067200, 62063912323, 59019374151, 64957014675, 71486458328, 74830312356, 69884516418, 76924025394,
    88647401002, 84363822498, 92885265628, 103374423886, 128267205229, 57900836012, 63754880868,
    70197449005, 77286962633, 73489678928, 80919885675, 93302476384, 87120056696, 95945744428, 105342435207,
    129363207303, 72601020725, 79986920013, 88122741263, 92298711375, 101697559435, 109591389662,
    132801590315, 91744359867, 101159165717, 111542302168, 116899861625, 139094262925, 116858183664,
    128991432333, 149351092481, 150122260669, 165949655386, 194719923627, 255422871076] = true := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem rows15 : certifies 15 1000000000000 [13038051739, 14345091160, 15780922294, 17357950306,
    19089736407, 20991099303, 23078224215, 25368779683, 16500999631, 18149933093, 19960696699, 21948790547,
    24131144325, 26526239279, 29154238260, 20871686346, 22950535945, 25232544947, 27737046511, 30485132470,
    26384713038, 29003725024, 31877509600, 35030121380, 33334293952, 36631323976, 42088815716, 19489115535,
    21434115438, 23569733755, 25914193238, 28487389239, 31311029609, 24646318385, 27098019951, 29788975654,
    32741898120, 35981550103, 31150759909, 34239030430, 37627251013, 39349382511, 43236504699, 29103633349,
    31995383018, 35168949296, 38651010381, 36779047638, 40421174322, 44416482893, 46453122056, 43427527391,
    47723610886, 54845280920, 23431822096, 25768516397, 28334099330, 31150437380, 34241395641, 37633000807,
    29630304621, 32575902160, 35808819043, 39356293792, 37449098409, 41159815875, 45230731450, 47306078603,
    34993178184, 38468548084, 42282504363, 46467038620, 44223049230, 48600806938, 55858855701, 52229190459,
    57395064266, 42086299656, 46265458469, 50851723715, 53192709666, 58457985530, 62842018942, 75651851094,
    28542069538, 31388261319, 34513430034, 37944248457, 41709817704, 36096246220, 39685309460, 43624725698,
    47947703238, 45629260772, 50152303830, 57653096192, 42641078926, 46877990340, 51528074264, 53901705101,
    59241055474, 63687058244, 51309122073, 56408536276, 62005281762, 64872481011, 76680519722, 62599374137,
    68829549544, 79186051416, 35123514854, 38629126606, 42479070242, 46706347252, 51346950025, 44434373786,
    48857984050, 53714383444, 56193652949, 61772501235, 52515664746, 57742198804, 63479646756, 66419139956,
    78528840715, 63237492055, 69535848205, 80006982034, 77234428922, 84942465285, 95430023621, 43590124827,
    47949790846, 52739326303, 58000100116, 55179530344, 60686905573, 66735236175, 69834680680, 65261670809,
    71776475329, 82611662214, 78668479104, 86532411964, 96220809005, 119119678474, 54501336486, 59971680964,
    65984609074, 72592627515, 69059345747, 75980844482, 87500622869, 81761031222, 89961706793, 98699569602,
    120954662510, 68616378875, 75540715515, 83157558829, 87069202819, 95849396374, 103227894462,
    124852835728, 86976667640, 95821305034, 105560122026, 110586968742, 131354758649, 111032245873,
    122441077132, 141550369550, 142839915345, 157718061190, 185381007093, 243081665562] = true := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem rows16 : certifies 16 1000000000000 [9897205011, 10887206938, 11974334454, 13167862691, 14477917210,
    15915546507, 17492799696, 19222809502, 21119880627, 12519316330, 13766945112, 15136361126, 16639109382,
    18287779912, 20096094209, 22078997187, 15824846428, 17395691069, 19119045994, 21009248639, 23081913587,
    25354033804, 19988279303, 21964122984, 24130665482, 26505660315, 25227386901, 27709981941, 30430606134,
    31813384194, 14779451281, 16249644711, 17863014381, 19633085846, 21574600456, 23703613851, 26037600136,
    18675615284, 20525956174, 22555492364, 24781001127, 27220740084, 23581266814, 25907707658, 28458064258,
    31253076415, 29752108571, 32673898401, 37506248509, 22037446181, 24216813641, 26606704670, 29226741181,
    32098256339, 27817329054, 30556339128, 33558215672, 35085275255, 38523612455, 32811758894, 36036275401,
    39569306070, 41371624335, 48781975113, 17757891082, 19521779427, 21457140917, 23580130387, 25908345091,
    28460938619, 22433836048, 24653258966, 27087214405, 29755719111, 32680538127, 28320186004, 31109958407,
    34167667736, 35723209352, 39225871520, 26471308149, 29085497977, 31951740257, 35093434684, 33407299484,
    36691995975, 40291222626, 42127446257, 39406404716, 43273649692, 49677982092, 31799638005, 34936100482,
    38374420830, 42142491231, 40125358947, 44065431969, 50591120606, 47334369793, 51973745744, 56870573382,
    21611820954, 23756445620, 26109351463, 28690127610, 31520100773, 34622467996, 27299320402, 29997655703,
    32956542120, 36200226092, 34459198173, 37850775737, 41567663214, 43464089318, 32214827169, 35393794013,
    38878960087, 42698655920, 40653766602, 44647978153, 51263944632, 47961938408, 52665777787, 38707674181,
    42523444686, 46706111397, 48842764013, 53636191225, 57630995214, 69271285188, 47135314742, 51780875264,
    56872732722, 59483013770, 70207290247, 26564220756, 29199475150, 32090670032, 35261864483, 38739236837,
    33556367713, 36872633846, 40509119691, 44495570346, 42361091450, 46530184295, 53437858472, 39606937441,
    43515570040, 47800706088, 49989754517, 54901845473, 58995852709, 47608661397, 52303615167, 57450050273,
    60088344732, 70929223550, 58010979747, 63732898858, 73232566665, 71461840411, 78519511425, 32916668151,
    36183852183, 39768767730, 43701305558, 48013967253, 41591035608, 45704561999, 50215795351, 52520591204,
    57694542471, 49109450525, 53961068461, 59280622498, 62007833098, 73218781690, 59068048958, 64901702167,
    74588828139, 72040466175, 79160211487, 88857395982, 110674788910, 41072494691, 45155755585, 49637246478,
    54554507037, 51922256914, 57067674156, 62711918116, 65606144817, 61345759931, 67420399839, 77512020564,
    73853107416, 81167486752, 90187273184, 111429088469, 51571965488, 56714232980, 62360360054, 68557984101,
    65249436307, 71737681707, 82524111113, 77160303713, 84830426602, 93009445080, 113773248319, 65144338818,
    71670121589, 78839632896, 82523508162, 90771980101, 97707826134, 117976357913, 82785462816, 91134177443,
    100313766353, 105053731680, 124588098697, 105875513322, 116651146417, 134670648619, 136361507440,
    150407757748, 177046363891, 232054631428] = true := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem rows17 : certifies 17 1000000000000 [7516857532, 8267712154, 9092025583, 9996774259, 10989567526,
    12078700568, 13273211004, 14582939237, 16018592624, 9505138990, 10450734083, 11488315166, 12626544075,
    13874857056, 15243527516, 16743732678, 18387624125, 12009702046, 13199247785, 14503796367, 15934073506,
    17501747147, 19219500650, 15161277140, 16655947923, 18294140908, 20089094729, 22055185924, 19122489524,
    20998135757, 23052528088, 24095123502, 26445490542, 11217691866, 12331240261, 13552788463, 14892459742,
    16361274756, 17971222695, 19735336475, 14167627766, 15567685311, 17102656558, 18785057996, 20628493833,
    22647737874, 17877704386, 19635841537, 21562191238, 23672172542, 22538292145, 24743120946, 27157209554,
    28385264732, 16710059994, 18357494154, 20163144183, 22141604603, 24308722257, 21076703285, 23144229169,
    25408819796, 27888412954, 26558933795, 29149992722, 33432264610, 24843453974, 27274204964, 29935708456,
    31290768039, 34334827563, 36858726229, 13472558857, 14807329492, 16271210701, 17876254015, 19635570095,
    21563410566, 23675253896, 17009324328, 18686745364, 20525338115, 22539980958, 24746830295, 21455569614,
    23560957569, 25867126349, 28392366801, 27038391758, 29677225186, 34038766153, 20058854005, 22032362854,
    24194835268, 26563606274, 29157477424, 25291349736, 27766842515, 30477474246, 31857613436, 34958126277,
    29807757312, 32717706037, 35902875383, 37529067404, 44202450336, 24077058206, 26441107904, 29030823623,
    31866779487, 30347191914, 33311058524, 36555431506, 38211967590, 35763117816, 39246665032, 45010425122,
    42908911082, 47079105366, 16386757642, 18007614766, 19784918042, 21733218620, 23868335343, 26207449611,
    20682773842, 22719039109, 24950492509, 27395071688, 30072235551, 26081985712, 28636840281, 31434675105,
    32859283447, 36060103361, 24389212686, 26784828410, 29409267078, 32283411610, 30743273603, 33747139560,
    37035498630, 38714516224, 36232309607, 39763275233, 45605941669, 29275679739, 32145724905, 35289060081,
    38730448862, 36891175238, 40488115386, 46440532805, 43475502781, 47703075956, 52170204697, 35602322094,
    39087785392, 42904305351, 44855458207, 49222109493, 52864612663, 63450989715, 20125634266, 22113984619,
    24293972289, 26683372313, 29301494255, 32169292345, 25397553976, 27895079873, 30631614113, 33629034637,
    32022605382, 35155595611, 38585938808, 40337587781, 29949734285, 32888356359, 36107190320, 39631683540,
    37747767171, 41431807224, 47529257240, 44491602608, 48822642592, 35955872416, 39477580298, 43334043321,
    45305606340, 49718417230, 53399466585, 64099429523, 43740183256, 48019436099, 52704389614, 55107737704,
    64961045097, 53766607539, 59024840484, 67744671364, 24911471923, 27371227403, 30067920665, 33023488085,
    36261740735, 31436240137, 34526033408, 37911291076, 41618965409, 39636738037, 43512776955, 49930041360,
    37076458906, 40713051408, 44696124680, 46732419817, 51291555883, 55094895059, 44526033123, 48886605330,
    53661282107, 56110668555, 66155164660, 54194409290, 59497404065, 68292178024, 66669647858, 73193326166,
    82760096691, 31039194960, 34104576222, 37465395368, 41148981121, 45184968819, 39175154085, 43026895731,
    47247079842, 49404761289, 54237956988, 46218347618, 50754114935, 55722106074, 58270765213, 68727473732,
    55533992789, 60977226614, 70006854440, 67645862342, 74273089112, 83309169722, 103567564106, 38899895343,
    42746060328, 46963619741, 51586927971, 49115645234, 53951505037, 59250651674, 61969640006, 57975860236,
    63674989262, 73133373320, 69715955884, 76563008393, 85014575941, 104854020002, 49014921873, 53872814910,
    59201432048, 65044333733, 61929795796, 68043816882, 78197926978, 73157638281, 80370832558, 88068777474,
    107553770565, 62085429001, 68262956325, 75042215823, 78527417039, 86313203163, 92864019722,
    111956839551, 79065471369, 86978258948, 95667213940, 100155584218, 118611501751, 101271932787,
    111488736206, 128548895449, 130553297721, 143863868180, 169553814121, 222132650463] = true := by decide +kernel

lemma MatchAt.large_weight {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u) :
    18 ≤ s.sum := by
  have hh := h.weight_six
  by_contra! hl
  generalize he : s.sum = d at hh hl
  interval_cases d
  · exact h.cert_exclude (by decide : 0 < 1000000000000) (he.symm ▸ rows6)
  · exact h.cert_exclude (by decide : 0 < 1000000000000) (he.symm ▸ rows7)
  · exact h.cert_exclude (by decide : 0 < 1000000000000) (he.symm ▸ rows8)
  · exact h.cert_exclude (by decide : 0 < 1000000000000) (he.symm ▸ rows9)
  · exact h.cert_exclude (by decide : 0 < 1000000000000) (he.symm ▸ rows10)
  · exact h.cert_exclude (by decide : 0 < 1000000000000) (he.symm ▸ rows11)
  · exact h.cert_exclude (by decide : 0 < 1000000000000) (he.symm ▸ rows12)
  · exact h.cert_exclude (by decide : 0 < 1000000000000) (he.symm ▸ rows13)
  · exact h.cert_exclude (by decide : 0 < 1000000000000) (he.symm ▸ rows14)
  · exact h.cert_exclude (by decide : 0 < 1000000000000) (he.symm ▸ rows15)
  · exact h.cert_exclude (by decide : 0 < 1000000000000) (he.symm ▸ rows16)
  · exact h.cert_exclude (by decide : 0 < 1000000000000) (he.symm ▸ rows17)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


def magnitude (s : Multiset ℕ) (a k : ℕ) : ℝ :=
  (ladder s k : ℝ) * ((a+k).choose k : ℝ)

lemma magnitude_nn (s : Multiset ℕ) (a k : ℕ) : 0 ≤ magnitude s a k := by
  unfold magnitude
  have h : 0 ≤ (ladder s k : ℝ) := by exact_mod_cast ladder_nn s k
  positivity

lemma choose_consec (a k : ℕ) :
    ((a+k).choose k : ℝ)*(a+k+1 : ℝ) = ((a+(k+1)).choose (k+1) : ℝ)*(k+1 : ℝ) := by
  have h := Nat.choose_mul_succ_eq (a+k) k
  exact_mod_cast h.trans (Nat.choose_succ_right_eq (a+k+1) k).symm

lemma magnitude_ratio (s : Multiset ℕ) (a : ℕ) {k : ℕ} (hk : k < s.sum)
    (hd : 5*s.sum^2 ≤ a+s.sum) :
    2 * magnitude s a k ≤ 2/5 * magnitude s a (k+1) := by
  have hn : 0 ≤ (ladder s (k+1) : ℝ) := by exact_mod_cast ladder_nn s (k+1)
  have hc : (5*(s.sum:ℝ))*(k+1:ℝ) ≤ (a+k+1:ℝ) := by
    have h : (5*s.sum)*(k+1) ≤ a+k+1 := by
      have h1 := Nat.mul_le_mul (show 1 ≤ 5*s.sum by omega)
        (Nat.le_refl (s.sum-(k+1)))
      rw [one_mul,Nat.mul_sub] at h1
      have h2 := Nat.mul_le_mul_left (5*s.sum) (show k+1 ≤ s.sum from hk)
      rw [sq] at hd
      rw [← mul_assoc] at hd
      omega
    exact_mod_cast h
  have he : 5*(s.sum:ℝ)*((a+k).choose k : ℝ) ≤ ((a+(k+1)).choose (k+1) : ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < (k+1 : ℝ) by positivity)
    rw [← choose_consec, mul_comm _ ((a+k).choose k : ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have hl : (ladder s k : ℝ) ≤ (s.sum : ℝ) * ladder s (k+1) := by
    rw [← Int.cast_natCast (R := ℝ) s.sum,← Int.cast_mul,Int.cast_le]
    exact ladder_ratio s k hk
  unfold magnitude
  linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ ((a+k).choose k : ℝ) by positivity),
    mul_le_mul_of_nonneg_left he hn]


lemma tower_prefix (s : Multiset ℕ) (a : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 2)
    (hd : 5*s.sum^2 ≤ a+s.sum) {k : ℕ} (hk : k ≤ s.sum) :
    ‖tower (ladder s) a k z‖ ≤ 5/3*magnitude s a k ∧
    magnitude s a k ≤ 3*‖tower (ladder s) a k z‖ := by
  induction k with
  | zero =>
    simp [tower,magnitude,ladder_zero]
    norm_num
  | succ k ih =>
    let w := (ladder s (k+1) : ℂ) * ((a+(k+1)).choose (k+1) : ℂ)
    have hw : ‖w‖ = magnitude s a (k+1) := by
      rw [show w = _ from rfl,norm_mul,ladder_norm,Complex.norm_natCast];rfl
    have he : tower (ladder s) a (k+1) z = tower (ladder s) a k z * z + w := by
      rw [tower,Finset.sum_range_succ,tower,Finset.sum_mul,Nat.sub_self,pow_zero,mul_one]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [show k+1-i=k-i+1 by omega,pow_succ,← mul_assoc]
    have ht : ‖tower (ladder s) a k z * z‖ ≤ 2/3*magnitude s a (k+1) := by
      rw [norm_mul]
      apply le_trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
      linarith [(ih (by omega)).1,magnitude_ratio s a hk hd]
    have hu := norm_add_le (tower (ladder s) a k z * z) w
    rw [← he,hw] at hu
    have hl := norm_sub_le (tower (ladder s) a (k+1) z) (tower (ladder s) a k z * z)
    rw [he,add_sub_cancel_left,hw,← he] at hl
    constructor <;> linarith

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


variable {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}

lemma MatchAt.mag_comp (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hl : t.sum ≤ s.sum)
    (hd : 5*s.sum^2 ≤ a+s.sum) :
    magnitude s a s.sum ≤ 5*magnitude t b t.sum := by
  have he : a+s.sum = b+t.sum := by simpa using h.hd
  obtain ⟨z,_,hz,h1,heq⟩ := h.equation hl
  have hs := (tower_prefix s a hz hd le_rfl).2
  rw [heq,norm_mul,norm_pow] at hs
  have ht := (tower_prefix t b hz
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)).trans (hd.trans he.le)) le_rfl).1
  have hw := mul_le_of_le_one_left (norm_nonneg (tower (ladder t) b t.sum z))
    (pow_le_one₀ (norm_nonneg _) h1 (n := s.sum-t.sum))
  linarith

lemma ladder_upper (s : Multiset ℕ) : (ladder s s.sum : ℝ) ≤ s.sum.factorial := by
  have he := top_count s
  rw [gen_at_one] at he
  have hh : 1 ≤ (denominator s : ℤ) := by
    have hn : (denominator s : ℤ) ≠ 0 := right_ne_zero_of_mul
      (he ▸ (show (s.sum.factorial : ℤ) ≠ 0 by positivity))
    have : 0 ≤ (denominator s : ℤ) := by positivity
    omega
  have hx := le_mul_of_one_le_right (ladder_nn s s.sum) hh
  rw [ladder,he] at hx
  exact_mod_cast hx

lemma MatchAt.long_drop (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hl : t.sum < s.sum)
    (hd : 5*s.sum^2 ≤ a+s.sum) :
    a+s.sum ≤ t.sum+5*(t.sum+1).factorial := by
  let d := a+s.sum
  have he : b+t.sum=d := by simpa [d] using h.hd.symm
  have hm := h.mag_comp hl.le hd
  rw [magnitude,magnitude,he] at hm
  have hc : d.choose (t.sum+1) ≤ d.choose s.sum :=
    small_choose hl (by dsimp [d]; nlinarith)
  have hle : (d.choose (t.sum+1) : ℝ) ≤
      5*((t.sum.factorial : ℝ)*d.choose t.sum) :=
    (Nat.cast_le.mpr hc).trans
      ((le_mul_of_one_le_left (by positivity) (ladder_big s)).trans (hm.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ladder_upper t)
          (by positivity)) (by positivity))))
  have hi : d.choose (t.sum+1) ≤ 5*(t.sum.factorial*d.choose t.sum) := by exact_mod_cast hle
  have hn := Nat.mul_le_mul_right (t.sum+1) hi
  rw [Nat.choose_succ_right_eq] at hn
  have hq : d-t.sum ≤ 5*(t.sum+1).factorial := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (by dsimp [d];omega : t.sum ≤ d))
    rw [Nat.factorial_succ]
    exact hn.trans (le_of_eq (by ring))
  unfold d at hq
  omega

lemma MatchAt.three_high (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hs : s.sum=3)
    (ht : 4 ≤ t.sum) (ht' : t.sum ≤ 7) : a+3 < 245 := by
  by_contra! hg
  have he : a+3 = b+t.sum := by simpa [hs] using h.hd
  have hl := h.flip.long_drop (by omega) (by nlinarith)
  rw [hs] at hl
  norm_num [Nat.factorial] at hl
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


variable {s t : Multiset ℕ} {a b j : ℕ} {u : ℝ}

lemma loss_card (hs : ∀ e ∈ s, 1 ≤ e) : loss s + s.card = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [loss]
  | cons x xs ih =>
    have hx := hs x (Multiset.mem_cons_self _ _)
    have hh := ih (fun e he => hs e (Multiset.mem_cons_of_mem he))
    rw [show loss (x ::ₘ xs) = x-1 + loss xs by simp [loss],
      Multiset.card_cons,Multiset.sum_cons]
    omega

lemma MatchAt.equal_three (h : MatchAt (a ::ₘ s) (a ::ₘ t) u)
    (hs : s.sum = 3) (ht : t.sum = 3) : False := by
  have hl := loss_card (s := s) (fun i hi => h.hs i (Multiset.mem_cons_of_mem hi))
  have hr := loss_card (s := t) (fun i hi => h.ht i (Multiset.mem_cons_of_mem hi))
  have hh : MatchAt (s+{a}) (t+{a}) u := by rw [add_comm s,add_comm t]; exact h
  have h1 := shifted_loss hh
  have h2 := shifted_loss hh.flip
  have h3 := cost_square s
  have h4 := cost_square t
  have hn := h.no_pairs
  have hs1 := h.multi
  have ht1 := h.flip.multi
  rw [Multiset.card_cons,Multiset.card_cons] at hn
  rw [Multiset.card_cons] at hs1 ht1
  by_cases hst : s.card = 1 ∧ t.card = 1
  · exact hn (by omega) (by omega)
  have hx : loss s = 0 ∨ loss s = 1 ∨ loss t = 0 ∨ loss t = 1 := by omega
  rcases hx with hx | hx | hx | hx
  · rw [hx] at h3; norm_num at h3; omega
  · rw [hx] at h3; norm_num at h3; have : loss t = 0 := by omega
    rw [this] at h4; norm_num at h4; omega
  · rw [hx] at h4; norm_num at h4; omega
  · rw [hx] at h4; norm_num at h4; have : loss s = 0 := by omega
    rw [this] at h3; norm_num at h3; omega

lemma tail_two_lower (hs : ∀ e ∈ s, 1 ≤ e) (hc : 2 ≤ s.card) (hj : 1 ≤ j) :
    (1+((s.sum-1 : ℕ) : ℝ)/j)*(1+1/(j : ℝ)) ≤ growth s j := by
  obtain ⟨x,t,rfl,hx,ht⟩ := uncons_positive hs (by omega)
  rw [Multiset.card_cons] at hc
  have hy := sum_pos ht (by omega)
  rw [Multiset.sum_cons,growth_cons]
  exact (compact_two hx hy hj).trans
    (mul_le_mul_of_nonneg_left (growth_min _ _) (by positivity))

lemma MatchAt.three_range (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hs : s.sum = 3)
    (hb : ∀ i ∈ t, i ≤ b) : 4 ≤ t.sum ∧ t.sum ≤ 13 := by
  have he := h.hd
  rw [Multiset.sum_cons,Multiset.sum_cons] at he
  have hd := h.flip.deep (Multiset.mem_cons_self b t)
  rw [Multiset.sum_cons] at hd
  have hl := h.tail_weight hb
  have hh := growth_max s 1
  rw [hs] at hh
  norm_num at hh
  have hlt : t.sum < 14 := by exact_mod_cast (show (t.sum:ℝ) < 14 by linarith)
  by_contra! hn
  have het : t.sum = 3 := by omega
  obtain rfl : b=a := by omega
  exact h.equal_three hs het

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


variable {s t : Multiset ℕ} {a b j : ℕ} {u : ℝ}

lemma three_pair_order {x y z w : ℝ} (he : x+3=y+z) (hx : 9 ≤ x)
    (hy : 4 ≤ y) (hz : 5 ≤ z) (hw : 1 ≤ w) :
    (1+x/w)*(1+1/w)^3 ≤ (1+y/w)*((1+(z-1)/w)*(1+1/w)) := by
  rw [pow_succ,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hp : 4*(x-2) ≤ y*(z-1) := by
    nlinarith [mul_nonneg (show 0 ≤ y-4 by linarith) (show 0 ≤ z-5 by linarith)]
  field_simp
  linarith [mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ w),
    mul_nonneg (show 0 ≤ 2*x-9 by linarith) (show 0 ≤ w-1 by linarith),
    congrArg (fun r : ℝ => r*w^2) he]

lemma MatchAt.single_long_tail (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hs : s.sum=3)
    (hl : 5 ≤ t.sum) (hu : t.sum ≤ 13) : t = {t.sum} := by
  have he := h.hd
  rw [Multiset.sum_cons,Multiset.sum_cons,hs] at he
  have hd := h.large_weight
  rw [Multiset.sum_cons,hs] at hd
  have hc := h.flip.multi
  rw [Multiset.card_cons] at hc
  by_cases ht : t.card = 1
  · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp ht
    simp
  obtain ⟨j,hj,hgt⟩ := h.growth_cross
  rw [growth_cons,growth_cons] at hgt
  have hr := growth_max s j
  rw [hs] at hr
  have hm := tail_two_lower (s := t) (fun i hi => h.ht _ (Multiset.mem_cons_of_mem hi))
    (by omega) hj
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hm
  exfalso
  apply hgt.not_ge
  apply (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 1+(a:ℝ)/j)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by positivity))
  exact three_pair_order (by exact_mod_cast he)
    (by exact_mod_cast (show 9 ≤ a by omega)) (by exact_mod_cast (show 4 ≤ b by omega))
    (by exact_mod_cast hl) (by exact_mod_cast hj)

lemma MatchAt.three_limit (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hs : s.sum=3)
    (hu : t.sum ≤ 13) (hd : 47 ≤ a+3) : t.sum ≤ 7 := by
  by_contra! hl
  have he := h.hd
  rw [Multiset.sum_cons,Multiset.sum_cons,hs] at he
  obtain ⟨j,hj,hgt⟩ := h.growth_cross
  have hr := growth_upper (a ::ₘ s) j hj
  rw [growth_cons a 1,Nat.cast_one,div_one,Multiset.sum_cons,hs,Nat.cast_add,
    Nat.cast_ofNat] at hr
  have hh := growth_max s 1
  rw [hs] at hh
  norm_num at hh
  have ht := growth_min t j
  rw [growth_cons b] at hgt
  have hlt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 1+(b:ℝ)/j by positivity)) (hgt.trans_le hr)
  have ha : (a:ℝ)+3=b+(t.sum:ℝ) := by exact_mod_cast he
  have hb : 8 ≤ (b:ℝ) := by exact_mod_cast (show 8 ≤ b by omega)
  have hc : 8 ≤ (t.sum:ℝ) := by exact_mod_cast hl
  have hd' : 47 ≤ (a:ℝ)+3 := by exact_mod_cast hd
  field_simp at hlt
  linarith [congrArg (fun x : ℝ => x*j) ha,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+(a:ℝ) by positivity),
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


def swiftChoose (n k : ℕ) := n.descFactorial k / k.factorial

lemma swiftChoose_correct (n k : ℕ) : swiftChoose n k = n.choose k := by
  rw [swiftChoose,Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_div_cancel_left _
    (Nat.factorial_pos _)]

def headList (a : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | i, x :: l => x * swiftChoose (a+i) i :: headList a (i+1) l

lemma head_length (a i : ℕ) (l : List ℕ) : (headList a i l).length = l.length := by
  induction l generalizing i <;> simp [headList, *]

lemma head_pick (a i k : ℕ) (l : List ℕ) :
    pickN (headList a i l) k = pickN l k * (a+(i+k)).choose (i+k) := by
  induction l generalizing i k with
  | nil => simp [headList,pickN]
  | cons x xs ih =>
    cases k with
    | zero => simp [headList,pickN,swiftChoose_correct]
    | succ k =>
      rw [headList,pickN,pickN,ih,show i+1+k=i+(k+1) by omega]

def shortCode (a : ℕ) (l : List ℕ) := headList a 0 (codeList l)

lemma short_pick (a : ℕ) (l : List ℕ) (i : ℕ) :
    (pickN (shortCode a l) i : ℝ) =
    (denominator l : ℝ) * ((ladder l i : ℝ) * ((a+i).choose i : ℝ)) := by
  rw [shortCode,head_pick,zero_add,Nat.cast_mul,← mul_assoc]
  congr 1
  exact_mod_cast code_correct l i

variable {s t : Multiset ℕ} {a : ℕ} {u : ℝ}

lemma MatchAt.head_raw (h : MatchAt (a ::ₘ s) t u) :
    u^2 * (∑ k ∈ Finset.range (s.sum+1),
      ((ladder s k : ℝ)*((a+k).choose k : ℝ)) * (u/(1-u))^k) = (1-u)^a := by
  have hn := sub_pos.mpr h.hv
  have he := radix_eval h.hs h.sn h.hu h.hv h.es
  rw [radix,head_formula,map_sub,map_pow,map_sub,map_one,aeval_X,map_mul,map_pow,aeval_X,
    map_sum,sub_eq_zero,Multiset.sum_cons] at he
  apply mul_right_cancel₀ (pow_ne_zero s.sum hn.ne')
  rw [← pow_add,he,mul_assoc,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hh := Finset.mem_range.mp hk
  simp only [map_mul,map_pow,map_sub,map_one,aeval_X,aeval_C,algebraMap_int_eq,
    Int.coe_castRingHom,Int.cast_natCast,div_pow]
  rw [show (1-u)^s.sum = (1-u)^k*(1-u)^(s.sum-k) by
    rw [← pow_add,Nat.add_sub_of_le (by omega)]]
  field_simp

def shortScore (a : ℕ) (c : List ℕ) (y : ℝ) := (1+y)^a * score c y

lemma MatchAt.head_score {l : List ℕ} (h : MatchAt (a ::ₘ l) t u) :
    shortScore a (shortCode a l) (u/(1-u)) = pickN (shortCode a l) 0 := by
  have hn := (sub_pos.mpr h.hv).ne'
  have h1 : 1+u/(1-u)=(1-u)⁻¹ := by field_simp;ring
  rw [shortScore,score,h1,show u/(1-u)/(1-u)⁻¹ = u by field_simp,
    realSum,short_pick,ladder_zero]
  have hl : (shortCode a l).length = (l : Multiset ℕ).sum+1 := by
    rw [shortCode,head_length,code_length]
  rw [hl]
  simp only [short_pick,mul_assoc,← Finset.mul_sum,Int.cast_one,Nat.choose_zero_right,
    Nat.cast_one,mul_one]
  have hf := h.head_raw
  simp only [mul_assoc] at hf
  rw [mul_left_comm (u^2),hf,inv_pow]
  field_simp

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


def lhsShort (a : ℕ) (l : List ℕ) (m n : ℕ) := (m+n)^a * lhsScore l m n
def rhsShort (a : ℕ) (l : List ℕ) (m n : ℕ) := m^a * rhsScore l m n

def bracketShort (a : ℕ) (l : List ℕ) (m n : ℕ) : Bool :=
  let c := shortCode a l
  decide (lhsShort a c m n < rhsShort a c m n) &&
  decide (rhsShort a c m (n+1) < lhsShort a c m (n+1))

lemma shortScore_mono (a : ℕ) (l : List ℕ) {y z : ℝ} (hy : 0 ≤ y) (h : y ≤ z) :
    shortScore a l y ≤ shortScore a l z := by
  have hz := hy.trans h
  apply mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right h 1) _)
    (score_mono l hy h) _ (by positivity)
  unfold score realSum; positivity

lemma lhsShort_real (a : ℕ) (l : List ℕ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (lhsShort a l m n : ℝ) = m^a * (((m:ℝ)+n)^2*m^l.length) * shortScore a l ((n:ℝ)/m) := by
  rw [lhsShort,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,lhs_real _ hm,shortScore,
    show 1+(n:ℝ)/m = ((m:ℝ)+n)/m by field_simp,div_pow]
  field_simp

lemma rhsShort_real (a : ℕ) (l : List ℕ) (m n : ℕ) :
    (rhsShort a l m n : ℝ) = m^a * (((m:ℝ)+n)^2*m^l.length) * pickN l 0 := by
  rw [rhsShort,Nat.cast_mul,Nat.cast_pow,rhs_real,← mul_assoc]

lemma MatchAt.short_bound {l : List ℕ} {t : Multiset ℕ} {u : ℝ} {a m n : ℕ}
    (h : MatchAt (a ::ₘ l) t u) (hm : 0 < m) (hc : bracketShort a l m n = true) :
    n < u/(1-u)*(m:ℝ) ∧ u/(1-u)*(m:ℝ) < (n:ℝ)+1 := by
  simp only [bracketShort,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hz : 0 ≤ u/(1-u) := div_nonneg h.hu.le (sub_pos.mpr h.hv).le
  have hp : 0 < (m:ℝ) := by positivity
  have hlo := Nat.cast_lt (α := ℝ) |>.mpr hc.1
  have hhi := Nat.cast_lt (α := ℝ) |>.mpr hc.2
  rw [lhsShort_real _ _ hm,rhsShort_real] at hlo hhi
  have hle := lt_of_mul_lt_mul_left hlo (by positivity)
  have hge := lt_of_mul_lt_mul_left hhi (by positivity)
  rw [← h.head_score] at hle hge
  rw [Nat.cast_add_one] at hge
  rw [← div_lt_iff₀ hp,← lt_div_iff₀ hp]
  constructor
  · exact lt_of_not_ge fun hh => hle.not_ge (shortScore_mono _ _ hz hh)
  · exact lt_of_not_ge fun hh => hge.not_ge (shortScore_mono _ _ (by positivity) hh)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


def shortRows (d m : ℕ) : List (List ℕ) → List ℕ → Bool
  | [], [] => true
  | l::ls, n::ns => bracketShort (d-l.sum) l m n && !(ns.contains n) && shortRows d m ls ns
  | _, _ => false

variable {d m n : ℕ} {l k : List ℕ} {ls : List (List ℕ)} {ns : List ℕ} {u : ℝ}

lemma short_find (h : shortRows d m ls ns = true) (hl : l ∈ ls) :
    ∃ n ∈ ns, bracketShort (d-l.sum) l m n = true := by
  induction ls generalizing ns with
  | nil => contradiction
  | cons head tail ih =>
    cases ns with
    | nil => simp [shortRows] at h
    | cons n ns =>
      simp only [shortRows,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hl with rfl | he
      · exact ⟨n,List.mem_cons_self,h.1.1⟩
      obtain ⟨i,hi,hg⟩ := ih h.2 he
      exact ⟨i,List.mem_cons_of_mem _ hi,hg⟩

lemma MatchAt.same_short (h : MatchAt ((d-l.sum) ::ₘ l) ((d-k.sum) ::ₘ k) u) {j : ℕ} (hm : 0 < m)
    (hi : bracketShort (d-l.sum) l m n = true) (hj : bracketShort (d-k.sum) k m j = true) : n=j := by
  obtain ⟨a,b⟩ := h.short_bound hm hi
  obtain ⟨c,d⟩ := h.flip.short_bound hm hj
  have hn : n < j+1 := by exact_mod_cast a.trans d
  have hj : j < n+1 := by exact_mod_cast c.trans b
  omega

lemma MatchAt.no_short (h : MatchAt ((d-l.sum) ::ₘ l) ((d-k.sum) ::ₘ k) u) (hm : 0 < m)
    (hc : shortRows d m ls ns = true) (hl : l ∈ ls) (hk : k ∈ ls) : False := by
  induction ls generalizing ns with
  | nil => contradiction
  | cons head tail ih =>
    cases ns with
    | nil => simp [shortRows] at hc
    | cons n ns =>
      simp only [shortRows,Bool.and_eq_true,Bool.not_eq_true'] at hc
      have hn : n ∉ ns := by simpa using hc.1.2
      rcases List.mem_cons.mp hl with he | he <;>
        rcases List.mem_cons.mp hk with hf | hf
      · exact h.ne (by rw [he,hf])
      · obtain ⟨i,hi,hg⟩ := short_find hc.2 hf
        exact hn ((h.same_short hm (he.symm ▸ hc.1.1) hg).symm ▸ hi)
      · obtain ⟨i,hi,hg⟩ := short_find hc.2 he
        exact hn ((h.same_short hm hg (hf.symm ▸ hc.1.1)) ▸ hi)
      · exact ih hc.2 he hf

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


def smallTails (d : ℕ) : List (List ℕ) :=
  partLists 3 3 3 ++ partLists 4 4 4 ++
    (List.range (min (if d < 47 then 9 else 3) (d/2-4))).map (fun i => [5+i])

def tailChecks : ℕ → ℕ → List (List ℕ) → Bool
  | _, _, [] => true
  | m, d, l::ls => shortRows d m (smallTails d) l && tailChecks m (d+1) ls

def ShortGood (d : ℕ) := ∃ m ns, 0 < m ∧ shortRows d m (smallTails d) ns = true

lemma tailChecks_good {m d k : ℕ} {ls : List (List ℕ)} (hm : 0 < m)
    (h : tailChecks m d ls = true) (hd : d ≤ k) (hk : k < d+ls.length) : ShortGood k := by
  induction ls generalizing d with
  | nil => simp at hk;omega
  | cons l ls ih =>
    rw [tailChecks,Bool.and_eq_true] at h
    rw [List.length_cons] at hk
    rcases hd.eq_or_lt with rfl|hd
    · exact ⟨m,l,hm,h.1⟩
    · exact ih h.2 hd (by omega)

variable {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}

lemma short_cover {d : ℕ} (hs : ∀ i ∈ s, 1 ≤ i)
    (hl : s.sum=3 ∨ s.sum=4) :
    ∃ l ∈ smallTails d, (l : Multiset ℕ)=s := by
  obtain ⟨l,he,hh⟩ := partLists_cover (le_refl s.sum)
    (fun i hi => Multiset.le_sum_of_mem hi) hs
  refine ⟨l,List.mem_append.mpr (.inl (List.mem_append.mpr ?_)),hh⟩
  rcases hl with hl|hl <;> rw [hl] at he
  · exact Or.inl he
  · exact Or.inr he

lemma MatchAt.cover_long (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hs : s.sum=3)
    (hb : ∀ i ∈ t, i ≤ b) :
    ∃ l ∈ smallTails (a+3), (l : Multiset ℕ)=t := by
  obtain ⟨hl,hu⟩ := h.three_range hs hb
  rcases hl.eq_or_lt with hh | hh
  · exact short_cover (fun i hi => h.ht _ (Multiset.mem_cons_of_mem hi)) (.inr hh.symm)
  have he := h.single_long_tail hs hh hu
  have hle : t.sum ≤ b := hb _ ((congrArg (fun v : Multiset ℕ => t.sum ∈ v) he).mpr (Multiset.mem_singleton_self _))
  have hd := h.hd
  rw [Multiset.sum_cons,Multiset.sum_cons,hs] at hd
  refine ⟨[t.sum],List.mem_append.mpr (.inr (List.mem_map.mpr
    ⟨t.sum-5,List.mem_range.mpr ?_,by rw [Nat.add_sub_of_le hh]⟩)),he.symm⟩
  split_ifs with hg
  · omega
  · have := h.three_limit hs hu (by omega)
    omega

lemma MatchAt.check_three (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hs : s.sum=3)
    (hb : ∀ i ∈ t, i ≤ b) (hc : ShortGood (a+3)) : False := by
  obtain ⟨m,ns,hm,hc⟩ := hc
  obtain ⟨l,hl,he⟩ := short_cover (d := a+3) (s := s)
    (fun i hi => h.hs _ (Multiset.mem_cons_of_mem hi)) (.inl hs)
  obtain ⟨k,hk,hf⟩ := h.cover_long hs hb
  have hd := h.hd
  rw [Multiset.sum_cons,Multiset.sum_cons,hs] at hd
  have hl' : l.sum=s.sum := by rw [← he];rfl
  have hk' : k.sum=t.sum := by rw [← hf];rfl
  have hh : MatchAt ((a+3-l.sum) ::ₘ l) ((a+3-k.sum) ::ₘ k) u := by
    rw [show a+3-l.sum=a by omega,show a+3-k.sum=b by omega,he,hf]
    exact h
  exact hh.no_short hm hc hl hk

end
end Granvik

namespace Granvik
noncomputable section
set_option maxHeartbeats 6000000 in
theorem batch18 : tailChecks 100000000 18 [
  [9713158, 10685106, 12305941, 7573634, 8326245, 9151696, 9578261, 11328647, 10663449, 10210428, 9915471, 9748607, 9694554],
  [9338361, 10265725, 11810357, 7273558, 7991600, 8778272, 9184959, 10850595, 10188799, 9728207, 9415731, 9221086, 9127520],
  [8997131, 9884271, 11360280, 7001374, 7688296, 8440111, 8828933, 10418576, 9762336, 9297857, 8973234, 8758254, 8635371, 8595369],
  [8684875, 9535515, 10949363, 6753113, 7411851, 8132138, 8504804, 10025868, 9376658, 8910958, 8578116, 8348226, 8203357, 8133263],
  [8397823, 9215175, 10572420, 6525548, 7158622, 7850238, 8208209, 9667033, 9025846, 8560870, 8222721, 7981938, 7820466, 7727448, 7697055],
  [8132855, 8919706, 10225167, 6316026, 6925619, 7591031, 7935572, 9337619, 8705105, 8242274, 7901001, 7652345, 7478294, 7367647, 7313842],
  [7887357, 8646147, 9904029, 6122344, 6710357, 7351714, 7683926, 9033943, 8410506, 7950861, 7608111, 7353878, 7170301, 7046007, 6973975, 6950370],
  [7659127, 8392003, 9606001, 5942653, 6510756, 7129943, 7450791, 8752929, 8138794, 7683093, 7340118, 7082075, 6891315, 6756417, 6670072, 6627921],
  [7446292, 8155153, 9328534, 5775392, 6325059, 6923738, 7234071, 8491988, 7887248, 7436039, 7093795, 6833308, 6637188, 6494038, 6396387, 6339527, 6320851],
  [7247248, 7933786, 9069450, 5619230, 6151771, 6731415, 7031989, 8248918, 7653574, 7207245, 6866462, 6604600, 6404547, 6254987, 6148369, 6079755, 6046155],
  [7060615, 7726340, 8826877, 5473025, 5989609, 6551533, 6843019, 8021841, 7435824, 6994643, 6655880, 6393478, 6190621, 6036106, 5922360, 5844303, 5798678],
  [6885195, 7531464, 8599197, 5335793, 5837467, 6382847, 6665849, 7809137, 7232329, 6796474, 6460155, 6197871, 5993108, 5834799, 5715389, 5629713, 5574335],
  [6719944, 7347981, 8385001, 5206678, 5694385, 6224281, 6499339, 7609406, 7041654, 6611232, 6277678, 6016033, 5810081, 5648910, 5525008, 5433170, 5369841],
  [6563949, 7174861, 8183058, 5084935, 5559527, 6074894, 6342498, 7421428, 6862554, 6437618, 6107071, 5846473, 5639911, 5476630, 5349185, 5252360, 5182523],
  [6416405, 7011197, 7992287, 4969908, 5432160, 5933864, 6194456, 7244137, 6693947, 6274508, 5947145, 5687919, 5481211, 5316432, 5186215, 5085357, 5010180],
  [6276602, 6856190, 7811733, 4861021, 5311635, 5800465, 6054449, 7076594, 6534883, 6120922, 5796869, 5539270, 5332792, 5167015, 5034659, 4930549, 4850984],
  [6143908, 6709130, 7640551, 4757763, 5197383, 5674057, 5921801, 6917972, 6384529, 5976002, 5655347, 5399573, 5193629, 5027264, 4893289, 4786569, 4703398],
  [6017761, 6569384, 7477989, 4659681, 5088894, 5554071, 5795911, 6767535, 6242147, 5838992, 5521789, 5267996, 5062834, 4896216, 4761053, 4652255, 4566126],
  [5897659, 6436389, 7323375, 4566369, 4985717, 5440000, 5676245, 6624630, 6107083, 5709225, 5395505, 5143811, 4939629, 4773036, 4637042, 4526610, 4438061],
  [5783151, 6309637, 7176107, 4477466, 4887446, 5331390, 5562324, 6488674, 5978755, 5586109, 5275882, 5026377, 4823335, 4656996, 4520468, 4408772, 4318253],
  [5673831, 6188673, 7035645, 4392646, 4793717, 5227835, 5453721, 6359142, 5856643, 5469116, 5162376, 4915125, 4713353, 4547457, 4410645, 4297995, 4205885],
  [5569333, 6073086, 6901501, 4311617, 4704203, 5128969, 5350048, 6235565, 5740280, 5357773, 5054503, 4809553, 4609154, 4443857, 4306967, 4193626, 4100243],
  [5469326, 5962505, 6773234, 4234113, 4618609, 5034461, 5250959, 6117518, 5629247, 5251659, 4951830, 4709212, 4510267, 4345697, 4208905, 4095094, 4000708],
  [5373508, 5856592, 6650446, 4159894, 4536666, 4944011, 5156136, 6004617, 5523165, 5150392, 4853968, 4613699, 4416273, 4252537, 4115988, 4001893, 3906735],
  [5281605, 5755040, 6532772, 4088743, 4458131, 4857349, 5065295, 5896513, 5421691, 5053629, 4760567, 4522656, 4326797, 4163981, 4027799, 3913579, 3817844],
  [5193369, 5657569, 6419883, 4020462, 4382783, 4774227, 4978175, 5792891, 5324514, 4961060, 4671313, 4435757, 4241503, 4079677, 3943965, 3829755, 3733610],
  [5108570, 5563925, 6311476, 3954868, 4310420, 4694419, 4894538, 5693461, 5231352, 4872400, 4585920, 4352710, 4160087, 3999309, 3864153, 3750068, 3653656],
  [5027000, 5473873, 6207274, 3891797, 4240857, 4617719, 4814166, 5597960, 5141948, 4787395, 4504127, 4273250, 4082275, 3922592, 3788065, 3674202, 3577646],
  [4948466, 5387198, 6107024, 3831096, 4173924, 4543939, 4736862, 5506147, 5056064, 4705811, 4425700, 4197136, 4007821, 3849269, 3715430, 3601872, 3505278],
  [4872792, 5303703, 6010494, 3772626, 4109465, 4472905, 4662443, 5417799, 4973487, 4627432, 4350423],
  [4799815, 5223206, 5917467, 3716258, 4047339, 4404456, 4590740, 5332715, 4894017, 4552063, 4278099],
  [4729385, 5145539, 5827748, 3661874, 3987412, 4338447, 4521599, 5250706, 4817473, 4479525, 4208548],
  [4661363, 5070546, 5741152, 3609364, 3929563, 4274741, 4454877, 5171598, 4743688, 4409652, 4141605],
  [4595620, 4998084, 5657511, 3558627, 3873679, 4213213, 4390442, 5095234, 4672505, 4342292, 4077117],
  [4532036, 4928020, 5576667, 3509569, 3819655, 4153747, 4328171, 5021463, 4603784, 4277303, 4014945],
  [4470502, 4860229, 5498475, 3462102, 3767395, 4096233, 4267951, 4950149, 4537390, 4214556, 3954959],
  [4410912, 4794597, 5422799, 3416147, 3716808, 4040573, 4209676, 4881165, 4473202, 4153930, 3897039],
  [4353172, 4731016, 5349514, 3371626, 3667810, 3986672, 4153248, 4814392, 4411104, 4095315, 3841075],
  [4297190, 4669386, 5278501, 3328471, 3620324, 3934444, 4098575, 4749720, 4350991, 4038604, 3786962],
  [4242884, 4609613, 5209651, 3286615, 3574275, 3883807, 4045573, 4687045, 4292765, 3983704, 3734607],
  [4190175, 4551610, 5142861, 3245996, 3529596, 3834686, 3994161, 4626271, 4236331, 3930522, 3683920],
  [4138989, 4495295, 5078035, 3206557, 3486222, 3787010, 3944264, 4567309, 4181606, 3878975, 3634818],
  [4089257, 4440591, 5015083, 3168245, 3444095, 3740711, 3895813, 4510074, 4128507, 3828986, 3587224],
  [4040915, 4387426, 4953921, 3131009, 3403157, 3695728, 3848743, 4454487, 4076960, 3780480, 3541066],
  [3993902, 4335733, 4894469, 3094801, 3363357, 3652002, 3802991, 4400474, 4026894, 3733389, 3496276],
  [3948160, 4285447, 4836653, 3059576, 3324643, 3609478, 3758500, 4347966, 3978241, 3687648, 3452790],
  [3903635, 4236509, 4780402, 3025294, 3286971, 3568105, 3715216, 4296897, 3930941, 3643197, 3410550],
  [3860278, 4188862, 4725651, 2991913, 3250296, 3527833, 3673087, 4247206, 3884935, 3599980, 3369500],
  [3818039, 4142453, 4672336, 2959397, 3214577, 3488617, 3632065, 4198835, 3840166, 3557942, 3329588],
  [3776874, 4097232, 4620400, 2927711, 3179774, 3450413, 3592104, 4151729, 3796584, 3517034, 3290763],
  [3736740, 4053151, 4569786, 2896821, 3145850, 3413180, 3553162, 4105836, 3754139, 3477207, 3252981],
  [3697596, 4010165, 4520443, 2866695, 3112771, 3376880, 3515197, 4061107, 3712784, 3438419, 3216197],
  [3659404, 3968231, 4472319, 2837305, 3080504, 3341476, 3478172, 4017497, 3672477, 3400625, 3180371],
  [3622127, 3927310, 4425369, 2808622, 3049017, 3306933, 3442050, 3974962, 3633175, 3363787, 3145462],
  [3585732, 3887362, 4379547, 2780618, 3018281, 3273219, 3406797, 3933460, 3594839, 3327867, 3111435],
  [3550186, 3848352, 4334811, 2753269, 2988268, 3240302, 3372379, 3892952, 3557433, 3292828, 3078255],
  [3515457, 3810245, 4291121, 2726551, 2958950, 3208153, 3338765, 3853401, 3520921, 3258638, 3045888],
  [3481516, 3773009, 4248439, 2700441, 2930303, 3176744, 3305928, 3814772, 3485269, 3225264, 3014305],
  [3448335, 3736612, 4206729, 2674916, 2902303, 3146048, 3273837, 3777031, 3450447, 3192675, 2983474],
  [3415888, 3701025, 4165956, 2649957, 2874926, 3116039, 3242467, 3740146, 3416423, 3160843, 2953368],
  [3384148, 3666219, 4126086, 2625543, 2848151, 3086694, 3211792, 3704087, 3383170, 3129740, 2923960],
  [3353092, 3632168, 4087090, 2601657, 2821957, 3057989, 3181788, 3668825, 3350660, 3099340, 2895226],
  [3322697, 3598845, 4048936, 2578279, 2796324, 3029903, 3152432, 3634332, 3318866, 3069619, 2867141],
  [3292940, 3566228, 4011597, 2555393, 2771234, 3002415, 3123703, 3600583, 3287765, 3040552, 2839681],
  [3263801, 3534291, 3975045, 2532982, 2746667, 2975504, 3095578, 3567552, 3257333, 3012117, 2812826],
  [3235258, 3503013, 3939254, 2511032, 2722608, 2949152, 3068039, 3535215, 3227547, 2984293, 2786554],
  [3207294, 3472373, 3904200, 2489527, 2699039, 2923341, 3041066, 3503549, 3198386, 2957059, 2760846],
  [3179890, 3442351, 3869859, 2468452, 2675946, 2898052, 3014641, 3472533, 3169829, 2930395, 2735683],
  [3153028, 3412926, 3836209, 2447795, 2653312, 2873270, 2988746, 3442146, 3141857, 2904283, 2711046],
  [3126691, 3384080, 3803227, 2427543, 2631123, 2848978, 2963365, 3412368, 3114451, 2878706, 2686919],
  [3100864, 3355795, 3770892, 2407682, 2609367, 2825162, 2938482, 3383180, 3087593, 2853645, 2663285],
  [3075530, 3328055, 3739186, 2388201, 2588028, 2801807, 2914081, 3354563, 3061266, 2829085, 2640128],
  [3050675, 3300842, 3708089, 2369089, 2567096, 2778898, 2890148, 3326501, 3035453, 2805009, 2617433],
  [3026285, 3274142, 3677582, 2350334, 2546557, 2756422, 2866669, 3298975, 3010139, 2781404, 2595186],
  [3002346, 3247938, 3647648, 2331926, 2526400, 2734367, 2843630, 3271971, 2985310, 2758254, 2573373],
  [2978845, 3222217, 3618271, 2313855, 2506615, 2712721, 2821018, 3245473, 2960949, 2735547, 2551981],
  [2955769, 3196964, 3589433, 2296112, 2487189, 2691470, 2798821, 3219466, 2937044, 2713267, 2530996],
  [2933107, 3172167, 3561121, 2278686, 2468113, 2670604, 2777027, 3193935, 2913581, 2691404, 2510407],
  [2910846, 3147812, 3533317, 2261569, 2449377, 2650112, 2755625, 3168868, 2890547, 2669945, 2490203],
  [2888976, 3123886, 3506010, 2244752, 2430972, 2629984, 2734603, 3144250, 2867930, 2648878, 2470371],
  [2867485, 3100379, 3479184, 2228227, 2412888, 2610209, 2713950, 3120070, 2845719, 2628192, 2450902],
  [2846364, 3077279, 3452826, 2211986, 2395116, 2590778, 2693658, 3096315, 2823901, 2607876, 2431784],
  [2825603, 3054574, 3426923, 2196022, 2377648, 2571680, 2673715, 3072973, 2802467, 2587920, 2413008],
  [2805191, 3032253, 3401464, 2180326, 2360476, 2552908, 2654113, 3050034, 2781404, 2568313, 2394565],
  [2785120, 3010308, 3376436, 2164892, 2343592, 2534453, 2634842, 3027486, 2760705, 2549047, 2376445],
  [2765381, 2988728, 3351828, 2149713, 2326989, 2516305, 2615893, 3005319, 2740357, 2530112, 2358638],
  [2745964, 2967503, 3327629, 2134782, 2310658, 2498458, 2597258, 2983523, 2720353, 2511500, 2341138],
  [2726862, 2946624, 3303828, 2120094, 2294593, 2480903, 2578929, 2962088, 2700683, 2493200, 2323935],
  [2708067, 2926082, 3280416, 2105640, 2278788, 2463633, 2560898, 2941005, 2681338, 2475206, 2307022],
  [2689572, 2905869, 3257381, 2091417, 2263235, 2446640, 2543158, 2920264, 2662310, 2457510, 2290391],
  [2671367, 2885977, 3234715, 2077417, 2247928, 2429917, 2525700, 2899858, 2643591, 2440103, 2274034],
  [2653447, 2866397, 3212408, 2063636, 2232861, 2413459, 2508519, 2879777, 2625173, 2422978, 2257945],
  [2635804, 2847123, 3190452, 2050069, 2218029, 2397258, 2491606, 2860014, 2607049, 2406128, 2242116],
  [2618432, 2828145, 3168838, 2036708, 2203425, 2381307, 2474956, 2840561, 2589211, 2389547, 2226542],
  [2601324, 2809458, 3147557, 2023551, 2189043, 2365601, 2458563, 2821409, 2571651, 2373226, 2211215],
  [2584474, 2791054, 3126602, 2010592, 2174880, 2350135, 2442419, 2802553, 2554364, 2357161, 2196130],
  [2567875, 2772927, 3105964, 1997826, 2160929, 2334901, 2426519, 2783984, 2537342, 2341345, 2181280],
  [2551523, 2755070, 3085637, 1985249, 2147185, 2319895, 2410857, 2765696, 2520580, 2325771, 2166660],
  [2535410, 2737477, 3065613, 1972856, 2133644, 2305112, 2395428, 2747681, 2504071, 2310435, 2152265],
  [2519532, 2720141, 3045884, 1960644, 2120300, 2290545, 2380226, 2729935, 2487808, 2295329, 2138088],
  [2503883, 2703057, 3026444, 1948607, 2107150, 2276191, 2365246, 2712450, 2471788, 2280450, 2124125],
  [2488458, 2686219, 3007287, 1936742, 2094189, 2262044, 2350482, 2695221, 2456002, 2265791, 2110370],
  [2473252, 2669621, 2988406, 1925046, 2081412, 2248100, 2335931, 2678241, 2440447, 2251347, 2096819],
  [2458260, 2653258, 2969794, 1913514, 2068816, 2234354, 2321586, 2661505, 2425117, 2237114, 2083468],
  [2443477, 2637126, 2951446, 1902143, 2056396, 2220801, 2307445, 2645008, 2410007, 2223087, 2070310],
  [2428899, 2621218, 2933356, 1890928, 2044149, 2207438, 2293501, 2628743, 2395112, 2209260, 2057343],
  [2414522, 2605530, 2915519, 1879868, 2032071, 2194260, 2279751, 2612707, 2380427, 2195631, 2044561],
  [2400340, 2590057, 2897928, 1868958, 2020158, 2181264, 2266190, 2596894, 2365948, 2182193, 2031961],
  [2386350, 2574794, 2880578, 1858196, 2008407, 2168444, 2252815, 2581299, 2351669, 2168943, 2019539],
  [2372548, 2559738, 2863465, 1847577, 1996814, 2155798, 2239621, 2565917, 2337587, 2155877, 2007290],
  [2358930, 2544883, 2846583, 1837100, 1985375, 2143322, 2226605, 2550745, 2323698, 2142991, 1995211],
  [2345491, 2530225, 2829927, 1826760, 1974088, 2131012, 2213762, 2535776, 2309997, 2130280, 1983298],
  [2332229, 2515761, 2813492, 1816556, 1962950, 2118864, 2201090, 2521008, 2296481, 2117742, 1971547],
  [2319139, 2501486, 2797275, 1806485, 1951957, 2106876, 2188584, 2506436, 2283144, 2105372, 1959956],
  [2306219, 2487397, 2781270, 1796543, 1941106, 2095045, 2176241, 2492056, 2269985, 2093168, 1948520],
  [2293464, 2473489, 2765473, 1786728, 1930395, 2083366, 2164058, 2477863, 2256998, 2081125, 1937237],
  [2280871, 2459759, 2749880, 1777038, 1919820, 2071836, 2152032, 2463855, 2244181, 2069240, 1926103],
  [2268437, 2446204, 2734487, 1767470, 1909380, 2060454, 2140159, 2450027, 2231530, 2057510, 1915115],
  [2256159, 2432820, 2719289, 1758021, 1899070, 2049215, 2128437, 2436376, 2219042, 2045931, 1904270],
  [2244034, 2419603, 2704284, 1748690, 1888889, 2038118, 2116862, 2422898, 2206713, 2034502, 1893566],
  [2232059, 2406550, 2689466, 1739474, 1878835, 2027158, 2105431, 2409589, 2194540, 2023218, 1882999],
  [2220230, 2393658, 2674833, 1730371, 1868904, 2016334, 2094142, 2396447, 2182520, 2012077, 1872566],
  [2208546, 2380925, 2660381, 1721378, 1859094, 2005643, 2082992, 2383469, 2170650, 2001076, 1862266],
  [2197003, 2368346, 2646106, 1712494, 1849403, 1995083, 2071978, 2370650, 2158928, 1990212, 1852095],
  [2185599, 2355919, 2632005, 1703716, 1839829, 1984650, 2061098, 2357988, 2147349, 1979483, 1842050],
  [2174330, 2343641, 2618075, 1695043, 1830369, 1974342, 2050348, 2345480, 2135913, 1968885, 1832130],
  [2163195, 2331510, 2604312, 1686472, 1821022, 1964158, 2039728, 2333123, 2124615, 1958417, 1822332],
  [2152192, 2319522, 2590713, 1678001, 1811785, 1954094, 2029233, 2320914, 2113453, 1948076, 1812654],
  [2141316, 2307675, 2577275, 1669630, 1802656, 1944149, 2018862, 2308850, 2102424, 1937860, 1803092],
  [2130567, 2295966, 2563996, 1661355, 1793633, 1934320, 2008613, 2296930, 2091527, 1927765, 1793646],
  [2119942, 2284394, 2550872, 1653175, 1784714, 1924605, 1998483, 2285149, 2080759, 1917791, 1784313],
  [2109439, 2272954, 2537900, 1645089, 1775898, 1915002, 1988470, 2273505, 2070116, 1907934, 1775090],
  [2099055, 2261645, 2525078, 1637094, 1767183, 1905510, 1978573, 2261996, 2059598, 1898193, 1765976],
  [2088788, 2250465, 2512403, 1629190, 1758566, 1896125, 1968788, 2250620, 2049202, 1888565, 1756969],
  [2078637, 2239411, 2499872, 1621374, 1750046, 1886846, 1959114, 2239374, 2038924, 1879048, 1748067],
  [2068599, 2228481, 2487483, 1613645, 1741621, 1877672, 1949549, 2228256, 2028765, 1869640, 1739268],
  [2058672, 2217673, 2475233, 1606001, 1733290, 1868600, 1940090, 2217263, 2018720, 1860340, 1730569],
  [2048854, 2206985, 2463120, 1598441, 1725050, 1859629, 1930737, 2206393, 2008789, 1851146, 1721970],
  [2039144, 2196414, 2451142, 1590964, 1716901, 1850757, 1921488, 2195645, 1998969, 1842054, 1713468],
  [2029540, 2185959, 2439295, 1583568, 1708841, 1841982, 1912340, 2185015, 1989258, 1833065, 1705062],
  [2020039, 2175617, 2427579, 1576251, 1700868, 1833302, 1903291, 2174503, 1979654, 1824176, 1696750],
  [2010640, 2165387, 2415990, 1569013, 1692981, 1824716, 1894341, 2164105, 1970156, 1815384, 1688530],
  [2001342, 2155267, 2404526, 1561852, 1685178, 1816222, 1885487, 2153821, 1960762, 1806689, 1680401],
  [1992142, 2145255, 2393186, 1554766, 1677458, 1807819, 1876727, 2143647, 1951470, 1798089, 1672361],
  [1983040, 2135349, 2381966, 1547755, 1669820, 1799506, 1868061, 2133583, 1942278, 1789583, 1664409],
  [1974032, 2125548, 2370867, 1540817, 1662261, 1791280, 1859487, 2123626, 1933184, 1781167, 1656543],
  [1965119, 2115849, 2359884, 1533951, 1654782, 1783140, 1851002, 2113774, 1924187, 1772842, 1648761],
  [1956297, 2106251, 2349016, 1527156, 1647380, 1775085, 1842607, 2104026, 1915285, 1764606, 1641063],
  [1947567, 2096752, 2338262, 1520431, 1640054, 1767114, 1834298, 2094380, 1906477, 1756457, 1633447],
  [1938926, 2087351, 2327620, 1513774, 1632804, 1759224, 1826075, 2084835, 1897762, 1748393, 1625911],
  [1930372, 2078046, 2317087, 1507184, 1625627, 1751416, 1817936, 2075389, 1889136, 1740414, 1618454],
  [1921905, 2068836, 2306662, 1500661, 1618523, 1743686, 1809881, 2066039, 1880600, 1732517, 1611076],
  [1913524, 2059719, 2296344, 1494204, 1611490, 1736035, 1801907, 2056786, 1872152, 1724702, 1603774],
  [1905226, 2050694, 2286130, 1487810, 1604528, 1728461, 1794013, 2047626, 1863790, 1716967, 1596547],
  [1897010, 2041758, 2276018, 1481480, 1597635, 1720963, 1786199, 2038559, 1855512, 1709311, 1589394],
  [1888876, 2032912, 2266009, 1475213, 1590811, 1713539, 1778462, 2029583, 1847319, 1701733, 1582314],
  [1880821, 2024153, 2256098, 1469006, 1584053, 1706189, 1770802, 2020697, 1839207, 1694231, 1575307],
  [1872845, 2015480, 2246286, 1462860, 1577361, 1698911, 1763218, 2011899, 1831176, 1686805, 1568369],
  [1864947, 2006891, 2236571, 1456774, 1570735, 1691704, 1755707, 2003188, 1823226, 1679452, 1561502],
  [1857125, 1998386, 2226950, 1450746, 1564172, 1684567, 1748270, 1994562, 1815353, 1672173, 1554702],
  [1849378, 1989963, 2217424, 1444775, 1557673, 1677499, 1740905, 1986021, 1807558, 1664965, 1547971],
  [1841705, 1981621, 2207989, 1438862, 1551236, 1670499, 1733611, 1977563, 1799839, 1657828, 1541305],
  [1834105, 1973359, 2198646, 1433004, 1544860, 1663566, 1726387, 1969186, 1792195, 1650760, 1534705],
  [1826577, 1965175, 2189392, 1427202, 1538544, 1656698, 1719231, 1960890, 1784624, 1643761, 1528169],
  [1819119, 1957069, 2180226, 1421454, 1532288, 1649896, 1712144, 1952673, 1777126, 1636829, 1521696],
  [1811731, 1949038, 2171146, 1415759, 1526090, 1643158, 1705123, 1944535, 1769700, 1629964, 1515286],
  [1804412, 1941083, 2162153, 1410117, 1519950, 1636482, 1698168, 1936473, 1762344, 1623164, 1508937],
  [1797160, 1933202, 2153243, 1404527, 1513867, 1629869, 1691277, 1928487, 1755058, 1616429, 1502649],
  [1789975, 1925393, 2144417, 1398988, 1507840, 1623317, 1684451, 1920575, 1747840, 1609757, 1496420],
  [1782856, 1917657, 2135673, 1393500, 1501868, 1616825, 1677687, 1912738, 1740689, 1603148, 1490250],
  [1775802, 1909991, 2127009, 1388061, 1495950, 1610393, 1670986, 1904972, 1733605, 1596600, 1484138],
  [1768811, 1902395, 2118424, 1382672, 1490086, 1604019, 1664345, 1897279, 1726586, 1590114, 1478083],
  [1761884, 1894868, 2109918, 1377331, 1484275, 1597703, 1657765, 1889655, 1719632, 1583687, 1472084],
  [1755018, 1887408, 2101490, 1372037, 1478515, 1591444, 1651245, 1882101, 1712741, 1577319, 1466140],
  [1748214, 1880015, 2093137, 1366791, 1472808, 1585241, 1644783, 1874616, 1705913, 1571009, 1460251],
  [1741470, 1872689, 2084859, 1361590, 1467151, 1579093, 1638378, 1867198, 1699147, 1564757, 1454416],
  [1734786, 1865427, 2076656, 1356436, 1461543, 1573000, 1632031, 1859846, 1692441, 1558561, 1448633],
  [1728160, 1858229, 2068525, 1351326, 1455985, 1566960, 1625740, 1852560, 1685796, 1552421, 1442903],
  [1721592, 1851095, 2060467, 1346261, 1450476, 1560974, 1619504, 1845339, 1679210, 1546336, 1437225],
  [1715081, 1844023, 2052479, 1341240, 1445015, 1555040, 1613322, 1838182, 1672682, 1540305, 1431597],
  [1708626, 1837012, 2044561, 1336262, 1439600, 1549157, 1607195, 1831087, 1666212, 1534327, 1426019],
  [1702227, 1830062, 2036713, 1331327, 1434233, 1543326, 1601121, 1824054, 1659799, 1528403, 1420491],
  [1695883, 1823172, 2028932, 1326433, 1428911, 1537544, 1595099, 1817083, 1653441, 1522530, 1415011],
  [1689593, 1816341, 2021219, 1321581, 1423635, 1531812, 1589128, 1810172, 1647139, 1516708, 1409580],
  [1683356, 1809568, 2013571, 1316771, 1418403, 1526129, 1583209, 1803320, 1640892, 1510937, 1404196],
  [1677171, 1802852, 2005990, 1312000, 1413216, 1520494, 1577340, 1796527, 1634698, 1505215, 1398858],
  [1671039, 1796193, 1998472, 1307270, 1408072, 1514907, 1571521, 1789792, 1628557, 1499543, 1393567],
  [1664958, 1789590, 1991019, 1302578, 1402971, 1509367, 1565750, 1783115, 1622468, 1493920, 1388321],
  [1658927, 1783043, 1983628, 1297926, 1397913, 1503873, 1560028, 1776493, 1616431, 1488344, 1383120],
  [1652946, 1776549, 1976299, 1293312, 1392896, 1498424, 1554354, 1769928, 1610445, 1482815, 1377963],
  [1647015, 1770110, 1969031, 1288736, 1387921, 1493021, 1548727, 1763417, 1604509, 1477333, 1372849],
  [1641132, 1763723, 1961824, 1284197, 1382987, 1487663, 1543146, 1756961, 1598623, 1471898, 1367779],
  [1635297, 1757389, 1954676, 1279695, 1378092, 1482348, 1537611, 1750558, 1592786, 1466507, 1362752],
  [1629509, 1751107, 1947587, 1275229, 1373238, 1477076, 1532121, 1744207, 1586997, 1461161, 1357766],
  [1623769, 1744875, 1940556, 1270799, 1368423, 1471848, 1526676, 1737909, 1581256, 1455860, 1352822],
  [1618074, 1738695, 1933582, 1266405, 1363646, 1466662, 1521275, 1731663, 1575561, 1450602, 1347919],
  [1612425, 1732563, 1926665, 1262046, 1358908, 1461517, 1515918, 1725467, 1569914, 1445387, 1343055],
  [1606821, 1726481, 1919804, 1257721, 1354208, 1456414, 1510604, 1719321, 1564312, 1440215, 1338232],
  [1601262, 1720448, 1912998, 1253431, 1349545, 1451351, 1505332, 1713225, 1558755, 1435084, 1333448],
  [1595746, 1714462, 1906246, 1249174, 1344919, 1446329, 1500102, 1707178, 1553243, 1429995, 1328703],
  [1590274, 1708524, 1899549, 1244950, 1340329, 1441346, 1494914, 1701179, 1547776, 1424947, 1323997],
  [1584844, 1702632, 1892904, 1240760, 1335775, 1436403, 1489766, 1695228, 1542352, 1419940, 1319328],
  [1579457, 1696787, 1886312, 1236602, 1331256, 1431498, 1484659, 1689324, 1536971, 1414972, 1314696],
  [1574112, 1690987, 1879771, 1232476, 1326773, 1426631, 1479592, 1683466, 1531632, 1410044, 1310101],
  [1568808, 1685232, 1873282, 1228382, 1322324, 1421802, 1474564, 1677654, 1526336, 1405155, 1305543],
  [1563545, 1679522, 1866843, 1224319, 1317910, 1417011, 1469575, 1671888, 1521081, 1400304, 1301021],
  [1558322, 1673855, 1860454, 1220287, 1313529, 1412256, 1464624, 1666166, 1515867, 1395491, 1296534],
  [1553138, 1668232, 1854115, 1216285, 1309181, 1407538, 1459712, 1660489, 1510693, 1390715, 1292083],
  [1547994, 1662652, 1847824, 1212314, 1304867, 1402856, 1454837, 1654856, 1505560, 1385977, 1287666],
  [1542889, 1657114, 1841582, 1208373, 1300585, 1398209, 1449999, 1649265, 1500466, 1381275, 1283283],
  [1537823, 1651618, 1835387, 1204461, 1296336, 1393597, 1445198, 1643718, 1495411, 1376610, 1278934],
  [1532794, 1646164, 1829238, 1200579, 1292118, 1389021, 1440433, 1638212, 1490394, 1371980, 1274619],
  [1527803, 1640750, 1823137, 1196725, 1287931, 1384478, 1435703, 1632748, 1485416, 1367385, 1270336],
  [1522849, 1635377, 1817081, 1192899, 1283776, 1379969, 1431009, 1627326, 1480475, 1362825, 1266086],
  [1517931, 1630044, 1811071, 1189102, 1279652, 1375494, 1426350, 1621944, 1475571, 1358300, 1261869],
  [1513050, 1624750, 1805105, 1185333, 1275557, 1371052, 1421726, 1616602, 1470705, 1353809, 1257683],
  [1508205, 1619495, 1799184, 1181591, 1271493, 1366643, 1417136, 1611301, 1465874, 1349351, 1253529],
  [1503395, 1614279, 1793307, 1177876, 1267459, 1362266, 1412579, 1606038, 1461080, 1344927, 1249406],
  [1498619, 1609101, 1787473, 1174188, 1263454, 1357921, 1408056, 1600814, 1456320, 1340535, 1245313],
  [1493879, 1603961, 1781681, 1170527, 1259478, 1353607, 1403566, 1595629, 1451597, 1336176, 1241251],
  [1489172, 1598858, 1775932, 1166892, 1255530, 1349325, 1399108, 1590482, 1446907, 1331849, 1237220],
  [1484500, 1593791, 1770225, 1163283, 1251611, 1345074, 1394683, 1585372, 1442252, 1327554, 1233217],
  [1479861, 1588761, 1764559, 1159700, 1247720, 1340853, 1390289, 1580299, 1437631, 1323290, 1229244],
  [1475254, 1583768, 1758934, 1156142, 1243856, 1336662, 1385927, 1575263, 1433043, 1319058, 1225300],
  [1470681, 1578809, 1753350, 1152609, 1240020, 1332502, 1381596, 1570263, 1428489, 1314856, 1221385],
  [1466140, 1573886, 1747805, 1149101, 1236211, 1328371, 1377296, 1565299, 1423967, 1310684, 1217498],
  [1461631, 1568998, 1742300, 1145618, 1232429, 1324269, 1373026, 1560370, 1419478, 1306542, 1213639]
  ] = true := by decide +kernel
end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
lemma short_all {d : ℕ} (hl : 18 ≤ d) (hu : d < 245) : ShortGood d := by
  exact tailChecks_good (by decide : 0 < 100000000) batch18 hl
    (by change d < 18+227; exact hu)

lemma MatchAt.three_done {a : ℕ} {s t : Multiset ℕ} {u : ℝ}
    (h : MatchAt (a ::ₘ s) t u) (hs : s.sum=3) : False := by
  obtain ⟨b,hb,hle⟩ := t.toFinset.exists_max_image id (by simpa using h.tn)
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_toFinset.mp hb)
  have hl : ∀ i ∈ t, i ≤ b :=
    fun i hi => hle _ (Multiset.mem_toFinset.mpr (Multiset.mem_cons_of_mem hi))
  have hd := h.large_weight
  rw [Multiset.sum_cons,hs] at hd
  apply h.check_three hs hl
  apply short_all hd
  by_contra! hu
  obtain ⟨ht,ht'⟩ := h.three_range hs hl
  exact hu.not_gt (h.three_high hs ht (h.three_limit hs ht' (by omega)))

lemma MatchAt.deep_four {a : ℕ} {s t : Multiset ℕ} {u : ℝ}
    (h : MatchAt s t u) (ha : a ∈ s) : a+4 ≤ s.sum := by
  have hd := h.deep ha
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.sum_cons] at hd ⊢
  by_contra! hu
  exact h.three_done (by omega)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


lemma ladder_last_step (s : Multiset ℕ) (a : ℕ) :
    ((a:ℤ)+1) * ladder ((a+1) ::ₘ s) ((a+1) ::ₘ s).sum =
    (((a ::ₘ s).sum : ℤ)+1) * ladder (a ::ₘ s) (a ::ₘ s).sum := by
  have hd : ((a+1) ::ₘ s).sum = (a ::ₘ s).sum+1 := by simp;omega
  rw [hd,ladder_step,ladder_end (a ::ₘ s) (by omega),mul_zero,zero_add,Nat.cast_add_one]

lemma binom_induct {a k d : ℕ} (ha : a ≤ d) (hk : k ≤ d) :
    ((a:ℤ)+1+((k+1:ℕ):ℤ)) * d.choose (k+1) + ((k+1:ℕ):ℤ)*d.choose k ≤
    ((d:ℤ)+1) * (d+1).choose (k+1) := by
  rw [Nat.choose_succ_succ,Nat.cast_add]
  have hx := congrArg (fun n : ℕ => (n:ℤ)) (Nat.choose_succ_right_eq d k)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hk] at hx ⊢
  have he : (a:ℤ) ≤ d := by exact_mod_cast ha
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℤ) (d.choose (k+1)))]

lemma ladder_binom (s : Multiset ℕ) (k : ℕ) :
    ladder s k ≤ (s.sum.choose k : ℤ) * ladder s s.sum := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [ladder_zero]
    | succ k => rw [ladder_end _ (by simp)];simp
  | cons a s ih =>
    induction a generalizing k with
    | zero =>
      have hh : counts (0 ::ₘ s) = counts s := by ext i; simp [counts_cons]
      simpa [ladder,hh] using ih k
    | succ a hi =>
      have hd : ((a+1) ::ₘ s).sum = (a ::ₘ s).sum+1 := by simp;omega
      have ha : a ≤ (a ::ₘ s).sum := by simp
      cases k with
      | zero =>
        rw [ladder_zero,Nat.choose_zero_right,Nat.cast_one,one_mul]
        exact_mod_cast ladder_big ((a+1) ::ₘ s)
      | succ k =>
        by_cases hk : k ≤ (a ::ₘ s).sum
        · apply le_of_mul_le_mul_left _ (show 0 < (a : ℤ)+1 by positivity)
          rw [mul_left_comm _ (_ : ℤ) (ladder _ _),ladder_last_step,ladder_step,hd]
          refine (add_le_add
            (mul_le_mul_of_nonneg_left (hi (k+1)) (by positivity))
            (mul_le_mul_of_nonneg_left (hi k) (by positivity))).trans ?_
          apply le_trans (b := ((((a:ℤ)+1+((k+1:ℕ):ℤ)) * (a ::ₘ s).sum.choose (k+1)
            + ((k+1:ℕ):ℤ)*(a ::ₘ s).sum.choose k) * ladder (a ::ₘ s) (a ::ₘ s).sum))
          · exact le_of_eq (by ring)
          apply (mul_le_mul_of_nonneg_right (binom_induct ha hk) (ladder_nn _ _)).trans
          exact le_of_eq (by ring)
        · rw [ladder_end _ (by omega),Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]


lemma denom_pos (s : Multiset ℕ) : 0 < (denominator s : ℤ) := by
  induction s using Multiset.induction_on with
  | empty => simp [denominator]
  | cons a s ih =>
    rw [show denominator (a ::ₘ s) = a.factorial * denominator s by simp [denominator],
      Nat.cast_mul]
    exact mul_pos (by positivity) ih

lemma ladder_cons_top (s : Multiset ℕ) (a : ℕ) :
    ladder (a ::ₘ s) (a ::ₘ s).sum = ((a+s.sum).choose s.sum : ℤ) * ladder s s.sum := by
  have h := top_count (a ::ₘ s)
  have h0 := top_count s
  rw [gen_at_one] at h h0
  apply mul_right_cancel₀ (denom_pos (a ::ₘ s)).ne'
  refine h.trans ?_
  have he := Nat.choose_mul_factorial_mul_factorial (by omega : s.sum ≤ a+s.sum)
  rw [Nat.add_sub_cancel] at he
  rw [Multiset.sum_cons,← he,Nat.cast_mul,Nat.cast_mul,
    show denominator (a ::ₘ s) = a.factorial * denominator s by simp [denominator],Nat.cast_mul,
    ← h0]
  unfold ladder
  ring

lemma ladder_card (s : Multiset ℕ) :
    (ladder s s.sum : ℝ) ≤ (s.card : ℝ)^s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [ladder_zero]
  | cons a s ih =>
    rw [ladder_cons_top,Int.cast_mul,Int.cast_natCast,Multiset.card_cons,Nat.cast_add_one,
      Multiset.sum_cons,add_pow]
    apply le_trans (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _))
    have h := Finset.single_le_sum (s := Finset.range (a+s.sum+1))
      (f := fun i => (s.card : ℝ)^i * 1^(a+s.sum-i) * (a+s.sum).choose i)
      (by intros;positivity) (show s.sum ∈ Finset.range (a+s.sum+1) by
        rw [Finset.mem_range];omega)
    simpa only [one_pow,mul_one,mul_comm ((a+s.sum).choose s.sum : ℝ)] using h

lemma head_tower_card (s : Multiset ℕ) (a : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖tower (ladder s) a s.sum z‖ ≤ 3^s.sum * (ladder (a ::ₘ s) (a ::ₘ s).sum : ℝ) := by
  rw [show (3:ℝ)=1+2 by norm_num,add_pow,Finset.sum_mul,ladder_cons_top,Int.cast_mul,
    Int.cast_natCast,tower]
  apply le_trans (norm_sum_le _ _)
  refine Finset.sum_le_sum (fun k hk => ?_)
  have hi := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hh : (a+k).choose k ≤ (a+s.sum).choose s.sum := by
    rw [← Nat.choose_symm_add (a := a) (b := k), ← Nat.choose_symm_add (a := a) (b := s.sum)]
    exact Nat.choose_le_choose _ (by omega)
  have hl : (ladder s k : ℝ) ≤ (s.sum.choose k : ℝ) * ladder s s.sum := by
    rw [← Int.cast_natCast (R := ℝ),← Int.cast_mul,Int.cast_le]
    exact ladder_binom s k
  have htop := ladder_big s
  rw [norm_mul,norm_mul,ladder_norm,Complex.norm_natCast,norm_pow,one_pow]
  have ht : 0 ≤ (ladder s s.sum : ℝ) := by linarith
  have hm := mul_le_mul hl (Nat.cast_le (α := ℝ) |>.mpr hh) (by positivity) (by positivity)
  have hp := mul_le_mul hm (pow_le_pow_left₀ (norm_nonneg _) hz (s.sum-k)) (by positivity) (by positivity)
  exact hp.trans (le_of_eq (by ring))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


lemma root_large_bound {s : Multiset ℕ} {a : ℕ} (ha : a ∈ s) (ha' : 3 ≤ a)
    {w : ℂ} (he : aeval w (radix s) = 0) :
    ‖w‖^(a-2) ≤ (6*(s.card : ℝ))^s.sum := by
  have hc : 1 ≤ (s.card : ℝ) := by
    exact_mod_cast (Multiset.card_pos.mpr (show s ≠ 0 by intro h; simp [h] at ha))
  have hle := Multiset.le_sum_of_mem ha
  rcases le_or_gt ‖w‖ 2 with hw|hw
  · exact (pow_le_pow_left₀ (norm_nonneg _) (hw.trans (by linarith : (2:ℝ) ≤ 6*s.card)) _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have hw0 := norm_pos_iff.mp (show 0 < ‖w‖ by linarith)
  have h2 : ‖w‖ ≤ 2 * ‖1-w‖ := by
    have hl := norm_sub_le (1:ℂ) (1-w)
    rw [sub_sub_cancel,norm_one] at hl
    linarith
  have hz : ‖(1-w)/w‖ ≤ 2 := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hw0)]
    have hl := norm_sub_le (1:ℂ) w
    rw [norm_one] at hl
    linarith
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ha
  have ht := (head_tower_card r a hz).trans (mul_le_mul
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
      (show r.sum ≤ (a ::ₘ r).sum by simp)) (ladder_card _)
    (by linarith [ladder_big (a ::ₘ r)]) (by positivity))
  rw [radix,map_sub,map_pow,map_sub,map_one,aeval_X,map_mul,map_pow,aeval_X,
    head_eval _ _ w hw0,sub_eq_zero] at he
  have hh := congrArg norm he
  rw [norm_pow,norm_mul,norm_mul,norm_pow,norm_pow] at hh
  have hh' := pow_le_pow_left₀ (norm_nonneg _) h2 (a ::ₘ r).sum
  rw [mul_pow,hh] at hh'
  apply le_of_mul_le_mul_left _ (show 0 < ‖w‖^2 * ‖w‖^r.sum from
    mul_pos (pow_pos (norm_pos_iff.mpr hw0) _) (pow_pos (norm_pos_iff.mpr hw0) _))
  rw [← pow_add,← pow_add,show 2+r.sum+(a-2)=(a ::ₘ r).sum by rw [Multiset.sum_cons];omega]
  apply hh'.trans
  rw [show (6:ℝ)=2*3 by norm_num, mul_pow,mul_pow]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ‖w‖^r.sum))
    (by positivity : 0 ≤ ‖w‖^2)) (by positivity : 0 ≤ (2:ℝ)^(a ::ₘ r).sum)).trans
  exact le_of_eq (by ring)

lemma monic_endpoint {P : ℂ[X]} {C₀ : ℝ} {n : ℕ} (hm : P.Monic) (hc : 0 ≤ C₀)
    (h : ∀ w : ℂ, P.eval w = 0 → ‖w‖^n ≤ C₀) :
    ‖P.eval 0‖^n ≤ C₀^P.natDegree := by
  have hs := IsAlgClosed.splits P
  rw [← coeff_zero_eq_eval_zero,hs.coeff_zero_eq_prod_roots_of_monic hm,norm_mul,norm_pow,
    norm_neg,norm_one,one_pow,one_mul,hs.natDegree_eq_card_roots]
  have hh : ∀ w ∈ P.roots, ‖w‖^n ≤ C₀ := fun w hw =>
    h w ((mem_roots hm.ne_zero).mp hw)
  generalize P.roots = l at hh ⊢
  induction l using Multiset.induction_on with
  | empty => simp
  | cons w l ih =>
    rw [Multiset.prod_cons,norm_mul,mul_pow,Multiset.card_cons,pow_succ']
    exact mul_le_mul (hh w (Multiset.mem_cons_self _ _))
      (ih (fun z hz => hh z (Multiset.mem_cons_of_mem hz))) (by positivity) hc


lemma MatchAt.outer_power {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u)
    {a : ℕ} (ha : a ∈ s) (ha' : 3 ≤ a) :
    (u⁻¹)^(a-2) ≤ (6*(s.card : ℝ))^(s.sum*((minpoly ℤ u).natDegree-1)) := by
  let q := minpoly ℤ u
  let P := q.map (Int.castRingHom ℂ)
  have hm : q.Monic := minpoly.monic h.integral
  have hm' : P.Monic := hm.map _
  have hP : P.eval (u : ℂ) = 0 := by
    have hv := congrArg (Complex.ofRealHom) (minpoly.aeval ℤ u)
    simp only [map_zero, aeval_def, ← eval_map, ← eval_map_apply, map_map] at hv
    exact hv
  have h0 : ‖P.eval 0‖ = 1 := by
    rw [← coeff_zero_eq_eval_zero,show P = q.map _ from rfl,coeff_map,coeff_zero_eq_eval_zero]
    rcases Int.isUnit_iff.mp (show IsUnit (q.eval 0) from factor_unit h.left_dvd) with he|he <;>
      simp [he]
  obtain ⟨R,hr⟩ := dvd_iff_isRoot.mpr (show P.IsRoot (u:ℂ) from hP)
  have hmR : R.Monic := (monic_X_sub_C _).of_mul_monic_left (by rwa [← hr])
  have hd : (minpoly ℤ u).natDegree-1 = R.natDegree := by
    change q.natDegree-1 = _
    rw [← hm.natDegree_map (Int.castRingHom ℂ),show q.map _ = P from rfl,hr,
      natDegree_mul (X_sub_C_ne_zero _) hmR.ne_zero,natDegree_X_sub_C]
    omega
  rw [hr,eval_mul,eval_sub,eval_X,eval_C,zero_sub,norm_mul,norm_neg,Complex.norm_real,
    Real.norm_of_nonneg h.hu.le] at h0
  have hu : u⁻¹ = ‖R.eval 0‖ := inv_eq_of_mul_eq_one_right h0
  rw [hu,hd,pow_mul]
  apply monic_endpoint hmR (by positivity)
  intro w hw
  apply root_large_bound ha ha'
  have he : aeval w (minpoly ℤ u) = 0 := by
    rw [aeval_def,← eval_map]
    change P.eval w = 0
    rw [hr,eval_mul,hw,mul_zero]
  obtain ⟨T,hT⟩ := h.left_dvd
  rw [hT,map_mul,he,zero_mul]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


lemma reverse_bernoulli {m k : ℕ} (hm : 0 < m) :
    (m:ℝ)^k * ((m:ℝ)+1) ≥ ((m:ℝ)+1)^k * ((m:ℝ)+1-k) := by
  have ht : (0:ℝ) < m := by exact_mod_cast hm
  have he := one_add_mul_le_pow (show (-2:ℝ) ≤ -1/((m:ℝ)+1) by
    rw [le_div_iff₀ (by positivity)];linarith) k
  rw [show 1+(-1:ℝ)/((m:ℝ)+1) = m/((m:ℝ)+1) by field_simp;ring,div_pow] at he
  field_simp at he
  linarith

lemma step_concave (n : ℕ) : (n+2)^n ≤ (n+1)^(n+1) := by
  have hh := reverse_bernoulli (m := n+1) (k := n) (by omega)
  rw [Nat.cast_add_one,show (n:ℝ)+1+1=(n:ℝ)+2 by ring,
    show (n:ℝ)+2-n=2 by ring] at hh
  have hv : ((n:ℝ)+2)^n ≤ ((n:ℝ)+1)^(n+1) := by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left (show (n:ℝ)+2 ≤ 2*(n+1) by linarith)
      (show 0 ≤ ((n:ℝ)+1)^n by positivity)]
  exact_mod_cast hv

lemma divisor_power {e a : ℕ} (he : 1 ≤ e) (ha : e ≤ a) :
    (a+1)^e ≤ (e+1)^a := by
  induction a, ha using Nat.le_induction with
  | base => exact le_rfl
  | succ a ha ih =>
    apply (Nat.pow_le_pow_iff_left (by omega : a ≠ 0)).mp
    rw [← pow_mul,← pow_mul,mul_comm e a,pow_mul,mul_comm (a+1) a]
    apply (Nat.pow_le_pow_left (step_concave a) e).trans
    rw [← pow_mul,mul_comm (a+1) e,pow_mul,pow_mul (e+1)]
    exact Nat.pow_le_pow_left ih _

lemma divisor_mass {s : Multiset ℕ} {a : ℕ} (hs : ∀ e ∈ s, 1 ≤ e)
    (ha : ∀ e ∈ s, e ≤ a) : (a+1)^s.sum ≤ sigPolyVal s 2 ^ a := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    have he := divisor_power (hs e (Multiset.mem_cons_self _ _)) (ha e (Multiset.mem_cons_self _ _))
    have hh := ih (fun i hi => hs _ (Multiset.mem_cons_of_mem hi))
      (fun i hi => ha _ (Multiset.mem_cons_of_mem hi))
    rw [Multiset.sum_cons,pow_add,show sigPolyVal (e ::ₘ s) 2 =
      (e+1)*sigPolyVal s 2 by simp [sigPolyVal,Nat.choose_succ_self_right],mul_pow]
    exact Nat.mul_le_mul he hh

lemma MatchAt.divisor_upper {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u) :
    (sigPolyVal s 2 : ℝ) ≤ 5*(u⁻¹)^3 := by
  have hu := h.hu
  have hv : u ≤ 4/5 := by
    by_contra! hh
    have he := HR_strictMono h.hs h.sn (by norm_num : (0:ℝ) ≤ 4/5) hh h.hv
    exact (HR_four_fifths_gt_one h.hs h.sn).not_ge (he.le.trans h.es.le)
  have hs := (summable_sigPolyVal_norm s hu.le h.hv).le_tsum 2 (fun j _ => by positivity)
  rw [tsum_sigPolyVal_of_HR_eq_one h.hs h.sn hu h.hv h.es,
    ← one_div,le_div_iff₀ (mul_pos hu (sub_pos.mpr h.hv))] at hs
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (show 0 ≤ (sigPolyVal s 2 : ℝ)*u^3 by positivity)
    (show 0 ≤ 4-5*u by linarith)]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


lemma mass_algebra {d a g n : ℕ} {r : ℝ} (ha : 3 ≤ a) (hd : a ≤ d)
    (hr : 1 ≤ r) (hh : ((a:ℝ)+1)^d ≤ (5*r^3)^a)
    (hb : r^(a-2) ≤ (6*(n:ℝ))^(d*(g-1))) :
    a+1 ≤ 5*(6*n)^(9*(g-1)) := by
  have h1 := pow_le_pow_left₀ (by positivity) hh (a-2)
  rw [mul_pow,← pow_mul (a := r),mul_pow,← pow_mul,← pow_mul,← pow_mul] at h1
  have h2 := pow_le_pow_left₀ (by positivity) hb (9*(a-2))
  rw [← pow_mul,← pow_mul] at h2
  have h3 : r^(3*a*(a-2)) ≤ (6*(n:ℝ))^(9*(g-1)*(d*(a-2))) := by
    rw [show 9*(g-1)*(d*(a-2)) = d*(g-1)*(9*(a-2)) by ring]
    exact (pow_le_pow_right₀ hr (by
      have h4 : 3*a ≤ 9*(a-2) := by omega
      rw [mul_comm (a-2) (9*(a-2))]
      exact Nat.mul_le_mul_right (a-2) h4)).trans h2
  have h5 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) (Nat.mul_le_mul_right (a-2) hd)
  have h6 := h1.trans (mul_le_mul h5 h3 (by positivity) (by positivity))
  rw [pow_mul (6*(n:ℝ)) (9*(g-1)),← mul_pow] at h6
  have hx : 0 < d*(a-2) := Nat.mul_pos (by omega) (by omega)
  apply (Nat.pow_le_pow_iff_left hx.ne').mp
  exact_mod_cast h6

variable {s t : Multiset ℕ} {u : ℝ} {a : ℕ}

lemma MatchAt.max_mass (h : MatchAt s t u) (ha : a ∈ s) (h3 : 3 ≤ a)
    (hm : ∀ e ∈ s, e ≤ a) :
    a+1 ≤ 5*(6*s.card)^(9*((minpoly ℤ u).natDegree-1)) := by
  have hu := h.hu
  apply mass_algebra h3 (Multiset.le_sum_of_mem ha) (one_le_inv₀ hu |>.mpr h.hv.le)
    _ (h.outer_power ha h3)
  exact le_trans (by exact_mod_cast divisor_mass h.hs hm)
    (pow_le_pow_left₀ (by positivity) h.divisor_upper _)

lemma sum_parts {s : Multiset ℕ} {a : ℕ} (hm : ∀ e ∈ s, e ≤ a) : s.sum ≤ s.card*a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.sum_cons,Multiset.card_cons,add_mul,one_mul,add_comm _ a]
    exact Nat.add_le_add (hm _ (Multiset.mem_cons_self _ _))
      (ih (fun i hi => hm _ (Multiset.mem_cons_of_mem hi)))

lemma MatchAt.mass_bound (h : MatchAt s t u) (hl : ∃ x ∈ s, 3 ≤ x) :
    s.sum ≤ (6*s.card)^(9*(minpoly ℤ u).natDegree) := by
  obtain ⟨a,ha,hle⟩ := s.toFinset.exists_max_image id (by simpa using h.sn)
  have hm : ∀ e ∈ s, e ≤ a := fun e he => hle e (Multiset.mem_toFinset.mpr he)
  obtain ⟨x,hx,h3⟩ := hl
  have hh := h.max_mass (Multiset.mem_toFinset.mp ha) (h3.trans (hm x hx)) hm
  have hcard := h.multi
  have hd := h.degree_bounds
  apply (sum_parts hm).trans
  apply (Nat.mul_le_mul_left s.card ((Nat.le_succ a).trans hh)).trans
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ (show s.card*5 ≤ 6*s.card by omega)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by omega)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


lemma power_double {m k : ℕ} (hm : 0 < m) (hk : 2*k ≤ m+1) :
    (m+1)^k ≤ 2*m^k := by
  have hh := reverse_bernoulli (m := m) (k := k) hm
  have he : 2*(k:ℝ) ≤ m+1 := by exact_mod_cast hk
  have ha : ((m:ℝ)+1)^k ≤ 2*(m:ℝ)^k := by
    apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)+1 by positivity)
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ ((m:ℝ)+1)^k by positivity)]
  exact_mod_cast ha

lemma log_mass_base {g G : ℕ} (hg : 0 < g) (hG : 0 < G) (he : g ≤ 2^G) :
    2 * (522*g*(512*g*G)^2)^(9*g) < 2^(512*g*G) := by
  have h1 : G ≤ 2^G := (Nat.lt_two_pow_self).le
  have hb : 522*g*(512*g*G)^2 ≤ 2^(28+5*G) := by
    apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul (show 522 ≤ 2^10 by decide) he)
      (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul (show 512 ≤ 2^9 by decide) he) h1) _))
    rw [← pow_add,← pow_add,← pow_add,← pow_mul,← pow_add]
    exact le_of_eq (by congr 1;ring)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))
  rw [← pow_mul,← pow_succ']
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr
  nlinarith [Nat.le_mul_of_pos_right g hG]

lemma log_mass_ind {g G L : ℕ} (hg : 0 < g) (hG : 0 < G)
    (he : g ≤ 2^G) (hl : 512*g*G ≤ L) :
    2 * (522*g*L^2)^(9*g) < 2^L := by
  induction L, hl using Nat.le_induction with
  | base => exact log_mass_base hg hG he
  | succ m hm ih =>
    have hh := Nat.le_mul_of_pos_right (512*g) hG
    have hp := power_double (m := m) (k := 2*(9*g)) (by omega) (by omega)
    rw [mul_pow,← pow_mul] at ih ⊢
    rw [pow_succ' (2:ℕ) m]
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)) ?_
    rw [mul_left_comm _ 2 (m^_),← mul_assoc 2 _ (m^_),mul_comm _ (m^_)] <;>
      nlinarith



lemma mass_log {g d n : ℕ} (hd : 0 < d) (hg : 0 < g)
    (hc : n ≤ 6 + 81*g*(Nat.log 2 d+1)^2) (hb : d ≤ (6*n)^(9*g)) :
    Nat.log 2 d + 1 < 512*g*(Nat.log 2 g+1) := by
  let L := Nat.log 2 d+1
  let G := Nat.log 2 g+1
  have hl : 0 < L := Nat.succ_pos _
  have hh : 0 < g*L^2 := by positivity
  have he : 6*n ≤ 522*g*L^2 := by
    change n ≤ 6 + 81*g*L^2 at hc
    rw [mul_assoc] at hc ⊢
    omega
  by_contra! hge
  have ht := log_mass_ind hg (Nat.succ_pos (Nat.log 2 g))
    (Nat.lt_pow_succ_log_self (by decide) _).le hge
  apply ht.not_ge
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ ((Nat.pow_log_le_self 2 hd.ne').trans
    (hb.trans (Nat.pow_le_pow_left he _)))

def degreeCap (g : ℕ) : ℕ := 2^(512*g*(Nat.log 2 g+1))

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.log_degree (h : MatchAt s t u) :
    Nat.log 2 s.sum + 1 <
      512*(minpoly ℤ u).natDegree*(Nat.log 2 (minpoly ℤ u).natDegree+1) := by
  have hd := h.degree_bounds
  have hu : 0 < (minpoly ℤ u).natDegree := by omega
  rcases h.large_part with hl|hl
  · exact mass_log (by omega) hu h.card_limit (h.mass_bound hl)
  · rw [h.hd]
    exact mass_log (by rw [← h.hd];omega) hu h.flip.card_limit (h.flip.mass_bound hl)

lemma MatchAt.degree_cap (h : MatchAt s t u) :
    s.sum < degreeCap (minpoly ℤ u).natDegree := by
  apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
  exact Nat.pow_le_pow_right (by decide) h.log_degree.le

lemma bounded_degree (g : ℕ) :
    ∃ N, ∀ (s t : Multiset ℕ) (u : ℝ), MatchAt s t u → (minpoly ℤ u).natDegree ≤ g →
      s.sum < N := by
  refine ⟨degreeCap g,fun s t u h hg => h.degree_cap.trans_le ?_⟩
  unfold degreeCap
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left _ hg)
    (Nat.add_le_add_right (Nat.log_mono_right hg) _))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


def Clean (p m : ℕ) (x : ℝ) := 0 < x ∧
  ∃ a b : ℕ, ¬ p ∣ a ∧ ¬ p ∣ b ∧ x^m * b = a

def ExpSum (p m : ℕ) (f : ℕ → ℝ) := ∃ (S : Finset ℝ) (c : ℝ → ℝ),
  (∀ x ∈ S, Clean p m x) ∧ ∀ n, f n = ∑ x ∈ S, c x * x^n

variable {p m : ℕ} [Fact p.Prime] {x y : ℝ} {f g : ℕ → ℝ}

lemma Clean.mul (h : Clean p m x) (k : Clean p m y) : Clean p m (x*y) := by
  obtain ⟨hx,a,b,ha,hb,he⟩ := h
  obtain ⟨hy,c,d,hc,hd,hf⟩ := k
  refine ⟨mul_pos hx hy,a*c,b*d,mt (Fact.out : p.Prime).dvd_mul.mp (not_or.mpr ⟨ha,hc⟩),
    mt (Fact.out : p.Prime).dvd_mul.mp (not_or.mpr ⟨hb,hd⟩),?_⟩
  rw [mul_pow,Nat.cast_mul,Nat.cast_mul,mul_mul_mul_comm,he,hf]

lemma ExpSum.single (h : Clean p m x) (a : ℝ) : ExpSum p m (fun n => a*x^n) :=
  ⟨{x},fun _ => a,by simpa,by simp⟩

lemma ExpSum.const (p m : ℕ) [Fact p.Prime] (a : ℝ) : ExpSum p m (fun _ => a) := by
  have h := (Fact.out : p.Prime).not_dvd_one
  simpa using ExpSum.single (m := m) (x := 1) ⟨one_pos,1,1,h,h,by simp⟩ a

lemma ExpSum.add (h : ExpSum p m f) (k : ExpSum p m g) :
    ExpSum p m (fun n => f n+g n) := by
  obtain ⟨S,c,hs,he⟩ := h
  obtain ⟨T,d,ht,hf⟩ := k
  refine ⟨S ∪ T,fun x => (if x ∈ S then c x else 0)+(if x ∈ T then d x else 0),?_,?_⟩
  · intro x hx
    exact (Finset.mem_union.mp hx).elim (hs x) (ht x)
  intro n
  simp only [he,hf,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,← Finset.sum_filter]
  congr 1
  · congr 1; ext; simp
  · congr 1; ext; simp

lemma ExpSum.sum {ι : Type} (S : Finset ι) {f : ι → ℕ → ℝ}
    (h : ∀ i ∈ S, ExpSum p m (f i)) :
    ExpSum p m (fun n => ∑ i ∈ S, f i n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ExpSum.const p m 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma ExpSum.mul (h : ExpSum p m f) (k : ExpSum p m g) :
    ExpSum p m (fun n => f n*g n) := by
  obtain ⟨S,c,hs,he⟩ := h
  obtain ⟨T,d,ht,hf⟩ := k
  simp only [he,hf,Finset.sum_mul,Finset.mul_sum]
  refine ExpSum.sum (p := p) (m := m) T (f := fun j n => ∑ i ∈ S, c i*i^n*(d j*j^n)) fun j hj => ?_
  refine ExpSum.sum (p := p) (m := m) S (f := fun i n => c i*i^n*(d j*j^n)) fun i hi => ?_
  simp only [mul_mul_mul_comm (c i) _ (d j),← mul_pow]
  exact ExpSum.single ((hs i hi).mul (ht j hj)) _

lemma ExpSum.sub (h : ExpSum p m f) (k : ExpSum p m g) :
    ExpSum p m (fun n => f n-g n) := by
  simpa [sub_eq_add_neg] using h.add ((ExpSum.const p m (-1)).mul k)

lemma ExpSum.pow (h : ExpSum p m f) (d : ℕ) :
    ExpSum p m (fun n => f n^d) := by
  induction d with
  | zero => simp only [pow_zero];exact ExpSum.const _ _ _
  | succ d ih => simp only [pow_succ];exact ih.mul h

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


variable {l : Filter ℕ} {p m : ℕ} {r a b x : ℝ} {f g : ℕ → ℝ}

def ScLim (l : Filter ℕ) (r : ℝ) (f : ℕ → ℝ) (a : ℝ) :=
  Tendsto (fun n => f n / r^n) l (𝓝 a)

lemma ScLim.add (h : ScLim l r f a) (k : ScLim l r g b) :
    ScLim l r (fun n => f n + g n) (a+b) := by
  unfold ScLim at *
  simpa only [add_div] using h.add k

lemma ScLim.sub (h : ScLim l r f a) (k : ScLim l r g b) :
    ScLim l r (fun n => f n - g n) (a-b) := by
  unfold ScLim at *
  simpa only [sub_div] using h.sub k

lemma ScLim.times (h : ScLim l r f a) (k : Tendsto g l (𝓝 b)) :
    ScLim l r (fun n => f n*g n) (a*b) := by
  unfold ScLim at *
  simpa only [div_mul_eq_mul_div] using h.mul k

lemma ScLim.product {s : ℝ} (h : ScLim l r f a) (k : ScLim l s g b) :
    ScLim l (r*s) (fun n => f n*g n) (a*b) := by
  unfold ScLim at *
  simpa only [mul_pow,div_mul_div_comm] using h.mul k

lemma ScLim.weaken (h : ScLim l r f a) (hl : l ≤ atTop) (hr : 0 < r) (hb : r < b) :
    ScLim l b f 0 := by
  have hp : 0 < b := hr.trans hb
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le hp.le)
    ((div_lt_one hp).mpr hb)).mono_left hl
  unfold ScLim at *
  have he := h.mul hh
  rw [mul_zero] at he
  refine he.congr' (Eventually.of_forall fun i => ?_)
  rw [div_pow]
  field_simp

lemma ScLim.zero_mono (h : ScLim l r f 0) (hl : l ≤ atTop) (hr : 0 < r) (hb : r ≤ b) :
    ScLim l b f 0 := by
  rcases hb.eq_or_lt with rfl|hh
  · exact h
  exact h.weaken hl hr hh

lemma ScLim.small [l.NeBot] (hl : l ≤ atTop) (h : ScLim l r f a)
    (hr : 0 < r) (he : ExpSum p m f) (hx : ¬ Clean p m r) : a = 0 := by
  obtain ⟨S,c,hs,hf⟩ := he
  have line {y : ℝ} (hy : 0 < y) (hm : ∀ i ∈ S, c i ≠ 0 → i ≤ y) :
      ScLim l y f (if y ∈ S then c y else 0) := by
    have hu : Tendsto (fun n : ℕ => ∑ i ∈ S, c i*i^n/y^n) l
        (𝓝 (∑ i ∈ S, if y=i then c i else 0)) := by
      refine tendsto_finsetSum S (f := fun i n => c i*i^n/y^n) fun i hi => ?_
      by_cases hz : c i = 0
      · simp [hz]
      by_cases he : y=i
      · subst i
        simp only [if_true,mul_div_assoc,div_self (pow_ne_zero _ hy.ne'),mul_one]
        exact tendsto_const_nhds
      have hi' := lt_of_le_of_ne (hm i hi hz) (Ne.symm he)
      have hd := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (hs i hi).1.le hy.le) ((div_lt_one hy).mpr hi')).mono_left hl
      simpa only [if_neg he,div_pow,mul_zero,mul_div_assoc] using
        (tendsto_const_nhds (x := c i)).mul hd
    rw [Finset.sum_ite_eq] at hu
    simpa only [ScLim,hf,Finset.sum_div] using hu
  by_cases ht : ∀ i ∈ S, c i ≠ 0 → i ≤ r
  · have hi : r ∉ S := fun hi => hx (hs _ hi)
    have hh := line hr ht
    rw [if_neg hi] at hh
    exact tendsto_nhds_unique h hh
  push Not at ht
  obtain ⟨i,hi,hc,hgt⟩ := ht
  let T := S.filter (fun j => c j ≠ 0)
  obtain ⟨y,hy,hmax⟩ := T.exists_max_image id ⟨i,Finset.mem_filter.mpr ⟨hi,hc⟩⟩
  obtain ⟨hys,hc'⟩ := Finset.mem_filter.mp hy
  have hh : r < y := hgt.trans_le (hmax i (Finset.mem_filter.mpr ⟨hi,hc⟩))
  have hk := line (hr.trans hh) (fun j hj hj' => hmax _ (Finset.mem_filter.mpr ⟨hj,hj'⟩))
  rw [if_pos hys] at hk
  exact (hc' (tendsto_nhds_unique hk (h.weaken hl hr hh))).elim

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


structure Fast (l : Filter ℕ) (r : ℝ) (f : ℕ → ℝ) (a : ℝ) : Prop where
  lim : Tendsto f l (𝓝 a)
  err : ScLim l r (fun n => f n-a) 0

variable {l : Filter ℕ} {r a b x : ℝ} {f g : ℕ → ℝ}

lemma ScLim.congr (h : ScLim l r f a) (he : ∀ n, f n = g n) : ScLim l r g a := by
  rwa [← funext he]

lemma ScLim.one (h : ScLim l 1 f a) : Tendsto f l (𝓝 a) := by
  simpa [ScLim] using h

lemma Fast.reg (h : Tendsto f l (𝓝 a)) : Fast l 1 f a := by
  refine ⟨h,?_⟩
  simpa [ScLim] using h.sub_const a

lemma Fast.const (l : Filter ℕ) (r a : ℝ) : Fast l r (fun _ => a) a :=
  ⟨tendsto_const_nhds,by simp [ScLim]; exact tendsto_const_nhds⟩

lemma Fast.congr (h : Fast l r f a) (he : ∀ n, f n=g n) : Fast l r g a := by
  rwa [← funext he]

lemma Fast.add (h : Fast l r f a) (k : Fast l r g b) :
    Fast l r (fun n => f n + g n) (a+b) := by
  refine ⟨h.lim.add k.lim,?_⟩
  have ht := h.err.add k.err
  rw [zero_add] at ht
  exact ht.congr fun n => by ring

lemma Fast.mul (h : Fast l r f a) (k : Fast l r g b) :
    Fast l r (fun n => f n * g n) (a*b) := by
  refine ⟨h.lim.mul k.lim,?_⟩
  have ht := (h.err.times k.lim).add (k.err.times (tendsto_const_nhds (x := a)))
  rw [zero_mul,zero_mul,zero_add] at ht
  exact ht.congr fun n => by ring

lemma Fast.neg (h : Fast l r f a) : Fast l r (fun n => -f n) (-a) := by
  simpa using (Fast.const l r (-1)).mul h

lemma Fast.sub (h : Fast l r f a) (k : Fast l r g b) :
    Fast l r (fun n => f n-g n) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma Fast.pow (h : Fast l r f a) (k : ℕ) : Fast l r (fun n => f n^k) (a^k) := by
  induction k with
  | zero => simpa using Fast.const l r 1
  | succ k ih => simp only [pow_succ]; exact ih.mul h

lemma Fast.zero_rate (hl : l ≤ atTop) (hx : 0 ≤ x) (h : x < r) (hu : r ≤ 1) :
    Fast l r (fun n => x^n) 0 := by
  refine ⟨(tendsto_pow_atTop_nhds_zero_of_lt_one hx (h.trans_le hu)).mono_left hl,?_⟩
  have hr := hx.trans_lt h
  simpa only [ScLim,sub_zero,div_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hx hr.le)
      ((div_lt_one hr).mpr h)).mono_left hl

structure Model (p m : ℕ) (l : Filter ℕ) (r v : ℝ) (F : ℕ → ℝ → ℝ) (a b : ℝ) : Prop where
  exp : ∀ x : ℕ → ℝ, ExpSum p m x → ExpSum p m (fun n => F n (x n))
  val : ∀ t, r ≤ t → t ≤ 1 → ∀ x : ℕ → ℝ, Fast l t x v →
    Fast l t (fun n => F n (x n)) a
  sec : ∀ t, r ≤ t → t ≤ 1 → ∀ x y : ℕ → ℝ, Fast l t x v → Fast l t y v →
    ∃ D : ℕ → ℝ, Fast l t D b ∧ ∀ n, F n (x n)-F n (y n) = (x n-y n)*D n

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


variable {p m : ℕ} [Fact p.Prime] {l : Filter ℕ} {r v a b c d : ℝ} {F G : ℕ → ℝ → ℝ}

lemma Model.const (p m : ℕ) [Fact p.Prime] (l : Filter ℕ) (r v a : ℝ) :
    Model p m l r v (fun _ _ => a) a 0 :=
  ⟨fun _ _ => ExpSum.const p m _,fun _ _ _ _ _ => Fast.const _ _ _,
    fun _ _ _ _ _ _ _ => ⟨_,Fast.const _ _ _,by simp⟩⟩

lemma Model.add (h : Model p m l r v F a b) (k : Model p m l r v G c d) :
    Model p m l r v (fun n x => F n x + G n x) (a+c) (b+d) := by
  refine ⟨fun x hx => (h.exp x hx).add (k.exp x hx),fun t ht hu x hx =>
    (h.val t ht hu x hx).add (k.val t ht hu x hx),?_⟩
  intro t ht hu x y hx hy
  obtain ⟨D,hD,he⟩ := h.sec t ht hu x y hx hy
  obtain ⟨E,hE,hf⟩ := k.sec t ht hu x y hx hy
  exact ⟨_,hD.add hE,fun n => by linear_combination he n + hf n⟩

lemma Model.mul (h : Model p m l r v F a b) (k : Model p m l r v G c d) :
    Model p m l r v (fun n x => F n x * G n x) (a*c) (b*c+a*d) := by
  refine ⟨fun x hx => (h.exp x hx).mul (k.exp x hx),fun t ht hu x hx =>
    (h.val t ht hu x hx).mul (k.val t ht hu x hx),?_⟩
  intro t ht hu x y hx hy
  obtain ⟨D,hD,he⟩ := h.sec t ht hu x y hx hy
  obtain ⟨E,hE,hf⟩ := k.sec t ht hu x y hx hy
  exact ⟨_,(hD.mul (k.val t ht hu x hx)).add ((h.val t ht hu y hy).mul hE),
    fun n => by linear_combination G n (x n)*he n + F n (y n)*hf n⟩

lemma Model.sub (h : Model p m l r v F a b) (k : Model p m l r v G c d) :
    Model p m l r v (fun n x => F n x - G n x) (a-c) (b-d) := by
  simpa [sub_eq_add_neg] using h.add ((Model.const p m l r v (-1)).mul k)

lemma Model.sum {ι : Type} (S : Finset ι) {F : ι → ℕ → ℝ → ℝ} {a b : ι → ℝ}
    (h : ∀ i ∈ S, Model p m l r v (F i) (a i) (b i)) :
    Model p m l r v (fun n x => ∑ i ∈ S, F i n x) (∑ i ∈ S, a i) (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Model.const p m l r v 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma Model.power (p m : ℕ) [Fact p.Prime] (l : Filter ℕ) (r v : ℝ) (k : ℕ) :
    Model p m l r v (fun _ x => x^(k+1)) (v^(k+1)) (((k:ℝ)+1)*v^k) := by
  have h : Model p m l r v (fun _ x => x) v 1 :=
    ⟨fun _ hx => hx,fun _ _ _ _ hx => hx,
      fun _ _ _ _ _ _ _ => ⟨_,Fast.const _ _ _,by simp⟩⟩
  induction k with
  | zero => simpa
  | succ k ih =>
    have he := ih.mul h
    rw [show ((k:ℝ)+1)*v^k*v+v^(k+1)*1 = (((k+1:ℕ):ℝ)+1)*v^(k+1) by
      rw [Nat.cast_add_one,pow_succ];ring] at he
    simp only [pow_succ] at he ⊢
    exact he

def unitPart (x : ℝ) : ℝ := if x=1 then 1 else 0

lemma Model.rate (hl : l ≤ atTop) (hx : Clean p m a) (ha : a=1 ∨ a<r) (v : ℝ) :
    Model p m l r v (fun n _ => a^n) (unitPart a) 0 := by
  by_cases he : a=1
  · subst a; simpa [unitPart] using Model.const p m l r v 1
  rw [unitPart,if_neg he]
  refine ⟨fun _ _ => by simpa using ExpSum.single hx 1,?_,
    fun _ _ _ _ _ _ _ => ⟨_,Fast.const _ _ _,by simp⟩⟩
  intro t ht hu x hx'
  exact Fast.zero_rate hl hx.1.le ((ha.resolve_left he).trans_le ht) hu

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


variable {p m : ℕ} [Fact p.Prime] {l : Filter ℕ} [l.NeBot]
  {r v a b c d z : ℝ} {F : ℕ → ℝ → ℝ} {u x : ℕ → ℝ}

lemma Model.initial (h : Model p m l r v F a b)
    (hl : l ≤ atTop) (hz : 0 < z) (hzr : z < r) (hr : r < 1)
    (hu : Tendsto u l (𝓝 v)) (he : ScLim l z (fun n => F n (u n)) c) :
    a = 0 := by
  have ht := (h.val 1 hr.le le_rfl _ (Fast.reg hu)).lim
  exact tendsto_nhds_unique ht (he.weaken hl hz (hzr.trans hr)).one

lemma Model.initial_fast (h : Model p m l r v F 0 b) (hb : b ≠ 0)
    (hl : l ≤ atTop) (hz : 0 < z) (hzr : z < r) (hr : r < 1)
    (hu : Tendsto u l (𝓝 v)) (he : ScLim l z (fun n => F n (u n)) c) :
    Fast l r u v := by
  have hf := (h.val r le_rfl hr.le _ (Fast.const _ _ v)).err
  simp only [sub_zero] at hf
  obtain ⟨D,hD,hsec⟩ := h.sec 1 hr.le le_rfl _ _ (Fast.reg hu) (Fast.const _ _ v)
  have h0 := (he.weaken hl hz hzr).sub hf
  unfold ScLim at h0
  have hh := h0.div hD.lim hb
  rw [sub_zero,zero_div] at hh
  refine ⟨hu,hh.congr' ?_⟩
  filter_upwards [hD.lim.eventually_ne hb] with n hn
  change (F n (u n) - F n v)/r^n/D n = (u n-v)/r^n
  rw [hsec n,div_right_comm,mul_div_cancel_right₀ _ hn]

lemma Model.correct (h : Model p m l r v F 0 b) (hb : b ≠ 0)
    (hl : l ≤ atTop) (hz : 0 < z) (hr : r < 1) (hp : 0 < r)
    (hu : Fast l r u v) (he : ScLim l z (fun n => F n (u n)) c)
    (k : ℕ) (hk : z < r^k) :
    ∃ x : ℕ → ℝ, ExpSum p m x ∧ Fast l r x v ∧
      ScLim l (r^k) (fun n => u n-x n) 0 := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ⟨_,ExpSum.const p m v,Fast.const l r v,hu.err.zero_mono hl hp hr.le⟩
  | succ k ih =>
    have hkr : r^(k+1) ≤ r^k := pow_le_pow_of_le_one hp.le hr.le (by omega)
    obtain ⟨x,hx,hf,herr⟩ := ih (hk.trans_le hkr)
    obtain ⟨D,hD,hsec⟩ := h.sec r le_rfl hr.le _ _ hu hf
    have hval := h.val r le_rfl hr.le _ hf
    refine ⟨fun n => x n - F n (x n)*b⁻¹,
      hx.sub ((h.exp x hx).mul (ExpSum.const p m b⁻¹)),?_,?_⟩
    · simpa only [zero_mul,sub_zero] using hf.sub (hval.mul (Fast.const _ _ b⁻¹))
    have ht := herr.product hD.err
    rw [← pow_succ,zero_mul] at ht
    have hh := ((he.weaken hl hz hk).sub ht).times (tendsto_const_nhds (x := b⁻¹))
    rw [sub_zero,zero_mul] at hh
    refine hh.congr fun n => ?_
    field_simp
    linear_combination hsec n

lemma Model.adjusted (h : Model p m l r v F 0 b)
    (hl : l ≤ atTop) (hr : r < 1) (hp : 0 < r)
    (hu : Fast l r u v) (he : ScLim l z (fun n => F n (u n)) c)
    {k : ℕ} (hk : r^(k+1) ≤ z) (hx : Fast l r x v)
    (herr : ScLim l (r^k) (fun n => u n-x n) 0) :
    ScLim l z (fun n => F n (x n)+(u n-x n)*b) c := by
  obtain ⟨D,hD,hsec⟩ := h.sec r le_rfl hr.le _ _ hu hx
  have ht := herr.product hD.err
  rw [← pow_succ,zero_mul] at ht
  have hh := he.sub (ht.zero_mono hl (by positivity) hk)
  rw [sub_zero] at hh
  exact hh.congr fun n => by linear_combination hsec n

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


lemma Model.eliminate {p m : ℕ} [Fact p.Prime] {l : Filter ℕ} [l.NeBot]
    {r v A B c d z : ℝ} {F G : ℕ → ℝ → ℝ} {u : ℕ → ℝ}
    (h : Model p m l r v F 0 A) (g : Model p m l r v G 0 B) (ha : A ≠ 0)
    (hl : l ≤ atTop) (hz : 0 < z) (hzr : z < r) (hr : r < 1)
    (hu : Tendsto u l (𝓝 v)) (he : ScLim l z (fun n => F n (u n)) c)
    (hf : ScLim l z (fun n => G n (u n)) d) (hn : ¬ Clean p m z) : c*B = d*A := by
  have hp := hz.trans hzr
  have hex : ∃ k : ℕ, r^(k+1) ≤ z := by
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hz hr
    exact ⟨k,(pow_le_pow_of_le_one hp.le hr.le (Nat.le_succ k)).trans hk.le⟩
  let k := Nat.find hex
  have hk : r^(k+1) ≤ z := Nat.find_spec hex
  have hlt : z < r^k := by
    by_cases h0 : k=0
    · rw [h0,pow_zero];exact hzr.trans hr
    have hh : ¬ r^(k-1+1) ≤ z :=
      Nat.find_min hex (show k-1 < k by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k),not_le] at hh
  have hi := h.initial_fast ha hl hz hzr hr hu he
  obtain ⟨x,hx,hv,herr⟩ := h.correct ha hl hz hr hp hi he k hlt
  have h1 := (h.adjusted hl hr hp hi he hk hv herr).times (tendsto_const_nhds (x := B))
  have h2 := (g.adjusted hl hr hp hi hf hk hv herr).times (tendsto_const_nhds (x := A))
  have hh : ScLim l z (fun n => F n (x n)*B-G n (x n)*A) (c*B-d*A) :=
    (h1.sub h2).congr (fun n => by ring)
  exact sub_eq_zero.mp (hh.small hl hz (((h.exp _ hx).mul (ExpSum.const p m B)).sub
    ((g.exp _ hx).mul (ExpSum.const p m A))) hn)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


def rayRate (r : Multiset ℕ) (B : ℝ) (i : ℕ) :=
  (sigPolyVal r (i+1) : ℝ)*B^(i+2)

lemma val_pos (s : Multiset ℕ) (i : ℕ) : 0 < (sigPolyVal s (i+1) : ℝ) := by
  exact_mod_cast sigPolyVal_pos (by omega : 1 ≤ i+1)

lemma rayRate_pos (s : Multiset ℕ) {B : ℝ} (hB : 0 < B) (i : ℕ) :
    0 < rayRate s B i := mul_pos (val_pos _ _) (by positivity)

lemma rayRate_mono (s : Multiset ℕ) {A B : ℝ} (hA : 0 < A) (h : A ≤ B) (i : ℕ) :
    rayRate s A i ≤ rayRate s B i :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le h _) (by positivity)

lemma rayRate_sum (r : Multiset ℕ) {B : ℝ} (hb : 0 ≤ B) (h1 : B < 1) :
    Summable (rayRate r B) := by
  have hh := (summable_nat_add_iff 1).mpr (summable_sigPolyVal_norm r hb h1)
  unfold rayRate
  simpa only [pow_succ B (_+1),mul_assoc] using hh.mul_right B

def level (r : Multiset ℕ) (i : ℕ) :=
  ((sigPolyVal r (i+1) : ℝ)⁻¹) ^ (((i+2:ℕ):ℝ)⁻¹)

lemma level_pos (s : Multiset ℕ) (i : ℕ) : 0 < level s i :=
  Real.rpow_pos_of_pos (inv_pos.mpr (val_pos s i)) _

lemma level_eq (s : Multiset ℕ) (i : ℕ) : rayRate s (level s i) i = 1 := by
  rw [rayRate,level,Real.rpow_inv_natCast_pow (by positivity) (by omega),
    mul_inv_cancel₀ (val_pos s i).ne']

structure Peak (r : Multiset ℕ) (B : ℝ) : Prop where
  pos : 0 < B
  lt : B < 1
  top : ∀ i, rayRate r B i ≤ 1
  attains : ∃ i, rayRate r B i = 1

lemma peak_exists {s : Multiset ℕ} (hs : ∀ i ∈ s, 1 ≤ i) (hn : s ≠ 0) :
    ∃ B, Peak s B := by
  have hl : level s 1 < 1 := by
    by_contra! he
    have hh := rayRate_mono s zero_lt_one he 1
    rw [level_eq,rayRate,one_pow,mul_one] at hh
    have hx : 2 ≤ (sigPolyVal s 2 : ℝ) := by exact_mod_cast sigPolyVal_two_ge hs hn
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((rayRate_sum s (level_pos s 1).le hl).tendsto_atTop_zero
    |>.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨m,hm,hmin⟩ := (Finset.range (N+2)).exists_min_image (level s)
    (by simp)
  have hle := hmin 1 (Finset.mem_range.mpr (by omega))
  refine ⟨_,level_pos s m,hle.trans_lt hl,?_,m,level_eq s m⟩
  intro i
  by_cases hi : i < N+2
  · exact (rayRate_mono s (level_pos _ _) (hmin i (Finset.mem_range.mpr hi)) _).trans
      (level_eq s i).le
  exact (rayRate_mono s (level_pos _ _) hle i).trans (hN i (by omega)).le

lemma growth_limit (s : Multiset ℕ) : Tendsto (growth s) atTop (𝓝 1) := by
  induction s using Multiset.induction_on with
  | empty => rw [show growth 0 = fun _ => 1 by ext; simp [growth]]; exact tendsto_const_nhds
  | cons a s ih =>
    have hh := tendsto_natCast_atTop_atTop (R := ℝ)
    have hv := (tendsto_const_nhds (x := (a:ℝ))).div_atTop hh
    simpa only [add_zero,one_mul,show growth (a ::ₘ s) =
      fun i => (1+(a:ℝ)/i)*growth s i from funext (growth_cons a · s)] using
      ((tendsto_const_nhds (x := (1:ℝ))).add hv).mul ih

lemma rayRate_drop (s : Multiset ℕ) {B : ℝ} (hb : 0 < B) (hu : B < 1) :
    ∀ᶠ i in atTop, rayRate s B (i+1) < rayRate s B i := by
  have he := ((growth_limit s).mul_const B)
  rw [one_mul] at he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds hu))
  filter_upwards [eventually_ge_atTop N] with i hi
  rw [rayRate,rayRate,growth_step _ _ (by omega),show i+1+2=i+2+1 by omega,pow_succ B (i+2)]
  have hh := mul_lt_of_lt_one_right (rayRate_pos s hb i) (hN (i+1) (by omega))
  unfold rayRate at hh
  linarith

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


def rayTerm (s r : Multiset ℕ) (B : ℝ) (n : ℕ) (v : ℝ) (i : ℕ) :=
  (sigPolyVal s (i+1) : ℝ)*v^(i+2)*(rayRate r B i)^n

lemma sigRay (s r : Multiset ℕ) (n i : ℕ) :
    sigPolyVal (s+n • r) i = sigPolyVal s i * sigPolyVal r i ^ n := by
  rw [sigPolyVal_add]
  congr 1
  induction n with
  | zero => simp [sigPolyVal]
  | succ n ih => rw [succ_nsmul,sigPolyVal_add,ih,pow_succ]

lemma ray_identity (s r : Multiset ℕ) (B : ℝ) (n : ℕ) (v : ℝ) (i : ℕ) :
    rayTerm s r B n v i = rayRate (s+n • r) (v*B^n) i := by
  rw [rayTerm,rayRate,rayRate,sigRay,Nat.cast_mul,Nat.cast_pow,mul_pow,mul_pow,← pow_mul,
    ← pow_mul,mul_comm (i+2) n]
  ring

lemma rayTerm_nonneg (s r : Multiset ℕ) {B : ℝ} (hb : 0 < B) (n : ℕ)
    {v : ℝ} (hv : 0 ≤ v) (i : ℕ) : 0 ≤ rayTerm s r B n v i := by
  have := rayRate_pos r hb i
  unfold rayTerm
  positivity

variable {s t r w : Multiset ℕ} {u B v : ℝ} {n i : ℕ}

lemma MatchAt.ray_sum (h : MatchAt (s+n • r) t u) (hu : u=v*B^n) :
    HasSum (rayTerm s r B n v) (1-u)⁻¹ := by
  have hh := (summable_sigPolyVal_norm (s+n • r) h.hu.le h.hv).hasSum
  rw [tsum_sigPolyVal_of_HR_eq_one h.hs h.sn h.hu h.hv h.es] at hh
  have ht := (hasSum_nat_add_iff' 1).mpr hh
  rw [Finset.sum_range_one,sigPolyVal_zero_of_ne_zero h.hs h.sn,Nat.cast_zero,
    zero_mul,sub_zero] at ht
  have he := ht.mul_right u
  rw [mul_inv,mul_right_comm,inv_mul_cancel₀ h.hu.ne',one_mul] at he
  apply he.congr_fun
  intro j
  rw [ray_identity,← hu,rayRate,pow_succ u (j+1),mul_assoc]

lemma MatchAt.ray_le (h : MatchAt (s+n • r) t u) (hu : u=v*B^n)
    (hb : 0 < B) (hv : 0 ≤ v) (hi : rayRate r B i = 1) : v ≤ 5 := by
  have hh := h.ray_sum hu
  have he := hh.summable.le_tsum i (fun j _ => rayTerm_nonneg _ _ hb _ hv _)
  rw [hh.tsum_eq,rayTerm,hi,one_pow,mul_one] at he
  have h4 : u ≤ 4/5 := by
    by_contra! hlt
    have hl := HR_strictMono h.hs h.sn (by norm_num : (0:ℝ) ≤ 4/5) hlt h.hv
    exact (HR_four_fifths_gt_one h.hs h.sn).not_ge (hl.le.trans h.es.le)
  have h5 : (1-u)⁻¹ ≤ 5 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  have ha : 1 ≤ (sigPolyVal s (i+1) : ℝ) := by exact_mod_cast sigPolyVal_pos (by omega : 1 ≤ i+1)
  by_contra! hx
  have hc : v ≤ v^(i+2) := le_self_pow₀ (by linarith) (by omega)
  exact hx.not_ge (hc.trans ((le_mul_of_one_le_left (by positivity) ha).trans (he.trans h5)))

lemma rayTerm_dom {k : ℕ} (hk : k ≤ n) (hv : 0 ≤ v) (hv' : v ≤ 5)
    (hb : 0 < B) {x : ℝ} (hi : rayRate r B i ≤ x) :
    rayTerm s r B n v i ≤ rayRate (s+k • r) (5*B^k) i * x^(n-k) := by
  rw [← ray_identity,rayTerm,rayTerm,show (rayRate r B i)^n =
    (rayRate r B i)^k * (rayRate r B i)^(n-k) by rw [← pow_add,Nat.add_sub_of_le hk],
    ← mul_assoc]
  have hp := rayRate_pos r hb i
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hv' _) (by positivity)) (by positivity))
    (pow_le_pow_left₀ hp.le hi _) (by positivity) (by positivity)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


structure OnRay (l : Filter ℕ) (s r : Multiset ℕ) (B v : ℝ) (u : ℕ → ℝ) : Prop where
  hl : l ≤ atTop
  hb : 0 < B
  hu : B < 1
  ht : ∀ i, rayRate r B i ≤ 1
  lim : Tendsto u l (𝓝 v)
  data : ∀ᶠ n in l, (0 ≤ u n ∧ u n ≤ 5) ∧ u n*B^n < 1 ∧
    HasSum (rayTerm s r B n (u n)) (1-u n*B^n)⁻¹

variable {l : Filter ℕ} {s r : Multiset ℕ} {B v z : ℝ} {u : ℕ → ℝ} {j : ℕ}

def rayRest (s r : Multiset ℕ) (B : ℝ) (j n : ℕ) (x : ℝ) :=
  (1-x*B^n)⁻¹ - ∑ i ∈ Finset.range j, rayTerm s r B n x i

lemma OnRay.rest (h : OnRay l s r B v u) (hd : ∀ i ≥ j, rayRate r B (i+1) < rayRate r B i)
    (hz : rayRate r B j < z) :
    ScLim l z (fun n => rayRest s r B j n (u n)) 0 := by
  let x := rayRate r B j
  have hx := rayRate_pos r h.hb j
  have hz' := hx.trans hz
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/5) h.hu
  have hb := h.hb
  let M := rayRate (s+k • r) (5*B^k)
  have hsum := rayRate_sum (s+k • r) (by positivity : 0 ≤ 5*B^k) (by linarith)
  have htail := (hasSum_nat_add_iff' j).mpr hsum.hasSum
  let C := (∑' i, M i) - ∑ i ∈ Finset.range j, M i
  have he : Tendsto (fun n : ℕ => (C/x^k)*(x/z)^n) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C/x^k)).mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hx.le hz'.le)
        ((div_lt_one hz').mpr hz)).mono_left h.hl)
  apply squeeze_zero' _ _ he
  · filter_upwards [h.data] with n hn
    have hm := (hasSum_nat_add_iff' j).mpr hn.2.2
    have hh := hasSum_le (fun i => rayTerm_nonneg s r hb n hn.1.1 (i+j))
      (show HasSum (fun _ : ℕ => (0:ℝ)) 0 from hasSum_zero) hm
    exact div_nonneg hh (by positivity)
  · filter_upwards [h.data,h.hl (eventually_ge_atTop k)] with n hn hnk
    have hm := (hasSum_nat_add_iff' j).mpr hn.2.2
    have hdec := antitoneOn_nat_Ici_of_succ_le (f := rayRate r B) (k := j)
      (fun i hi => (hd i hi).le)
    have hh : rayRest s r B j n (u n) ≤ C*x^(n-k) :=
      hasSum_le (fun i => rayTerm_dom hnk hn.1.1 hn.1.2 hb
        (hdec (show j ≤ j from le_rfl) (show j ≤ i+j by omega) (by omega))) hm
        (htail.mul_right (x^(n-k)))
    apply (div_le_div_of_nonneg_right hh (show 0 ≤ z^n by positivity)).trans
    have hv : 0 < x := hx
    rw [div_pow,pow_sub₀ _ hv.ne' hnk]
    exact le_of_eq (by field_simp)

def rayPoly (s r : Multiset ℕ) (B : ℝ) (j n : ℕ) (x : ℝ) :=
  (1-x*B^n) * (∑ i ∈ Finset.range j, rayTerm s r B n x i) - 1

def rayLead (s : Multiset ℕ) (v : ℝ) (j : ℕ) := (sigPolyVal s (j+1) : ℝ)*v^(j+2)

lemma OnRay.leading (h : OnRay l s r B v u)
    (hd : ∀ i ≥ j, rayRate r B (i+1) < rayRate r B i) :
    ScLim l (rayRate r B j) (fun n => rayPoly s r B j n (u n)) (-rayLead s v j) := by
  have hh := h.rest (j := j+1) (fun i hi => hd _ (by omega)) (hd j le_rfl)
  have hz := rayRate_pos r h.hb j
  have ht : ScLim l (rayRate r B j) (fun n => rayTerm s r B n (u n) j) (rayLead s v j) := by
    simpa only [ScLim,rayTerm,rayLead,mul_div_cancel_right₀ _ (pow_ne_zero _ hz.ne')] using
      (tendsto_const_nhds (x := (sigPolyVal s (j+1):ℝ))).mul (h.lim.pow (j+2))
  have hm := h.lim.mul ((tendsto_pow_atTop_nhds_zero_of_lt_one h.hb.le h.hu).mono_left h.hl)
  have hv := (hh.add ht).times (hm.sub_const 1)
  rw [zero_add,mul_zero,zero_sub,mul_neg_one] at hv
  unfold ScLim at *
  refine hv.congr' ?_
  filter_upwards [h.data] with n hn
  have he := mul_inv_cancel₀ (sub_pos.mpr hn.2.1).ne'
  simp only [rayPoly,rayRest,Finset.sum_range_succ]
  congr 1
  linear_combination -he

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


def massAt (s r : Multiset ℕ) (B v : ℝ) (i : ℕ) :=
  rayLead s v i * unitPart (rayRate r B i)

def derivAt (s r : Multiset ℕ) (B v : ℝ) (i : ℕ) :=
  (sigPolyVal s (i+1):ℝ)*((((i+1:ℕ):ℝ)+1)*v^(i+1))*unitPart (rayRate r B i)

def rayMass (s r : Multiset ℕ) (B v : ℝ) (j : ℕ) :=
  ∑ i ∈ Finset.range j, massAt s r B v i

def rayD (s r : Multiset ℕ) (B v : ℝ) (j : ℕ) :=
  ∑ i ∈ Finset.range j, derivAt s r B v i

variable {l : Filter ℕ} {s r : Multiset ℕ} {B v z : ℝ} {u : ℕ → ℝ} {j p m : ℕ} [Fact p.Prime]

lemma ray_model (hl : l ≤ atTop) (hb : Clean p m B) (hz : B < z) (hu : z < 1)
    (hc : ∀ i < j, Clean p m (rayRate r B i))
    (ht : ∀ i < j, rayRate r B i = 1 ∨ rayRate r B i < z) (s : Multiset ℕ) (v : ℝ) :
    Model p m l z v (rayPoly s r B j) (rayMass s r B v j-1) (rayD s r B v j) := by
  have hlin : Model p m l z v (fun n x => 1-x*B^n) 1 0 := by
    have hh := Model.rate hl hb (r := z) (.inr hz) v
    rw [unitPart,if_neg (hz.trans hu).ne] at hh
    simpa using (Model.const p m l z v 1).sub ((Model.power p m l z v 0).mul hh)
  have hsum : Model p m l z v (fun n x => ∑ i ∈ Finset.range j, rayTerm s r B n x i)
      (rayMass s r B v j) (rayD s r B v j) := by
    apply Model.sum (F := fun i n x => rayTerm s r B n x i) (a := massAt s r B v)
      (b := derivAt s r B v)
    intro i hi
    have hx := Finset.mem_range.mp hi
    have hh := Model.rate hl (hc i hx) (ht i hx) v
    have h0 := (Model.const p m l z v (sigPolyVal s (i+1) : ℝ)).mul
        (Model.power p m l z v (i+1))
    simpa only [zero_mul,add_zero,zero_add,mul_zero,massAt,derivAt,rayLead,rayTerm]
      using h0.mul hh
  unfold rayPoly
  simpa only [zero_mul,zero_add,one_mul,sub_zero] using
    (hlin.mul hsum).sub (Model.const p m l z v 1)

lemma ray_positive (hv : 0 ≤ v) (he : rayMass s r B v j = 1) :
    0 < v ∧ 0 < rayD s r B v j := by
  have hl : rayMass s r B v j ≤ rayD s r B v j * v := by
    rw [rayMass,rayD,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [massAt,rayLead,derivAt,pow_succ v (i+1)]
    have hn : 0 ≤ unitPart (rayRate r B i) := by unfold unitPart;split <;> norm_num
    have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) (sigPolyVal s (i+1)))
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (i+1)) (mul_nonneg (pow_nonneg hv (i+1))
        (mul_nonneg hn hv)))
    linarith
  have hd : 0 < rayD s r B v j * v := by linarith
  have hv' := lt_of_le_of_ne hv (fun hh => by rw [← hh,mul_zero] at hd;exact hd.false)
  exact ⟨hv',pos_of_mul_pos_left hd hv⟩

lemma rayD_fixed {N : ℕ} (hN : ∀ i ≥ N, rayRate r B i < 1) (hj : N ≤ j) :
    rayD s r B v j = rayD s r B v N := by
  symm
  apply Finset.sum_subset (Finset.range_mono hj)
  intro i hi hn
  rw [Finset.mem_range,not_lt] at hn
  rw [derivAt,unitPart,if_neg (hN i hn).ne,mul_zero]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


variable {l : Filter ℕ} [l.NeBot] {s r t w : Multiset ℕ} {B v z : ℝ} {u : ℕ → ℝ}
  {j k p m : ℕ} [Fact p.Prime]

lemma rate_cutoff {B : ℝ} {r : Multiset ℕ} (h : ∀ i, rayRate r B i ≤ 1) (j : ℕ)
    {x : ℝ} (hx : x < 1) : ∃ y, x < y ∧ y < 1 ∧
      ∀ i < j, rayRate r B i = 1 ∨ rayRate r B i < y := by
  induction j generalizing x with
  | zero =>
    obtain ⟨y,h1,h2⟩ := exists_between hx
    exact ⟨y,h1,h2,by simp⟩
  | succ j ih =>
    obtain ⟨y,h1,h2,h3⟩ := ih hx
    rcases (h j).eq_or_lt with he|he
    · refine ⟨y,h1,h2,fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt|rfl
      · exact h3 _ hlt
      · exact .inl he
    obtain ⟨z,hz,hz'⟩ := exists_between (max_lt h2 he)
    obtain ⟨hy,hr⟩ := max_lt_iff.mp hz
    refine ⟨z,h1.trans hy,hz',fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl|rfl
    · exact (h3 _ hl).imp_right (fun hh => hh.trans hy)
    · exact .inr hr

lemma OnRay.model (h : OnRay l s r B v u) (hb : Clean p m B) (hz : B < z) (hu : z < 1)
    (hc : ∀ i < j, Clean p m (rayRate r B i))
    (ht : ∀ i < j, rayRate r B i = 1 ∨ rayRate r B i < z)
    (hj : rayRate r B j < z) (hd : ∀ i ≥ j, rayRate r B (i+1) < rayRate r B i) :
    Model p m l z v (rayPoly s r B j) 0 (rayD s r B v j) ∧ 0 < v ∧ 0 < rayD s r B v j := by
  have hm := ray_model h.hl hb hz hu hc ht s v
  have he := hm.initial h.hl (rayRate_pos _ h.hb j) hj hu h.lim (h.leading hd)
  rw [he] at hm
  have hv := ge_of_tendsto h.lim (h.data.mono fun _ hn => hn.1.1)
  exact ⟨hm,ray_positive hv (sub_eq_zero.mp he)⟩

lemma OnRay.compare (h : OnRay l s r B v u) (g : OnRay l t w B v u)
    (hb : Clean p m B) (hc : ∀ i < j, Clean p m (rayRate r B i))
    (hf : ∀ i < k, Clean p m (rayRate w B i))
    (hj : rayRate r B j < 1) (hk : rayRate w B k < 1)
    (hd : ∀ i ≥ j, rayRate r B (i+1) < rayRate r B i)
    (he : ∀ i ≥ k, rayRate w B (i+1) < rayRate w B i)
    (hn : ¬ Clean p m (rayRate r B j)) (hn' : ¬ Clean p m (rayRate w B k)) :
    0 < v ∧ 0 < rayD s r B v j ∧ 0 < rayD t w B v k ∧
    rayRate r B j = rayRate w B k ∧
    rayLead s v j * rayD t w B v k = rayLead t v k * rayD s r B v j := by
  obtain ⟨y,hy,hy',hry⟩ := rate_cutoff h.ht j (max_lt h.hu (max_lt hj hk))
  obtain ⟨z,hz,hz',hwz⟩ := rate_cutoff g.ht k hy'
  obtain ⟨hbz,hm⟩ := max_lt_iff.mp (hy.trans hz)
  obtain ⟨hjz,hkz⟩ := max_lt_iff.mp hm
  obtain ⟨hs,hv,hA⟩ := h.model hb hbz hz' hc
    (fun i hi => (hry i hi).imp_right (fun he => he.trans hz)) hjz hd
  obtain ⟨ht,_,hC⟩ := g.model hb hbz hz' hf hwz hkz he
  refine ⟨hv,hA,hC,?_⟩
  have h1 := h.leading hd
  have h2 := g.leading he
  have hr := rayRate_pos r h.hb j
  have hw := rayRate_pos w h.hb k
  rcases lt_trichotomy (rayRate r B j) (rayRate w B k) with hl|hl|hl
  · have hh := hs.eliminate ht hA.ne' h.hl hw hkz hz' h.lim (h1.weaken h.hl hr hl) h2 hn'
    have hp : 0 < rayLead t v k := mul_pos (val_pos _ _) (by positivity)
    linarith [mul_pos hp hA]
  · rw [← hl] at h2
    have hh := hs.eliminate ht hA.ne' h.hl hr hjz hz' h.lim h1 h2 hn
    exact ⟨hl, by linarith⟩
  · have hh := hs.eliminate ht hA.ne' h.hl hr hjz hz' h.lim h1 (h2.weaken h.hl hw hl) hn
    have hp : 0 < rayLead s v j := mul_pos (val_pos _ _) (by positivity)
    linarith [mul_pos hp hC]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


variable {p m a b N : ℕ} [Fact p.Prime] {B x : ℝ} {r : Multiset ℕ}

lemma clean_nat (m : ℕ) (ha : ¬ p ∣ a) : Clean p m (a:ℝ) := by
  have hp := (Fact.out : p.Prime)
  have hne : a ≠ 0 := by rintro rfl; exact ha (dvd_zero _)
  exact ⟨by positivity,a^m,1,fun h => ha (hp.dvd_of_dvd_pow h),hp.not_dvd_one,by simp⟩

lemma Clean.pow (h : Clean p m x) (k : ℕ) : Clean p m (x^k) := by
  induction k with
  | zero => simpa using clean_nat m (Fact.out : p.Prime).not_dvd_one
  | succ k ih => rw [pow_succ];exact ih.mul h

lemma unclean_mul (hm : 0 < m) (hx : Clean p m x) (ha : p ∣ a) : ¬ Clean p m ((a:ℝ)*x) := by
  obtain ⟨_,b,c,hb,hc,he⟩ := hx
  rintro ⟨_,d,e,hd,_,hf⟩
  have hh : p ∣ d*c := by
    have ht : d*c = a^m*b*e := by
      have hl : (d:ℝ)*c = (a:ℝ)^m*b*e := by
        rw [← hf,mul_pow,← he];ring
      exact_mod_cast hl
    rw [ht]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow ha hm.ne') _) _
  exact ((Fact.out : p.Prime).dvd_mul.mp hh).elim hd hc

lemma first_new_prime (hb : Clean p m B) (hm : 0 < m) (ha : a ∈ r)
    (hmax : ∀ i ∈ r, i ≤ a) (h0 : 0 < a) (hp : a < p) :
    (∀ i < p-a, Clean p m (rayRate r B i)) ∧ ¬ Clean p m (rayRate r B (p-a)) := by
  constructor
  · intro i hi
    have hv := counts_no_zero (p := p) (s := r) (j := i) (by
      intro e he
      have := hmax _ he; omega)
    have hn : ¬ p ∣ sigPolyVal r (i+1) := by
      simpa only [counts,Int.cast_natCast,Ne,ZMod.natCast_eq_zero_iff] using hv
    exact (clean_nat m hn).mul (hb.pow _)
  apply unclean_mul hm (hb.pow _)
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [sigPolyVal,Multiset.map_cons,Multiset.prod_cons,show a+(p-a+1)-1=p by omega]
  exact dvd_mul_of_dvd_left ((Fact.out : p.Prime).dvd_choose_self h0.ne' hp) _

lemma peak_unit {r : Multiset ℕ} (h : Peak r B) :
    ∃ m N : ℕ, 0 < m ∧ ∀ p : ℕ, ∀ [Fact p.Prime], N ≤ p → Clean p m B := by
  obtain ⟨i,hi⟩ := h.attains
  refine ⟨i+2,sigPolyVal r (i+1)+1,by omega,?_⟩
  intro p _ hp
  refine ⟨h.pos,1,sigPolyVal r (i+1),(Fact.out : p.Prime).not_dvd_one,?_,?_⟩
  · exact fun hd => (Nat.le_of_dvd (sigPolyVal_pos (by omega)) hd).not_gt hp
  · rw [mul_comm,Nat.cast_one]; exact hi

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


def realCount (s : Multiset ℕ) : ℝ[X] := (sigPoly s).map (algebraMap ℚ ℝ)

lemma realCount_val (s : Multiset ℕ) {i : ℕ} (hi : 1 ≤ i) :
    (realCount s).eval (i:ℝ) = (sigPolyVal s i : ℝ) := by
  have he := eval_map_apply (p := sigPoly s) (algebraMap ℚ ℝ) (i:ℚ)
  rw [sigPoly_eval_nat _ hi] at he
  simpa [realCount] using he

lemma realCount_zero {s : Multiset ℕ} {a : ℕ} (ha : a ∈ s) (h0 : 0 < a) :
    (realCount s).eval 0 = 0 := by
  have hh : (sigPoly s).eval 0 = 0 := by
    obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [sigPoly,Multiset.map_cons,Multiset.prod_cons,eval_mul,eval_mul]
    have he : (∏ i ∈ Finset.range a, (X+C (i:ℚ))).eval 0 = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr h0) (by simp)
    rw [he,mul_zero,zero_mul]
  simpa [realCount,hh] using eval_map_apply (p := sigPoly s) (algebraMap ℚ ℝ) 0

lemma ray_proportion {s t : Multiset ℕ} {x y : ℝ} {k : ℕ}
    (h : ∀ N : ℕ, ∃ j ≥ N, (sigPolyVal s j:ℝ)*x = (sigPolyVal t (j+k):ℝ)*y) (z : ℝ) :
    (realCount s).eval z * x = (realCount t).eval (z+k) * y := by
  let P := realCount s * C x - (realCount t).comp (X + C (k:ℝ)) * C y
  have hz : P = 0 := by
    by_contra hn
    obtain ⟨M,hM⟩ := P.roots.toFinset.bddAbove
    obtain ⟨N,hN⟩ := exists_nat_gt M
    obtain ⟨j,hj,he⟩ := h (N+1)
    have hv : (j : ℝ) ∈ P.roots := by
      rw [mem_roots hn,IsRoot]
      unfold P
      rw [eval_sub,eval_mul,eval_C,eval_mul,eval_C,eval_comp,eval_add,eval_X,eval_C,
        ← Nat.cast_add,realCount_val _ (by omega), realCount_val _ (by omega),he,sub_self]
    exact (hN.trans_le (Nat.cast_le.mpr (by omega : N ≤ j))).not_ge
      (hM (Multiset.mem_toFinset.mpr hv))
  have hh := congrArg (eval z) hz
  simpa [P,sub_eq_zero] using hh

lemma ray_equal {s t : Multiset ℕ} {x y : ℝ}
    (hs : ∀ i ∈ s, 1 ≤ i) (ht : ∀ i ∈ t, 1 ≤ i) (hx : x ≠ 0)
    (h : ∀ N : ℕ, ∃ j ≥ N, (sigPolyVal s j:ℝ)*x = (sigPolyVal t j:ℝ)*y) : s=t := by
  have hi (j : ℕ) (hj : 1 ≤ j) : (sigPolyVal s j:ℝ)*x = (sigPolyVal t j:ℝ)*y := by
    have hv := ray_proportion (k := 0) h j
    rwa [Nat.cast_zero,add_zero,realCount_val _ hj,realCount_val _ hj] at hv
  have he : x=y := by simpa [sigPolyVal_one] using hi 1 le_rfl
  subst y
  exact signature_eq_of_sigPolyVal_eq hs ht (fun j hj => Nat.cast_injective (R := ℝ)
    (mul_right_cancel₀ hx (hi j hj)))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


variable {l : Filter ℕ} [l.NeBot] {s r t w : Multiset ℕ} {B v : ℝ} {u : ℕ → ℝ}
  {a b : ℕ}

lemma OnRay.uniform_drop (h : OnRay l s r B v u) :
    ∃ N, (∀ i ≥ N, rayRate r B i < 1) ∧
    (∀ i ≥ N, rayRate r B (i+1) < rayRate r B i) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (rayRate_drop r h.hb h.hu)
  refine ⟨N+1,fun i hi => ?_,fun i hi => hN i (by omega)⟩
  have hh := (hN (i-1) (by omega)).trans_le (h.ht _)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hh

lemma OnRay.prime_equal (h : OnRay l s r B v u) (g : OnRay l t w B v u)
    (hp : Peak r B)
    (ha : a ∈ r) (ham : ∀ i ∈ r, i ≤ a) (ha0 : 0 < a)
    (hb : b ∈ w) (hbm : ∀ i ∈ w, i ≤ b) (hb0 : 0 < b) :
    ∃ A C : ℝ, 0 < v ∧ 0 < A ∧ 0 < C ∧ ∀ n : ℕ, ∃ p ≥ n,
      rayRate r B (p-a) = rayRate w B (p-b) ∧
      rayLead s v (p-a)*C = rayLead t v (p-b)*A := by
  obtain ⟨N,hN,hN'⟩ := h.uniform_drop
  obtain ⟨M,hM,hM'⟩ := g.uniform_drop
  obtain ⟨m,K,hm,hk⟩ := peak_unit hp
  let A := rayD s r B v N
  let C₀ := rayD t w B v M
  have he (n : ℕ) : 0 < v ∧ 0 < A ∧ 0 < C₀ ∧ ∃ p ≥ n,
      rayRate r B (p-a) = rayRate w B (p-b) ∧
      rayLead s v (p-a)*C₀ = rayLead t v (p-b)*A := by
    obtain ⟨p,hl,pp⟩ := Nat.exists_infinite_primes (n+a+b+N+M+K+1)
    haveI : Fact p.Prime := ⟨pp⟩
    have hu := hk p (by omega)
    obtain ⟨hc,hd⟩ := first_new_prime hu hm ha ham ha0 (by omega)
    obtain ⟨hc',hd'⟩ := first_new_prime hu hm hb hbm hb0 (by omega)
    have hx := h.compare g hu hc hc' (hN _ (by omega)) (hM _ (by omega))
      (fun i hi => hN' i (by omega)) (fun i hi => hM' i (by omega)) hd hd'
    rw [rayD_fixed hN (by omega : N ≤ p-a),rayD_fixed hM (by omega : M ≤ p-b)] at hx
    exact ⟨hx.1,hx.2.1,hx.2.2.1,p,by omega,hx.2.2.2⟩
  exact ⟨A,C₀,(he 0).1,(he 0).2.1,(he 0).2.2.1,fun n => (he n).2.2.2⟩

lemma max_rate_order (ha : a ∈ r) (ha0 : 0 < a) (hp : 0 < B)
    (he : ∀ n : ℕ, ∃ p ≥ n, rayRate r B (p-a) = rayRate w B (p-b)) :
    a ≤ b := by
  by_contra! hl
  have hh (N : ℕ) : ∃ j ≥ N, (sigPolyVal r j : ℝ)*1 = (sigPolyVal w (j+(a-b)) : ℝ)*B^(a-b) := by
    obtain ⟨p,hp',hg⟩ := he (N+a)
    refine ⟨p-a+1,by omega,?_⟩
    rw [rayRate,rayRate,show p-b+2=(a-b)+(p-a+2) by omega,pow_add B (a-b),← mul_assoc] at hg
    rw [mul_one,show p-a+1+(a-b)=p-b+1 by omega]
    exact mul_right_cancel₀ (pow_ne_zero _ hp.ne') hg
  have hg := ray_proportion hh 0
  rw [realCount_zero ha ha0,zero_mul,zero_add,realCount_val _ (by omega)] at hg
  have hx : 0 < (sigPolyVal w (a-b) : ℝ) := by
    exact_mod_cast sigPolyVal_pos (by omega : 1 ≤ a-b)
  exact (show 0 < (sigPolyVal w (a-b) : ℝ)*B^(a-b) by positivity).ne hg

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


variable {l : Filter ℕ} [l.NeBot] {s r t w : Multiset ℕ} {B v : ℝ} {u : ℕ → ℝ}

lemma OnRay.rigid (h : OnRay l s r B v u) (g : OnRay l t w B v u) (hp : Peak r B)
    (hs : ∀ i ∈ s, 1 ≤ i) (ht : ∀ i ∈ t, 1 ≤ i)
    (hr : ∀ i ∈ r, 1 ≤ i) (hw : ∀ i ∈ w, 1 ≤ i)
    (hr0 : r ≠ 0) (hw0 : w ≠ 0) : s = t ∧ r = w := by
  obtain ⟨a,ha,hma⟩ := r.toFinset.exists_max_image id (by simpa using hr0)
  obtain ⟨b,hb,hmb⟩ := w.toFinset.exists_max_image id (by simpa using hw0)
  rw [Multiset.mem_toFinset] at ha hb
  obtain ⟨A,C₀,hv,hA,hC,he⟩ := h.prime_equal g hp ha
    (fun i hi => hma i (Multiset.mem_toFinset.mpr hi)) (hr _ ha) hb
    (fun i hi => hmb i (Multiset.mem_toFinset.mpr hi)) (hw _ hb)
  have hl : a ≤ b := by
    apply max_rate_order (w := w) ha (hr _ ha) h.hb
    intro n
    obtain ⟨p,hp,hf,_⟩ := he n
    exact ⟨p,hp,hf⟩
  have hu : b ≤ a := by
    apply max_rate_order (w := r) hb (hw _ hb) h.hb
    intro n
    obtain ⟨p,hp,hf,_⟩ := he n
    exact ⟨p,hp,hf.symm⟩
  rw [le_antisymm hu hl] at he
  constructor
  · apply ray_equal (y := A) hs ht hC.ne'
    intro n
    obtain ⟨p,hp,_,hg⟩ := he (n+a)
    refine ⟨p-a+1,by omega,?_⟩
    rw [rayLead,rayLead,mul_right_comm _ _ C₀,mul_right_comm _ _ A] at hg
    exact mul_right_cancel₀ (pow_ne_zero _ hv.ne') hg
  · apply ray_equal (x := 1) (y := 1) hr hw one_ne_zero
    intro n
    obtain ⟨p,hp,hg,_⟩ := he (n+a)
    refine ⟨p-a+1,by omega,?_⟩
    rw [mul_one,mul_one]
    exact mul_right_cancel₀ (pow_ne_zero (p-a+2) h.hb.ne') hg

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


variable {s r t w : Multiset ℕ} {B : ℝ}

def manyMatches (s r t w : Multiset ℕ) :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ u : ℝ, MatchAt (s+n • r) (t+n • w) u

lemma choose_matches (h : manyMatches s r t w) :
    ∃ (k : ℕ → ℕ) (u : ℕ → ℝ), Tendsto k atTop atTop ∧
      ∀ i, MatchAt (s+k i • r) (t+k i • w) (u (k i)) := by
  classical
  let H := fun (n : ℕ) u => MatchAt (s+n • r) (t+n • w) u
  have hall : ∀ n : ℕ, ∃ y : ℝ, (∃ x, H n x) → H n y := by
    intro n
    by_cases he : ∃ x, H n x
    · exact ⟨he.choose,fun _ => he.choose_spec⟩
    exact ⟨0,fun ha => (he ha).elim⟩
  choose u hu using hall
  unfold manyMatches at h
  choose k hk hh using h
  exact ⟨k,u,tendsto_atTop_mono hk tendsto_id,fun i => hu _ (hh i)⟩

lemma onRay_exists (h : manyMatches s r t w) (hp : Peak r B) (ht : ∀ i, rayRate w B i ≤ 1) :
    ∃ (l : Filter ℕ) (v : ℝ) (x : ℕ → ℝ), l.NeBot ∧ OnRay l s r B v x ∧ OnRay l t w B v x := by
  obtain ⟨k,u,hk,hu⟩ := choose_matches h
  let x := fun n => u n/B^n
  have hx (n) : u n = x n*B^n := (div_mul_cancel₀ _ (pow_ne_zero _ hp.pos.ne')).symm
  obtain ⟨i,hi⟩ := hp.attains
  have hs (j : ℕ) : (x ∘ k) j ∈ Set.Icc (0:ℝ) 5 := by
    have hh := hu j
    have hn : 0 ≤ x (k j) := div_nonneg hh.hu.le (pow_nonneg hp.pos.le _)
    exact ⟨hn,hh.ray_le (hx _) hp.pos hn hi⟩
  obtain ⟨v,hv,φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq hs
  let l := Filter.map (k ∘ φ) atTop
  have hn : l.NeBot := by unfold l; infer_instance
  have htend : Tendsto x l (𝓝 v) := tendsto_map'_iff.mpr hl
  have hle : l ≤ atTop := hk.comp hφ.tendsto_atTop
  refine ⟨l,v,x,hn,⟨hle,hp.pos,hp.lt,hp.top,htend,?_⟩,⟨hle,hp.pos,hp.lt,ht,htend,?_⟩⟩
  · apply eventually_map.mpr
    refine Eventually.of_forall fun j => ?_
    have hh := hu (φ j)
    exact ⟨hs (φ j),(hx _).symm.trans_lt hh.hv,
      by rw [← hx]; exact hh.ray_sum (hx _)⟩
  · apply eventually_map.mpr
    refine Eventually.of_forall fun j => ?_
    have hh := (hu (φ j)).flip
    exact ⟨hs (φ j),(hx _).symm.trans_lt hh.hv,
      by rw [← hx]; exact hh.ray_sum (hx _)⟩

lemma no_ray_peak (h : manyMatches s r t w) (hp : Peak r B) (ht : ∀ i, rayRate w B i ≤ 1)
    (hr0 : r ≠ 0) (hw0 : w ≠ 0) : False := by
  obtain ⟨l,v,x,hn,hf,hg⟩ := onRay_exists h hp ht
  obtain ⟨n,h1,u,hu⟩ := h 1
  have hs : ∀ i ∈ s, 1 ≤ i := fun i hi => hu.hs _ (Multiset.mem_add.mpr (.inl hi))
  have ht' : ∀ i ∈ t, 1 ≤ i := fun i hi => hu.ht _ (Multiset.mem_add.mpr (.inl hi))
  have hr : ∀ i ∈ r, 1 ≤ i := fun i hi => hu.hs _
    (Multiset.mem_add.mpr (.inr (Multiset.mem_nsmul.mpr ⟨by omega,hi⟩)))
  have hw : ∀ i ∈ w, 1 ≤ i := fun i hi => hu.ht _
    (Multiset.mem_add.mpr (.inr (Multiset.mem_nsmul.mpr ⟨by omega,hi⟩)))
  obtain ⟨he,hq⟩ := hf.rigid hg hp hs ht' hr hw hr0 hw0
  exact hu.ne (by rw [he,hq])

lemma bounded_affine (s r t w : Multiset ℕ) (hr0 : r ≠ 0) (hw0 : w ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ u : ℝ, ¬ MatchAt (s+n • r) (t+n • w) u := by
  by_contra! h
  obtain ⟨n,h1,u,hu⟩ := h 1
  have hr : ∀ i ∈ r, 1 ≤ i := fun i hi => hu.hs _
    (Multiset.mem_add.mpr (.inr (Multiset.mem_nsmul.mpr ⟨by omega,hi⟩)))
  have hw : ∀ i ∈ w, 1 ≤ i := fun i hi => hu.ht _
    (Multiset.mem_add.mpr (.inr (Multiset.mem_nsmul.mpr ⟨by omega,hi⟩)))
  obtain ⟨B,hb⟩ := peak_exists hr hr0
  obtain ⟨C₀,hc⟩ := peak_exists hw hw0
  rcases le_total B C₀ with hl|hl
  · exact no_ray_peak (s := s) (t := t) h hb
      (fun i => (rayRate_mono _ hb.pos hl _).trans (hc.top i)) hr0 hw0
  · apply no_ray_peak (s := t) (t := s) _ hc
      (fun i => (rayRate_mono _ hc.pos hl _).trans (hb.top i)) hw0 hr0
    intro M
    obtain ⟨k,hk,z,hz⟩ := h M
    exact ⟨k,hk,z,hz.flip⟩

end
end Granvik
