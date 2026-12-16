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

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.left_dvd (h : MatchAt s t u) : minpoly ℤ u ∣ radix s :=
  minpoly.isIntegrallyClosed_dvd h.integral (radix_eval h.hs h.sn h.hu h.hv h.es)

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

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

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

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma p_dvd_red {p : ℕ} {J : ℤ[X]} (h : red p J = 0) : C (p : ℤ) ∣ J := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  have hi := congrArg (fun f => coeff f i) h
  simpa [red, coeff_map, ZMod.intCast_zmod_eq_zero_iff_dvd] using hi

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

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

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma growth_cons (e j : ℕ) (s : Multiset ℕ) :
    growth (e ::ₘ s) j = (1+(e : ℝ)/j) * growth s j := by simp [growth]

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

lemma MatchAt.loss_bound {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u) :
    loss s < cost t := by
  obtain ⟨j,hj,hgt⟩ := h.growth_cross
  exact growth_compare_loss h.hd hj hgt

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

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b : ℕ} [Fact p.Prime] {Q R : ℤ[X]} {s t : Multiset ℕ} {u : ℝ}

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

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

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

open Filter Topology

def rayRate (r : Multiset ℕ) (B : ℝ) (i : ℕ) :=
  (sigPolyVal r (i+1) : ℝ)*B^(i+2)

lemma val_pos (s : Multiset ℕ) (i : ℕ) : 0 < (sigPolyVal s (i+1) : ℝ) := by
  exact_mod_cast sigPolyVal_pos (by omega : 1 ≤ i+1)

lemma rayRate_pos (s : Multiset ℕ) {B : ℝ} (hB : 0 < B) (i : ℕ) :
    0 < rayRate s B i := mul_pos (val_pos _ _) (by positivity)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {s t : Multiset ℕ} {u : ℝ} {k j : ℕ}

lemma MatchAt.rate_sum (h : MatchAt s t u) : HasSum (rayRate s u) (1-u)⁻¹ := by
  have hh := (summable_sigPolyVal_norm s h.hu.le h.hv).hasSum
  rw [tsum_sigPolyVal_of_HR_eq_one h.hs h.sn h.hu h.hv h.es] at hh
  have ht := (hasSum_nat_add_iff' 1).mpr hh
  rw [Finset.sum_range_one,sigPolyVal_zero_of_ne_zero h.hs h.sn,Nat.cast_zero,
    zero_mul,sub_zero] at ht
  have he := ht.mul_right u
  rw [mul_inv,mul_right_comm,inv_mul_cancel₀ h.hu.ne',one_mul] at he
  apply he.congr_fun
  intro j
  rw [rayRate,pow_succ u (j+1),mul_assoc]

lemma MatchAt.rate_upper (h : MatchAt s t u) (i : ℕ) :
    rayRate s u i ≤ (1-u)⁻¹ ∧ (1-u)⁻¹ ≤ 5 := by
  have he := h.rate_sum.summable.le_tsum i (fun j _ => (rayRate_pos _ h.hu j).le)
  rw [h.rate_sum.tsum_eq] at he
  have h4 : u ≤ 4/5 := by
    by_contra! hlt
    have hl := HR_strictMono h.hs h.sn (by norm_num : (0:ℝ) ≤ 4/5) hlt h.hv
    exact (HR_four_fifths_gt_one h.hs h.sn).not_ge (hl.le.trans h.es.le)
  exact ⟨he,by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith⟩

lemma MatchAt.rate_bound (h : MatchAt s t u) (i : ℕ) :
    rayRate s u i ≤ 5 := (h.rate_upper i).1.trans (h.rate_upper i).2

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {p a b e : ℕ} [Fact p.Prime] {Q R : ℤ[X]} {s t : Multiset ℕ} {u : ℝ}

lemma first_nonzero {P : (ZMod p)[X]} (hp : P ≠ 0) :
    ∃ m, P.coeff m ≠ 0 ∧ ∃ T : (ZMod p)[X], P = X^m * T ∧ T.eval 0 ≠ 0 := by
  classical
  have hex : ∃ n, P.coeff n ≠ 0 := by
    by_contra! hn
    exact hp (by ext n; rw [hn,coeff_zero])
  let m := Nat.find hex
  have hm : P.coeff m ≠ 0 := Nat.find_spec hex
  have hd : X^m ∣ P := X_pow_dvd_iff.mpr fun i hi => by
    by_contra hn
    exact hi.not_ge (Nat.find_min' hex hn)
  obtain ⟨T,hT⟩ := hd
  refine ⟨m,hm,T,hT,?_⟩
  rw [hT] at hm
  have hh := coeff_X_pow_mul T m 0
  rw [zero_add,coeff_zero_eq_eval_zero] at hh
  rwa [← hh]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma gen_next (d : ℕ) (f : ℕ → ℤ) : gen (d+1) f =
    (1-X)^(d+1)*C (f 0) + X*gen d (fwdDiff 1 f) := by rw [gen]

lemma gen_additive (d : ℕ) (f g : ℕ → ℤ) :
    gen d (f+g) = gen d f + gen d g := by
  induction d generalizing f g with
  | zero => simp [gen]
  | succ d ih =>
    have he : fwdDiff 1 (f+g) = fwdDiff 1 f + fwdDiff 1 g := by
      funext i; simp [fwdDiff]; ring
    rw [gen,he,ih,gen_next d f,gen_next d g,Pi.add_apply,map_add]
    ring

lemma gen_scalar (d : ℕ) (f : ℕ → ℤ) (c : ℤ) :
    gen d (fun i => c*f i) = C c * gen d f := by
  induction d generalizing f with
  | zero => simp [gen]
  | succ d ih =>
    have he : fwdDiff 1 (fun i => c*f i) = fun i => c*fwdDiff 1 f i := by
      funext i; simp [fwdDiff,mul_sub]
    rw [gen,he,ih,gen_next d f,map_mul]
    ring

lemma gen_deriv (d : ℕ) (f : ℕ → ℤ) (e : ℤ) (hf : (fwdDiff 1)^[d+1] f = 0) :
    gen (d+1) (fun i => (e+i)*f i) = (C e + (C (d+1 : ℤ)-C e)*X)*gen d f +
      X*(1-X)*derivative (gen d f) := by
  induction d generalizing f e with
  | zero =>
    have ha : f 1 - f 0 = 0 := congrFun hf 0
    simp [gen,fwdDiff,sub_eq_zero.mp ha]
    ring
  | succ d ih =>
    rw [Function.iterate_succ_apply] at hf
    have he : fwdDiff 1 (fun i => (e+i)*f i) =
        (fun i => (e+1+i)*fwdDiff 1 f i) + f := by
      funext i; simp [fwdDiff]; ring
    rw [gen,he,gen_additive,ih _ _ hf,gen_next d f]
    simp only [Nat.cast_succ, Nat.cast_zero, add_zero, map_add, map_mul,
      map_one, derivative_add,derivative_mul,derivative_pow, derivative_sub,
      derivative_C,derivative_one,derivative_X,Nat.add_sub_cancel, map_natCast]
    rw [pow_succ _ (d+1),pow_succ _ d]
    ring

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def eulerP (s : Multiset ℕ) := (gen s.sum (counts s)).map (Int.castRingHom ℂ)

lemma eulerP_zero (s : Multiset ℕ) : (eulerP s).eval 0 = 1 := by
  have hh := eval_map_apply (p := gen s.sum (counts s)) (Int.castRingHom ℂ) 0
  rwa [map_zero,gen_const,map_one] at hh

lemma eulerP_step (s : Multiset ℕ) (a : ℕ) :
    C ((a:ℂ)+1) * eulerP ((a+1) ::ₘ s) =
      (C ((a:ℂ)+1)+C (s.sum : ℂ)*X)*eulerP (a ::ₘ s) +
      X*(1-X)*derivative (eulerP (a ::ₘ s)) := by
  have he := gen_deriv _ _ ((a:ℤ)+1) (counts_diff (a ::ₘ s))
  have hx : (fun i : ℕ => ((a:ℤ)+1+i)*counts (a ::ₘ s) i) =
      fun i => ((a:ℤ)+1)*counts ((a+1) ::ₘ s) i := by
    funext i
    rw [fraction_step]
    ring
  rw [hx,gen_scalar,show (a ::ₘ s).sum+1=((a+1) ::ₘ s).sum by simp; omega,
    show (((a ::ₘ s).sum : ℤ)+1) = ((a:ℤ)+1)+s.sum by simp; ring,map_add C ((a:ℤ)+1) (s.sum:ℤ),add_sub_cancel_left] at he
  unfold eulerP
  rw [derivative_map]
  have hh := congrArg (Polynomial.map (Int.castRingHom ℂ)) he
  simpa only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,map_C,
    map_X,Polynomial.map_one,Int.coe_castRingHom,Int.cast_add,Int.cast_natCast,Int.cast_one] using hh

lemma eulerP_degree (s : Multiset ℕ) (a : ℕ) : (eulerP (a ::ₘ s)).roots.card ≤ s.sum := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots]
  apply natDegree_map_le.trans
  have := gen_short (Multiset.mem_cons_self a s)
  rw [Multiset.sum_cons] at this ⊢
  omega

lemma eulerP_nil : eulerP 0 = 1 := by simp [eulerP, gen, counts, sigPolyVal]
lemma eulerP_cons_zero (s : Multiset ℕ) : eulerP (0 ::ₘ s) = eulerP s := by
  have hh : counts (0 ::ₘ s) = counts s := by ext i; simp [counts_cons]
  simp [eulerP,hh]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def NegReal (z : ℂ) : Prop := z.im=0 ∧ z.re<0

def side (z w : ℂ) : ℝ := if z.im=0 then w.re else -(w.im*z.im)

lemma side_add (z u v : ℂ) : side z (u+v)=side z u+side z v := by
  unfold side
  split <;> simp [add_mul,add_comm]

lemma side_const (z : ℂ) (n d : ℕ) (hn : d ≤ n) : 0 ≤ side z (n-d) := by
  unfold side
  split <;> simp [hn]

lemma side_ratio {z w : ℂ} (hz : ¬ NegReal z) (h0 : z ≠ 0)
    (hw : w.im=0) (hneg : w.re ≤ 0) {c : ℂ} (hc : c.im=0) (hp : 0 < c.re) :
    0 < side z (c / (z-w)) := by
  have hx : z.im=0 → 0 < z.re := by
    intro hi
    rcases lt_trichotomy z.re 0 with h|h|h
    · exact (hz ⟨hi,h⟩).elim
    · exact (h0 (Complex.ext h hi)).elim
    exact h
  have hne : z-w ≠ 0 := by
    rw [sub_ne_zero]
    intro he
    have := hx (he ▸ hw)
    rw [he] at this
    exact this.not_ge hneg
  have hs := Complex.normSq_pos.mpr hne
  unfold side
  split
  next hi =>
    rw [Complex.div_re,hc,zero_mul,zero_div,add_zero,Complex.sub_re]
    exact div_pos (mul_pos hp (sub_pos.mpr (hneg.trans_lt (hx hi)))) hs
  next hi =>
    rw [Complex.div_im,hc,zero_mul,zero_div,zero_sub,Complex.sub_im,hw,sub_zero]
    have hv := sq_pos_of_ne_zero hi
    rw [show -(-(c.re * z.im / Complex.normSq (z-w)) * z.im) =
        c.re*z.im^2 / Complex.normSq (z-w) by ring]
    exact div_pos (mul_pos hp hv) hs

lemma side_sum {z : ℂ} (hz : ¬ NegReal z) (h0 : z ≠ 0)
    (R : Multiset ℂ) (hr : ∀ w ∈ R, NegReal w) :
    0 ≤ side z (R.map fun w => (1-w)/(z-w)).sum := by
  induction R using Multiset.induction_on with
  | empty => simp [side]
  | cons w R ih =>
    obtain ⟨hw,hR⟩ := Multiset.forall_mem_cons.mp hr
    rw [Multiset.map_cons,Multiset.sum_cons,side_add]
    exact add_nonneg (side_ratio hz h0 hw.1 hw.2.le (by simp [hw.1])
      (by simp; linarith [hw.2])).le (ih hR)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma combine_poles (z : ℂ) (R : Multiset ℂ) (hr : ∀ w ∈ R, z ≠ w) :
    (R.map fun w => (1-w)/(z-w)).sum =
      R.card + (1-z)*(R.map fun w => 1/(z-w)).sum := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons w R ih =>
    obtain ⟨hw,hR⟩ := Multiset.forall_mem_cons.mp hr
    simp only [Multiset.map_cons,Multiset.sum_cons,ih hR,Multiset.card_cons,Nat.cast_add,
      Nat.cast_one]
    have he : (1-w)/(z-w)=1+(1-z)*(1/(z-w)) := by
      field_simp [sub_ne_zero.mpr hw]
      ring
    rw [he]
    ring

lemma eulerP_transmit (s : Multiset ℕ) (a : ℕ)
    (ih : ∀ z, (eulerP (a ::ₘ s)).eval z = 0 → NegReal z) (z : ℂ)
    (hz : (eulerP ((a+1) ::ₘ s)).eval z = 0) : NegReal z := by
  by_contra h
  have h0 : z ≠ 0 := by intro he; simp [he,eulerP_zero] at hz
  let P := eulerP (a ::ₘ s)
  have hn : P.eval z ≠ 0 := fun hx => h (ih z hx)
  have hne : P ≠ 0 := by intro he; simp [he] at hn
  have hr : ∀ w ∈ P.roots, NegReal w :=
    fun w hw => ih w ((mem_roots hne).mp hw)
  have hu := combine_poles z P.roots (fun w hw he => h (he ▸ hr w hw))
  rw [← (IsAlgClosed.splits _).eval_derivative_div_eval_of_ne_zero hn] at hu
  have he := congrArg (eval z) (eulerP_step s a)
  rw [eval_mul,hz,mul_zero,eval_add,eval_mul,eval_add,eval_C,eval_mul,eval_C,eval_X,
    eval_mul,eval_mul,eval_X,eval_sub,eval_one,eval_X] at he
  change 0 = ((a:ℂ)+1+s.sum*z)*P.eval z + z*(1-z)*P.derivative.eval z at he
  have hzero : ((a:ℂ)+1)/z + ((s.sum:ℂ)-P.roots.card) +
      (P.roots.map fun w => (1-w)/(z-w)).sum = 0 := by
    rw [hu]
    field_simp
    linear_combination -he
  have hp : 0 < side z (((a:ℂ)+1)/z) := by
    simpa only [sub_zero] using side_ratio (w := 0) (c := (a:ℂ)+1) h h0
      (by simp) (by simp) (by simp) (by simp; positivity)
  have hf := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg hp (side_const z _ _ (eulerP_degree s a))) (side_sum h h0 _ hr)
  rw [← side_add,← side_add,hzero] at hf
  simp [side] at hf

lemma eulerP_neg (s : Multiset ℕ) : ∀ z, (eulerP s).eval z = 0 → NegReal z := by
  induction s using Multiset.induction_on with
  | empty => simp [eulerP_nil]
  | cons a s ih =>
    induction a with
    | zero => rwa [eulerP_cons_zero]
    | succ a h => exact eulerP_transmit s a h

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma farther (z x : ℂ) (hz : 0 ≤ z.re) (hx : NegReal x) : ‖0-x‖ ≤ ‖z-x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm,
    Complex.normSq_apply,Complex.normSq_apply,Complex.sub_re,Complex.sub_re,Complex.sub_im,
    Complex.sub_im,Complex.zero_re,Complex.zero_im,hx.1]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hz hx.2.le,sq_nonneg z.im,sq_nonneg z.re]

lemma prod_farther (z : ℂ) (hz : 0 ≤ z.re) (R : Multiset ℂ) (hr : ∀ x ∈ R, NegReal x) :
    ‖(R.map (0 - ·)).prod‖ ≤ ‖(R.map (z - ·)).prod‖ := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons x R ih =>
    obtain ⟨hx,hR⟩ := Multiset.forall_mem_cons.mp hr
    simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul]
    exact mul_le_mul (farther z x hz hx) (ih hR) (norm_nonneg _) (norm_nonneg _)

lemma eulerP_norm (s : Multiset ℕ) (z : ℂ) (hz : 0 ≤ z.re) : 1 ≤ ‖(eulerP s).eval z‖ := by
  have hne : eulerP s ≠ 0 := by
    intro he
    have hh := eulerP_zero s
    simp [he] at hh
  have hh := (IsAlgClosed.splits (eulerP s)).eval_eq_prod_roots
  rw [← norm_one (α := ℂ),← eulerP_zero s,hh,hh z,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (prod_farther z hz _ fun x hx => eulerP_neg s x ((mem_roots hne).mp hx)) (norm_nonneg _)

lemma eulerP_eval (s : Multiset ℕ) (z : ℂ) : (eulerP s).eval z = aeval z (gen s.sum (counts s)) := by
  rw [aeval_def,← eval_map]
  rfl

lemma euler_disk {s : Multiset ℕ} {w : ℂ} (hd : 2 ≤ s.sum)
    (he : aeval w (radix s) = 0) : ‖w‖ ≤ 2*‖1-w‖ := by
  by_contra! h
  have hw : 0 < ‖w‖ := lt_of_le_of_lt (by positivity) h
  have ht := norm_add_le (1-w) w
  rw [sub_add_cancel,norm_one] at ht
  have ht' := norm_sub_le (1 : ℂ) (1-w)
  rw [sub_sub_cancel,norm_one] at ht'
  have hw' : ‖1-w‖ < 1 := by linarith
  have hw2 := Complex.re_le_norm (1-w)
  rw [Complex.sub_re,Complex.one_re] at hw2
  have hm := eulerP_norm s w (by linarith)
  rw [radix,map_sub,map_pow,map_mul,map_pow,map_sub,map_one,aeval_X,sub_eq_zero,
    ← eulerP_eval] at he
  have heq := congrArg norm he
  rw [norm_pow,norm_mul,norm_pow] at heq
  have hv := pow_le_pow_of_le_one (norm_nonneg _) hw'.le hd
  have hl := le_mul_of_one_le_right (sq_nonneg ‖w‖) hm
  have hs : ‖1-w‖ < ‖w‖ := by linarith
  exact (pow_lt_pow_left₀ hs (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)).not_ge
    ((hl.trans heq.ge).trans hv)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma farther_strict (z x : ℂ) (hn : z ≠ 0) (hz : 0 ≤ z.re) (hx : NegReal x) :
    ‖0-x‖ < ‖z-x‖ := by
  have hh := sq_pos_of_pos (norm_pos_iff.mpr hn)
  rw [Complex.sq_norm,Complex.normSq_apply] at hh
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm,
    Complex.normSq_apply,Complex.normSq_apply,Complex.sub_re,Complex.sub_re,Complex.sub_im,
    Complex.sub_im,Complex.zero_re,Complex.zero_im,hx.1]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hz hx.2.le]

lemma eulerP_strict (s : Multiset ℕ) (hs : (eulerP s).roots ≠ 0)
    (z : ℂ) (hn : z ≠ 0) (hz : 0 ≤ z.re) : 1 < ‖(eulerP s).eval z‖ := by
  have hne : eulerP s ≠ 0 := by intro he; simp [he] at hs
  have hh := (IsAlgClosed.splits (eulerP s)).eval_eq_prod_roots
  have hr : ∀ x ∈ (eulerP s).roots, NegReal x :=
    fun x hx => eulerP_neg s x ((mem_roots hne).mp hx)
  obtain ⟨x,hxx⟩ := Multiset.exists_mem_of_ne_zero hs
  obtain ⟨R,hR⟩ := Multiset.exists_cons_of_mem hxx
  rw [hR] at hr
  obtain ⟨hx,hr⟩ := Multiset.forall_mem_cons.mp hr
  have h0 := congrArg norm (eulerP_zero s)
  rw [hh,hR,Multiset.map_cons,Multiset.prod_cons,norm_mul,norm_mul,norm_one] at h0
  have hp : 0 < ‖(R.map (0 - ·)).prod‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) ?_
    intro he
    rw [← he,mul_zero,mul_zero] at h0
    norm_num at h0
  rw [← h0,hh z,hR,Multiset.map_cons,Multiset.prod_cons,norm_mul,norm_mul]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (farther_strict z x hn hz hx) hp
    |>.trans_le (mul_le_mul_of_nonneg_left (prod_farther z hz R hr) (norm_nonneg _)))
    (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hne))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma MatchAt.euler_nonempty {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u) :
    (eulerP s).roots ≠ 0 ∨ (eulerP t).roots ≠ 0 := by
  by_contra! he
  have aux (r : Multiset ℕ) (hr : (eulerP r).roots = 0) : eulerP r = 1 := by
    have hd := (IsAlgClosed.splits (eulerP r)).natDegree_eq_card_roots
    rw [hr,Multiset.card_zero] at hd
    have hg := eulerP_zero r
    rw [eq_C_of_natDegree_eq_zero hd,eval_C] at hg
    rw [eq_C_of_natDegree_eq_zero hd,hg,map_one]
  apply h.gen_ne
  apply Polynomial.map_injective (Int.castRingHom ℂ)
    (show Function.Injective (fun n : ℤ => (n : ℂ)) from Int.cast_injective)
  exact (aux s he.1).trans (aux t he.2).symm

lemma euler_greater {s : Multiset ℕ} (hs : (eulerP s).roots ≠ 0)
    (hd : 2 ≤ s.sum) {z : ℂ} (he : aeval z (radix s) = 0) :
    ‖z‖^2 < ‖1-z‖^s.sum := by
  rw [radix,map_sub,map_pow,map_mul,map_pow,map_sub,map_one,aeval_X,sub_eq_zero,
    ← eulerP_eval] at he
  have hn : z ≠ 0 := by intro hz; simp [hz] at he
  rcases le_or_gt 0 z.re with hz|hz
  · rw [← norm_pow,← norm_pow,he,norm_mul]
    exact lt_mul_of_one_lt_right (norm_pos_iff.mpr (pow_ne_zero _ hn)) (eulerP_strict s hs z hn hz)
  · have hm : ‖1-z‖^2 = 1+‖z‖^2-2*z.re := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
        Complex.one_re,Complex.one_im]
      ring
    have h1 : 1 ≤ ‖1-z‖ := by linarith [Complex.re_le_norm (1-z),Complex.sub_re 1 z,Complex.one_re]
    exact lt_of_lt_of_le (by linarith : ‖z‖^2 < ‖1-z‖^2) (pow_le_pow_right₀ h1 hd)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma strict_endpoint {P : ℂ[X]} {d : ℕ} (hm : P.Monic) (hd : 0 < P.natDegree)
    (h : ∀ z : ℂ, P.eval z = 0 → ‖z‖^2 < ‖1-z‖^d) :
    ‖P.eval 0‖^2 < ‖P.eval 1‖^d := by
  have hs := IsAlgClosed.splits P
  rw [hs.eval_eq_prod_roots_of_monic hm,hs.eval_eq_prod_roots_of_monic hm]
  rw [hs.natDegree_eq_card_roots] at hd
  have hh : ∀ z ∈ P.roots, ‖z‖^2 < ‖1-z‖^d := fun z hz => h z ((mem_roots hm.ne_zero).mp hz)
  generalize P.roots = R at hh hd ⊢
  induction R using Multiset.induction_on with
  | empty => simp at hd
  | cons z R ih =>
    obtain ⟨hz,hr⟩ := Multiset.forall_mem_cons.mp hh
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,norm_mul,
      norm_mul,zero_sub,norm_neg,mul_pow,mul_pow]
    by_cases he : R = 0
    · simpa [he] using hz
    have hlt := ih hr (Multiset.card_pos.mpr he)
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hz.le hlt (by positivity)
      (lt_of_le_of_lt (by positivity) hz)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma MatchAt.norm_floor_of {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u)
    (hs : (eulerP s).roots ≠ 0) : 2 ≤ ((minpoly ℤ u).eval 1).natAbs := by
  let q := minpoly ℤ u
  let P := q.map (Int.castRingHom ℂ)
  have hm : q.Monic := minpoly.monic h.integral
  have hm' : P.Monic := hm.map _
  have hbound : ∀ w : ℂ, P.eval w = 0 → ‖w‖^2 < ‖1-w‖^s.sum := by
    intro w hw
    have he : aeval w q = 0 := by rw [aeval_def, ← eval_map]; exact hw
    apply euler_greater hs (by have := h.degree_bounds; omega)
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
  have hdeg : 0 < P.natDegree := by
    rw [show P.natDegree = (minpoly ℤ u).natDegree from hm.natDegree_map _]
    have := h.degree_bounds
    omega
  have hlt := strict_endpoint hm' hdeg hbound
  rw [h0,h1,one_pow] at hlt
  by_contra! he
  have hv : ((q.eval 1).natAbs : ℝ) ≤ 1 := by exact_mod_cast (Nat.le_of_lt_succ he)
  exact hlt.not_ge (pow_le_one₀ (by positivity) hv)

lemma MatchAt.norm_floor {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u) :
    2 ≤ ((minpoly ℤ u).eval 1).natAbs := by
  rcases h.euler_nonempty with hs|ht
  · exact h.norm_floor_of hs
  · exact h.flip.norm_floor_of ht

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma neg_norm (x : ℂ) (hx : NegReal x) : ‖1-x‖ = 1+‖x‖ := by
  have he : x = (x.re : ℂ) := by apply Complex.ext <;> simp [hx.1]
  conv_lhs => rw [he,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by linarith [hx.2] : 0 < 1-x.re)]
  conv_rhs => rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_neg hx.2]
  ring

lemma upper_far (z : ℂ) {B : ℝ} (h1 : 1 ≤ B) (hz : ‖z‖ ≤ B)
    (R : Multiset ℂ) (hr : ∀ x ∈ R, NegReal x) :
    ‖(R.map (z - ·)).prod‖ ≤ B^R.card * ‖(R.map (1 - ·)).prod‖ := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons x R ih =>
    obtain ⟨hx,hR⟩ := Multiset.forall_mem_cons.mp hr
    have hh : ‖z-x‖ ≤ B*‖1-x‖ := by
      rw [neg_norm x hx,mul_add,mul_one]
      exact (norm_sub_le _ _).trans (add_le_add hz (le_mul_of_one_le_left (norm_nonneg _) h1))
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,norm_mul,
      norm_mul,Multiset.card_cons,pow_succ']
    apply (mul_le_mul hh (ih hR) (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).trans
    exact le_of_eq (by ring)

lemma eulerP_upper (s : Multiset ℕ) (z : ℂ) {B : ℝ} (h1 : 1 ≤ B) (hz : ‖z‖ ≤ B) :
    ‖(eulerP s).eval z‖ ≤ B^(eulerP s).roots.card * ‖(eulerP s).eval 1‖ := by
  have hne : eulerP s ≠ 0 := by
    intro he
    have hh := eulerP_zero s
    simp [he] at hh
  have hh := (IsAlgClosed.splits (eulerP s)).eval_eq_prod_roots
  rw [hh,hh 1,norm_mul,norm_mul,mul_left_comm (B^_)]
  exact mul_le_mul_of_nonneg_left
    (upper_far z h1 hz _ fun x hx => eulerP_neg s x ((mem_roots hne).mp hx)) (norm_nonneg _)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma ladder_tail_bound (s : Multiset ℕ) (a : ℕ) :
    (ladder (a ::ₘ s) (a ::ₘ s).sum : ℝ) ≤ ((a:ℝ)+s.sum)^s.sum := by
  have hh : 1 ≤ (denominator s : ℤ) := denom_pos s
  have ht := top_count (a ::ₘ s)
  rw [gen_at_one,show denominator (a ::ₘ s) = a.factorial * denominator s by
    simp [denominator],Nat.cast_mul] at ht
  change ladder _ _ * _ = _ at ht
  have hl := ladder_nn (a ::ₘ s) (a ::ₘ s).sum
  let x := ladder (a ::ₘ s) (a ::ₘ s).sum
  have he : x ≤ (((a+s.sum).descFactorial s.sum : ℕ) : ℤ) := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < a.factorial by positivity)
    have hd := Nat.factorial_mul_descFactorial (show s.sum ≤ a+s.sum by omega)
    rw [Nat.add_sub_cancel] at hd
    rw [← Nat.cast_mul,hd,← Multiset.sum_cons,← ht]
    change (a.factorial : ℤ) * x ≤ x * _
    rw [mul_comm _ x,← mul_assoc]
    exact le_mul_of_one_le_right (mul_nonneg hl (by positivity)) hh
  have h1 := he.trans (Int.ofNat_le.mpr (Nat.descFactorial_le_pow _ _))
  have hn := (Int.cast_le (R := ℝ)).mpr h1
  rw [Int.cast_natCast,Nat.cast_pow,Nat.cast_add] at hn
  exact hn

lemma eulerP_one (s : Multiset ℕ) : ‖(eulerP s).eval 1‖ = (ladder s s.sum : ℝ) := by
  have hh := eval_map_apply (p := gen s.sum (counts s)) (Int.castRingHom ℂ) 1
  rw [map_one,gen_at_one] at hh
  rw [eulerP,hh]
  exact ladder_norm _ _

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma double_side {s : Multiset ℕ} {w : ℂ} (hd : 2 ≤ s.sum)
    (he : aeval w (radix s) = 0) : 1 ≤ 2*‖1-w‖ := by
  by_contra! hn
  have hr := Complex.re_le_norm (1-w)
  rw [Complex.sub_re,Complex.one_re] at hr
  have hs := eulerP_norm s w (by linarith)
  rw [radix,map_sub,map_pow,map_mul,map_pow,map_sub,map_one,aeval_X,sub_eq_zero,
    ← eulerP_eval] at he
  have hh := congrArg norm he
  rw [norm_pow,norm_mul,norm_pow] at hh
  have hm := pow_le_pow_of_le_one (norm_nonneg (1-w)) (by linarith) hd
  have hg := le_mul_of_one_le_right (sq_nonneg ‖w‖) hs
  have ht := norm_add_le (1-w) w
  rw [sub_add_cancel,norm_one] at ht
  exact (pow_lt_pow_left₀ (by linarith : ‖1-w‖ < ‖w‖) (norm_nonneg _)
    (by decide : (2:ℕ) ≠ 0)).not_ge ((hg.trans hh.ge).trans hm)

lemma euler_ratio {s : Multiset ℕ} {w : ℂ} (hd : 2 ≤ s.sum)
    {a : ℕ} (ha : a ∈ s) (he : aeval w (radix s) = 0) :
    ‖1-w‖^a ≤ ‖w‖^2 * (2*(s.sum:ℝ))^(s.sum-a) := by
  have hb := double_side hd he
  have hw := euler_disk hd he
  have hz : 0 < ‖1-w‖ := by linarith
  have hu := eulerP_upper s w hb hw
  rw [eulerP_one] at hu
  rw [radix,map_sub,map_pow,map_mul,map_pow,map_sub,map_one,aeval_X,sub_eq_zero,
    ← eulerP_eval] at he
  have hh := congrArg norm he
  rw [norm_pow,norm_mul,norm_pow] at hh
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.sum_cons,Nat.add_sub_cancel_left,Nat.cast_add]
  rw [Multiset.sum_cons,pow_add] at hh
  apply le_of_mul_le_mul_right _ (pow_pos hz r.sum)
  rw [hh]
  have he' := hu.trans (mul_le_mul (pow_le_pow_right₀ hb (eulerP_degree r a))
    (ladder_tail_bound r a) (by linarith [ladder_big (a ::ₘ r)]) (by positivity))
  refine (mul_le_mul_of_nonneg_left he' (sq_nonneg _)).trans ?_
  rw [mul_pow,mul_pow]
  exact le_of_eq (by ring)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma ratio_endpoint {P : ℂ[X]} {a : ℕ} {B : ℝ} (hm : P.Monic) (hb : 0 ≤ B)
    (h : ∀ z : ℂ, P.eval z = 0 → ‖1-z‖^a ≤ ‖z‖^2 * B) :
    ‖P.eval 1‖^a ≤ ‖P.eval 0‖^2 * B^P.natDegree := by
  have hs := IsAlgClosed.splits P
  rw [hs.eval_eq_prod_roots_of_monic hm,hs.eval_eq_prod_roots_of_monic hm,
    hs.natDegree_eq_card_roots]
  have hh : ∀ z ∈ P.roots, ‖1-z‖^a ≤ ‖z‖^2 * B := fun z hz => h z ((mem_roots hm.ne_zero).mp hz)
  generalize P.roots = R at hh ⊢
  induction R using Multiset.induction_on with
  | empty => simp
  | cons z R ih =>
    obtain ⟨hz,hr⟩ := Multiset.forall_mem_cons.mp hh
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,norm_mul,
      norm_mul,zero_sub,norm_neg,mul_pow,mul_pow,Multiset.card_cons,pow_succ']
    exact (mul_le_mul hz (ih hr) (by positivity) (by positivity)).trans (le_of_eq (by ring))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma MatchAt.norm_tail_power {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u)
    {a : ℕ} (ha : a ∈ s) :
    ((minpoly ℤ u).eval 1).natAbs^a ≤ (2*s.sum)^((s.sum-a)*(minpoly ℤ u).natDegree) := by
  let q := minpoly ℤ u
  let P := q.map (Int.castRingHom ℂ)
  have hm : q.Monic := minpoly.monic h.integral
  have hm' : P.Monic := hm.map _
  have hbound : ∀ w : ℂ, P.eval w = 0 → ‖1-w‖^a ≤ ‖w‖^2 * (2*(s.sum:ℝ))^(s.sum-a) := by
    intro w hw
    have he : aeval w q = 0 := by rw [aeval_def, ← eval_map]; exact hw
    apply euler_ratio (by have := h.degree_bounds; omega) ha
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
  have hh := ratio_endpoint hm' (by positivity) hbound
  rw [h0,h1,one_pow,one_mul,← pow_mul,show P.natDegree = q.natDegree from hm.natDegree_map _] at hh
  exact_mod_cast hh

lemma MatchAt.norm_tail {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u)
    {a : ℕ} (ha : a ∈ s) :
    a ≤ (s.sum.log2+2)*((s.sum-a)*(minpoly ℤ u).natDegree) := by
  apply (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp
  rw [pow_mul]
  have hb : 2*s.sum ≤ 2^(s.sum.log2+2) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ Nat.lt_log2_self.le
  exact (Nat.pow_le_pow_left h.norm_floor a).trans ((h.norm_tail_power ha).trans
    (Nat.pow_le_pow_left hb _))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma eulerP_deg_le (s : Multiset ℕ) (a : ℕ) :
    (eulerP (a ::ₘ s)).natDegree ≤ s.sum := by
  rw [(IsAlgClosed.splits _).natDegree_eq_card_roots]
  exact eulerP_degree _ _

lemma xDeriv_coeff (P : ℂ[X]) (k : ℕ) :
    (X*P.derivative).coeff k = P.coeff k * k := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]

lemma eulerP_rise (s : Multiset ℕ) (a b : ℕ) :
    ((b:ℂ)+1) * (eulerP (a ::ₘ (b+1) ::ₘ s)).coeff ((b ::ₘ s).sum+1) =
    ((a:ℂ)-b) * (eulerP (a ::ₘ b ::ₘ s)).coeff (b ::ₘ s).sum := by
  let k := (b ::ₘ s).sum
  have hh := congrArg (fun P : ℂ[X] => P.coeff (k+1)) (eulerP_step (a ::ₘ s) b)
  rw [Multiset.cons_swap (b+1) a,Multiset.cons_swap b a] at hh
  have hz : (eulerP (a ::ₘ b ::ₘ s)).coeff (k+1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (eulerP_deg_le _ _))
  rw [coeff_C_mul,add_mul (C _),coeff_add,coeff_add,coeff_C_mul,mul_assoc,coeff_C_mul,
    coeff_X_mul,hz,mul_zero,zero_add,mul_assoc,coeff_X_mul,sub_mul,one_mul,coeff_sub,
    coeff_derivative,hz,zero_mul,xDeriv_coeff] at hh
  rw [hh]
  simp only [k,Multiset.sum_cons,Nat.cast_add]
  ring

lemma eulerP_top (s : Multiset ℕ) (a : ℕ) (hs : ∀ b ∈ s, b ≤ a) :
    (eulerP (a ::ₘ s)).coeff s.sum ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty =>
    change (eulerP {a}).coeff 0 ≠ 0
    rw [coeff_zero_eq_eval_zero,eulerP_zero]
    exact one_ne_zero
  | cons b s ih =>
    obtain ⟨hb,hss⟩ := Multiset.forall_mem_cons.mp hs
    specialize ih hss
    clear hs
    induction b with
    | zero =>
      rw [Multiset.cons_swap a 0,eulerP_cons_zero,Multiset.sum_cons,zero_add]
      exact ih
    | succ b ihb =>
      have h1 : (a:ℂ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : a ≠ b))
      have hh := (eulerP_rise s a b).trans_ne (mul_ne_zero h1 (ihb (by omega)))
      rw [show ((b+1) ::ₘ s).sum = (b ::ₘ s).sum+1 by simp; omega]
      exact right_ne_zero_of_mul hh

lemma eulerP_card (s : Multiset ℕ) (a : ℕ) (hs : ∀ b ∈ s, b ≤ a) :
    (eulerP (a ::ₘ s)).roots.card = s.sum := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots]
  exact le_antisymm (eulerP_deg_le _ _) (le_natDegree_of_ne_zero (eulerP_top s a hs))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma rootHalf (w x : ℂ) (hw : 0 ≤ w.re) (hx : NegReal x) :
    2*‖w‖*‖0-x‖ ≤ ‖w-x‖^2 := by
  rw [zero_sub,norm_neg]
  have he : ‖w-x‖^2 = ‖w‖^2 + ‖x‖^2 - 2*w.re*x.re := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,hx.1]
    ring
  rw [he]
  nlinarith [sq_nonneg (‖w‖-‖x‖),mul_nonpos_of_nonneg_of_nonpos hw hx.2.le]

lemma prodHalf (w : ℂ) (hw : 0 ≤ w.re) (R : Multiset ℂ) (hr : ∀ x ∈ R, NegReal x) :
    (2*‖w‖)^R.card * ‖(R.map (0 - ·)).prod‖ ≤ ‖(R.map (w - ·)).prod‖^2 := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons x R ih =>
    obtain ⟨hx,hh⟩ := Multiset.forall_mem_cons.mp hr
    rw [Multiset.card_cons,pow_succ',Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,
      Multiset.prod_cons,norm_mul,norm_mul,mul_pow ‖w-x‖ _ 2,mul_mul_mul_comm]
    exact mul_le_mul (rootHalf w x hw hx) (ih hh) (by positivity) (by positivity)

lemma eulerP_lc (s : Multiset ℕ) : 1 ≤ ‖(eulerP s).leadingCoeff‖ := by
  have hz : gen s.sum (counts s) ≠ 0 := by
    intro hh
    have := gen_const s
    simp [hh] at this
  have hc : 1 ≤ (gen s.sum (counts s)).leadingCoeff.natAbs :=
    Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hz)
  rw [eulerP,leadingCoeff_map_of_injective
    (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective),
    Int.coe_castRingHom,Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact_mod_cast hc

lemma eulerP_half (s : Multiset ℕ) (w : ℂ) (hw : 0 ≤ w.re) :
    (2*‖w‖)^(eulerP s).roots.card ≤ ‖(eulerP s).eval w‖^2 := by
  have hn : eulerP s ≠ 0 := by
    intro hh
    have := eulerP_zero s
    simp [hh] at this
  have hr : ∀ x ∈ (eulerP s).roots, NegReal x :=
    fun x hx => eulerP_neg s x ((mem_roots hn).mp hx)
  have he := (IsAlgClosed.splits (eulerP s)).eval_eq_prod_roots
  have h0 := congrArg norm (eulerP_zero s)
  rw [he,norm_mul,norm_one] at h0
  have h1 := mul_le_mul_of_nonneg_left (prodHalf w hw _ hr)
    (norm_nonneg (eulerP s).leadingCoeff)
  rw [mul_left_comm,h0,mul_one] at h1
  rw [he,norm_mul,mul_pow _ _ 2]
  exact h1.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (eulerP_lc s) (by decide : (2:ℕ) ≠ 0))
    (by positivity))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma eulerP_spread (s : Multiset ℕ) {w : ℂ}
    (hd : (eulerP s).roots.card+2 ≤ s.sum) (he : aeval w (radix s) = 0) :
    2^(eulerP s).roots.card * ‖w‖^((eulerP s).roots.card+4) ≤ ‖1-w‖^(2*s.sum) := by
  let k := (eulerP s).roots.card
  rw [pow_add,← mul_assoc,← mul_pow,mul_comm (2:ℕ),pow_mul]
  rcases le_or_gt 0 w.re with hw|hw
  · rw [radix,map_sub,map_pow,map_mul,map_pow,map_sub,map_one,aeval_X,sub_eq_zero,
      ← eulerP_eval] at he
    rw [← norm_pow (1-w) s.sum,he,norm_mul,mul_pow _ _ 2,norm_pow,← pow_mul ‖w‖ 2 2]
    rw [mul_comm ((‖w‖:ℝ)^(2*2))]
    exact mul_le_mul_of_nonneg_right (eulerP_half s w hw) (by positivity)
  · have hm : ‖1-w‖^2 = 1+‖w‖^2-2*w.re := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
        Complex.one_re,Complex.one_im]
      ring
    have hl : 2*‖w‖ ≤ ‖1-w‖^2 := by nlinarith [sq_nonneg (‖w‖-1)]
    have h1 : 1 ≤ ‖1-w‖^2 := by linarith [sq_nonneg ‖w‖]
    have h2 : ‖w‖^2 ≤ ‖1-w‖^2 := by linarith
    rw [← pow_mul,mul_comm s.sum 2,pow_mul]
    apply le_trans _ (pow_le_pow_right₀ h1 hd)
    rw [pow_add (‖1-w‖^2) (eulerP s).roots.card 2,show (4:ℕ)=2*2 by decide,pow_mul ‖w‖ 2]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hl _)
      (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity)

lemma prod_spread (R : Multiset ℂ) {k d : ℕ}
    (h : ∀ w ∈ R, (2:ℝ)^k * ‖w‖^(k+4) ≤ ‖1-w‖^(2*d)) :
    2^(k*R.card) * ‖(R.map (0 - ·)).prod‖^(k+4) ≤ ‖(R.map (1 - ·)).prod‖^(2*d) := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons w R ih =>
    obtain ⟨hw,hr⟩ := Multiset.forall_mem_cons.mp h
    rw [Multiset.card_cons,mul_add,mul_one,add_comm (k*R.card),pow_add,
      Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,
      norm_mul,norm_mul,zero_sub,norm_neg,mul_pow ‖w‖,mul_pow ‖1-w‖,mul_mul_mul_comm]
    exact mul_le_mul hw (ih hr) (by positivity) (by positivity)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma prod_at_root {P : ℂ[X]} {k d : ℕ} {z : ℂ} (hm : P.Monic)
    (h : ∀ w ∈ P.roots, (2:ℝ)^k * ‖w‖^(k+4) ≤ ‖1-w‖^(2*d))
    (hz : z ∈ P.roots) (hu : ‖z‖^4 ≤ ‖1-z‖^(2*d)) :
    2^(k*(P.natDegree-1)) * ‖P.eval 0‖^(k+4) ≤ ‖P.eval 1‖^(2*d) * ‖z‖^k := by
  have hs := IsAlgClosed.splits P
  rw [hs.eval_eq_prod_roots_of_monic hm,hs.eval_eq_prod_roots_of_monic hm,
    hs.natDegree_eq_card_roots]
  obtain ⟨R,hR⟩ := Multiset.exists_cons_of_mem hz
  rw [hR] at h ⊢
  rw [Multiset.card_cons,Nat.add_sub_cancel,Multiset.map_cons,Multiset.map_cons,
    Multiset.prod_cons,Multiset.prod_cons,zero_sub,norm_mul,norm_neg,norm_mul,
    mul_pow ‖z‖,mul_pow ‖1-z‖,pow_add ‖z‖]
  have hr := prod_spread R (Multiset.forall_mem_cons.mp h).2
  calc
    _ = ‖z‖^4 * (2^(k*R.card)*‖(R.map (0 - ·)).prod‖^(k+4)) * ‖z‖^k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hu hr (by positivity) (by positivity))
      (by positivity)

lemma root_lower_four {s : Multiset ℕ} {z : ℂ} (hd : 2 ≤ s.sum) (he : aeval z (radix s) = 0) :
    ‖z‖^4 ≤ ‖1-z‖^(2*s.sum) := by
  rw [radix,map_sub,map_pow,map_mul,map_pow,map_sub,map_one,aeval_X,sub_eq_zero,
    ← eulerP_eval] at he
  rw [mul_comm 2 s.sum,pow_mul,show (4:ℕ)=2*2 by decide,pow_mul ‖z‖]
  apply pow_le_pow_left₀ (by positivity)
  rcases le_or_gt 0 z.re with hz|hz
  · rw [← norm_pow (1-z),he,norm_mul,norm_pow]
    exact le_mul_of_one_le_right (by positivity) (eulerP_norm _ _ hz)
  · have hm : ‖1-z‖^2 = 1+‖z‖^2-2*z.re := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
        Complex.one_re,Complex.one_im]
      ring
    have h1 : 1 ≤ ‖1-z‖ := by linarith [Complex.re_le_norm (1-z),Complex.sub_re 1 z,Complex.one_re]
    exact le_trans (by linarith : ‖z‖^2 ≤ ‖1-z‖^2) (pow_le_pow_right₀ h1 hd)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma MatchAt.norm_euler {s t : Multiset ℕ} {u : ℝ} {k : ℕ} (h : MatchAt s t u)
    (hk : (eulerP s).roots.card = k) (hd : k+2 ≤ s.sum) :
    2^(k*(minpoly ℤ u).natDegree) ≤ ((minpoly ℤ u).eval 1).natAbs^(2*s.sum) ∧
    (2:ℝ)^(k*((minpoly ℤ u).natDegree-1)) ≤
      (((minpoly ℤ u).eval 1).natAbs : ℝ)^(2*s.sum)*u^k := by
  let q := minpoly ℤ u
  let P := q.map (Int.castRingHom ℂ)
  have hm : q.Monic := minpoly.monic h.integral
  have hm' : P.Monic := hm.map _
  have hP : P.eval (u : ℂ) = 0 := by
    have hv := congrArg (Complex.ofRealHom) (minpoly.aeval ℤ u)
    simp only [map_zero, aeval_def, ← eval_map, ← eval_map_apply, Polynomial.map_map] at hv
    exact hv
  have hz := (mem_roots hm'.ne_zero).mpr (show IsRoot P (u:ℂ) from hP)
  have hrad (w : ℂ) (hw : w ∈ P.roots) : aeval w (radix s) = 0 := by
    have he : aeval w q = 0 := by
      rw [aeval_def, ← eval_map]
      exact (mem_roots hm'.ne_zero).mp hw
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
  have hb : ∀ w ∈ P.roots, (2:ℝ)^k * ‖w‖^(k+4) ≤ ‖1-w‖^(2*s.sum) := by
    intro w hw
    rw [← hk]
    exact eulerP_spread _ (by omega) (hrad w hw)
  have hdq : P.natDegree = q.natDegree := hm.natDegree_map _
  constructor
  · have ha := prod_spread P.roots hb
    have hs := IsAlgClosed.splits P
    rw [← hs.eval_eq_prod_roots_of_monic hm',← hs.eval_eq_prod_roots_of_monic hm',
      ← hs.natDegree_eq_card_roots,hdq,h0,h1,one_pow,mul_one] at ha
    exact_mod_cast ha
  · have ha := prod_at_root hm' hb hz (root_lower_four (by omega) (hrad _ hz))
    rw [h0,h1,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.hu,hdq] at ha
    exact ha

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma chooseExponential {x : ℝ} (hx : 1 ≤ x) {n k : ℕ} (h : k*x ≤ (n:ℝ)) :
    x^k ≤ n.choose k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ] at h
    cases n with
    | zero =>
      rw [Nat.cast_zero] at h
      nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    | succ n =>
      rw [Nat.cast_succ] at h
      have he := ih (n:=n) (by linarith)
      have ha := Nat.add_one_mul_choose_eq n k
      apply le_of_mul_le_mul_right _ (by positivity : 0 < ((k+1:ℕ):ℝ))
      rw [← Nat.cast_mul,← ha,pow_succ,mul_assoc,Nat.cast_mul,Nat.cast_succ,Nat.cast_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)+1))
      rw [mul_comm ((n:ℝ)+1),mul_comm x]
      exact mul_le_mul_of_nonneg_left h (pow_nonneg (zero_le_one.trans hx) _)

lemma ladder_tail_low (s : Multiset ℕ) (a : ℕ) (hs : ∀ e ∈ s, e ≤ a) :
    (2:ℝ)^s.sum ≤ ladder (a ::ₘ s) (a ::ₘ s).sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using ladder_big ({a} : Multiset ℕ)
  | cons e s ih =>
    obtain ⟨he,hh⟩ := Multiset.forall_mem_cons.mp hs
    rw [Multiset.cons_swap a e,ladder_cons_top,Int.cast_mul,Int.cast_natCast,← Nat.choose_symm_add,
      Multiset.sum_cons,pow_add]
    have hle : e*2 ≤ e+(a ::ₘ s).sum := by rw [Multiset.sum_cons]; omega
    have hc := chooseExponential (n:=e+(a ::ₘ s).sum) (k:=e)
      (by norm_num : (1:ℝ) ≤ 2) (by exact_mod_cast hle)
    exact mul_le_mul hc (ih hh) (by positivity) (by positivity)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma root_one_sq (w x : ℂ) (hw : 1 ≤ ‖w‖) (hp : 0 ≤ w.re) (hx : NegReal x) :
    ‖1-x‖^2 ≤ 2*‖w-x‖^2 := by
  rw [neg_norm _ hx]
  have he : ‖w-x‖^2 = ‖w‖^2 + ‖x‖^2 - 2*w.re*x.re := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,hx.1]
    ring
  rw [he]
  nlinarith [sq_nonneg (‖x‖-1),mul_nonpos_of_nonneg_of_nonpos hp hx.2.le]

lemma prod_one_sq (w : ℂ) (hw : 1 ≤ ‖w‖) (hp : 0 ≤ w.re)
    (R : Multiset ℂ) (hr : ∀ x ∈ R, NegReal x) :
    ‖(R.map (1 - ·)).prod‖^2 ≤ 2^R.card * ‖(R.map (w - ·)).prod‖^2 := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons x R ih =>
    obtain ⟨hx,hh⟩ := Multiset.forall_mem_cons.mp hr
    rw [Multiset.card_cons,pow_succ' (2:ℝ) R.card,Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,
      Multiset.prod_cons,norm_mul,norm_mul,mul_pow ‖1-x‖,mul_pow ‖w-x‖,mul_mul_mul_comm]
    exact mul_le_mul (root_one_sq w x hw hp hx) (ih hh) (by positivity) (by positivity)

lemma eulerP_lower (s : Multiset ℕ) (w : ℂ) (hw : 1 ≤ ‖w‖) (hp : 0 ≤ w.re) :
    ‖(eulerP s).eval 1‖^2 ≤ 2^(eulerP s).roots.card * ‖(eulerP s).eval w‖^2 := by
  have hn : eulerP s ≠ 0 := by intro he; have := eulerP_zero s; simp [he] at this
  have hr : ∀ x ∈ (eulerP s).roots, NegReal x :=
    fun x hx => eulerP_neg s x ((mem_roots hn).mp hx)
  have he := (IsAlgClosed.splits (eulerP s)).eval_eq_prod_roots
  rw [he,he w,norm_mul,norm_mul,mul_pow,mul_pow _ _ 2,mul_left_comm ((2:ℝ)^_)]
  exact mul_le_mul_of_nonneg_left (prod_one_sq w hw hp _ hr) (by positivity)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma wide_two {d : ℕ} : 2*d ≤ 2^(d.log2+2) := by
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ Nat.lt_log2_self.le

lemma wide_three {d : ℕ} : 3*d ≤ 2^(d.log2+3) := by
  rw [pow_succ']
  have := wide_two (d:=d)
  omega
end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}

lemma MatchAt.shared_eval (h : MatchAt s t u) :
    ∃ w : ℂ, 1 ≤ ‖w‖ ∧ aeval w (radix s) = 0 ∧ (eulerP s).eval w = (eulerP t).eval w := by
  obtain ⟨w,hw,hz⟩ := unit_outside (minpoly.monic h.integral)
    (minpoly.natDegree_pos h.integral) (factor_unit h.left_dvd)
  have transfer (P : ℤ[X]) (hp : minpoly ℤ u ∣ P) : aeval w P = 0 := by
    obtain ⟨R,rfl⟩ := hp
    rw [map_mul,hz,zero_mul]
  have he := transfer _ h.left_dvd
  have hf := transfer _ h.flip.left_dvd
  refine ⟨w,hw,he,?_⟩
  rw [radix,map_sub,map_pow,map_mul,map_pow,map_sub,map_one,aeval_X,sub_eq_zero,
    ← eulerP_eval] at he hf
  rw [h.hd] at he
  have hw' : w ≠ 0 := by rintro rfl; norm_num at hw
  exact mul_left_cancel₀ (pow_ne_zero 2 hw') (he.symm.trans hf)

lemma wide_upper (a : ℕ) (s : Multiset ℕ) (w : ℂ) (hw : ‖w‖ ≤ 3) :
    ‖(eulerP (a ::ₘ s)).eval w‖ ≤ (3*((a ::ₘ s).sum:ℝ))^s.sum := by
  have ht := eulerP_upper (a ::ₘ s) w (by norm_num : (1:ℝ) ≤ 3) hw
  rw [eulerP_one] at ht
  rw [mul_pow,Multiset.sum_cons,Nat.cast_add]
  have hn := ladder_big (a ::ₘ s)
  exact ht.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) (eulerP_degree s a))
    (ladder_tail_bound s a) (by linarith) (by positivity))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def negTerm (P : ℚ → ℚ) (w : ℂ) (i : ℕ) : ℂ := (P (-(i:ℚ)) : ℂ) * (w⁻¹)^i

lemma neg_shift {P : ℚ → ℚ} {w z : ℂ} (hz : HasSum (negTerm P w) z) :
    HasSum (negTerm (fwdDiff 1 P) w) ((P 1:ℂ) + w⁻¹*z - z) := by
  have hh : HasSum (fun i : ℕ => (P (-(i:ℚ)+1):ℂ) * (w⁻¹)^i) ((P 1:ℂ) + w⁻¹*z) := by
    apply (hasSum_nat_add_iff' 1).mp
    simp only [Finset.sum_range_one,Nat.cast_zero,neg_zero,zero_add,pow_zero,mul_one,
      add_sub_cancel_left]
    refine (hz.mul_left w⁻¹).congr_fun fun i => ?_
    rw [negTerm,Nat.cast_succ,show -((i:ℚ)+1)+1= -i by ring,pow_succ]
    ring
  refine (hh.sub hz).congr_fun fun i => ?_
  simp only [negTerm,fwdDiff,Rat.cast_sub,sub_mul]

lemma neg_gen {d : ℕ} {P : ℚ → ℚ} {f : ℕ → ℤ} {w z : ℂ} (hw : w ≠ 0)
    (hf : ∀ i : ℕ, (f i : ℚ) = P ((i:ℚ)+1)) (hp : (fwdDiff 1)^[d+1] P = 0)
    (hz : HasSum (negTerm P w) z) :
    w * aeval w (gen d f) = -(1-w)^(d+1)*z := by
  induction d generalizing P f z with
  | zero =>
    have ht := neg_shift hz
    change fwdDiff 1 P = 0 at hp
    rw [hp,show negTerm 0 w = 0 by ext i; simp [negTerm]] at ht
    have he := ht.unique hasSum_zero
    have h0 := hf 0
    rw [Nat.cast_zero,zero_add] at h0
    simp only [gen,aeval_C,algebraMap_int_eq,Int.coe_castRingHom]
    rw [← h0,Rat.cast_intCast] at he
    field_simp at he
    linear_combination he
  | succ d ih =>
    rw [Function.iterate_succ_apply] at hp
    have hg : ∀ i : ℕ, ((fwdDiff 1 f i:ℤ):ℚ) = fwdDiff 1 P ((i:ℚ)+1) := by
      intro i
      simp only [fwdDiff,Int.cast_sub,hf,Nat.cast_succ]
    have he := ih hg hp (neg_shift hz)
    have h0 := hf 0
    rw [Nat.cast_zero,zero_add] at h0
    rw [← h0,Rat.cast_intCast] at he
    simp only [gen,map_add,map_mul,map_pow,map_sub,map_one,aeval_X,aeval_C,
      algebraMap_int_eq,Int.coe_castRingHom]
    rw [he,pow_succ _ (d+1)]
    field_simp
    ring

lemma neg_radix {s : Multiset ℕ} {w z : ℂ} (hw : w ≠ 0) (h1 : w ≠ 1)
    (he : aeval w (radix s) = 0) (hz : HasSum (negTerm (sigPoly s).eval w) z) :
    1 = w*(w-1)*z := by
  have hf : ∀ i : ℕ, (counts s i:ℚ) = (sigPoly s).eval ((i:ℚ)+1) := by
    intro i
    rw [← Nat.cast_succ,sigPoly_eval_nat s (by omega)]
    simp [counts]
  have ha := neg_gen hw hf (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
    (Nat.lt_succ_of_le (count_degree s))) hz
  rw [radix,map_sub,map_pow,map_mul,map_pow,map_sub,map_one,aeval_X,sub_eq_zero] at he
  apply mul_left_cancel₀ (pow_ne_zero s.sum (sub_ne_zero.mpr (Ne.symm h1)))
  rw [pow_succ] at ha
  linear_combination he + w * ha

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def backCount (s : Multiset ℕ) (m : ℕ) : ℕ := (s.map (fun e => m.choose e)).prod

lemma backCount_cons (s : Multiset ℕ) (m e : ℕ) :
    backCount (e ::ₘ s) m = m.choose e * backCount s m := by simp [backCount]

lemma backCount_zero {s : Multiset ℕ} {a m : ℕ} (ha : a ∈ s) (hm : m < a) :
    backCount s m = 0 := by
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [backCount_cons,Nat.choose_eq_zero_of_lt hm,zero_mul]

lemma prod_negative (m e : ℕ) :
    (∏ i ∈ Finset.range e, (-(m:ℚ)+i)) = (-1:ℚ)^e * m.descFactorial e := by
  rcases lt_or_ge m e with hl|hl
  · rw [Finset.prod_eq_zero (Finset.mem_range.mpr hl) (by ring),
      Nat.descFactorial_eq_factorial_mul_choose,Nat.choose_eq_zero_of_lt hl,mul_zero,
      Nat.cast_zero,mul_zero]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.prod_range_succ,ih (by omega),Nat.descFactorial_succ,Nat.cast_mul,
      Nat.cast_sub (by omega),pow_succ]
    ring

lemma negative_eval (s : Multiset ℕ) (m : ℕ) :
    (sigPoly s).eval (-(m:ℚ)) = (-1:ℚ)^s.sum * backCount s m := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPoly,backCount]
  | cons e s ih =>
    rw [backCount_cons,Multiset.sum_cons,pow_add,Nat.cast_mul]
    simp only [sigPoly,Multiset.map_cons,Multiset.prod_cons,eval_mul,eval_prod,eval_add,
      eval_X,eval_C] at ih ⊢
    rw [prod_negative,ih,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
    have hn : (e.factorial:ℚ) ≠ 0 := by positivity
    field_simp

lemma norm_negTerm (s : Multiset ℕ) (m : ℕ) (w : ℂ) :
    ‖negTerm (sigPoly s).eval w m‖ = (backCount s m:ℝ) / ‖w‖^m := by
  rw [negTerm,negative_eval,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,
    Rat.cast_natCast,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,
    one_mul,Complex.norm_natCast,norm_pow,norm_inv,inv_pow,div_eq_mul_inv]
end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def backH (g : ℕ) := 2*g^2 + 3
def backJ (g : ℕ) := 2*g
def backT (g : ℕ) := backJ g * 2^(g+1)
lemma backH_eq {g : ℕ} (hg : 2 ≤ g) :
    backH g = (backJ g+2)*(g-1)+5 := by
  unfold backJ backH
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [show 2+k-1=1+k by omega]
  ring

lemma backH_le {g : ℕ} (hg : 2 ≤ g) : backH g ≤ (g+1)*backJ g := by
  unfold backJ backH
  nlinarith

lemma backT_pow {H T : ℕ} (hh : 2 ≤ H) (ht : 2*H ≤ T) : 4*H < 2^T := by
  suffices 2*T < 2^T by omega
  have hl : 4 ≤ T := by omega
  clear ht
  induction T,hl using Nat.le_induction with
  | base => decide
  | succ T h ih => rw [pow_succ]; omega

lemma square_step {m k : ℕ} (hm : 0 < m) (hk : 2*k ≤ m) :
    (m+1)^k ≤ 2*m^k := by
  have h := reverse_bernoulli (k:=k) hm
  have hl : 2*(k:ℝ) ≤ m := by exact_mod_cast hk
  have he : ((m:ℝ)+1)^k ≤ 2*m^k := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ)+1)
    nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ ((m:ℝ)+1)^k),
      show 0 ≤ ((m:ℝ)+1)^k by positivity]
  exact_mod_cast he

lemma back_size {m H T : ℕ} (hh : 2 ≤ H) (ht : 2*H ≤ T) (hm : 2*H*T ≤ m) :
    m^(H*T) ≤ (T+1)^m := by
  induction m,hm using Nat.le_induction with
  | base =>
    have hl : 2*H*T ≤ (T+1)^2 := by nlinarith
    apply (Nat.pow_le_pow_left hl _).trans
    rw [← pow_mul,mul_assoc]
  | succ m h ih =>
    rw [pow_succ' (T+1) m]
    have ht0 : 0 < T := by omega
    have he : 0 < 2*H*T := by positivity
    exact (square_step (he.trans_le h) (by rwa [← mul_assoc])).trans
      (Nat.mul_le_mul (by omega) ih)
end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma high_bin {e g : ℕ} (hg : 2 ≤ g) (he : backT g ≤ e) :
    2^(backH g) ≤ (e + backJ g).choose e := by
  rw [Nat.choose_symm_add]
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) (backH_le hg)).trans
  rw [pow_mul]
  have hh : backJ g * 2^(g+1) ≤ e+backJ g := he.trans (Nat.le_add_right _ _)
  have hl : (1:ℝ) ≤ (2:ℝ)^(g+1) := one_le_pow₀ (by norm_num)
  exact_mod_cast chooseExponential (n:=e+backJ g) (k:=backJ g) hl (by exact_mod_cast hh)

lemma low_bin {e m H T : ℕ} (hh : 2 ≤ H) (ht : 2*H ≤ T) (hm : 2*H*T ≤ m)
    (he : 1 ≤ e) (he' : e ≤ T) :
    m.choose e ^ H ≤ (e+1)^m := by
  apply (Nat.pow_le_pow_left (Nat.choose_le_pow m e) H).trans
  apply (Nat.pow_le_pow_iff_left (show T ≠ 0 by omega)).mp
  rw [← pow_mul,← pow_mul,← pow_mul,show e*(H*T) = H*T*e by ring,
    mul_comm m T,pow_mul,pow_mul (e+1)]
  apply (Nat.pow_le_pow_left (back_size hh ht hm) e).trans
  rw [← pow_mul,mul_comm m e,pow_mul]
  exact Nat.pow_le_pow_left (divisor_power he he') m

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma half_rate {H : ℕ} (hh : 2 ≤ H) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ (1-q)⁻¹ = 2*H ∧ 1 ≤ 2*q^H := by
  have hp : (2:ℝ) ≤ H := by exact_mod_cast hh
  have he : -(1/(2*(H:ℝ))) ≥ -2 := by
    rw [ge_iff_le,le_neg,neg_neg,div_le_iff₀ (by positivity)]
    linarith
  have ht := one_add_mul_le_pow he H
  rw [show (1:ℝ)+H * -(1/(2*H))=1/2 by field_simp; ring] at ht
  refine ⟨1 + -(1/(2*H)),?_,?_,?_,by linarith⟩
  · have : 1/(2*(H:ℝ)) ≤ 1 := by rw [div_le_iff₀ (by positivity)];linarith
    linarith
  · have : 0 < 1/(2*(H:ℝ)) := by positivity
    linarith
  · simp [sub_eq_add_neg]

lemma back_rate {H T m : ℕ} {b r q : ℝ}
    (hh : 2 ≤ H) (ht : 2*H ≤ T) (hm : 2*H*T ≤ m)
    (hr : 2 ≤ r) (hq : 0 ≤ q) (hl : 1 ≤ 2*q^H)
    (hb : b^H ≤ (r^(H-2))^m) :
    b / r^m ≤ q^m / (2^T * r^2) := by
  have hs : 2*H + T*H ≤ m := by nlinarith
  have hp : 0 < r := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_pow_le_pow_left₀ (show H ≠ 0 by omega) (by positivity)
  rw [mul_pow,mul_pow (2^T : ℝ),← pow_mul (2:ℝ),← pow_mul r 2,mul_pow (q^m),
    ← pow_mul q,mul_comm m H,pow_mul q]
  have h1 : 1 ≤ r*q^H := hl.trans (mul_le_mul_of_nonneg_right hr (by positivity))
  have h2 : r^(T*H)*r^(2*H) ≤ r^m := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by omega)
  calc
    _ ≤ (r^(H-2))^m * r^m := mul_le_mul hb
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hr _) (by positivity)).trans h2)
      (by positivity) (by positivity)
    _ ≤ (r^(H-2))^m * r^m * (r*q^H)^m := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
    _ = _ := by
      rw [← mul_pow,← mul_pow,show r^(H-2)*r*(r*q^H) = q^H * r^H by
        rw [show r^H = r^(H-2)*r^2 by rw [← pow_add,Nat.sub_add_cancel hh]];ring,
        mul_pow,← pow_mul r H,← pow_mul r m,mul_comm H m]
end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma back_impossible {s : Multiset ℕ} {w : ℂ} {H T : ℕ} {q : ℝ}
    (hw : 2 ≤ ‖w‖) (he : aeval w (radix s) = 0)
    (ht : 4*H < 2^T) (hq : 0 ≤ q) (hl : q < 1) (hq' : (1-q)⁻¹ = 2*H)
    (hb : ∀ i, ‖negTerm (sigPoly s).eval w i‖ ≤ q^i / (2^T*‖w‖^2)) : False := by
  have hp : 0 < ‖w‖ := by linarith
  have hw0 := norm_pos_iff.mp hp
  have hw1 : w ≠ 1 := by rintro rfl;norm_num at hw
  have hs := (hasSum_geometric_of_lt_one hq hl).div_const (2^T*‖w‖^2)
  have hf : Summable (negTerm (sigPoly s).eval w) := Summable.of_norm_bounded hs.summable hb
  have hm := (norm_tsum_le_tsum_norm hf.norm).trans (hf.norm.tsum_le_tsum hb hs.summable)
  rw [hs.tsum_eq,hq'] at hm
  have ha := congrArg norm (neg_radix hw0 hw1 he hf.hasSum)
  rw [norm_one,norm_mul,norm_mul] at ha
  have hh : ‖w‖ * ‖w-1‖ ≤ 2*‖w‖^2 := by
    have hh := norm_sub_le w 1
    rw [norm_one] at hh
    nlinarith
  have hc := ha.le.trans (mul_le_mul hh hm (norm_nonneg _) (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hc
  have h' : 4*(H:ℝ)<2^T := by exact_mod_cast ht
  nlinarith [mul_lt_mul_of_pos_right h' (pow_pos hp 2)]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma MatchAt.far_root {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u) :
    ∃ w : ℂ, aeval w (radix s) = 0 ∧ 1 ≤ ‖w‖ ∧ u⁻¹ ≤ ‖w‖^((minpoly ℤ u).natDegree-1) := by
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
  have hp : R.roots ≠ 0 := by
    intro he
    have he' := (IsAlgClosed.splits R).natDegree_eq_card_roots
    rw [he,Multiset.card_zero] at he'
    have := h.degree_bounds
    omega
  obtain ⟨w,hw,hmax⟩ := R.roots.exists_max_image norm hp
  have hw0 : R.eval w = 0 := (mem_roots hmR.ne_zero).mp hw
  have hv : u⁻¹ ≤ ‖w‖^((minpoly ℤ u).natDegree-1) := by
    rw [hd,hu]
    have hh := monic_endpoint (n:=1) hmR (norm_nonneg w)
      (fun y hy => by rw [pow_one];exact hmax y ((mem_roots hmR.ne_zero).mpr hy))
    rwa [pow_one] at hh
  refine ⟨w,?_,?_,hv⟩
  · have he : aeval w (minpoly ℤ u) = 0 := by
      rw [aeval_def,← eval_map]
      change P.eval w = 0
      rw [hr,eval_mul,hw0,mul_zero]
    obtain ⟨T,hT⟩ := h.left_dvd
    rw [hT,map_mul,he,zero_mul]
  · by_contra! hl
    have hi : 1 < u⁻¹ := (one_lt_inv₀ h.hu).mpr h.hv
    exact hi.not_ge (hv.trans (pow_le_one₀ (norm_nonneg w) hl.le))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma back_scale {x r : ℝ} {H k : ℕ} (hh : H=k+5) (hr : 1 ≤ r)
    (hx : (2:ℝ)^H ≤ x) (he : x ≤ 5*r^k) : 2 ≤ r ∧ x ≤ r^(H-2) := by
  have hn : 2 ≤ r := by
    by_contra! hl
    rw [hh,pow_add] at hx
    have hi := pow_le_pow_left₀ (show 0 ≤ r by linarith) hl.le k
    linarith [pow_pos (by norm_num : (0:ℝ)<2) k]
  refine ⟨hn,he.trans ?_⟩
  rw [show H-2=k+3 by omega,pow_add,mul_comm 5]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact le_trans (by norm_num : (5:ℝ) ≤ 2^3) (pow_le_pow_left₀ (by norm_num) hn 3)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def shortVal (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, n => if n%p = 0 then shortVal p j (n/p)+1 else 0

variable {p : ℕ} [Fact p.Prime]

lemma shortVal_eq {n j : ℕ} (hn : 0 < n) (hj : n < p^j) :
    shortVal p j n = padicValNat p n := by
  have hp := (Fact.out : p.Prime)
  induction j generalizing n with
  | zero => simp at hj;omega
  | succ j ih =>
    rw [shortVal]
    split_ifs with hh
    · have hd := Nat.dvd_of_mod_eq_zero hh
      have ht := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
      rw [pow_succ] at hj
      rw [ih ht ((Nat.div_lt_iff_lt_mul hp.pos).mpr hj)]
      have he := padicValNat.mul (p:=p) ht.ne' hp.ne_zero
      rw [Nat.div_mul_cancel hd,padicValNat.self hp.one_lt] at he
      exact he.symm
    · exact (padicValNat.eq_zero_of_not_dvd (fun h => hh (Nat.mod_eq_zero_of_dvd h))).symm

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
variable {p K r d : ℕ} [Fact p.Prime]
lemma select_ratio {P Q : ℤ[X]} (hm : Q.Monic) (hd : Q ∣ P)
    (h0 : P.coeff 0 = -(d.factorial : ℤ))
    (hf : ∀ i, ((d-i).factorial : ℤ) ∣ P.coeff i)
    (hK : 0 < K) :
    ∃ i ≤ d, K*padicValInt p (Q.coeff 0) + r*i ≤
      r*Q.natDegree + K*padicValNat p (d.descFactorial i) := by
  let v := localNorm p K hK
  let c := 1/(p : ℝ)
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : 0 < c := by unfold c; positivity
  have hc' : c < 1 := by unfold c; rw [one_div];exact inv_lt_one_of_one_lt₀ hp
  obtain ⟨i,hi⟩ := choose_weighted (local_ultra (p := p) hK) (pow_pos hc r) hm hd
  rw [← pow_mul,← pow_mul] at hi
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
  have hle : c^(r*Q.natDegree) * v (d.descFactorial j : ℤ) ≤ c^(r*j) * v (Q.coeff 0) := by
    apply le_of_mul_le_mul_left _ (v.pos (show ((d-j).factorial : ℤ) ≠ 0 by positivity))
    rw [mul_left_comm, ← he,← mul_assoc]
    refine hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul (local_dvd hK ha)
      (pow_le_pow_of_le_one hc.le hc'.le (Nat.mul_le_mul_left r (min_le_left _ _))) (by positivity) (v.nonneg _)) (v.nonneg _))
  have hd0 : (d.descFactorial j : ℤ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hj).ne'
  unfold v at hle
  rw [local_formula hK hd0,local_formula hK hn,
    show padicValInt p (d.descFactorial j : ℤ) = padicValNat p (d.descFactorial j) by
      simp [padicValInt],← pow_add,← pow_add,add_comm (r*j)] at hle
  by_contra! h
  exact (pow_right_strictAnti₀ hc hc' h).not_ge hle

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.norm_index_ratio (h : MatchAt s t u) (hK : 0 < K) :
    ∃ i ≤ s.sum, K*padicValInt p ((minpoly ℤ u).eval 1) + r*i ≤
      r*(minpoly ℤ u).natDegree + K*padicValNat p (s.sum.descFactorial i) := by
  have hm : (X+1 : ℤ[X]).Monic := by simpa using monic_X_add_C (1 : ℤ)
  have hd : (X+1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℤ)
  have hq : (minpoly ℤ u).comp (X+1) ∣ shifted s := by
    obtain ⟨r,hr⟩ := h.left_dvd
    rw [shifted,hr,mul_comp]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hdeg := h.degree_bounds
  have hv := select_ratio (p := p) (r := r)
    ((minpoly.monic h.integral).comp hm (by omega)) hq
    (shifted_zero (by omega)) (shifted_dvd s) hK
  rwa [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_one,zero_add,
    natDegree_comp,hd,mul_one] at hv

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def ratExcess (p k r fuel : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => ratExcess p k r fuel n + k*shortVal p fuel (n+1) - r

variable {p k r fuel d : ℕ} [Fact p.Prime]

lemma ratExcess_bound {i : ℕ} (hd : d < p^fuel) (hi : i ≤ d) :
    k*padicValNat p (d.descFactorial i) ≤ ratExcess p k r fuel d + r*i := by
  induction i generalizing d with
  | zero => simp
  | succ i ih =>
    cases d with
    | zero => omega
    | succ d =>
      have hh := ih (d:=d) (by omega) (by omega)
      rw [Nat.succ_descFactorial_succ,padicValNat.mul (by omega)
        (Nat.descFactorial_pos.mpr (by omega)).ne',mul_add,ratExcess,
        shortVal_eq (by omega) hd,mul_add r i 1,mul_one]
      omega

lemma MatchAt.norm_excess {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u)
    (hk : 0 < k) (hd : s.sum < p^fuel) :
    padicValInt p ((minpoly ℤ u).eval 1) ≤
      (r*(minpoly ℤ u).natDegree+ratExcess p k r fuel s.sum)/k := by
  obtain ⟨i,hi,hv⟩ := h.norm_index_ratio (p:=p) (r:=r) hk
  have hh := ratExcess_bound (k:=k) (r:=r) hd hi
  rw [Nat.le_div_iff_mul_le hk,mul_comm]
  omega
end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {s t : Multiset ℕ} {u : ℝ} {p g d : ℕ} [Fact p.Prime]

lemma large_falling (hd : d < p^2) (hg : g ≤ d) :
    padicValNat p (d.descFactorial g) + (d-g)/p = d/p := by
  have hf {x : ℕ} (hx : x < p^2) : padicValNat p x.factorial = x/p := by
    simpa [padicValInt] using (val_neg_factorial (p:=p) hx)
  have hr := padicValNat.mul (p:=p) (Nat.factorial_ne_zero (d-g))
    (Nat.descFactorial_pos.mpr hg).ne'
  rw [Nat.factorial_mul_descFactorial hg,hf hd,hf (show d-g < p^2 by omega)] at hr
  omega

lemma MatchAt.large_falling_v (h : MatchAt s t u) (hd : s.sum < p^2) :
    padicValInt p ((minpoly ℤ u).eval 1) ≤
      padicValNat p (s.sum.descFactorial (minpoly ℤ u).natDegree) := by
  let g := (minpoly ℤ u).natDegree
  have hg : g ≤ s.sum := by unfold g; have := h.degree_bounds;omega
  have hh := h.prime_square hd
  have he := large_falling hd hg
  have hl := Nat.div_add_mod s.sum p
  have hl' := Nat.mul_div_le (s.sum-g) p
  apply Nat.le_of_mul_le_mul_left _ (Fact.out : p.Prime).pos
  have ht := congrArg (fun x => p*x) he
  rw [mul_add] at ht
  change p*padicValInt p ((minpoly ℤ u).eval 1) ≤ p*padicValNat p (s.sum.descFactorial g)
  by_contra! hn
  have hp := (Fact.out : p.Prime).pos
  have hi : padicValNat p (s.sum.descFactorial g)+1 ≤ padicValInt p ((minpoly ℤ u).eval 1) :=
    Nat.lt_of_mul_lt_mul_left hn
  have hw := Nat.mul_le_mul_left p hi
  rw [mul_add,mul_one] at hw
  unfold g at *
  omega
end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def ratExtra (d g fuel : ℕ) (K R : ℕ → ℕ) (p : ℕ) :=
  p ^ ((R p*g+ratExcess p (K p) (R p) fuel d)/(K p)-padicValNat p (d.descFactorial g))

def ratPrimes (d : ℕ) := (Finset.range (d+1)).filter fun p => p.Prime ∧ p^2 ≤ d

def ratNorm (d g fuel : ℕ) (K R : ℕ → ℕ) :=
  d.descFactorial g * ∏ p ∈ ratPrimes d, ratExtra d g fuel K R p

lemma ratNorm_pos {d g fuel : ℕ} {K R : ℕ → ℕ} (hg : g ≤ d) : 0 < ratNorm d g fuel K R := by
  apply Nat.mul_pos (Nat.descFactorial_pos.mpr hg)
  exact Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.1.pos _

lemma MatchAt.rat_norm_dvd {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u)
    {fuel : ℕ} (hf : s.sum < 2^fuel) (K R : ℕ → ℕ) (hk : ∀ p, p.Prime → 0 < K p) :
    ((minpoly ℤ u).eval 1).natAbs ∣ ratNorm s.sum (minpoly ℤ u).natDegree fuel K R := by
  let g := (minpoly ℤ u).natDegree
  have hg : g ≤ s.sum := by unfold g; have := h.degree_bounds;omega
  have hd := (Nat.descFactorial_pos.mpr hg).ne'
  have hn : ratNorm s.sum g fuel K R ≠ 0 := (ratNorm_pos hg).ne'
  rw [← Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr h.eval_one_ne) hn]
  intro p
  by_cases hp : p.Prime
  · let _ : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp]
    rcases lt_or_ge s.sum (p^2) with hl|hl
    · have hz := h.large_falling_v hl
      rw [← Nat.factorization_def _ hp] at hz
      exact hz.trans (((Nat.factorization_le_iff_dvd hd hn).mpr (dvd_mul_right _ _)) p)
    have hm : p ∈ ratPrimes s.sum := by
      rw [ratPrimes,Finset.mem_filter,Finset.mem_range]
      exact ⟨by have := hp.two_le; nlinarith,hp,hl⟩
    have hq := h.norm_excess (r:=R p) (hk p hp) (hf.trans_le (Nat.pow_le_pow_left hp.two_le _))
    have hc : 0 < ratExtra s.sum g fuel K R p := pow_pos hp.pos _
    have hv := (Nat.factorization_le_iff_dvd (mul_ne_zero hd hc.ne') hn).mpr
      (mul_dvd_mul_left (s.sum.descFactorial g) (Finset.dvd_prod_of_mem (ratExtra s.sum g fuel K R) hm)) p
    apply le_trans _ hv
    rw [Nat.factorization_mul hd hc.ne',Finsupp.add_apply,ratExtra,Nat.factorization_pow_self hp,
      Nat.factorization_def _ hp]
    unfold g
    apply hq.trans
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _
end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma choose_weighted_at {c : ℝ} {v : AbsoluteValue ℤ ℝ} (hv : IsNonarchimedean v)
    (hc : 0 < c) {P Q : ℤ[X]} (j : ℕ) (hd : Q ∣ P) :
    ∃ i : ℕ, v (Q.coeff j)*c^j * v (P.coeff 0) ≤ v (P.coeff i) * c^i * v (Q.coeff 0) := by
  obtain ⟨R,rfl⟩ := hd
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm v c (Q*R)
  refine ⟨i,?_⟩
  rw [← hi,gaussNorm_mul hv hc,coeff_mul_zero_idx,map_mul,mul_left_comm _ (v (Q.coeff 0)),
    mul_comm (v (Q.coeff 0))]
  have hr := le_gaussNorm v R hc.le 0
  rw [pow_zero,mul_one] at hr
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (le_gaussNorm v Q hc.le j) hr (v.nonneg _) (gaussNorm_nonneg _ _ hc.le)) (v.nonneg _)

def jetDrop (p : ℕ) (z b : ℤ) := if b=0 then 0 else padicValInt p z - padicValInt p b

variable {p K r d : ℕ} [Fact p.Prime]
lemma select_ratio_at {P Q : ℤ[X]} (n : ℕ) (hd : Q ∣ P)
    (h0 : P.coeff 0 = -(d.factorial : ℤ))
    (hf : ∀ i, ((d-i).factorial : ℤ) ∣ P.coeff i)
    (hK : 0 < K) :
    ∃ i ≤ d, K*jetDrop p (Q.coeff 0) (Q.coeff n) + r*i ≤
      r*n + K*padicValNat p (d.descFactorial i) := by
  by_cases hz : jetDrop p (Q.coeff 0) (Q.coeff n) = 0
  · exact ⟨0,Nat.zero_le _,by simp [hz]⟩
  have hb : Q.coeff n ≠ 0 := by intro e; simp [jetDrop,e] at hz
  rw [jetDrop,if_neg hb] at hz ⊢
  let v := localNorm p K hK
  let c := 1/(p : ℝ)
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : 0 < c := by unfold c; positivity
  have hc' : c < 1 := by unfold c; rw [one_div];exact inv_lt_one_of_one_lt₀ hp
  obtain ⟨i,hi⟩ := choose_weighted_at (local_ultra (p := p) hK) (pow_pos hc r) n hd
  rw [← pow_mul,← pow_mul] at hi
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
  have hle : v (Q.coeff n)*c^(r*n) * v (d.descFactorial j : ℤ) ≤ c^(r*j) * v (Q.coeff 0) := by
    apply le_of_mul_le_mul_left _ (v.pos (show ((d-j).factorial : ℤ) ≠ 0 by positivity))
    rw [mul_left_comm, ← he,← mul_assoc]
    refine hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul (local_dvd hK ha)
      (pow_le_pow_of_le_one hc.le hc'.le (Nat.mul_le_mul_left r (min_le_left _ _))) (by positivity) (v.nonneg _)) (v.nonneg _))
  have hd0 : (d.descFactorial j : ℤ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hj).ne'
  unfold v at hle
  rw [local_formula hK hd0,local_formula hK hn,local_formula hK hb,
    show padicValInt p (d.descFactorial j : ℤ) = padicValNat p (d.descFactorial j) by
      simp [padicValInt],← pow_add,← pow_add,← pow_add] at hle
  have hh : r*j+K*padicValInt p (Q.coeff 0) ≤
      K*padicValInt p (Q.coeff n)+r*n+K*padicValNat p (d.descFactorial j) := by
    by_contra! he'
    exact (pow_right_strictAnti₀ hc hc' he').not_ge hle
  have hl := Nat.mul_le_mul_left K (show padicValInt p (Q.coeff n) ≤ padicValInt p (Q.coeff 0) by omega)
  rw [Nat.mul_sub]
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def JetLimit (p d m w : ℕ) := ∀ k r : ℕ, 0 < k →
  ∃ i ≤ d, k*w+r*i ≤ r*m + k*padicValNat p (d.descFactorial i)

def jetCoeff (q : ℤ[X]) (n : ℕ) := (q.comp (X+1)).coeff n

variable {s t : Multiset ℕ} {u : ℝ} {p d n m w : ℕ} [Fact p.Prime]

lemma MatchAt.jet_limit (h : MatchAt s t u) (hn : n ≤ m) :
    JetLimit p s.sum m (jetDrop p ((minpoly ℤ u).eval 1) (jetCoeff (minpoly ℤ u) n)) := by
  intro k r hk
  have hq : (minpoly ℤ u).comp (X+1) ∣ shifted s := by
    obtain ⟨z,hz⟩ := h.left_dvd
    rw [shifted,hz,mul_comp]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hdeg := h.degree_bounds
  obtain ⟨i,hi,he⟩ := select_ratio_at (p:=p) (r:=r) n hq
    (shifted_zero (by omega)) (shifted_dvd s) hk
  rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_one,zero_add] at he
  exact ⟨i,hi,he.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) _)⟩

lemma JetLimit.excess (h : JetLimit p d m w) {k r fuel : ℕ}
    (hk : 0 < k) (hd : d < p^fuel) :
    w ≤ (r*m+ratExcess p k r fuel d)/k := by
  obtain ⟨i,hi,hv⟩ := h k r hk
  have hh := ratExcess_bound (k:=k) (r:=r) hd hi
  rw [Nat.le_div_iff_mul_le hk,mul_comm]
  omega

lemma JetLimit.large (h : JetLimit p d m w) (hd : d < p^2) (hm : m ≤ d) :
    w ≤ padicValNat p (d.descFactorial m) := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨i,hi,he⟩ := h p 1 hp
  have hf := congrArg (fun x => p*x) (large_falling hd hi)
  have hg := congrArg (fun x => p*x) (large_falling hd hm)
  simp only [mul_add] at hf hg
  have ht := Nat.lt_mul_div_succ (d-i) hp
  rw [mul_add,mul_one] at ht
  have hl := Nat.mul_div_le (d-m) p
  by_contra! hn
  have hw := Nat.mul_le_mul_left p hn
  rw [Nat.succ_eq_add_one,mul_add,mul_one] at hw
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def JetWeight (d m W : ℕ) := 0 < W ∧ ∀ (p : ℕ) [Fact p.Prime] (w : ℕ),
  JetLimit p d m w → w ≤ padicValNat p W

lemma ratNorm_weight {d m fuel : ℕ} (hm : m ≤ d) (hf : d < 2^fuel)
    (K R : ℕ → ℕ) (hk : ∀ p, p.Prime → 0 < K p) :
    JetWeight d m (ratNorm d m fuel K R) := by
  have hd := (Nat.descFactorial_pos.mpr hm).ne'
  have hn : ratNorm d m fuel K R ≠ 0 := (ratNorm_pos hm).ne'
  refine ⟨ratNorm_pos hm,?_⟩
  intro p hp' w h
  have hp := hp'.out
  rw [← Nat.factorization_def _ hp]
  rcases lt_or_ge d (p^2) with hl|hl
  · have hz := h.large hl hm
    rw [← Nat.factorization_def _ hp] at hz
    exact hz.trans (((Nat.factorization_le_iff_dvd hd hn).mpr (dvd_mul_right _ _)) p)
  have hmem : p ∈ ratPrimes d := by
    rw [ratPrimes,Finset.mem_filter,Finset.mem_range]
    exact ⟨by have := hp.two_le; nlinarith,hp,hl⟩
  have hq := h.excess (r:=R p) (hk p hp) (hf.trans_le (Nat.pow_le_pow_left hp.two_le _))
  have hc : 0 < ratExtra d m fuel K R p := pow_pos hp.pos _
  have hv := (Nat.factorization_le_iff_dvd (mul_ne_zero hd hc.ne') hn).mpr
    (mul_dvd_mul_left (d.descFactorial m) (Finset.dvd_prod_of_mem (ratExtra d m fuel K R) hmem)) p
  apply le_trans _ hv
  rw [Nat.factorization_mul hd hc.ne',Finsupp.add_apply,ratExtra,Nat.factorization_pow_self hp,
    Nat.factorization_def _ hp]
  apply hq.trans
  omega

variable {s t : Multiset ℕ} {u : ℝ} {m n W : ℕ}

lemma MatchAt.jet_dvd (h : MatchAt s t u) (hw : JetWeight s.sum m W) (hn : n ≤ m) :
    (minpoly ℤ u).eval 1 ∣ (W:ℤ)*jetCoeff (minpoly ℤ u) n := by
  by_cases hb : jetCoeff (minpoly ℤ u) n = 0
  · rw [hb,mul_zero]; exact dvd_zero _
  have hc := Int.natAbs_ne_zero.mpr hb
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,
    ← Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr h.eval_one_ne) (mul_ne_zero hw.1.ne' hc)]
  intro p
  by_cases hp : p.Prime
  · let _ : Fact p.Prime := ⟨hp⟩
    have hh := hw.2 p _ (h.jet_limit hn)
    rw [jetDrop,if_neg hb] at hh
    rw [Nat.factorization_mul hw.1.ne' hc,Finsupp.add_apply,Nat.factorization_def _ hp,
      Nat.factorization_def _ hp,Nat.factorization_def _ hp]
    simp only [padicValInt] at hh
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {m n W : ℕ}

lemma jet_top {q : ℤ[X]} (hm : q.Monic) :
    jetCoeff q q.natDegree = 1 := by
  have hx : (X+1 : ℤ[X]).Monic := by simpa using monic_X_add_C (1 : ℤ)
  have he : (X+1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℤ)
  have h := (hm.comp hx (by omega)).coeff_natDegree
  rwa [natDegree_comp,he,mul_one] at h

lemma jet_zero (q : ℤ[X]) : jetCoeff q 0 = q.eval 1 := by
  simp [jetCoeff,coeff_zero_eq_eval_zero]

lemma jet_alt {q : ℤ[X]} (hm : q.Monic) :
    q.eval 0 - (-1)^q.natDegree =
      ∑ i ∈ Finset.range q.natDegree, jetCoeff q i * (-1)^i := by
  have he : (X+1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℤ)
  have hh := eval_eq_sum_range (p:=q.comp (X+1)) (-1)
  rw [natDegree_comp,he,mul_one,Finset.sum_range_succ,eval_comp,eval_add,eval_X,eval_one,
      neg_add_cancel] at hh
  unfold jetCoeff
  have ht := jet_top hm
  unfold jetCoeff at ht
  rw [ht,one_mul] at hh
  exact sub_eq_iff_eq_add.mpr hh

lemma MatchAt.jet_alt_dvd (h : MatchAt s t u) (hw : JetWeight s.sum m W) (hn : n ≤ m+1) :
    (minpoly ℤ u).eval 1 ∣
      (W:ℤ)*(∑ i ∈ Finset.range n, jetCoeff (minpoly ℤ u) i * (-1)^i) := by
  rw [Finset.mul_sum]
  apply Finset.dvd_sum
  intro i hi
  rw [← mul_assoc]
  exact dvd_mul_of_dvd_left (h.jet_dvd hw (by rw [Finset.mem_range] at hi;omega)) _

lemma MatchAt.jet_sign (h : MatchAt s t u)
    (hw : JetWeight s.sum ((minpoly ℤ u).natDegree-1) W) :
    (minpoly ℤ u).eval 0 = (-1)^(minpoly ℤ u).natDegree ∨
    ((minpoly ℤ u).eval 1).natAbs ∣ 2*W := by
  have hg := h.degree_bounds
  have hd := h.jet_alt_dvd hw (n:=(minpoly ℤ u).natDegree) (by omega)
  rw [← jet_alt (minpoly.monic h.integral),← Int.natAbs_dvd_natAbs,Int.natAbs_mul,
      Int.natAbs_natCast] at hd
  have hh := Int.isUnit_iff.mp (show IsUnit ((minpoly ℤ u).eval 0) from factor_unit h.left_dvd)
  have he := Int.isUnit_iff.mp ((isUnit_one.neg : IsUnit (-1:ℤ)).pow (minpoly ℤ u).natDegree)
  by_cases hz : (minpoly ℤ u).eval 0 = (-1)^(minpoly ℤ u).natDegree
  · exact Or.inl hz
  right
  have hc : ((minpoly ℤ u).eval 0 - (-1)^(minpoly ℤ u).natDegree).natAbs = 2 := by omega
  rwa [hc,mul_comm] at hd

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def digitLo (p : ℕ) (s : Multiset ℕ) := s.map (· % p)
def digitHi (p : ℕ) (s : Multiset ℕ) := s.map (· / p)

variable {p : ℕ} [Fact p.Prime] {s t : Multiset ℕ}

lemma digit_bin (e i : ℕ) :
    ((e+i).choose e : ZMod p) =
      ((e%p+i%p).choose (e%p) : ZMod p) * ((e/p+i/p).choose (e/p) : ZMod p) := by
  have hp := (Fact.out : p.Prime)
  have ha := Nat.mod_lt e hp.pos
  have hb := Nat.mod_lt i hp.pos
  have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=e+i) (k:=e) (p:=p))
  rw [h,Nat.cast_mul,Nat.add_mod]
  by_cases hz : p ≤ e%p+i%p
  · rw [Nat.mod_eq_sub_mod hz,Nat.mod_eq_of_lt (show e%p+i%p-p < p by omega),
      Nat.choose_eq_zero_of_lt (show e%p+i%p-p < e%p by omega),Nat.cast_zero,zero_mul,
      (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_add ha hb hz),zero_mul]
  · rw [Nat.mod_eq_of_lt (by omega : e%p+i%p < p),Nat.add_div hp.pos,if_neg hz,add_zero]

lemma digit_count (s : Multiset ℕ) (i : ℕ) :
    (counts s i : ZMod p) =
      (counts (digitLo p s) (i%p) : ZMod p) * (counts (digitHi p s) (i/p) : ZMod p) := by
  induction s using Multiset.induction_on with
  | empty => simp [digitLo,digitHi,counts,sigPolyVal]
  | cons e s ih =>
    simp only [digitLo,digitHi,Multiset.map_cons,counts_cons,Int.cast_mul,Int.cast_natCast] at ih ⊢
    rw [digit_bin,ih]
    ring

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p : ℕ} [Fact p.Prime] {s : Multiset ℕ}

lemma digit_period (k : ℕ) (hs : ∀ e ∈ s, e < p^k) (i : ℕ) :
    (counts s (p^k+i) : ZMod p) = (counts s i : ZMod p) := by
  induction k generalizing s i with
  | zero =>
    simp only [pow_zero] at hs
    induction s using Multiset.induction_on with
    | empty => simp [counts,sigPolyVal]
    | cons e s ih =>
      obtain ⟨he,hf⟩ := Multiset.forall_mem_cons.mp hs
      simp only [counts_cons, show e=0 by omega,Nat.choose_zero_right,Nat.cast_one,one_mul,ih hf]
  | succ k ih =>
    have hp := (Fact.out : p.Prime).pos
    have hh : ∀ e ∈ digitHi p s, e < p^k := by
      intro e he
      obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp he
      rw [Nat.div_lt_iff_lt_mul hp,← pow_succ]
      exact hs b hb
    rw [pow_succ',digit_count,digit_count (p:=p) s i,add_comm (p*p^k),
      Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hp,add_comm (i/p),ih hh]

def digitA (p : ℕ) (s : Multiset ℕ) := red p (gen s.sum (counts s))

lemma digit_chunk_eq (k : ℕ) (hs : ∀ e ∈ s, e < p^k) :
    (1-X)^(p^k)*digitA p s = (1-X)^(s.sum+1)*red p (chunk s (p^k)) := by
  have ht : red p (offsetGen s (p^k)) = digitA p s :=
    gen_mod (digit_period k hs) _
  have hc := congrArg (red p) (chunk_sum s (p^k))
  unfold digitA red at ht ⊢
  unfold red at hc
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    map_X, Polynomial.map_one, ht] at hc
  rw [sub_pow_char_pow,one_pow,sub_mul,one_mul]
  exact sub_eq_of_eq_add hc

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p K : ℕ} [Fact p.Prime]

lemma pair_witness {c : ℝ} {v : AbsoluteValue ℤ ℝ} (hv : IsNonarchimedean v)
    (hc : 0 < c) {P Q R : ℤ[X]} (i j : ℕ) (hd : P=Q*R) :
    ∃ k : ℕ, v (Q.coeff i * R.coeff j) * c^(i+j) ≤ v (P.coeff k) * c^k := by
  obtain ⟨k,hk⟩ := exists_eq_gaussNorm v c P
  refine ⟨k,?_⟩
  rw [← hk,hd,gaussNorm_mul hv hc,map_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (le_gaussNorm v Q hc.le i) (le_gaussNorm v R hc.le j)
    (mul_nonneg (v.nonneg _) (by positivity)) (gaussNorm_nonneg _ _ hc.le)

def PairLimit (p d m w : ℕ) := ∀ K r : ℕ, 0 < K →
    ∃ i, K*padicValNat p (d-i).factorial+r*i ≤ K*w+r*m

lemma pair_limit {Q R : ℤ[X]} {i j : ℕ} {s : Multiset ℕ} (hd : shifted s = Q*R)
    (hn : Q.coeff i * R.coeff j ≠ 0) :
    PairLimit p s.sum (i+j) (padicValInt p (Q.coeff i * R.coeff j)) := by
  intro K r hK
  let v := localNorm p K hK
  let c := 1/(p : ℝ)
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : 0 < c := by unfold c; positivity
  have hc' : c < 1 := by unfold c; rw [one_div];exact inv_lt_one_of_one_lt₀ hp
  obtain ⟨k,hk⟩ := pair_witness (local_ultra (p := p) hK) (pow_pos hc r) i j hd
  rw [← pow_mul,← pow_mul] at hk
  refine ⟨k,?_⟩
  have he := hk.trans (mul_le_mul_of_nonneg_right
    (local_dvd (p:=p) hK (shifted_dvd s k)) (pow_nonneg hc.le _))
  have h0 : ((s.sum-k).factorial : ℤ) ≠ 0 := by positivity
  rw [local_formula hK hn,local_formula hK h0,
    show padicValInt p ((s.sum-k).factorial : ℤ) = padicValNat p (s.sum-k).factorial by
      simp [padicValInt],← pow_add,← pow_add] at he
  by_contra! hl
  exact (pow_right_strictAnti₀ hc hc' hl).not_ge he

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p k d m w : ℕ} [Fact p.Prime]

def legTilt (p k : ℕ) := ∑ i ∈ Finset.Ico 1 (k+1), p^(k-i)

lemma leg_partial (n k : ℕ) :
    ∑ i ∈ Finset.Ico 1 (k+1), n / (p^i) ≤ padicValNat p n.factorial := by
  have hp := (Fact.out : p.Prime)
  rw [← Nat.factorization_def _ hp,
      Nat.factorization_factorial hp (by omega : Nat.log p n < Nat.log p n+k+1)]
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl (by omega))

lemma leg_tilt_bound (n k : ℕ) :
    legTilt p k * (n+1) ≤ p^k * (padicValNat p n.factorial + k) := by
  unfold legTilt
  rw [Finset.sum_mul]
  have he : (∑ _i ∈ Finset.Ico 1 (k+1), (1:ℕ))=k := by simp
  have ht := Nat.mul_le_mul_left (p^k) (Nat.add_le_add (leg_partial (p:=p) n k) he.le)
  rw [← Finset.sum_add_distrib,Finset.mul_sum] at ht
  apply le_trans _ ht
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mem_Ico] at hi
  have hh := Nat.lt_mul_div_succ n (pow_pos (Fact.out : p.Prime).pos i)
  have hb := Nat.mul_le_mul_left (p^(k-i)) (show n+1 ≤ p^i*(n/p^i+1) from hh)
  rwa [← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : i ≤ k)] at hb

lemma PairLimit.leg (h : PairLimit p d m w) (hm : m ≤ d) (k : ℕ) :
    legTilt p k * (d-m+1) ≤ p^k*(w+k) := by
  obtain ⟨i,hi⟩ := h (p^k) (legTilt p k) (pow_pos (Fact.out : p.Prime).pos k)
  have he := leg_tilt_bound (p:=p) (d-i) k
  have hh := Nat.mul_le_mul_left (legTilt p k) (show d-m+1+m ≤ d-i+1+i by omega)
  rw [mul_add,mul_add _ (d-i+1)] at hh
  rw [mul_add (p^k)] at he ⊢
  omega

lemma PairLimit.first (h : PairLimit p d m w) (hm : m ≤ d) :
    (d-m)/p ≤ w := by
  have hh := h.leg hm 1
  have he : legTilt p 1 = 1 := by
    rw [legTilt,show Finset.Ico 1 (1+1)={1} by decide]
    simp
  rw [he,one_mul,pow_one] at hh
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).mpr
    (by rw [mul_comm];exact hh))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p d k : ℕ} [Fact p.Prime] {P : ℤ[X]}

lemma pair_limit_general {P Q R : ℤ[X]} {i j : ℕ} {d : ℕ} (hd : P = Q*R)
    (hf : ∀ i, ((d-i).factorial : ℤ) ∣ P.coeff i)
    (hn : Q.coeff i * R.coeff j ≠ 0) :
    PairLimit p d (i+j) (padicValInt p (Q.coeff i * R.coeff j)) := by
  intro K r hK
  let v := localNorm p K hK
  let c := 1/(p : ℝ)
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : 0 < c := by unfold c; positivity
  have hc' : c < 1 := by unfold c; rw [one_div];exact inv_lt_one_of_one_lt₀ hp
  obtain ⟨k,hk⟩ := pair_witness (local_ultra (p := p) hK) (pow_pos hc r) i j hd
  rw [← pow_mul,← pow_mul] at hk
  refine ⟨k,?_⟩
  have he := hk.trans (mul_le_mul_of_nonneg_right
    (local_dvd (p:=p) hK (hf k)) (pow_nonneg hc.le _))
  have h0 : ((d-k).factorial : ℤ) ≠ 0 := by positivity
  rw [local_formula hK hn,local_formula hK h0,
    show padicValInt p ((d-k).factorial : ℤ) = padicValNat p (d-k).factorial by
      simp [padicValInt],← pow_add,← pow_add] at he
  by_contra! hl
  exact (pow_right_strictAnti₀ hc hc' hl).not_ge he

lemma factorial_pred (h : ∀ i, ((d-i).factorial : ℤ) ∣ ((X+1)*P).coeff i) :
    ∀ i, ((d-i).factorial : ℤ) ∣ P.coeff i := by
  intro i
  induction i with
  | zero => simpa using h 0
  | succ i ih =>
    have hd : ((d-(i+1)).factorial : ℤ) ∣ P.coeff i :=
      dvd_trans (by exact_mod_cast Nat.factorial_dvd_factorial (by omega : d-(i+1) ≤ d-i)) ih
    have he := h (i+1)
    rw [add_mul,one_mul,coeff_add,coeff_X_mul] at he
    exact (dvd_add_right hd).mp he

lemma factorial_drop (h : ∀ i, ((d-i).factorial : ℤ) ∣ ((X+1)^k*P).coeff i) :
    ∀ i, ((d-i).factorial : ℤ) ∣ P.coeff i := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (factorial_pred h)

lemma red_unit_coeff (h : red p P ≠ 0) :
    ∃ j ≤ P.natDegree, P.coeff j ≠ 0 ∧ padicValInt p (P.coeff j) = 0 := by
  obtain ⟨j,hj⟩ : ∃ i, (red p P).coeff i ≠ 0 := by
    by_contra! hz
    exact h (by ext i;rw [hz,coeff_zero])
  rw [red,coeff_map,Int.coe_castRingHom,Ne,ZMod.intCast_zmod_eq_zero_iff_dvd] at hj
  have hn : P.coeff j ≠ 0 := by intro hz;exact hj (hz.symm ▸ dvd_zero _)
  exact ⟨j,le_natDegree_of_ne_zero hn,hn,padicValInt.eq_zero_of_not_dvd hj⟩

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b r : ℕ} [Fact p.Prime] {s t : Multiset ℕ} {u : ℝ}

def gapScale (s t : Multiset ℕ) : ℤ := (denominator s:ℤ)*denominator t
def gapShift (s t : Multiset ℕ) (r : ℕ) :=
  C (gapScale s t) * (offsetGen s r - offsetGen t r).comp (X+1)

lemma gap_shift_eq (hd : s.sum=t.sum) (hr : ∀ i < r, counts s i = counts t i) :
    (X+1)^(r+2)*gapShift s t r =
      C (denominator s:ℤ)*shifted t - C (denominator t:ℤ)*shifted s := by
  have he : radix t-radix s = X^(r+2)*(offsetGen s r - offsetGen t r) := by
    unfold radix
    have ee := offset_gap hd hr
    rw [hd] at ee
    rw [hd,sub_sub_sub_cancel_left,← mul_sub,ee,pow_add]
    ring
  have hh := congrArg (fun P : ℤ[X] => P.comp (X+1)) he
  rw [sub_comp,mul_comp,pow_comp,X_comp] at hh
  rw [gapShift,shifted,shifted,gapScale,map_mul,mul_left_comm,← hh]
  ring

lemma gap_fact (hd : s.sum=t.sum) (hr : ∀ i < r, counts s i = counts t i) :
    ∀ i, ((s.sum-i).factorial:ℤ) ∣ (gapShift s t r).coeff i := by
  apply factorial_drop (k:=r+2)
  rw [gap_shift_eq hd hr]
  intro i
  rw [coeff_sub,coeff_C_mul,coeff_C_mul]
  exact dvd_sub (dvd_mul_of_dvd_right (by rw [hd];exact shifted_dvd t i) _)
    (dvd_mul_of_dvd_right (shifted_dvd s i) _)

lemma MatchAt.gap_dvd (h : MatchAt s t u) (hr : ∀ i < r, counts s i = counts t i) :
    (minpoly ℤ u).comp (X+1) ∣ gapShift s t r := by
  have he := offset_gap h.hd hr
  have hv := congrArg (aeval u) he
  rw [map_sub, h.gen_eval, sub_self, map_mul, map_pow, aeval_X] at hv
  have hz := (mul_eq_zero.mp hv.symm).resolve_left (pow_ne_zero _ h.hu.ne')
  obtain ⟨R,hR⟩ := minpoly.isIntegrallyClosed_dvd h.integral hz
  rw [gapShift,hR,mul_comp]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

lemma MatchAt.gap_deg (h : MatchAt s t u) (ha : a ∈ s) (hb : b ∈ t)
    (hr : ∀ i < r, counts s i = counts t i) :
    (gapShift s t r).natDegree + r + min a b ≤ s.sum := by
  have he := offset_gap h.hd hr
  have hn : offsetGen s r - offsetGen t r ≠ 0 := by
    intro hz
    exact h.gen_ne (sub_eq_zero.mp (he.trans (by rw [hz, mul_zero])))
  have hd := natDegree_sub_le (gen s.sum (counts s)) (gen t.sum (counts t))
  rw [he, natDegree_mul (pow_ne_zero _ X_ne_zero) hn, natDegree_X_pow] at hd
  have h1 := gen_short ha
  have h2 := gen_short hb
  have ht := h.hd
  have hx : (X+1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℤ)
  rw [gapShift,gapScale,natDegree_C_mul (mul_ne_zero (denom_pos s).ne' (denom_pos t).ne'),
    natDegree_comp,hx,mul_one]
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b r : ℕ} [Fact p.Prime] {s t : Multiset ℕ} {u : ℝ}

lemma denom_unit (hs : ∀ e ∈ s, e < p) : (denominator s : ZMod p) ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [denominator]
  | cons e s ih =>
    obtain ⟨he,hf⟩ := Multiset.forall_mem_cons.mp hs
    rw [show denominator (e ::ₘ s) = e.factorial * denominator s by simp [denominator],
      Nat.cast_mul]
    apply mul_ne_zero _ (ih hf)
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => he.not_ge ((Fact.out : p.Prime).dvd_factorial.mp h)

lemma red_comp_shift_ne {Q : ℤ[X]} (h : red p Q ≠ 0) :
    red p (Q.comp (X+1)) ≠ 0 := by
  intro he
  have hh := congrArg (fun f : (ZMod p)[X] => f.comp (X-1)) he
  apply h
  simpa [red,map_comp,comp_assoc] using hh

lemma digitA_low_of_lt (hs : ∀ e ∈ s, e < p) :
    (1-X)^p * digitA p s = (1-X)^(s.sum+1) * red p (chunk s p) := by
  simpa only [pow_one] using digit_chunk_eq 1 (p:=p) (s:=s) (by simpa using hs)

lemma digitA_ne_of_block_ne (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p)
    (hd : s.sum=t.sum) (hh : red p (chunk s p) ≠ red p (chunk t p)) :
    digitA p s ≠ digitA p t := by
  intro he
  have h := digitA_low_of_lt hs
  rw [he,digitA_low_of_lt ht,hd] at h
  exact hh (mul_left_cancel₀ (pow_ne_zero _ (one_X_ne p)) h.symm)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b r i : ℕ} [Fact p.Prime] {s t : Multiset ℕ} {u : ℝ}

lemma gap_shift_red (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p) (hd : s.sum=t.sum)
    (hh : red p (chunk s p) ≠ red p (chunk t p)) (hr : ∀ i < r, counts s i = counts t i) :
    red p (gapShift s t r) ≠ 0 := by
  have hn : red p (offsetGen s r - offsetGen t r) ≠ 0 := by
    intro hz
    unfold red at hz
    apply digitA_ne_of_block_ne hs ht hd hh
    rw [digitA,digitA,red,red,← sub_eq_zero,← Polynomial.map_sub,offset_gap hd hr,
      Polynomial.map_mul,hz,mul_zero]
  have hc : (gapScale s t : ZMod p) ≠ 0 := by
    rw [gapScale,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
    exact mul_ne_zero (denom_unit hs) (denom_unit ht)
  rw [red,gapShift,Polynomial.map_mul,map_C,Int.coe_castRingHom]
  exact mul_ne_zero (C_ne_zero.mpr hc) (red_comp_shift_ne hn)

omit [Fact p.Prime] in
lemma PairLimit.mono {d m n w : ℕ} (h : PairLimit p d m w) (hm : m ≤ n) :
    PairLimit p d n w := by
  intro K r hK
  obtain ⟨i,hi⟩ := h K r hK
  exact ⟨i,hi.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hm) _)⟩

lemma MatchAt.gap_pair (h : MatchAt s t u) (ha : a ∈ s) (hb : b ∈ t)
    (hr : ∀ j < r, counts s j = counts t j)
    (hu : red p (gapShift s t r) ≠ 0) (hi : jetCoeff (minpoly ℤ u) i ≠ 0) :
    PairLimit p s.sum (i+(s.sum-((minpoly ℤ u).natDegree+r+min a b)))
      (padicValInt p (jetCoeff (minpoly ℤ u) i)) := by
  obtain ⟨R,he⟩ := h.gap_dvd hr
  have hn : red p R ≠ 0 := by
    intro hz
    unfold red at hz
    apply hu
    rw [he,red,Polynomial.map_mul,hz,mul_zero]
  obtain ⟨j,hj,hj',hv⟩ := red_unit_coeff hn
  have hx := h.gap_deg ha hb hr
  have hm : (X+1 : ℤ[X]).Monic := by simpa using monic_X_add_C (1 : ℤ)
  have ht : (X+1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℤ)
  have hq := (minpoly.monic h.integral).comp hm (by omega)
  have hR : R ≠ 0 := by rintro rfl;exact hn (by simp [red])
  rw [he,natDegree_mul hq.ne_zero hR,natDegree_comp,ht,mul_one] at hx
  unfold jetCoeff at hi ⊢
  have hy := pair_limit_general (p:=p) he (gap_fact h.hd hr) (mul_ne_zero hi hj')
  rw [padicValInt.mul hi hj',hv,add_zero] at hy
  exact hy.mono (by omega)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b r i : ℕ} [Fact p.Prime] {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.gap_floor (h : MatchAt s t u) (ha : a ∈ s) (hb : b ∈ t)
    (hr : ∀ j < r, counts s j = counts t j)
    (hu : red p (gapShift s t r) ≠ 0) (hi : i ≤ (minpoly ℤ u).natDegree)
    (hn : jetCoeff (minpoly ℤ u) i ≠ 0) :
    ((minpoly ℤ u).natDegree+r+min a b-i)/p ≤ padicValInt p (jetCoeff (minpoly ℤ u) i) := by
  have hd := h.upper ha hb hr
  have he := (h.gap_pair ha hb hr hu hn).first (by omega)
  generalize (minpoly ℤ u).natDegree = g at *
  rwa [show s.sum-(i+(s.sum-(g+r+min a b)))=g+r+min a b-i by omega] at he

lemma MatchAt.gap_norm (h : MatchAt s t u) (ha : a ∈ s) (hb : b ∈ t)
    (hr : ∀ j < r, counts s j = counts t j) (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p)
    (hh : red p (chunk s p) ≠ red p (chunk t p)) :
    ((minpoly ℤ u).natDegree+r+min a b)/p ≤ padicValInt p ((minpoly ℤ u).eval 1) := by
  have hn := h.eval_one_ne
  rw [← jet_zero] at hn ⊢
  exact h.gap_floor ha hb hr (gap_shift_red hs ht h.hd hh hr) (Nat.zero_le _) hn

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b r : ℕ} [Fact p.Prime] {s t : Multiset ℕ} {u : ℝ}

lemma full_absorb {Q F : ℤ[X]} {n : ℕ} (hd : Q ∣ F)
    (hf : F.eval 1 ≠ 0) (hv : padicValInt p (F.eval 1) ≤ padicValInt p (Q.eval 1))
    (hm : (1-X)^n ∣ red p F) : (1-X)^n ∣ red p Q := by
  obtain ⟨R,rfl⟩ := hd
  rw [eval_mul] at hf hv
  have hr := right_ne_zero_of_mul hf
  rw [padicValInt.mul (left_ne_zero_of_mul hf) hr] at hv
  have hn : ¬ (p : ℤ) ∣ R.eval 1 := by
    intro hp
    have hh := (ord_power (p:=p) (k:=1) hr).mp (by simpa using hp)
    omega
  have hc := avoid_one (mt (red_one p R).mp hn)
  rw [show red p (Q*R) = red p Q * red p R from Polynomial.map_mul _] at hm
  exact hc.pow_left.dvd_of_dvd_mul_right hm

lemma radix_prime_cap (hd : 0 < s.sum) (hp : s.sum < p^2) :
    (radix s).eval 1 ≠ 0 ∧ padicValInt p ((radix s).eval 1) ≤ s.sum/p := by
  have he := radix_at_one hd
  have hn : (radix s).eval 1 * (denominator s : ℤ) ≠ 0 := by rw [he];exact neg_ne_zero.mpr (by positivity)
  have hv := congrArg (padicValInt p) he
  rw [padicValInt.mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    val_neg_factorial hp] at hv
  exact ⟨left_ne_zero_of_mul hn,by omega⟩

def gapLeft (s : Multiset ℕ) (u : ℝ) (a b r : ℕ) :=
  s.sum-((minpoly ℤ u).natDegree+r+min a b)

lemma MatchAt.gap_full (h : MatchAt s t u) (ha : a ∈ s) (hb : b ∈ t)
    (hr : ∀ j < r, counts s j = counts t j) (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p)
    (hh : red p (chunk s p) ≠ red p (chunk t p)) (hp : s.sum < p^2) (hl : p ≤ s.sum+1)
    (he : gapLeft s u a b r ≤ s.sum%p) :
    (1-X)^(s.sum+1-p) ∣ red p (minpoly ℤ u) := by
  obtain ⟨hn,hv⟩ := radix_prime_cap (by have := h.large_weight;omega : 0 < s.sum) hp
  apply full_absorb h.left_dvd hn
  · apply hv.trans
    apply le_trans _ (h.gap_norm ha hb hr hs ht hh)
    rw [Nat.le_div_iff_mul_le (Fact.out : p.Prime).pos,mul_comm]
    have := Nat.div_add_mod s.sum p
    unfold gapLeft at he
    omega
  · rw [radix_chunk hs hl]
    exact dvd_mul_right _ _

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b c e r : ℕ} [Fact p.Prime] {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.full_lift (h : MatchAt s t u) (hs : ∀ e ∈ s, e < p)
    (ht : ∀ e ∈ t, e < p) (hp : p ≤ s.sum+1)
    (hf : (1-X)^(s.sum+1-p) ∣ red p (minpoly ℤ u)) :
    (1-X)^(p-1) ∣ red p (secondBlock s p) * red p (chunk t p) -
      red p (secondBlock t p) * red p (chunk s p) := by
  obtain ⟨J,hJ⟩ := second_lift h.hd hs ht hp
  have hj : (1-X)^(s.sum+1-p) ∣ red p J :=
    hf.trans (Polynomial.map_dvd _ (h.lift_dvd hJ))
  exact block_cross (block_cancel (div_identity_red h.hd hs ht hp hJ) hj)

lemma chunk_ne_max (ha : a ∈ s) (hb : b ∈ t) (hs : ∀ i ∈ s, i ≤ a)
    (ht : ∀ i ∈ t, i ≤ b) (hpa : a < p) (hpb : b < p) (hne : a ≠ b) :
    red p (chunk s p) ≠ red p (chunk t p) := by
  intro he
  have hh := congrArg natDegree he
  rw [chunk_degree ha hs hpa,chunk_degree hb ht hpb] at hh
  omega

lemma top_two_le (hs : ∀ i ∈ s, i ≤ b) (hba : b ≤ a) :
    ∀ e ∈ (a ::ₘ b ::ₘ s), e ≤ a :=
  Multiset.forall_mem_cons.mpr ⟨le_rfl,Multiset.forall_mem_cons.mpr
    ⟨hba,fun i hi => (hs i hi).trans hba⟩⟩

lemma MatchAt.gap_peak (h : MatchAt (a ::ₘ b ::ₘ s) (c ::ₘ e ::ₘ t) u)
    (hs : ∀ i ∈ s, i ≤ b) (ht : ∀ i ∈ t, i ≤ e)
    (hba : b ≤ a) (hec : e ≤ c) (ha : a < p) (hc : c < p)
    (hgap : b+c < a+e) (hwide : p ≤ b+c) (hd : (a ::ₘ b ::ₘ s).sum < p^2)
    (hne : a ≠ c)
    (hr : ∀ j < r, counts (a ::ₘ b ::ₘ s) j = counts (c ::ₘ e ::ₘ t) j) :
    (a ::ₘ b ::ₘ s).sum % p < gapLeft (a ::ₘ b ::ₘ s) u a c r := by
  by_contra! hx
  have hsum := h.hd
  have hp : p ≤ (a ::ₘ b ::ₘ s).sum+1 := by
    simp only [Multiset.sum_cons] at hsum ⊢
    omega
  have hh := chunk_ne_max (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _)
    (top_two_le hs hba) (top_two_le ht hec) ha hc hne
  have hf := h.gap_full (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _) hr
    (under_prime hs hba ha) (under_prime ht hec hc) hh hd hp hx
  exact block_obstruction hs ht hba hec ha hc hgap hwide
    (h.full_lift (under_prime hs hba ha) (under_prime ht hec hc) hp hf)

lemma MatchAt.gap_near (h : MatchAt s t u) (ha : a ∈ s) (hb : b ∈ t)
    (hr : ∀ j < r, counts s j = counts t j) (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p)
    (hh : red p (chunk s p) ≠ red p (chunk t p)) (hp : s.sum < p^2)
    (hl : p ≤ s.sum-(minpoly ℤ u).natDegree) :
    s.sum % p < gapLeft s u a b r := by
  by_contra! he
  have hf := h.gap_full ha hb hr hs ht hh hp (by omega) he
  have hm := (minpoly.monic h.integral).map (Int.castRingHom (ZMod p))
  have hx := natDegree_le_of_dvd hf hm.ne_zero
  rw [red,(minpoly.monic h.integral).natDegree_map,natDegree_pow,← neg_sub,natDegree_neg,
    ← C_1,natDegree_X_sub_C,mul_one] at hx
  have := (Fact.out : p.Prime).pos
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p d m w : ℕ} [Fact p.Prime]

lemma val_fall_split {i : ℕ} (hi : i ≤ d) :
    padicValNat p (d-i).factorial + padicValNat p (d.descFactorial i) =
      padicValNat p d.factorial := by
  rw [← padicValNat.mul (Nat.factorial_ne_zero _) (Nat.descFactorial_pos.mpr hi).ne',
      Nat.factorial_mul_descFactorial hi]

lemma PairLimit.dual (h : PairLimit p d m w) :
    JetLimit p d m (padicValNat p d.factorial-w) := by
  intro K r hk
  rcases le_or_gt (padicValNat p d.factorial) w with hh|hh
  · exact ⟨0,Nat.zero_le _,by simp [Nat.sub_eq_zero_of_le hh]⟩
  obtain ⟨i,hi⟩ := h K r hk
  let j := min i d
  have hj : j ≤ d := min_le_right _ _
  have ha := congrArg (fun x => K*x) (val_fall_split (p:=p) hj)
  rw [mul_add] at ha
  rw [show d-i=d-j by unfold j;omega] at hi
  have hl := Nat.mul_le_mul_left r (show j ≤ i from min_le_left _ _)
  have hm := Nat.mul_le_mul_left K hh.le
  refine ⟨j,hj,?_⟩
  rw [Nat.mul_sub]
  omega

lemma jet_weight_dual {m w x : ℕ} (hm : JetWeight d m w) (hx : 0 < x)
    (h : ∀ p : ℕ, ∀ [Fact p.Prime], PairLimit p d m (padicValNat p x)) :
    d.factorial ∣ x*w := by
  rw [← Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.mul_pos hx hm.1).ne']
  intro p
  by_cases hp : p.Prime
  · let _ : Fact p.Prime := ⟨hp⟩
    have hh := hm.2 p _ (h p).dual
    rw [Nat.factorization_mul hx.ne' hm.1.ne',Finsupp.add_apply,Nat.factorization_def _ hp,
      Nat.factorization_def _ hp,Nat.factorization_def _ hp]
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma prime_rem_inj {d p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hl : p ≤ d) (ha : d < p^2) (hb : d < q^2) (he : d%p = d%q) : p=q := by
  by_contra hn
  have hd : p*q ∣ d-d%p := by
    apply (Nat.coprime_primes hp hq).mpr hn |>.mul_dvd_of_dvd_of_dvd
    · exact Nat.dvd_sub_mod _
    · rw [he]
      exact Nat.dvd_sub_mod _
  have hx := Nat.le_of_dvd (show 0 < d-d%p by have := Nat.mod_lt d hp.pos; omega) hd
  have hqle := hx.trans (Nat.sub_le d (d%p))
  rcases le_total p q with hh|hh
  · nlinarith
  · nlinarith

lemma prime_rem_card {d k : ℕ} {P : Finset ℕ}
    (h : ∀ p ∈ P, p.Prime ∧ p ≤ d ∧ d < p^2 ∧ d%p < k) : P.card ≤ k := by
  have hi : Set.InjOn (fun p => d%p) P := by
    intro p hp q hq he
    exact prime_rem_inj (h p hp).1 (h q hq).1 (h p hp).2.1 (h p hp).2.2.1 (h q hq).2.2.1 he
  have hs : P.image (fun p => d%p) ⊆ Finset.range k := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (h p hp).2.2.2
  simpa [Finset.card_image_of_injOn hi] using Finset.card_le_card hs

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b r m : ℕ} [Fact p.Prime] {s t : Multiset ℕ} {u : ℝ}

lemma jet_unit {Q : ℤ[X]} (h : (red p (Q.comp (X+1))).coeff m ≠ 0) :
    m ≤ Q.natDegree ∧ jetCoeff Q m ≠ 0 ∧ padicValInt p (jetCoeff Q m) = 0 := by
  rw [red,coeff_map,Int.coe_castRingHom,Ne,ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have hn : (Q.comp (X+1)).coeff m ≠ 0 := fun e => h (e.symm ▸ dvd_zero _)
  have ht : (X+1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℤ)
  have hi := le_natDegree_of_ne_zero hn
  rw [natDegree_comp,ht,mul_one] at hi
  exact ⟨hi,hn,padicValInt.eq_zero_of_not_dvd h⟩

lemma jet_multiplicity {Q : ℤ[X]} (h : X^m ∣ red p (Q.comp (X+1))) :
    (1-X)^m ∣ red p Q := by
  obtain ⟨R,hR⟩ := h
  have he := congrArg (fun P : (ZMod p)[X] => P.comp (X-1)) hR
  refine ⟨C ((-1:ZMod p)^m) * R.comp (X-1),?_⟩
  simp [red,map_comp,comp_assoc] at he
  rw [red,he,← mul_assoc,map_pow,← mul_pow]
  simp

lemma MatchAt.gap_order (h : MatchAt s t u) (ha : a ∈ s) (hb : b ∈ t)
    (hr : ∀ j < r, counts s j = counts t j)
    (hu : red p (gapShift s t r) ≠ 0) :
    (1-X)^(s.sum+1-p) ∣ (1-X)^gapLeft s u a b r * red p (minpoly ℤ u) := by
  have hm : red p ((minpoly ℤ u).comp (X+1)) ≠ 0 :=
    red_comp_shift_ne (((minpoly.monic h.integral).map _).ne_zero)
  obtain ⟨i,hi,T,ht,_⟩ := first_nonzero hm
  obtain ⟨hle,hne,hval⟩ := jet_unit hi
  have hf := h.gap_floor ha hb hr hu hle hne
  rw [hval,Nat.le_zero,Nat.div_eq_zero_iff_lt (Fact.out : p.Prime).pos] at hf
  have hd := mul_dvd_mul (dvd_refl ((1-X : (ZMod p)[X])^gapLeft s u a b r))
    (jet_multiplicity (Q:=minpoly ℤ u) (p:=p) (m:=i) ⟨T,ht⟩)
  rw [← pow_add] at hd
  exact (pow_dvd_pow _ (by unfold gapLeft; omega)).trans hd

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p k n : ℕ} [Fact p.Prime]

lemma partial_cancel {J H : (ZMod p)[X]}
    (he : (1-X)^p * J = (1-X)^k * (X^(p+2) * H))
    (hj : (1-X)^k ∣ (1-X)^n * J) : (1-X)^(p-n) ∣ H := by
  obtain ⟨K,hK⟩ := hj
  have hd : (1-X)^p ∣ (1-X)^n * (X^(p+2) * H) := by
    refine ⟨K,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero k (one_X_ne p))
    rw [mul_left_comm,← he,mul_left_comm _ ((1-X)^p),mul_left_comm ((1-X)^k),← hK]
  have hc : IsCoprime (1-X : (ZMod p)[X]) X := ⟨1,1,by ring⟩
  apply (hc.pow_left.pow_right (n := p+2)).dvd_of_dvd_mul_left
  rcases le_total n p with hl|hl
  · rw [show (1-X : (ZMod p)[X])^p = (1-X)^n*(1-X)^(p-n) by rw [← pow_add,Nat.add_sub_of_le hl]] at hd
    exact (mul_dvd_mul_iff_left (pow_ne_zero n (one_X_ne p))).mp hd
  · simp [Nat.sub_eq_zero_of_le hl]

lemma partial_cross {A B C D : (ZMod p)[X]}
    (he : (1-X)^n ∣ B * ((1-X)^(p-1)-X^2*C) - A * ((1-X)^(p-1)-X^2*D)) :
    (1-X)^(min (p-1) n) ∣ A * D - B * C := by
  have hc : IsCoprime (1-X : (ZMod p)[X]) X := ⟨1,1,by ring⟩
  apply (hc.pow_left.pow_right (n := 2)).dvd_of_dvd_mul_left
  obtain ⟨H,hH⟩ := (pow_dvd_pow (1-X) (min_le_right (p-1) n)).trans he
  obtain ⟨K,hK⟩ := pow_dvd_pow (1-X : (ZMod p)[X]) (min_le_left (p-1) n)
  refine ⟨H - B*K + A*K,?_⟩
  rw [hK] at hH
  linear_combination hH

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b c e : ℕ} {s t : Multiset ℕ} {u : ℝ} [Fact p.Prime]

lemma block_short {m : ℕ} (hs : ∀ i ∈ s, i ≤ b) (ht : ∀ i ∈ t, i ≤ e)
    (hba : b ≤ a) (hec : e ≤ c) (ha : a < p) (hc : c < p)
    (hgap : b+c < a+e) (hwide : p ≤ b+c)
    (hd : (1-X)^m ∣
      red p (secondBlock (a ::ₘ b ::ₘ s) p) * red p (chunk (c ::ₘ e ::ₘ t) p) -
      red p (secondBlock (c ::ₘ e ::ₘ t) p) * red p (chunk (a ::ₘ b ::ₘ s) p)) :
    m+b+c+2 ≤ 2*p := by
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

lemma MatchAt.partial_lift {r : ℕ} (h : MatchAt s t u)
    (ha : a ∈ s) (hb : b ∈ t) (hr : ∀ j < r, counts s j = counts t j)
    (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p) (hp : p ≤ s.sum+1)
    (hh : red p (chunk s p) ≠ red p (chunk t p)) :
    (1-X)^(min (p-1) (p-gapLeft s u a b r)) ∣
      red p (secondBlock s p) * red p (chunk t p) -
        red p (secondBlock t p) * red p (chunk s p) := by
  obtain ⟨J,hJ⟩ := second_lift h.hd hs ht hp
  have hj := h.gap_order ha hb hr (gap_shift_red hs ht h.hd hh hr)
  have hk := hj.trans (mul_dvd_mul_left _ (show red p (minpoly ℤ u) ∣ red p J from
    Polynomial.map_dvd _ (h.lift_dvd hJ)))
  exact partial_cross (partial_cancel (div_identity_red h.hd hs ht hp hJ) hk)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b c e r : ℕ} {s t : Multiset ℕ} {u : ℝ} [Fact p.Prime]

lemma MatchAt.partial_peak (h : MatchAt (a ::ₘ b ::ₘ s) (c ::ₘ e ::ₘ t) u)
    (hs : ∀ i ∈ s, i ≤ b) (ht : ∀ i ∈ t, i ≤ e)
    (hba : b ≤ a) (hec : e ≤ c) (ha : a < p) (hc : c < p)
    (hgap : b+c < a+e) (hwide : p ≤ b+c) (hne : a ≠ c)
    (hr : ∀ j < r, counts (a ::ₘ b ::ₘ s) j = counts (c ::ₘ e ::ₘ t) j) :
    b+c+2 ≤ p + gapLeft (a ::ₘ b ::ₘ s) u a c r := by
  have hd := h.hd
  have hp : p ≤ (a ::ₘ b ::ₘ s).sum+1 := by
    simp only [Multiset.sum_cons] at hd ⊢
    omega
  have hh := chunk_ne_max (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _)
    (top_two_le hs hba) (top_two_le ht hec) ha hc hne
  have hx := h.partial_lift (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _) hr
    (under_prime hs hba ha) (under_prime ht hec hc) hp hh
  have hy := block_short hs ht hba hec ha hc hgap hwide hx
  omega

lemma MatchAt.partial_peak_both (h : MatchAt (a ::ₘ b ::ₘ s) (c ::ₘ e ::ₘ t) u)
    (hs : ∀ i ∈ s, i ≤ b) (ht : ∀ i ∈ t, i ≤ e)
    (hba : b ≤ a) (hec : e ≤ c) (ha : a < p) (hc : c < p)
    (hgap : b+c ≠ a+e) (hwide : p ≤ min (b+c) (a+e)) (hne : a ≠ c)
    (hr : ∀ j < r, counts (a ::ₘ b ::ₘ s) j = counts (c ::ₘ e ::ₘ t) j) :
    (minpoly ℤ u).natDegree + r + min a c + min (b+c) (a+e) + 2 ≤ (a ::ₘ b ::ₘ s).sum + p := by
  have hu := h.upper (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _) hr
  rcases lt_or_gt_of_ne hgap with hh | hh
  · have hl := h.partial_peak hs ht hba hec ha hc hh (by omega) hne hr
    unfold gapLeft at hl
    omega
  · have hl := h.flip.partial_peak ht hs hec hba hc ha (by omega) (by omega) hne.symm
      (r:=r) (fun i hi => (hr i hi).symm)
    unfold gapLeft at hl
    rw [← h.hd] at hl
    omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {a b c e r : ℕ} {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.peak_count (h : MatchAt (a ::ₘ b ::ₘ s) (c ::ₘ e ::ₘ t) u)
    (hs : ∀ i ∈ s, i ≤ b) (ht : ∀ i ∈ t, i ≤ e)
    (hba : b ≤ a) (hec : e ≤ c) (hgap : b+c < a+e) (hne : a ≠ c)
    (hr : ∀ j < r, counts (a ::ₘ b ::ₘ s) j = counts (c ::ₘ e ::ₘ t) j)
    {P : Finset ℕ} (hh : ∀ p ∈ P, p.Prime ∧ a<p ∧ c<p ∧ (a ::ₘ b ::ₘ s).sum < p^2 ∧
      p ≤ max (b+c) ((a ::ₘ b ::ₘ s).sum-(minpoly ℤ u).natDegree)) :
    P.card ≤ gapLeft (a ::ₘ b ::ₘ s) u a c r := by
  apply prime_rem_card (d:=(a ::ₘ b ::ₘ s).sum)
  intro p hp
  obtain ⟨hpp,ha,hc,hl,hp'⟩ := hh p hp
  let _ : Fact p.Prime := ⟨hpp⟩
  have hd := h.hd
  refine ⟨hpp,?_,hl,?_⟩
  · simp only [Multiset.sum_cons] at hd hp' ⊢
    omega
  rcases le_max_iff.mp hp' with hh|hh
  · exact h.gap_peak hs ht hba hec ha hc hgap hh hl hne hr
  have hj := chunk_ne_max (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _)
    (top_two_le hs hba) (top_two_le ht hec) ha hc hne
  exact h.gap_near (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _) hr
    (under_prime hs hba ha) (under_prime ht hec hc) hj hl hh

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def ratePoly (p : ℕ) (s : Multiset ℕ) : (ZMod p)[X] :=
  (s.map (fun e => 1+C (e:ZMod p)*X)).prod

variable {p a b L : ℕ} {s t : Multiset ℕ}

lemma ratePoly_cons (e : ℕ) (s : Multiset ℕ) :
    ratePoly p (e ::ₘ s) = (1+C (e:ZMod p)*X)*ratePoly p s := by simp [ratePoly]

lemma ratePoly_zero (s : Multiset ℕ) : (ratePoly p s).coeff 0 = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [ratePoly]
  | cons e s ih => simp [ratePoly_cons,ih]

lemma ratePoly_one (s : Multiset ℕ) : (ratePoly p s).coeff 1 = (s.sum : ZMod p) := by
  induction s using Multiset.induction_on with
  | empty => simp [ratePoly,coeff_one]
  | cons e s ih =>
    rw [ratePoly_cons,add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul,ratePoly_zero,ih]
    simp [add_comm]

lemma ratePoly_degree [Fact p.Prime] (s : Multiset ℕ) : (ratePoly p s).natDegree ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [ratePoly]
  | cons e s ih =>
    rw [ratePoly_cons,Multiset.card_cons]
    have hl := natDegree_C_mul_le (e:ZMod p) X
    rw [natDegree_X] at hl
    apply natDegree_mul_le.trans
    have hd := natDegree_add_le 1 (C (e:ZMod p)*X)
    rw [natDegree_one] at hd
    omega

lemma ratePoly_diff {s t : Multiset ℕ} (h : s.sum = t.sum) :
    X^2 ∣ ratePoly p s - ratePoly p t := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  interval_cases i <;> simp [coeff_sub,ratePoly_zero,ratePoly_one,h]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b L : ℕ} [Fact p.Prime] {s t : Multiset ℕ}
lemma rate_nat_inj (ha : a < p) (hb : b < p) (he : (a:ZMod p)=b) : a=b := by
  rwa [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at he

lemma rate_nat_ne (ha : 0 < a) (hb : a < p) : (a:ZMod p) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact fun h => hb.not_ge (Nat.le_of_dvd ha h)

lemma ratePoly_root (ha : 0 < a) (hb : a < p) (ht : ∀ e ∈ t, e < p) :
    (ratePoly p t).eval (-(a:ZMod p)⁻¹) = 0 ↔ a ∈ t := by
  have hn := rate_nat_ne ha hb
  induction t using Multiset.induction_on with
  | empty => simp [ratePoly]
  | cons b t ih =>
    obtain ⟨he,hf⟩ := Multiset.forall_mem_cons.mp ht
    rw [ratePoly_cons,eval_mul,mul_eq_zero,Multiset.mem_cons]
    refine or_congr ?_ (ih hf)
    rw [eval_add,eval_one,eval_mul,eval_C,eval_X,mul_neg,← sub_eq_add_neg,sub_eq_zero]
    constructor
    · intro hh
      exact rate_nat_inj hb he (by simpa [hn,mul_assoc] using congrArg (· * (a:ZMod p)) hh)
    · rintro rfl
      rw [mul_inv_cancel₀ hn]

lemma ratePoly_inj (hs : ∀ e ∈ s, 0 < e ∧ e < p) (ht : ∀ e ∈ t, 0 < e ∧ e < p)
    (he : ratePoly p s = ratePoly p t) : s=t := by
  induction s using Multiset.induction_on generalizing t with
  | empty =>
    by_contra hn
    obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero (Ne.symm hn)
    have hh := (ratePoly_root (ht _ ha).1 (ht _ ha).2 (fun e h => (ht e h).2)).mpr ha
    rw [← he] at hh
    simp [ratePoly] at hh
  | cons a s ih =>
    obtain ⟨⟨ha,hb⟩,hs⟩ := Multiset.forall_mem_cons.mp hs
    have hh : (ratePoly p (a ::ₘ s)).eval (-(a:ZMod p)⁻¹) = 0 := by
      simp [ratePoly_cons,rate_nat_ne ha hb]
    rw [he] at hh
    obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ((ratePoly_root ha hb (fun e h => (ht e h).2)).mp hh)
    rw [ratePoly_cons,ratePoly_cons] at he
    have hn : 1+C (a:ZMod p)*X ≠ 0 := by
      intro hz
      simpa using congrArg (eval 0) hz
    rw [ih hs (Multiset.forall_mem_cons.mp ht).2 (mul_left_cancel₀ hn he)]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b L : ℕ} [Fact p.Prime] {s t : Multiset ℕ}

lemma rate_interpolate (hd : s.sum=t.sum) (hs : s.card ≤ L) (ht : t.card ≤ L)
    (hp : L ≤ p)
    (he : ∀ j : ℕ, 0 < j → j < L →
      (ratePoly p s).eval (j:ZMod p)⁻¹ = (ratePoly p t).eval (j:ZMod p)⁻¹) :
    ratePoly p s = ratePoly p t := by
  obtain ⟨D,hD⟩ := ratePoly_diff (p:=p) hd
  by_contra hn
  have hz : D ≠ 0 := by intro h;apply hn; apply sub_eq_zero.mp;rw [hD,h,mul_zero]
  have hh := (natDegree_sub_le (ratePoly p s) (ratePoly p t)).trans
    (max_le ((ratePoly_degree _).trans hs) ((ratePoly_degree _).trans ht))
  rw [hD,natDegree_mul (pow_ne_zero _ X_ne_zero) hz,natDegree_X_pow] at hh
  let f := fun i : Fin (L-1) => (((i.val+1:ℕ):ZMod p)⁻¹)
  have hi : Function.Injective f := by
    intro i j h
    have h₁ := i.isLt
    have h₂ := j.isLt
    simp only [f,inv_inj,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (show i.val+1 < p by omega),
      Nat.mod_eq_of_lt (show j.val+1 < p by omega)] at h
    exact Fin.ext (by omega)
  apply hz
  apply D.eq_zero_of_natDegree_lt_card_of_eval_eq_zero hi
  · intro i
    have h₁ := i.isLt
    have hm := congrArg (eval (f i)) hD
    rw [eval_sub,eval_mul,eval_pow,eval_X,show (ratePoly p s).eval (f i) =
      (ratePoly p t).eval (f i) from he (i.val+1) (by omega) (by omega),sub_self] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_left (pow_ne_zero _ (inv_ne_zero
      (rate_nat_ne (a:=i.val+1) (p:=p) (by omega) (by omega))))
  · rw [Fintype.card_fin];omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a j : ℕ} [Fact p.Prime]

lemma rate_choose (a j : ℕ) (hj : j+1 < p) :
    ((a+(j+1)).choose a : ZMod p) =
      ((a+j).choose a : ZMod p) * (1+(a:ZMod p)*((j+1:ℕ):ZMod p)⁻¹) := by
  have hn := rate_nat_ne (p:=p) (a:=j+1) (by omega) hj
  have he := Nat.add_one_mul_choose_eq (a+j) j
  rw [show a+j+1=a+(j+1) by omega,← Nat.choose_symm_add,← Nat.choose_symm_add] at he
  have hv := congrArg (Nat.cast : ℕ → ZMod p) he
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add a (j+1)] at hv
  apply mul_right_cancel₀ hn
  rw [← hv,mul_assoc,add_mul 1,one_mul,mul_assoc,inv_mul_cancel₀ hn]
  ring

lemma rate_counts (s : Multiset ℕ) (hj : j+1 < p) :
    (counts s (j+1) : ZMod p) = counts s j * (ratePoly p s).eval ((j+1:ℕ):ZMod p)⁻¹ := by
  induction s using Multiset.induction_on with
  | empty => simp [counts, sigPolyVal, ratePoly]
  | cons e s ih =>
    rw [counts_cons,counts_cons,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      rate_choose e j hj,ih,ratePoly_cons,eval_mul,eval_add,eval_one,eval_mul,eval_C,eval_X]
    ring

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a L : ℕ} [Fact p.Prime] {s t v : Multiset ℕ}

lemma rate_counts_add (s t : Multiset ℕ) (i : ℕ) :
    counts (s+t) i = counts s i * counts t i := by
  simp [counts,sigPolyVal]

lemma rate_prefix (hv : ∀ i ∈ v, i ≤ a)
    (hp : a+L ≤ p) (he : red p (chunk (v+s) p) = red p (chunk (v+t) p))
    (j : ℕ) (hj : j < L) : (counts s j : ZMod p) = counts t j := by
  have hi := congrArg (fun P : (ZMod p)[X] => P.coeff j) he
  have hn : (counts v j : ZMod p) ≠ 0 := counts_no_zero (fun e h => by have := hv e h;omega)
  simp only [chunk_coeff,if_pos (show j < p by omega),rate_counts_add,Int.cast_mul] at hi
  exact mul_left_cancel₀ hn hi

lemma rate_block_eq (hs : ∀ i ∈ s, i ≤ a) (hv : ∀ i ∈ v, i ≤ a)
    (hp : a+L ≤ p) (he : red p (chunk (v+s) p) = red p (chunk (v+t) p))
    (hd : s.sum=t.sum) (hsc : s.card ≤ L) (htc : t.card ≤ L) :
    ratePoly p s = ratePoly p t := by
  apply rate_interpolate hd hsc htc (by omega)
  intro j hj hj'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hx := rate_prefix hv hp he (i+1) hj'
  have hy := rate_prefix hv hp he i (by omega)
  have hn : (counts s i : ZMod p) ≠ 0 := counts_no_zero (fun e h => by have := hs e h;omega)
  have hi : i+1 < p := by omega
  rw [rate_counts s hi,rate_counts t hi,← hy] at hx
  exact mul_left_cancel₀ hn hx

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b c e L r : ℕ} [Fact p.Prime] {s t v : Multiset ℕ} {u : ℝ}

lemma MatchAt.block_ne_cancel (h : MatchAt (v+s) (v+t) u)
    (hs : ∀ i ∈ v+s, i ≤ a) (ht : ∀ i ∈ v+t, i ≤ a)
    (hp : a+L ≤ p) (ha : a < p) (hsc : s.card ≤ L) (htc : t.card ≤ L) :
    red p (chunk (v+s) p) ≠ red p (chunk (v+t) p) := by
  intro he
  have hd := h.hd
  simp only [Multiset.sum_add, Nat.add_left_cancel_iff] at hd
  have hk : ∀ i ∈ s, i ≤ a := fun i hi => hs i (Multiset.mem_add.mpr (Or.inr hi))
  have hv : ∀ i ∈ v, i ≤ a := fun i hi => hs i (Multiset.mem_add.mpr (Or.inl hi))
  have hr := rate_block_eq hk hv hp he hd hsc htc
  apply h.ne
  rw [ratePoly_inj (fun i hi =>
    ⟨h.hs i (Multiset.mem_add.mpr (Or.inr hi)),(hk i hi).trans_lt ha⟩)
    (fun i hi => ⟨h.ht i (Multiset.mem_add.mpr (Or.inr hi)),
      (ht i (Multiset.mem_add.mpr (Or.inr hi))).trans_lt ha⟩) hr]

lemma MatchAt.block_ne_common (h : MatchAt (a ::ₘ s) (a ::ₘ t) u)
    (hs : ∀ i ∈ s, i ≤ a) (ht : ∀ i ∈ t, i ≤ a)
    (hsc : a+s.card ≤ p) (htc : a+t.card ≤ p) (ha : a < p) :
    red p (chunk (a ::ₘ s) p) ≠ red p (chunk (a ::ₘ t) p) := by
  have hx : MatchAt (({a}:Multiset ℕ)+s) ({a}+t) u := by simpa using h
  simpa using hx.block_ne_cancel (a:=a) (L:=max s.card t.card)
    (by simpa using hs)
    (by simpa using ht)
    (by omega) ha (by omega) (by omega)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b c e r : ℕ} {s t : Multiset ℕ} {u : ℝ} [Fact p.Prime]

lemma MatchAt.same_peak (h : MatchAt (a ::ₘ b ::ₘ s) (a ::ₘ e ::ₘ t) u)
    (hs : ∀ i ∈ s, i ≤ b) (ht : ∀ i ∈ t, i ≤ e)
    (he : e ≤ a) (hgap : b < e) (hwide : p ≤ a+b)
    (hsc : a+s.card < p) (htc : a+t.card < p)
    (hr : ∀ j < r, counts (a ::ₘ b ::ₘ s) j = counts (a ::ₘ e ::ₘ t) j) :
    (minpoly ℤ u).natDegree + r + 2 + a ≤ s.sum + p := by
  have ha : a < p := by omega
  have hb : b ≤ a := by omega
  have hp : p ≤ (a ::ₘ b ::ₘ s).sum+1 := by simp only [Multiset.sum_cons];omega
  have hh := h.block_ne_common (Multiset.forall_mem_cons.mpr
      ⟨hb,fun i hi => (hs _ hi).trans hb⟩)
    (Multiset.forall_mem_cons.mpr ⟨he,fun i hi => (ht _ hi).trans he⟩)
    (by rw [Multiset.card_cons];omega) (by rw [Multiset.card_cons];omega) ha
  have hx := h.partial_lift (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _) hr
    (under_prime hs hb ha) (under_prime ht he ha) hp hh
  have hy := block_short hs ht hb he ha ha (by omega) (by omega) hx
  have hu := h.upper (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _) hr
  simp only [gapLeft,Multiset.sum_cons] at hy hu
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma eulerP_root_neg (s : Multiset ℕ) : ∀ x ∈ (eulerP s).roots, NegReal x := by
  have hn : eulerP s ≠ 0 := by intro he; have := eulerP_zero s; simp [he] at this
  exact fun x hx => eulerP_neg s x ((mem_roots hn).mp hx)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma circle_re (w : ℂ) : ‖1-w‖^2 = 1 + ‖w‖^2 - 2*w.re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im]
  ring

lemma circle_factor (w : ℂ) {x : ℂ} (hx : NegReal x) :
    ‖w-x‖^2 = (1+‖x‖)*‖w‖^2+‖x‖*(1+‖x‖-‖1-w‖^2) := by
  have he : x = (x.re : ℂ) := by apply Complex.ext <;> simp [hx.1]
  have hn : ‖x‖ = -x.re := by
    conv_lhs => rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_neg hx.2]
  rw [circle_re,hn]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,hx.1]
  ring

lemma circle_mono {w z x : ℂ} (hx : NegReal x) (hw : ‖w‖^2 ≤ ‖z‖^2)
    (hy : ‖1-z‖^2 ≤ ‖1-w‖^2) : ‖w-x‖^2 ≤ ‖z-x‖^2 := by
  rw [circle_factor w hx,circle_factor z hx]
  exact add_le_add (mul_le_mul_of_nonneg_left hw (by positivity))
    (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg x))

lemma circle_scaled {w z x : ℂ} {l : ℝ} (hx : NegReal x)
    (hl : l ≤ 1) (hw : ‖w‖^2 = l*‖z‖^2)
    (hy : ‖1-w‖^2 ≤ l*‖1-z‖^2) : l*‖z-x‖^2 ≤ ‖w-x‖^2 := by
  rw [circle_factor w hx,circle_factor z hx,hw]
  linarith [mul_le_mul_of_nonneg_left hy (norm_nonneg x),
    mul_nonneg (sub_nonneg.mpr hl) (by positivity : 0 ≤ ‖x‖*(1+‖x‖))]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {w z : ℂ} {l : ℝ}

lemma circle_prod (R : Multiset ℂ) (hl : 0 ≤ l)
    (he : ∀ x ∈ R, l * ‖w-x‖^2 ≤ ‖z-x‖^2) :
    l^R.card * ‖(R.map (w-·)).prod‖^2 ≤ ‖(R.map (z-·)).prod‖^2 := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons x R ih =>
    obtain ⟨hx,hr⟩ := Multiset.forall_mem_cons.mp he
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,
      Multiset.card_cons,pow_succ' l,norm_mul,norm_mul,mul_pow,mul_pow,mul_mul_mul_comm]
    exact mul_le_mul hx (ih hr) (by positivity) (by positivity)

lemma circle_prod_euler (s : Multiset ℕ) (hl : 0 ≤ l)
    (he : ∀ x : ℂ, NegReal x → l * ‖w-x‖^2 ≤ ‖z-x‖^2) :
    l^(eulerP s).roots.card * ‖(eulerP s).eval w‖^2 ≤ ‖(eulerP s).eval z‖^2 := by
  have hf := (IsAlgClosed.splits (eulerP s)).eval_eq_prod_roots
  rw [hf,hf z,norm_mul,norm_mul,mul_pow,mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (circle_prod _ hl (fun x hx => he x (eulerP_root_neg s x hx))) (by positivity)

lemma circle_eq {s : Multiset ℕ} (h : aeval w (radix s) = 0) :
    (‖1-w‖^2)^s.sum = (‖w‖^2)^2 * ‖(eulerP s).eval w‖^2 := by
  rw [radix,map_sub,map_pow,map_mul,map_pow,map_sub,map_one,aeval_X,sub_eq_zero,
    ← eulerP_eval] at h
  have he := congrArg norm h
  rw [norm_pow,norm_mul,norm_pow] at he
  rw [← pow_mul,mul_comm 2 s.sum,pow_mul,he,mul_pow]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {w z : ℂ} {l : ℝ} {s : Multiset ℕ}

lemma circle_order (hd : 0 < s.sum) (hw : aeval w (radix s) = 0)
    (hz : aeval z (radix s) = 0) (he : ‖w‖^2 ≤ ‖z‖^2) :
    ‖1-w‖^2 ≤ ‖1-z‖^2 := by
  by_contra! hn
  have h := circle_prod_euler (w:=w) (z:=z) s (zero_le_one : (0:ℝ) ≤ 1)
    (fun x hx => by rw [one_mul];exact circle_mono hx he hn.le)
  rw [one_pow,one_mul] at h
  have ha := pow_lt_pow_left₀ hn (sq_nonneg _) hd.ne'
  rw [circle_eq hw,circle_eq hz] at ha
  exact ha.not_ge (mul_le_mul (pow_le_pow_left₀ (by positivity) he 2) h (by positivity) (by positivity))

lemma circle_scale_order (hd : (eulerP s).roots.card + 2 ≤ s.sum)
    (hw : aeval w (radix s) = 0) (hz : aeval z (radix s) = 0)
    (hl : 0 ≤ l) (hlt : l ≤ 1) (he : ‖w‖^2 = l*‖z‖^2) :
    l*‖1-z‖^2 ≤ ‖1-w‖^2 := by
  by_contra! hn
  have h := circle_prod_euler (w:=z) (z:=w) s hl (fun x hx => circle_scaled hx hlt he hn.le)
  have ha := pow_lt_pow_left₀ hn (sq_nonneg _) (by omega : s.sum ≠ 0)
  rw [mul_pow,circle_eq hw,circle_eq hz,he,mul_pow] at ha
  apply ha.not_ge
  calc
    _ ≤ l^((eulerP s).roots.card+2) * ((‖z‖^2)^2 * ‖(eulerP s).eval z‖^2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hl hlt hd) (by positivity)
    _ = l^2 * (‖z‖^2)^2 * (l^(eulerP s).roots.card * ‖(eulerP s).eval z‖^2) := by
      rw [pow_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

structure CirclePair (w z : ℂ) (l : ℝ) : Prop where
  hl : 0 ≤ l
  hlt : l ≤ 1
  hw : 1 ≤ ‖w‖
  hz : 1 ≤ ‖z‖
  hyw : ‖1-w‖^2 ≤ 2
  hyz : ‖1-z‖^2 ≤ 2
  hx : ‖w‖^2 = l*‖z‖^2
  hle : l*‖1-z‖^2 ≤ ‖1-w‖^2
  hge : ‖1-w‖^2 ≤ ‖1-z‖^2

variable {w z x : ℂ} {l : ℝ}
end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma real_min_roots {u : ℝ} (hu : IsIntegral ℤ u) :
    ((minpoly ℤ u).map (Int.castRingHom ℂ)).roots.Nodup := by
  have hx : IsIntegral ℚ u := hu.tower_top
  have hs : (minpoly ℚ u).Separable := (minpoly.irreducible hx).separable
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hu] at hs
  have hn := hs.map (f:=algebraMap ℚ ℂ)
  rw [map_map,show (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ by exact Subsingleton.elim _ _] at hn
  exact nodup_roots hn

lemma circle_unique {w z : ℂ} (hx : ‖w‖^2 = ‖z‖^2) (hy : ‖1-w‖^2 = ‖1-z‖^2) :
    w = z ∨ w = starRingEnd ℂ z := by
  rw [circle_re,circle_re] at hy
  have hr : w.re = z.re := by linarith
  simp only [Complex.sq_norm,Complex.normSq_apply,hr] at hx
  have hi : w.im^2 = z.im^2 := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with h | h
  · exact Or.inl (Complex.ext hr h)
  · exact Or.inr (Complex.ext (by simpa using hr) (by simpa using h))

lemma circle_card {R : Multiset ℂ} {z : ℂ} (hn : R.Nodup)
    (hh : ∀ w ∈ R, 1 ≤ ‖w‖ → w=z ∨ w=starRingEnd ℂ z) :
    (R.filter (fun w => 1 ≤ ‖w‖)).card ≤ 2 := by
  classical
  have hl : R.filter (fun w => 1 ≤ ‖w‖) ≤ ({z, starRingEnd ℂ z} : Multiset ℂ) := by
    apply (Multiset.le_iff_subset (hn.filter _)).mpr
    intro w hw
    obtain ⟨hm,hh'⟩ := Multiset.mem_filter.mp hw
    simpa using hh w hm hh'
  simpa using Multiset.card_le_card hl

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma circle_prod_le (R : Multiset ℂ) {B : ℝ} (hb : 0 ≤ B) (h : ∀ w ∈ R, ‖w‖ ≤ B) :
    ‖R.prod‖ ≤ B^R.card := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons x R ih =>
    obtain ⟨hx,hr⟩ := Multiset.forall_mem_cons.mp h
    rw [Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ']
    exact mul_le_mul hx (ih hr) (norm_nonneg _) hb

lemma circle_nine (R : Multiset ℂ) (hh : ∀ w ∈ R, 1 ≤ ‖w‖ → ‖w‖ ≤ 3)
    (hk : (R.filter (fun w => 1 ≤ ‖w‖)).card ≤ 2) : ‖R.prod‖ ≤ 9 := by
  have ha := circle_prod_le (R.filter (fun w => 1 ≤ ‖w‖)) (by norm_num : (0:ℝ) ≤ 3)
    (fun w hw => hh w (Multiset.mem_filter.mp hw).1 (Multiset.mem_filter.mp hw).2)
  have hb := circle_prod_le (R.filter (fun w => ¬ 1 ≤ ‖w‖)) (by norm_num : (0:ℝ) ≤ 1)
    (fun w hw => le_of_not_ge (Multiset.mem_filter.mp hw).2)
  rw [one_pow] at hb
  conv_lhs => rw [← Multiset.filter_add_not (fun w => 1 ≤ ‖w‖) R,Multiset.prod_add,norm_mul]
  apply (mul_le_mul ha hb (norm_nonneg _) (by positivity)).trans
  rw [mul_one]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hk).trans (by norm_num)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {u : ℝ}

lemma real_min_outside (hu : IsIntegral ℤ u) (hp : 0 < u) (ht : u < 1/10)
    (hq : IsUnit ((minpoly ℤ u).eval 0)) {z : ℂ}
    (hh : ∀ w : ℂ, 1 ≤ ‖w‖ → aeval w (minpoly ℤ u) = 0 → ‖w‖ ≤ 3) :
    ∃ w : ℂ, 1 ≤ ‖w‖ ∧ aeval w (minpoly ℤ u) = 0 ∧ w ≠ z ∧ w ≠ starRingEnd ℂ z := by
  let f := (minpoly ℤ u).map (Int.castRingHom ℂ)
  have hf : f.Monic := (minpoly.monic hu).map _
  have hn : f.roots.Nodup := real_min_roots hu
  have hr : (u:ℂ) ∈ f.roots := by
    apply (mem_roots hf.ne_zero).mpr
    have he := congrArg (algebraMap ℝ ℂ) (minpoly.aeval ℤ u)
    rw [map_zero,← aeval_algebraMap_apply] at he
    unfold f
    rw [IsRoot,eval_map]
    exact he
  obtain ⟨R,hR⟩ := Multiset.exists_cons_of_mem hr
  have hr' : ∀ w ∈ R, aeval w (minpoly ℤ u) = 0 := by
    intro w hw
    rw [aeval_def,← eval_map]
    exact (mem_roots hf.ne_zero).mp (hR.symm ▸ (Multiset.mem_cons_of_mem (a:=w) (b:=(u:ℂ)) hw))
  by_contra! he
  rw [hR,Multiset.nodup_cons] at hn
  have hc := circle_card (z:=z) hn.2 (fun w hw h1 => or_iff_not_imp_left.mpr (he w h1 (hr' w hw)))
  have hl := circle_nine R (fun w hw h1 => hh w h1 (hr' w hw)) hc
  have ha := congrArg (fun z : ℂ => ‖z‖) ((IsAlgClosed.splits f).coeff_zero_eq_prod_roots_of_monic hf)
  have h0 : ‖f.coeff 0‖ = 1 := by
    rcases Int.isUnit_iff.mp hq with h|h <;>
      simp [f,coeff_map,coeff_zero_eq_eval_zero (p:=minpoly ℤ u),h]
  rw [h0,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,hR,Multiset.prod_cons,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at ha
  nlinarith

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {u : ℝ} {s t : Multiset ℕ} {a : ℕ} {w : ℂ}

lemma MatchAt.circle_transfer (h : MatchAt s t u) (hw : 1 ≤ ‖w‖)
    (hz : aeval w (minpoly ℤ u) = 0) :
    aeval w (radix s) = 0 ∧ (eulerP s).eval w = (eulerP t).eval w := by
  have transfer (P : ℤ[X]) (hp : minpoly ℤ u ∣ P) : aeval w P = 0 := by
    obtain ⟨R,rfl⟩ := hp
    rw [map_mul,hz,zero_mul]
  have he := transfer _ h.left_dvd
  have hf := transfer _ h.flip.left_dvd
  refine ⟨he,?_⟩
  rw [radix,map_sub,map_pow,map_mul,map_pow,map_sub,map_one,aeval_X,sub_eq_zero,
    ← eulerP_eval] at he hf
  rw [h.hd] at he
  have hw' : w ≠ 0 := by rintro rfl; norm_num at hw
  exact mul_left_cancel₀ (pow_ne_zero 2 hw') (he.symm.trans hf)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def radial (b : ℝ) (P : ℂ[X]) :=
  ∑ i ∈ Finset.range (P.natDegree+1), ‖P.coeff i‖ * b^i

variable {b : ℝ} {P Q : ℂ[X]} {n i : ℕ}

lemma radial_range (h : P.natDegree ≤ n) (b : ℝ) :
    radial b P = ∑ i ∈ Finset.range (n+1), ‖P.coeff i‖*b^i := by
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
  intro i _ hi
  rw [Finset.mem_range] at hi
  rw [coeff_eq_zero_of_natDegree_lt (by omega),norm_zero,zero_mul]

lemma radial_nn (hb : 0 ≤ b) (P : ℂ[X]) : 0 ≤ radial b P :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma radial_coeff (hb : 0 ≤ b) (P : ℂ[X]) (i : ℕ) :
    ‖P.coeff i‖ * b^i ≤ radial b P := by
  rw [radial_range (le_max_left _ i)]
  exact Finset.single_le_sum (f:=fun k => ‖P.coeff k‖ * b^k)
    (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))

lemma radial_mono {c : ℝ} (hb : 0 ≤ b) (hc : b ≤ c) (P : ℂ[X]) : radial b P ≤ radial c P :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hb hc i) (norm_nonneg _))

lemma radial_add (hb : 0 ≤ b) (P Q : ℂ[X]) :
    radial b (P+Q) ≤ radial b P + radial b Q := by
  rw [radial_range (natDegree_add_le P Q),radial_range (le_max_left P.natDegree Q.natDegree),
    radial_range (le_max_right P.natDegree Q.natDegree),← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [coeff_add,← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)

lemma radial_neg (b : ℝ) (P : ℂ[X]) : radial b (-P) = radial b P := by
  simp [radial]

lemma radial_sub (hb : 0 ≤ b) (P Q : ℂ[X]) :
    radial b (P-Q) ≤ radial b P + radial b Q := by
  simpa only [sub_eq_add_neg, radial_neg] using radial_add hb P (-Q)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {b : ℝ} {P Q : ℂ[X]} {z : ℂ}
lemma radial_C (b : ℝ) (z : ℂ) (P : ℂ[X]) : radial b (C z * P) = ‖z‖ * radial b P := by
  rw [radial_range (natDegree_C_mul_le z P),radial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_C_mul,norm_mul,mul_assoc]

lemma radial_X (b : ℝ) (P : ℂ[X]) : radial b (X * P) = b * radial b P := by
  have hh : (X*P).natDegree ≤ P.natDegree+1 := by
    apply natDegree_mul_le.trans
    rw [natDegree_X,add_comm]
  rw [radial_range hh,Finset.sum_range_succ',coeff_X_mul_zero,norm_zero,zero_mul,
    add_zero,radial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_X_mul,pow_succ]
  ring

lemma radial_lower (hb : 0 ≤ b) (z : ℂ) (P : ℂ[X]) :
    (b-‖z‖) * radial b P ≤ radial b ((X-C z)*P) := by
  have he := radial_add hb ((X-C z)*P) (C z*P)
  rw [sub_mul,sub_add_cancel,radial_X,radial_C] at he
  rw [sub_mul]
  exact sub_le_iff_le_add.mpr (by rwa [sub_mul])

lemma radial_upper (hb : 0 ≤ b) (z : ℂ) (P : ℂ[X]) :
    radial b ((X-C z)*P) ≤ (b+‖z‖) * radial b P := by
  rw [sub_mul,add_mul,← radial_X,← radial_C]
  exact radial_sub hb _ _

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma radial_step {P : ℂ[X]} {A B : ℝ} {z : ℂ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hl : 1/2 ≤ ‖z‖) (hu : ‖z‖ ≤ 8)
    (hi : A*radial (1/2) P ≤ B*radial 16 P) :
    (4*A)*radial (1/2) ((X-C z)*P) ≤ (‖z‖*B)*radial 16 ((X-C z)*P) := by
  have hs := (radial_upper (by norm_num : (0:ℝ) ≤ 1/2) z P).trans
    (mul_le_mul_of_nonneg_right (show 1/2+‖z‖ ≤ 2*‖z‖ by linarith)
      (radial_nn (by norm_num) P))
  have ht := (mul_le_mul_of_nonneg_right (show 8 ≤ 16-‖z‖ by linarith)
      (radial_nn (by norm_num) P)).trans (radial_lower (by norm_num) z P)
  apply (mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*A by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (show 0 ≤ ‖z‖*B by positivity))
  linarith only [mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ) ≤ 8*‖z‖)]

lemma radial_far {P : ℂ[X]} {A B : ℝ} {z : ℂ} (hb : 0 ≤ B) (hu : 8 ≤ ‖z‖)
    (hi : A*radial (1/2) P ≤ B*radial 16 P) :
    (4*A)*radial (1/2) P ≤ (‖z‖*B)*radial 16 P := by
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 4) |>.trans
    (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hb (radial_nn (by norm_num) P)))

def outsideZ (w : ℂ) := (1-w)/w

lemma outsideZ_mul (w : ℂ) (hw : w ≠ 0) : outsideZ w * w = 1-w :=
  div_mul_cancel₀ _ hw

lemma outsideZ_inj {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0)
    (he : outsideZ w = outsideZ z) : w=z := by
  have ht := (div_eq_div_iff hw hz).mp he
  linear_combination -ht

lemma outsideZ_norm {w : ℂ} (hw : w ≠ 0) : ‖outsideZ w‖ * ‖w‖ = ‖1-w‖ := by
  rw [← norm_mul,outsideZ_mul w hw]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma radial_roots (R : Multiset ℂ) (hn : R.Nodup) (P : ℂ[X])
    (he : ∀ w ∈ R, w ≠ 0 ∧ 1/2 ≤ ‖outsideZ w‖ ∧ P.eval (outsideZ w) = 0) :
    (4^R.card*‖R.prod‖)*radial (1/2) P ≤ ‖(R.map (1-·)).prod‖*radial 16 P := by
  induction R using Multiset.induction_on generalizing P with
  | empty => simpa using radial_mono (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 16) P
  | cons w R ih =>
    obtain ⟨hw,hr⟩ := Multiset.forall_mem_cons.mp he
    obtain ⟨hw,hl,hp⟩ := hw
    obtain ⟨hm,hn⟩ := Multiset.nodup_cons.mp hn
    have ht : (4*(4^R.card*‖R.prod‖))*radial (1/2) P ≤
        (‖outsideZ w‖*‖(R.map (1-·)).prod‖)*radial 16 P := by
      rcases le_total 8 ‖outsideZ w‖ with hu|hu
      · exact radial_far (norm_nonneg _) hu (ih hn P hr)
      obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show P.IsRoot (outsideZ w) from hp)
      rw [hQ]
      apply radial_step (by positivity) (norm_nonneg _) hl hu
      apply ih hn
      intro z hz
      obtain ⟨hz0,hz1,hz2⟩ := hr z hz
      refine ⟨hz0,hz1,?_⟩
      rw [hQ,eval_mul,eval_sub,eval_X,eval_C] at hz2
      apply (mul_eq_zero.mp hz2).resolve_left
      exact sub_ne_zero.mpr fun h => hm ((outsideZ_inj hz0 hw h) ▸ hz)
    rw [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,norm_mul,
      norm_mul,pow_succ' (4:ℝ),← outsideZ_norm hw]
    linarith only [mul_le_mul_of_nonneg_left ht (norm_nonneg w)]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {a : ℕ} {u : ℝ}
lemma MatchAt.conj_radix (h : MatchAt s t u) {w : ℂ} (hw : aeval w (minpoly ℤ u) = 0) :
    aeval w (radix s) = 0 := by
  obtain ⟨R,hR⟩ := h.left_dvd
  rw [hR,map_mul,hw,zero_mul]

lemma MatchAt.conj_disk (h : MatchAt s t u) {w : ℂ} (hw : aeval w (minpoly ℤ u) = 0) :
    w ≠ 0 ∧ 1/2 ≤ ‖outsideZ w‖ := by
  have he := h.conj_radix hw
  have hn : w ≠ 0 := by rintro rfl; simp [radix] at he
  refine ⟨hn,?_⟩
  have hc := euler_disk (by have := h.degree_bounds; omega) he
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hn)
  rw [outsideZ_norm hn]
  linarith

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {a : ℕ} {u : ℝ}

lemma MatchAt.radial_common (h : MatchAt s t u) (P : ℂ[X])
    (he : ∀ w : ℂ, aeval w (minpoly ℤ u) = 0 → P.eval (outsideZ w) = 0) :
    4^(minpoly ℤ u).natDegree * radial (1/2) P ≤
      (((minpoly ℤ u).eval 1).natAbs:ℝ) * radial 16 P := by
  let Q := (minpoly ℤ u).map (Int.castRingHom ℂ)
  have hn := real_min_roots h.integral
  have hm : Q.Monic := (minpoly.monic h.integral).map _
  have hh := radial_roots Q.roots hn P (fun w hw => by
    have hr : aeval w (minpoly ℤ u) = 0 := by
      rw [aeval_def, ← eval_map]; exact (mem_roots hm.ne_zero).mp hw
    exact ⟨(h.conj_disk hr).1,(h.conj_disk hr).2,he w hr⟩)
  have hs := IsAlgClosed.splits Q
  have hc := congrArg (fun z : ℂ => ‖z‖) (hs.coeff_zero_eq_prod_roots_of_monic hm)
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hc
  have hq := factor_unit h.left_dvd
  have h0 : ‖Q.coeff 0‖ = 1 := by
    rcases Int.isUnit_iff.mp hq with h|h <;>
      simp [Q,coeff_map,coeff_zero_eq_eval_zero (p:=minpoly ℤ u),h]
  have h1 : ‖Q.eval 1‖ = (((minpoly ℤ u).eval 1).natAbs:ℝ) := by
    have ht : Q.eval 1 = (((minpoly ℤ u).eval 1 : ℤ) : ℂ) := by
      simpa [Q] using (eval_map_apply (p := minpoly ℤ u) (Int.castRingHom ℂ) 1)
    rw [ht,Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rwa [← hs.natDegree_eq_card_roots,← hc,h0,mul_one,
    ← hs.eval_eq_prod_roots_of_monic hm,h1,
    show Q.natDegree = (minpoly ℤ u).natDegree from (minpoly.monic h.integral).natDegree_map _] at hh

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def headCoeff (a : ℕ) (s : Multiset ℕ) (i : ℕ) : ℤ :=
  ladder s (s.sum-i) * ((a+(s.sum-i)).choose (s.sum-i) : ℤ)

def headPoly (a : ℕ) (s : Multiset ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.range (s.sum+1), C (headCoeff a s i:ℂ) * X^i

lemma headPoly_coeff (a : ℕ) (s : Multiset ℕ) (i : ℕ) :
    (headPoly a s).coeff i = if i ≤ s.sum then (headCoeff a s i:ℂ) else 0 := by
  simp [headPoly,finsetSum_coeff,coeff_C_mul_X_pow, Nat.lt_succ_iff,eq_comm]

lemma headPoly_degree (a : ℕ) (s : Multiset ℕ) : (headPoly a s).natDegree ≤ s.sum := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [headPoly_coeff,if_neg (by omega)]

lemma headPoly_eval (a : ℕ) (s : Multiset ℕ) (z : ℂ) :
    (headPoly a s).eval z = tower (ladder s) a s.sum z := by
  rw [headPoly,eval_finsetSum,tower,← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  simp only [eval_mul,eval_C,eval_pow,eval_X,headCoeff,
    show s.sum+1-1-i=s.sum-i by omega,show s.sum-(s.sum-i)=i by omega,
    Int.cast_mul,Int.cast_natCast]

lemma headCoeff_nn (a : ℕ) (s : Multiset ℕ) (i : ℕ) : 0 ≤ headCoeff a s i :=
  mul_nonneg (ladder_nn _ _) (by positivity)

lemma headCoeff_zero (a : ℕ) (s : Multiset ℕ) :
    headCoeff a s 0 = ladder (a ::ₘ s) (a ::ₘ s).sum := by
  rw [headCoeff, Nat.sub_zero, ladder_cons_top,mul_comm]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {a i : ℕ}

lemma head_factorial (s : Multiset ℕ) (a : ℕ) (hi : i ≤ s.sum) :
    headCoeff a s i * (denominator s:ℤ) * a.factorial * (s.sum-i).factorial =
      (ladder s (s.sum-i) * (denominator s:ℤ)) * (a+s.sum-i).factorial := by
  have hh := Nat.choose_mul_factorial_mul_factorial (by omega : s.sum-i ≤ a+(s.sum-i))
  rw [Nat.add_sub_cancel] at hh
  rw [headCoeff,show a+s.sum-i=a+(s.sum-i) by omega,← hh]
  push_cast
  ring

lemma head_multiplier (s : Multiset ℕ) (a : ℕ) (hi : i ≤ s.sum) :
    ∃ z : ℤ, headCoeff a s i * ((a+s.sum).descFactorial i:ℤ) = headCoeff a s 0 * z ∧
      ladder s (s.sum-i) * (denominator s:ℤ) = ((s.sum-i).factorial:ℤ) * z := by
  have hh := ladder_fact s (s.sum-i)
  rw [mul_comm (denominator s:ℤ)] at hh
  obtain ⟨z,hz⟩ := hh
  refine ⟨z,?_,hz⟩
  have ht := head_factorial s a hi
  rw [hz] at ht
  have h0 : headCoeff a s 0 * (denominator s:ℤ) * a.factorial = ((a+s.sum).factorial:ℤ) := by
    have he := top_count (a ::ₘ s)
    rw [gen_at_one,show denominator (a ::ₘ s) = a.factorial * denominator s by
      simp [denominator],Multiset.sum_cons,Nat.cast_mul] at he
    rw [headCoeff_zero,Multiset.sum_cons,mul_right_comm,mul_assoc]
    exact he
  apply mul_right_cancel₀ (by positivity : ((s.sum-i).factorial:ℤ) ≠ 0)
  apply mul_right_cancel₀ (mul_ne_zero (denom_pos s).ne' (show (a.factorial:ℤ) ≠ 0 by positivity))
  have hf := Nat.factorial_mul_descFactorial (show i ≤ a+s.sum by omega)
  calc
    _ = (headCoeff a s i * (denominator s:ℤ) * a.factorial * (s.sum-i).factorial) *
          (↑((a+s.sum).descFactorial i):ℤ) := by ring
    _ = ((a+s.sum).factorial:ℤ) * z * (s.sum-i).factorial := by
      rw [ht,← hf,Nat.cast_mul];ring
    _ = _ := by rw [← h0];ring

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {a i : ℕ} {u : ℝ}

lemma head_zero_pos (a : ℕ) (s : Multiset ℕ) : 0 < headCoeff a s 0 := by
  rw [headCoeff_zero]
  exact lt_of_le_of_ne (ladder_nn _ _) (ladder_top _).symm

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def monCounts (s : Multiset ℕ) : ℚ[X] :=
  C (denominator s:ℚ) * (sigPoly s).comp (X+1)

lemma monCounts_degree (s : Multiset ℕ) : (monCounts s).natDegree = s.sum := by
  have hn : (denominator s:ℚ) ≠ 0 := by have hh := denom_pos s; exact_mod_cast hh.ne'
  have hx : (X+1 : ℚ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1:ℚ)
  rw [monCounts,natDegree_C_mul hn,natDegree_comp,hx,mul_one,count_exact]

lemma monCounts_eval (s : Multiset ℕ) (j : ℕ) :
    (monCounts s).eval (j:ℚ) = ((counts s j * (denominator s:ℤ):ℤ):ℚ) := by
  rw [monCounts,eval_mul,eval_C,eval_comp,eval_add,eval_X,eval_one,← Nat.cast_add_one,
    sigPoly_eval_nat _ (by omega),counts]
  push_cast
  ring

lemma rat_nat_eq {P Q : ℚ[X]} (h : ∀ j : ℕ, P.eval (j:ℚ) = Q.eval (j:ℚ)) : P=Q := by
  apply eq_of_infinite_eval_eq
  exact (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℚ))).mono
    (by rintro _ ⟨j,rfl⟩;exact h j)

def normLadder (s : Multiset ℕ) (k : ℕ) : ℚ :=
  ((ladder s k * (denominator s:ℤ):ℤ):ℚ) / k.factorial

lemma normNewton (s : Multiset ℕ) :
    monCounts s = ∑ k ∈ Finset.range (s.sum+1), C (normLadder s k)*descPochhammer ℚ k := by
  apply rat_nat_eq
  intro j
  rw [monCounts_eval,newton_counts,Finset.sum_mul,Int.cast_sum,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  rw [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose,
    normLadder]
  push_cast
  field_simp

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def growProd (s : Multiset ℕ) : ℚ[X] := (s.map (fun i => X+C (i:ℚ))).prod
def growPad (s : Multiset ℕ) (L : ℕ) := X^(L-s.card) * growProd s

lemma grow_cons (s : Multiset ℕ) (a : ℕ) :
    growProd (a ::ₘ s) = (X+C (a:ℚ)) * growProd s := by simp [growProd]

lemma grow_nonzero (s : Multiset ℕ) : growProd s ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [growProd]
  | cons a s ih =>
    rw [grow_cons]
    exact mul_ne_zero (X_add_C_ne_zero _) ih

lemma grow_degree (s : Multiset ℕ) : (growProd s).natDegree = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [growProd]
  | cons a s ih =>
    rw [grow_cons,natDegree_mul (X_add_C_ne_zero _) (grow_nonzero _),natDegree_X_add_C,ih,
      Multiset.card_cons,add_comm]

lemma growPad_degree {s : Multiset ℕ} {L : ℕ} (hl : s.card ≤ L) :
    (growPad s L).natDegree = L := by
  rw [growPad,natDegree_mul (pow_ne_zero _ X_ne_zero) (grow_nonzero _),natDegree_X_pow,
    grow_degree,Nat.sub_add_cancel hl]

lemma growPad_ne (s : Multiset ℕ) (L : ℕ) : growPad s L ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ X_ne_zero) (grow_nonzero _)

lemma grow_counts (s : Multiset ℕ) (j : ℕ) :
    (counts s (j+1):ℚ) * ((j:ℚ)+1)^s.card = counts s j * (growProd s).eval ((j:ℚ)+1) := by
  induction s using Multiset.induction_on with
  | empty => simp [growProd,counts,sigPolyVal]
  | cons a s ih =>
    have ht := Nat.add_one_mul_choose_eq (a+j) j
    rw [show a+j+1=a+(j+1) by omega,← Nat.choose_symm_add,← Nat.choose_symm_add] at ht
    have he := congrArg (Nat.cast : ℕ → ℚ) ht
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add a (j+1),Nat.cast_add_one] at he
    rw [grow_cons,counts_cons,counts_cons,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      Multiset.card_cons,pow_succ',eval_mul,eval_add,eval_X,eval_C,mul_mul_mul_comm,
      ← he,ih]
    ring

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {a k : ℕ} {u : ℝ}

lemma normNewton_diff (hd : s.sum=t.sum) :
    monCounts s - monCounts t =
      ∑ j ∈ Finset.range (s.sum+1), C (normLadder s j - normLadder t j)*descPochhammer ℚ j := by
  rw [normNewton,normNewton,← hd,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sub,sub_mul]

lemma monCounts_near (hd : s.sum=t.sum) (hn : monCounts s ≠ monCounts t)
    (he : ∀ j ≤ s.sum, s.sum-j ≤ k → normLadder s j = normLadder t j) :
    (monCounts s - monCounts t).natDegree + k < s.sum := by
  have hh := normNewton_diff hd
  have hm : k < s.sum := by
    by_contra! hx
    apply hn
    apply sub_eq_zero.mp
    rw [hh]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    rw [he j (by omega) (by omega),sub_self,map_zero,zero_mul]
  have hl : (monCounts s - monCounts t).natDegree ≤ s.sum-k-1 := by
    rw [hh]
    apply natDegree_sum_le_of_forall_le
    intro j hj
    rw [Finset.mem_range] at hj
    rcases le_or_gt (s.sum-j) k with ht|ht
    · rw [he j (by omega) ht,sub_self,map_zero,zero_mul,natDegree_zero]
      exact Nat.zero_le _
    · apply (natDegree_C_mul_le _ _).trans
      rw [descPochhammer_natDegree]
      omega
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {a L k : ℕ} {u : ℝ}

lemma grow_eval (s : Multiset ℕ) {j : ℕ} (hj : 0 < j) :
    (Rat.cast ((growProd s).eval (j:ℚ)) : ℝ) = (j:ℝ)^s.card * growth s j := by
  induction s using Multiset.induction_on with
  | empty => simp [growProd,growth]
  | cons e s ih =>
    rw [grow_cons,eval_mul,eval_add,eval_X,eval_C,Rat.cast_mul,ih,Multiset.card_cons,pow_succ,
      growth_cons]
    push_cast
    field_simp

lemma growPad_eval (hs : s.card ≤ L) {j : ℕ} (hj : 0 < j) :
    (Rat.cast ((growPad s L).eval (j:ℚ)) : ℝ) = (j:ℝ)^L * growth s j := by
  rw [growPad,eval_mul,eval_pow,eval_X,Rat.cast_mul,grow_eval s hj]
  push_cast
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hs]

lemma monCounts_grow (hs : s.card ≤ L) :
    monCounts s * X^L = (monCounts s).comp (X-1) * growPad s L := by
  apply eq_of_infinite_eval_eq
  have hf : Function.Injective (fun j : ℕ => ((j+1:ℕ):ℚ)) := fun i j h =>
    Nat.succ.inj (Nat.cast_injective h)
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨j,rfl⟩
  simp only [Set.mem_ofPred_eq]
  rw [eval_mul,eval_pow,eval_X,eval_mul,eval_comp,eval_sub,eval_X,eval_one,Nat.cast_add_one,
    add_sub_cancel_right,monCounts_eval,← Nat.cast_add_one,monCounts_eval,Nat.cast_add_one,
    growPad,eval_mul,eval_pow,eval_X]
  push_cast
  have hh := grow_counts s j
  rw [show ((j:ℚ)+1)^L = ((j:ℚ)+1)^s.card * ((j:ℚ)+1)^(L-s.card) by
    rw [← pow_add,Nat.add_sub_of_le hs]]
  linear_combination ((denominator s:ℚ) * ((j:ℚ)+1)^(L-s.card)) * hh

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma wronskian_ne {P R : ℚ[X]} (hr : R ≠ 0) (hd : R.natDegree < P.natDegree) :
    derivative P * R - P * derivative R ≠ 0 := by
  have hp : P ≠ 0 := by rintro rfl;rw [natDegree_zero] at hd;omega
  intro hz
  have he := congrArg leadingCoeff (sub_eq_zero.mp hz)
  rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_derivative,leadingCoeff_derivative] at he
  apply hd.ne
  apply Nat.cast_injective (R:=ℚ)
  apply mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hp)
  apply mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hr)
  linarith

lemma wronskian_short {P Q : ℚ[X]} {L k : ℕ}
    (hp : P.natDegree=L) (hq : Q.natDegree=L) (hn : P-Q ≠ 0)
    (hd : (P-Q).natDegree+k < L) :
    derivative P*Q-P*derivative Q ≠ 0 ∧
      (derivative P*Q-P*derivative Q).natDegree+k < L+L := by
  have hr : (P-Q).natDegree < P.natDegree := by omega
  have he : derivative P*Q-P*derivative Q = -(derivative P*(P-Q)-P*derivative (P-Q)) := by
    rw [map_sub];ring
  rw [he,natDegree_neg]
  refine ⟨neg_ne_zero.mpr (wronskian_ne hn hr),?_⟩
  have hh := (natDegree_sub_le _ _).trans
    (max_le_max (natDegree_mul_le (p:=derivative P) (q:=P-Q))
      (natDegree_mul_le (p:=P) (q:=derivative (P-Q))))
  rw [natDegree_derivative,natDegree_derivative] at hh
  omega

lemma both_log_dvd {P Q D : ℚ[X]} (hp : P ∣ D * derivative P) (hq : Q ∣ D * derivative Q) :
    P*Q ∣ D*(derivative P*Q-P*derivative Q) := by
  rw [mul_sub,← mul_assoc,mul_left_comm D P]
  exact dvd_sub (mul_dvd_mul hp (dvd_refl Q)) (mul_dvd_mul (dvd_refl P) hq)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {P Q D : ℚ[X]}

lemma log_dvd_mul (hp : P ∣ D * derivative P) (hq : Q ∣ D * derivative Q) :
    P*Q ∣ D*derivative (P*Q) := by
  rw [derivative_mul,mul_add,← mul_assoc,mul_left_comm D P]
  exact dvd_add (mul_dvd_mul hp (dvd_refl Q)) (mul_dvd_mul (dvd_refl P) hq)

lemma log_dvd_pow (hp : P ∣ D) (n : ℕ) : P^n ∣ D*derivative (P^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact log_dvd_mul ih (dvd_mul_of_dvd_left hp _)

lemma log_grow {s : Multiset ℕ} (hh : ∀ i ∈ s, (X+C (i:ℚ)) ∣ D) :
    growProd s ∣ D * derivative (growProd s) := by
  induction s using Multiset.induction_on with
  | empty => simp [growProd]
  | cons i s ih =>
    obtain ⟨hi,h⟩ := Multiset.forall_mem_cons.mp hh
    rw [grow_cons]
    exact log_dvd_mul (dvd_mul_of_dvd_left hi _) (ih h)

def growDistinct (s t : Multiset ℕ) := X * growProd (s+t).dedup

lemma log_padded {s t v : Multiset ℕ} (h : ∀ i ∈ v, i ∈ s+t) (L : ℕ) :
    growPad v L ∣ growDistinct s t * derivative (growPad v L) := by
  apply log_dvd_mul (log_dvd_pow (dvd_mul_right _ _) _)
  apply log_grow
  intro i hi
  have hh : i ∈ (s+t).dedup := Multiset.mem_dedup.mpr (h i hi)
  obtain ⟨r,hr⟩ := Multiset.exists_cons_of_mem hh
  change X+C (i:ℚ) ∣ X * growProd (s+t).dedup
  rw [hr,grow_cons]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {a L k : ℕ} {u : ℝ}

lemma monCounts_nz (s : Multiset ℕ) : monCounts s ≠ 0 := by
  intro he
  have h := monCounts_eval s 0
  have hp : (denominator s:ℚ) ≠ 0 := by have hh := denom_pos s;exact_mod_cast hh.ne'
  simp [he,counts,sigPolyVal_one] at h
  exact hp h.symm

lemma shifted_mon_degree (P : ℚ[X]) : (P.comp (X-1)).natDegree = P.natDegree := by
  rw [natDegree_comp,← C_1,natDegree_X_sub_C,mul_one]

lemma shifted_mon_ne {P : ℚ[X]} (hp : P ≠ 0) : P.comp (X-1) ≠ 0 := by
  intro h
  have he := congrArg (fun Q : ℚ[X] => Q.comp (X+1)) h
  rw [comp_assoc,sub_comp,X_comp,one_comp,add_sub_cancel_right,comp_X,zero_comp] at he
  exact hp he

lemma monCounts_cross (hs : s.card ≤ L) (ht : t.card ≤ L) :
    (monCounts s).comp (X-1) * (monCounts t).comp (X-1) * (growPad s L-growPad t L) =
    X^L*((monCounts s-monCounts t)*(monCounts t).comp (X-1)-
      monCounts t*(monCounts s-monCounts t).comp (X-1)) := by
  rw [sub_comp]
  linear_combination -(monCounts t).comp (X-1) * monCounts_grow hs +
    (monCounts s).comp (X-1) * monCounts_grow ht

lemma monCounts_neq (hs : s.card ≤ L) (ht : t.card ≤ L) (hn : growPad s L ≠ growPad t L) :
    monCounts s ≠ monCounts t := by
  intro he
  have hh := monCounts_grow hs
  rw [he,monCounts_grow ht] at hh
  exact hn (mul_left_cancel₀ (shifted_mon_ne (monCounts_nz _)) hh.symm)

lemma grow_short (hs : s.card ≤ L) (ht : t.card ≤ L) (hn : growPad s L ≠ growPad t L)
    (hd : s.sum=t.sum) (hr : (monCounts s-monCounts t).natDegree + k < s.sum) :
    (growPad s L-growPad t L).natDegree + k < L := by
  have he := congrArg natDegree (monCounts_cross hs ht)
  have h₁ := shifted_mon_ne (monCounts_nz s)
  have h₂ := shifted_mon_ne (monCounts_nz t)
  rw [natDegree_mul (mul_ne_zero h₁ h₂) (sub_ne_zero.mpr hn),natDegree_mul h₁ h₂,
    shifted_mon_degree,shifted_mon_degree,monCounts_degree,monCounts_degree] at he
  have hh := he.le.trans (natDegree_mul_le.trans (Nat.add_le_add_left
    ((natDegree_sub_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)) _))
  rw [natDegree_X_pow,shifted_mon_degree,shifted_mon_degree,monCounts_degree] at hh
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma nodup_weight (s : Multiset ℕ) (hn : s.Nodup) (hs : ∀ e ∈ s, 1 ≤ e) :
    s.card*(s.card+1) ≤ 2*s.sum := by
  induction s using Multiset.strongInductionOn with
  | _ s ih =>
    by_cases hz : s=0
    · simp [hz]
    obtain ⟨m,hm,ht⟩ := s.exists_max_image id hz
    have hc : s.card ≤ m := by
      have hi : s.toFinset ⊆ Finset.Icc 1 m := by
        intro i h
        have hh := Multiset.mem_toFinset.mp h
        exact Finset.mem_Icc.mpr ⟨hs i hh,ht i hh⟩
      have hh := Finset.card_le_card hi
      rwa [Multiset.toFinset_card_of_nodup hn,Nat.card_Icc,Nat.add_sub_cancel] at hh
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hm
    have hh := ih t (Multiset.lt_cons_self _ _) (Multiset.nodup_cons.mp hn).2
      (Multiset.forall_mem_cons.mp hs).2
    rw [Multiset.card_cons] at hc
    rw [Multiset.card_cons,Multiset.sum_cons]
    nlinarith

lemma dedup_weight (s : Multiset ℕ) (hs : ∀ e ∈ s, 1 ≤ e) :
    s.dedup.card*(s.dedup.card+1) ≤ 2*s.sum := by
  have hh := nodup_weight s.dedup (Multiset.nodup_dedup s)
    (fun i hi => hs i (Multiset.mem_dedup.mp hi))
  obtain ⟨r,h⟩ := exists_add_of_le (Multiset.dedup_le s)
  apply hh.trans
  apply Nat.mul_le_mul_left
  conv_rhs => rw [h,Multiset.sum_add]
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {L k : ℕ}

lemma grow_distinct_bound (hs : s.card ≤ L) (ht : t.card ≤ L)
    (hn : growPad s L ≠ growPad t L) (hd : (growPad s L-growPad t L).natDegree + k < L) :
    k < (s+t).dedup.card + 1 := by
  obtain ⟨hh,hk⟩ := wronskian_short (growPad_degree hs) (growPad_degree ht) (sub_ne_zero.mpr hn) hd
  have hp := log_padded (s:=s) (t:=t) (v:=s) (fun i h => Multiset.mem_add.mpr (Or.inl h)) L
  have hq := log_padded (s:=s) (t:=t) (v:=t) (fun i h => Multiset.mem_add.mpr (Or.inr h)) L
  have hb : growDistinct s t ≠ 0 := mul_ne_zero X_ne_zero (grow_nonzero _)
  have he := natDegree_le_of_dvd (both_log_dvd hp hq) (mul_ne_zero hb hh)
  rw [natDegree_mul (growPad_ne s L) (growPad_ne t L),growPad_degree hs,growPad_degree ht,
    natDegree_mul hb hh,growDistinct,natDegree_mul X_ne_zero (grow_nonzero _),natDegree_X,
    grow_degree] at he
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def turnPoly (R : Multiset ℂ) : ℂ[X] :=
  (R.map (fun x => C ((1+‖x‖:ℝ):ℂ)+C (‖x‖:ℂ)*X)).prod

def turnMass (R : Multiset ℂ) : ℝ := (R.map (fun x => ‖x‖/(1+‖x‖))).sum

lemma turn_cons (x : ℂ) (R : Multiset ℂ) :
    turnPoly (x ::ₘ R) = (C ((1+‖x‖:ℝ):ℂ)+C (‖x‖:ℂ)*X) * turnPoly R := by
  simp [turnPoly]

lemma turn_mass_cons (x : ℂ) (R : Multiset ℂ) :
    turnMass (x ::ₘ R) = ‖x‖/(1+‖x‖)+turnMass R := by simp [turnMass]

lemma turn_mass_nn (R : Multiset ℂ) : 0 ≤ turnMass R := by
  induction R using Multiset.induction_on with
  | empty => simp [turnMass]
  | cons x R ih => rw [turn_mass_cons];positivity

lemma turn_slope (R : Multiset ℂ) :
    (turnPoly R).coeff 1 = (turnMass R:ℂ) * (turnPoly R).coeff 0 := by
  induction R using Multiset.induction_on with
  | empty => simp [turnPoly,turnMass,coeff_one]
  | cons x R ih =>
    rw [turn_cons,turn_mass_cons,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul,ih]
    have hn : (1:ℂ)+‖x‖ ≠ 0 := by
      exact_mod_cast (show (1:ℝ)+‖x‖ ≠ 0 by positivity)
    simp only [coeff_add,coeff_C_mul,coeff_X_mul_zero,mul_zero,add_zero,Complex.ofReal_add,
      Complex.ofReal_div,Complex.ofReal_one]
    field_simp
    ring

lemma neg_eq_cast {x : ℂ} (h : NegReal x) : x = -(‖x‖:ℂ) := by
  have he : x = (x.re : ℂ) := by apply Complex.ext <;> simp [h.1]
  conv_rhs => rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_neg h.2,Complex.ofReal_neg,neg_neg]
  exact he

lemma turn_eval (R : Multiset ℂ) (hr : ∀ x ∈ R, NegReal x) (z w : ℂ) (he : (1+z)*w=1) :
    (turnPoly R).eval z = (1+z)^R.card * (R.map (w-·)).prod := by
  induction R using Multiset.induction_on with
  | empty => simp [turnPoly]
  | cons x R ih =>
    obtain ⟨hx,hr⟩ := Multiset.forall_mem_cons.mp hr
    rw [turn_cons,eval_mul,eval_add,eval_C,eval_mul,eval_C,eval_X,ih hr,
      Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,pow_succ',mul_mul_mul_comm (1+z)]
    congr 1
    rw [Complex.ofReal_add,Complex.ofReal_one]
    linear_combination -he + (1+z) * (neg_eq_cast hx)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {a b : ℕ}

lemma head_turn (s : Multiset ℕ) (a : ℕ) (hs : ∀ i ∈ s, i ≤ a) :
    headPoly a s =
      C (eulerP (a ::ₘ s)).leadingCoeff * turnPoly (eulerP (a ::ₘ s)).roots := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℂ))).mono
  rintro _ ⟨j,rfl⟩
  simp only [Set.mem_ofPred_eq]
  let z := (j:ℂ)
  let w := (1+z)⁻¹
  have hn : 1+z ≠ 0 := by
    unfold z
    exact_mod_cast (show 1+j ≠ 0 by omega)
  have hw : w ≠ 0 := inv_ne_zero hn
  have hz : (1+z)*w=1 := mul_inv_cancel₀ hn
  have hi : (1-w)/w=z := (div_eq_iff hw).mpr (by linear_combination -hz)
  change (headPoly a s).eval z = _
  rw [eval_mul,eval_C,turn_eval _ (eulerP_root_neg _) z w hz,eulerP_card s a hs,
    mul_left_comm,← (IsAlgClosed.splits _).eval_eq_prod_roots,eulerP_eval,head_eval _ _ _ hw,
    hi,← mul_assoc,← mul_pow,hz,one_pow,one_mul,headPoly_eval]

def eMass (s : Multiset ℕ) := turnMass (eulerP s).roots

lemma head_turn_slope (s : Multiset ℕ) (a : ℕ) (hs : ∀ i ∈ s, i ≤ a) (hr : 0 < s.sum) :
    (headCoeff a s 1:ℝ) = eMass (a ::ₘ s) * (headCoeff a s 0:ℝ) := by
  have hh : (headPoly a s).coeff 1 = (eMass (a ::ₘ s):ℂ) * (headPoly a s).coeff 0 := by
    rw [head_turn s a hs,coeff_C_mul,coeff_C_mul,turn_slope,mul_left_comm]
    rfl
  rw [headPoly_coeff,if_pos (show 1 ≤ s.sum from hr),headPoly_coeff,if_pos (Nat.zero_le _)] at hh
  exact_mod_cast hh

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma headCoeff_first (s : Multiset ℕ) (a : ℕ) (hr : 0 < s.sum) :
    (((a ::ₘ s).sum:ℕ):ℤ) * headCoeff a s 1 ≤ (s.sum:ℤ)^2 * headCoeff a s 0 := by
  have hh := ladder_ratio s (s.sum-1) (by omega)
  rw [Nat.sub_add_cancel hr] at hh
  have ht := Nat.add_one_mul_choose_eq (a+(s.sum-1)) (s.sum-1)
  rw [show a+(s.sum-1)+1=a+s.sum by omega,Nat.sub_add_cancel hr] at ht
  have he := congrArg (Nat.cast : ℕ → ℤ) ht
  rw [Nat.cast_mul,Nat.cast_mul] at he
  rw [headCoeff,headCoeff,Nat.sub_zero,Multiset.sum_cons,mul_left_comm,he]
  have hv := mul_le_mul_of_nonneg_right hh (show (0:ℤ) ≤ ((a+s.sum).choose s.sum:ℤ)*s.sum by positivity)
  linarith only [hv]

lemma turn_eval_bound (R : Multiset ℂ) :
    ‖(turnPoly R).eval 16‖ ≤ Real.exp (16*turnMass R) * ‖(turnPoly R).eval 0‖ := by
  induction R using Multiset.induction_on with
  | empty => simp [turnPoly,turnMass]
  | cons x R ih =>
    rw [turn_cons,turn_mass_cons,mul_add,Real.exp_add,eval_mul,eval_mul,norm_mul,norm_mul,
      mul_mul_mul_comm (Real.exp _)]
    apply mul_le_mul _ ih (norm_nonneg _) (by positivity)
    rw [eval_add,eval_add,eval_C,eval_C,eval_mul,eval_mul,eval_C,eval_C,eval_X,eval_X,
      mul_zero,add_zero,← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_add,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity))
    field_simp
    exact le_of_eq (by ring)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma radial_head_eval (s : Multiset ℕ) (a : ℕ) :
    radial 16 (headPoly a s) = ‖(headPoly a s).eval 16‖ := by
  rw [radial_range (headPoly_degree a s)]
  have he : (headPoly a s).eval 16 = (↑(radial 16 (headPoly a s)):ℂ) := by
    rw [radial_range (headPoly_degree a s),headPoly,eval_finsetSum,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [eval_mul,eval_C,eval_pow,eval_X]
    have hh := headPoly_coeff a s i
    rw [headPoly] at hh
    rw [hh, if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),Complex.norm_intCast,
      abs_of_nonneg (by exact_mod_cast headCoeff_nn a s i)]
    push_cast
    rfl
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (radial_nn (by norm_num) _)]
  exact (radial_range (headPoly_degree a s) _).symm

lemma headPoly_zero_norm (s : Multiset ℕ) (a : ℕ) :
    ‖(headPoly a s).eval 0‖ = (headCoeff a s 0:ℝ) := by
  rw [← coeff_zero_eq_eval_zero,headPoly_coeff,if_pos (Nat.zero_le _),Complex.norm_intCast,
    abs_of_nonneg (by exact_mod_cast headCoeff_nn a s 0)]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma circle_exp_le {A B l x : ℝ} (hx : 0 ≤ x) (hl : l ≤ 1)
    (hb : 1+x^2/9 ≤ B) (ha : A-B ≤ x*(1+x)*(1-l)) :
    A ≤ Real.exp (18*(1-l)*(x/(1+x))) * B := by
  have hb' : 0 ≤ B := by nlinarith
  have he : (1+x)^2 ≤ 18*B := by nlinarith [sq_nonneg (x-1)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hb')
  have ht := mul_le_mul_of_nonneg_left he (mul_nonneg (sub_nonneg.mpr hl) hx)
  have hh := mul_le_mul_of_nonneg_right ha (show 0 ≤ 1+x by positivity)
  field_simp
  linarith only [ht,hh]

lemma circle_ninth {w x : ℂ} (hw : 1 ≤ ‖w‖) (hy : ‖1-w‖^2 ≤ 2) (hx : NegReal x) :
    ‖w‖^2 + ‖x‖^2 ≤ ‖w-x‖^2 := by
  rw [circle_factor w hx]
  linarith [mul_nonneg (norm_nonneg x) (show 0 ≤ ‖w‖^2 + 1 - ‖1-w‖^2 by nlinarith)]

lemma CirclePair.expo_delta {w z x : ℂ} {l : ℝ} (h : CirclePair w z l) (hx : NegReal x)
    (hz : ‖z‖ ≤ 3) :
    ‖w-x‖^2 ≤ Real.exp (18*(1-l)*(‖x‖/(1+‖x‖))) * (l*‖z-x‖^2) ∧
    l*‖z-x‖^2 ≤ Real.exp (18*(1-l)*(‖x‖/(1+‖x‖))) * ‖w-x‖^2 := by
  have hl : 1/9 ≤ l := by
    have hb : ‖z‖^2 ≤ 9 := by nlinarith [norm_nonneg z]
    nlinarith [h.hw,h.hx,mul_le_mul_of_nonneg_left hb h.hl]
  have hh := mul_le_mul_of_nonneg_left (circle_ninth h.hz h.hyz hx) h.hl
  have hf : ‖w-x‖^2 - l*‖z-x‖^2 =
      ‖x‖*((1-l)*(1+‖x‖)-(‖1-w‖^2-l*‖1-z‖^2)) := by
    rw [circle_factor w hx,circle_factor z hx,h.hx];ring
  have hg : ‖1-w‖^2-l*‖1-z‖^2 ≤ 2*(1-l) := by
    linarith [h.hge,mul_le_mul_of_nonneg_left h.hyz (sub_nonneg.mpr h.hlt)]
  constructor
  · apply circle_exp_le (norm_nonneg _) h.hlt
    · nlinarith [h.hw,h.hx,mul_le_mul_of_nonneg_right hl (sq_nonneg ‖x‖)]
    · linarith [mul_le_mul_of_nonneg_left h.hle (norm_nonneg x)]
  · apply circle_exp_le (norm_nonneg _) h.hlt
    · nlinarith [circle_ninth h.hw h.hyw hx,h.hw]
    · linarith [mul_le_mul_of_nonneg_left hg (norm_nonneg x),
        mul_nonneg (sq_nonneg ‖x‖) (sub_nonneg.mpr h.hlt)]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s : Multiset ℕ} {a : ℕ}

lemma eMass_nonneg (s : Multiset ℕ) : 0 ≤ eMass s := turn_mass_nn _

lemma eMass_bound (hs : ∀ i ∈ s, i ≤ a) (hr : 0 < s.sum) :
    ((a ::ₘ s).sum:ℝ) * eMass (a ::ₘ s) ≤ (s.sum:ℝ)^2 := by
  have he := headCoeff_first s a hr
  have hh : ((a ::ₘ s).sum:ℝ) * (headCoeff a s 1:ℝ) ≤ (s.sum:ℝ)^2 * (headCoeff a s 0:ℝ) := by
    simpa only [Int.cast_mul,Int.cast_pow,Int.cast_natCast] using (Int.cast_le (R:=ℝ)).mpr he
  rw [head_turn_slope s a hs hr,← mul_assoc] at hh
  exact le_of_mul_le_mul_right hh (by exact_mod_cast head_zero_pos a s)

lemma radial_exp (hs : ∀ i ∈ s, i ≤ a) :
    radial 16 (headPoly a s) ≤ Real.exp (16*eMass (a ::ₘ s)) * (headCoeff a s 0:ℝ) := by
  rw [radial_head_eval,← headPoly_zero_norm,head_turn s a hs,eval_mul,eval_mul,eval_C,eval_C,
    norm_mul,norm_mul,mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (turn_eval_bound _) (norm_nonneg _)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {w z : ℂ} {l : ℝ}
lemma CirclePair.exp_product (h : CirclePair w z l) (hz : ‖z‖ ≤ 3)
    (R : Multiset ℂ) (hr : ∀ x ∈ R, NegReal x) :
    ‖(R.map (w-·)).prod‖^2 ≤ Real.exp (18*(1-l)*turnMass R) *
      (l^R.card*‖(R.map (z-·)).prod‖^2) ∧
    l^R.card*‖(R.map (z-·)).prod‖^2 ≤ Real.exp (18*(1-l)*turnMass R) *
      ‖(R.map (w-·)).prod‖^2 := by
  have hl := h.hl
  induction R using Multiset.induction_on with
  | empty => simp [turnMass]
  | cons x R ih =>
    obtain ⟨hx,hr⟩ := Multiset.forall_mem_cons.mp hr
    have hs := ih hr
    have he := h.expo_delta hx hz
    rw [turn_mass_cons,mul_add,Real.exp_add,Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,
      Multiset.prod_cons,Multiset.card_cons,pow_succ' l,norm_mul,norm_mul,mul_pow,mul_pow,
      mul_mul_mul_comm l]
    constructor
    · rw [mul_mul_mul_comm (Real.exp _)]
      exact mul_le_mul he.1 hs.1 (by positivity) (by positivity)
    · rw [mul_mul_mul_comm (Real.exp _)]
      exact mul_le_mul he.2 hs.2 (by positivity) (by positivity)

lemma CirclePair.exp_euler (h : CirclePair w z l) (hz : ‖z‖ ≤ 3) (s : Multiset ℕ) :
    ‖(eulerP s).eval w‖^2 ≤ Real.exp (18*(1-l)*eMass s) *
      (l^(eulerP s).roots.card * ‖(eulerP s).eval z‖^2) ∧
    l^(eulerP s).roots.card * ‖(eulerP s).eval z‖^2 ≤
      Real.exp (18*(1-l)*eMass s) * ‖(eulerP s).eval w‖^2 := by
  have he := h.exp_product hz _ (eulerP_root_neg s)
  have hf := (IsAlgClosed.splits (eulerP s)).eval_eq_prod_roots
  rw [hf,hf z,norm_mul,norm_mul,mul_pow,mul_pow]
  constructor
  · rw [mul_left_comm (l^_),mul_left_comm]
    exact mul_le_mul_of_nonneg_left he.1 (by positivity)
  · rw [mul_left_comm,mul_left_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left he.2 (by positivity)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma expo_gap {A B l m n : ℝ} {R S : ℕ} (hb : 0 < B) (hl : 0 < l)
    (hlt : l < 1) (hr : S ≤ R)
    (hh : A ≤ Real.exp (18*(1-l)*m) * (l^R*B))
    (hk : l^S*B ≤ Real.exp (18*(1-l)*n) * A) :
    (R:ℝ) ≤ S+18*(m+n) := by
  let k := R-S
  have he := hk.trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
  rw [show R=k+S by unfold k;omega,pow_add,← mul_assoc,← Real.exp_add,mul_assoc (l^k)] at he
  have hz : 1 ≤ Real.exp (18*(1-l)*n+18*(1-l)*m) * l^k := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < l^S*B)
    rwa [one_mul,mul_assoc]
  have ht : l ≤ Real.exp (l-1) := by linarith [Real.add_one_le_exp (l-1)]
  have hy := hz.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le ht k) (Real.exp_pos _).le)
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.one_le_exp_iff] at hy
  unfold k at hy
  rw [Nat.cast_sub hr] at hy
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  linarith

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {w z : ℂ} {s t : Multiset ℕ}

lemma exp_forced (hd : (eulerP s).roots.card + 2 ≤ s.sum)
    (hc : ((eulerP t).roots.card:ℝ) + 18*(eMass s+eMass t) < (eulerP s).roots.card)
    (hw : 1 ≤ ‖w‖) (hz : 1 ≤ ‖z‖)
    (haw : aeval w (radix s) = 0) (haz : aeval z (radix s) = 0)
    (hew : (eulerP s).eval w = (eulerP t).eval w)
    (hez : (eulerP s).eval z = (eulerP t).eval z)
    (huw : ‖1-w‖^2 ≤ 2) (huz : ‖1-z‖^2 ≤ 2) : ‖z‖^2 ≤ ‖w‖^2 := by
  by_contra! hx
  let l := ‖w‖^2 / ‖z‖^2
  have h₀ : 0 < ‖z‖^2 := by nlinarith
  have hl : 0 < l := div_pos (by nlinarith) h₀
  have ht : l < 1 := (div_lt_one h₀).mpr hx
  have hh : ‖w‖^2 = l*‖z‖^2 := (div_mul_cancel₀ _ h₀.ne').symm
  have hp : CirclePair w z l :=
    ⟨hl.le,ht.le,hw,hz,huw,huz,hh,circle_scale_order hd haw haz hl.le ht.le hh,
      circle_order (by omega) haw haz hx.le⟩
  have hz' : ‖z‖ ≤ 3 := by
    have hv := norm_sub_le (1:ℂ) (1-z)
    rw [sub_sub_cancel,norm_one] at hv
    nlinarith
  have hf := hp.exp_euler hz' s
  have hg := hp.exp_euler hz' t
  rw [← hew,← hez] at hg
  have hzr : 0 ≤ z.re := by rw [circle_re] at huz; nlinarith
  have hb : 0 < ‖(eulerP s).eval z‖^2 := by nlinarith [eulerP_norm s z hzr]
  have hr : (eulerP t).roots.card ≤ (eulerP s).roots.card := by
    exact_mod_cast (show ((eulerP t).roots.card:ℝ) ≤ (eulerP s).roots.card by
      linarith [eMass_nonneg s,eMass_nonneg t])
  exact hc.not_ge (expo_gap hb hl ht hr hf.1 hg.2)
end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
variable {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}

lemma slim_count {d R S : ℕ} {x : ℝ}
    (hx : 2^S ≤ x) (hs : x^2 ≤ 2^S*(3*(d:ℝ))^(R*2)) :
    S ≤ (d.log2+3)*(R*2) := by
  have he : (2:ℝ)^S ≤ (3*d)^(R*2) := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^S)
    rw [← sq]
    exact (pow_le_pow_left₀ (by positivity) hx 2).trans hs
  have ho : (2:ℝ)^S ≤ 2^((d.log2+3)*(R*2)) := by
    rw [pow_mul]
    exact he.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (wide_three (d:=d))) _)
  have hi := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp ho
  exact hi

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}

lemma slim_drop {d S : ℕ} (hd : 144*S*(d.log2+3) ≤ d) :
    6*S*(d.log2+3) ≤ d := by
  nlinarith [Nat.zero_le (S*d.log2),Nat.zero_le S]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma head_full_eval (s : Multiset ℕ) (w : ℂ) (hw : w ≠ 0) :
    (eulerP s).eval w = w^s.sum * (headPoly 0 s).eval (outsideZ w) := by
  have he := head_eval s 0 w hw
  rw [← eulerP_eval,eulerP_cons_zero] at he
  rw [headPoly_eval]
  exact he

lemma head_full (s : Multiset ℕ) (a : ℕ) :
    headPoly 0 (a ::ₘ s) = (X+1)^a * headPoly a s := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℂ))).mono
  rintro _ ⟨j,rfl⟩
  simp only [Set.mem_ofPred_eq]
  let z := (j:ℂ)
  let w := (1+z)⁻¹
  have hn : 1+z ≠ 0 := by
    unfold z
    exact_mod_cast (show 1+j ≠ 0 by omega)
  have hw : w ≠ 0 := inv_ne_zero hn
  have hz : (1+z)*w=1 := mul_inv_cancel₀ hn
  have hi : outsideZ w=z := (div_eq_iff hw).mpr (by linear_combination -hz)
  have he := head_full_eval (a ::ₘ s) w hw
  rw [eulerP_eval,head_eval _ _ _ hw,hi] at he
  change (headPoly 0 (a ::ₘ s)).eval z = _
  rw [eval_mul,eval_pow,eval_add,eval_X,eval_one,add_comm (j:ℂ),headPoly_eval a s]
  apply mul_left_cancel₀ (pow_ne_zero (a ::ₘ s).sum hw)
  rw [← he,Multiset.sum_cons,pow_add,← mul_assoc,mul_right_comm (w^a),← mul_pow,
    mul_comm w (1+z),hz,one_pow,one_mul]
  rw [show (1-w)/w = (j:ℂ) from hi]

lemma full_head_eq {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u)
    (w : ℂ) (hw : aeval w (minpoly ℤ u) = 0) :
    (headPoly 0 s).eval (outsideZ w) = (headPoly 0 t).eval (outsideZ w) := by
  have hn := (h.conj_disk hw).1
  have he := h.conj_radix hw
  have hf := h.flip.conj_radix hw
  rw [radix,map_sub,map_pow,map_mul,map_pow,map_sub,map_one,aeval_X,sub_eq_zero,
    ← eulerP_eval,head_full_eval _ _ hn] at he hf
  rw [h.hd] at he
  exact mul_left_cancel₀ (pow_ne_zero t.sum hn) (mul_left_cancel₀ (pow_ne_zero 2 hn) (he.symm.trans hf))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma radial_plus (P : ℂ[X]) (a : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    radial b ((X+1)^a * P) ≤ (b+1)^a * radial b P := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',mul_assoc,pow_succ' (b+1),mul_assoc]
    have he := radial_upper hb (-1) ((X+1)^a*P)
    rw [map_neg,map_one,sub_neg_eq_add,norm_neg,norm_one] at he
    exact he.trans (mul_le_mul_of_nonneg_left ih (by positivity))

def thinRad (d : ℕ) : ℝ := (2*(d:ℝ))⁻¹

lemma thinRad_bound {d : ℕ} (hd : 0 < d) :
    0 < thinRad d ∧ thinRad d ≤ 1/2 := by
  unfold thinRad
  constructor
  · positivity
  · have hh : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith

lemma thin_plus {a d : ℕ} (hd : 0 < d) (ha : a ≤ d) :
    (thinRad d+1)^a ≤ 2 := by
  have he := (thinRad_bound hd).1
  have hh := (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (thinRad d)) a)
  rw [← Real.exp_nat_mul] at hh
  apply hh.trans
  have hl : (a:ℝ) * thinRad d ≤ 1/2 := by
    rw [thinRad,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith [show (a:ℝ) ≤ d by exact_mod_cast ha]
  apply (Real.exp_le_exp.mpr hl).trans
  have hx := Real.add_one_le_exp (-(1/2:ℝ))
  rw [Real.exp_neg] at hx
  linarith [mul_le_mul_of_nonneg_left hx (Real.exp_pos (1/2)).le,
    mul_inv_cancel₀ (Real.exp_pos (1/2)).ne']

lemma exp_to_two {x : ℝ} {U : ℕ} (h : x ≤ U) : Real.exp (16*x) ≤ 2^(32*U) := by
  have hx := Real.add_one_le_exp (-(1/2:ℝ))
  rw [Real.exp_neg] at hx
  have ht : Real.exp (1/2) ≤ 2 := by
    linarith [mul_le_mul_of_nonneg_left hx (Real.exp_pos (1/2)).le,
      mul_inv_cancel₀ (Real.exp_pos (1/2)).ne']
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le ht (32*U))
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  linarith

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}

def stripped (s t : Multiset ℕ) (a b : ℕ) :=
  headPoly a s - (X+1)^(b-a) * headPoly b t

lemma stripped_eq (s t : Multiset ℕ) (hab : a ≤ b) :
    headPoly 0 (a ::ₘ s) - headPoly 0 (b ::ₘ t) = (X+1)^a * stripped s t a b := by
  rw [head_full,head_full,stripped,mul_sub,← mul_assoc,← pow_add,Nat.add_sub_of_le hab]

lemma MatchAt.stripped_root (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hab : a ≤ b)
    (w : ℂ) (hw : aeval w (minpoly ℤ u) = 0) :
    (stripped s t a b).eval (outsideZ w) = 0 := by
  have he : (headPoly 0 (a ::ₘ s) - headPoly 0 (b ::ₘ t)).eval (outsideZ w) = 0 := by
    rw [eval_sub,full_head_eq h w hw,sub_self]
  rw [stripped_eq s t hab,eval_mul,eval_pow,eval_add,eval_X,eval_one] at he
  have hn : outsideZ w + 1 ≠ 0 := by
    intro hz
    have hh := outsideZ_mul w (h.conj_disk hw).1
    apply (one_ne_zero : (1:ℂ) ≠ 0)
    linear_combination w * hz - hh
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hn)

lemma head_zero_both (s : Multiset ℕ) (a : ℕ) :
    headCoeff a s 0 = headCoeff 0 (a ::ₘ s) 0 := by
  rw [headCoeff_zero,headCoeff_zero,ladder_cons_top _ 0]
  simp

lemma head_no_top (s : Multiset ℕ) (j : ℕ) :
    headCoeff 0 s j = ladder s (s.sum-j) := by simp [headCoeff]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma radial_restore {P : ℂ[X]} {a d : ℕ} (hd : 0 < d) (ha : a ≤ d) :
    radial (thinRad d) ((X+1)^a * P) ≤ 2 * radial (1/2) P := by
  have ht := thinRad_bound hd
  apply (radial_plus _ _ ht.1.le).trans
  exact mul_le_mul (thin_plus hd ha) (radial_mono ht.1.le ht.2 P)
    (radial_nn ht.1.le P) (by norm_num)

lemma head_power {a U : ℕ} {s : Multiset ℕ} (hs : ∀ i ∈ s, i ≤ a)
    (he : eMass (a ::ₘ s) ≤ U) :
    radial 16 (headPoly a s) ≤ 2^(32*U) * (headCoeff a s 0:ℝ) := by
  exact (radial_exp hs).trans (mul_le_mul_of_nonneg_right (exp_to_two he)
    (by exact_mod_cast headCoeff_nn a s 0))

lemma eMass_cap {a U : ℕ} {s : Multiset ℕ} (hs : ∀ i ∈ s, i ≤ a) (hr : 0 < s.sum)
    (hh : s.sum^2 ≤ (a ::ₘ s).sum * U) :
    eMass (a ::ₘ s) ≤ U := by
  have hd : 0 < (a ::ₘ s).sum := by rw [Multiset.sum_cons];omega
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((a ::ₘ s).sum:ℝ))
  apply (eMass_bound hs hr).trans
  simpa only [Nat.cast_pow,Nat.cast_mul] using (Nat.cast_le (α:=ℝ)).mpr hh

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {a b U : ℕ} {u : ℝ}

lemma stripped_bound (hs : ∀ i ∈ s, i ≤ a) (ht : ∀ i ∈ t, i ≤ b)
    (he : eMass (a ::ₘ s) ≤ U) (hf : eMass (b ::ₘ t) ≤ U)
    (hg : b-a ≤ 36*U) :
    radial 16 (stripped s t a b) ≤ 2^(212*U+1) *
      (max (headCoeff 0 (a ::ₘ s) 0) (headCoeff 0 (b ::ₘ t) 0):ℤ) := by
  have hh := head_power hs he
  have hk := head_power ht hf
  rw [head_zero_both] at hh hk
  let M := ((max (headCoeff 0 (a ::ₘ s) 0) (headCoeff 0 (b ::ₘ t) 0):ℤ):ℝ)
  have hl : (headCoeff 0 (a ::ₘ s) 0:ℝ) ≤ M :=
    Int.cast_le.mpr (le_max_left _ _)
  have hr : (headCoeff 0 (b ::ₘ t) 0:ℝ) ≤ M :=
    Int.cast_le.mpr (le_max_right _ _)
  have hm : 0 ≤ M := le_trans (by exact_mod_cast headCoeff_nn _ _ _) hl
  have h₁ : radial 16 (headPoly a s) ≤ 2^(212*U)*M :=
    hh.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) hl
      (by exact_mod_cast headCoeff_nn _ _ _) (by positivity))
  have h₂ : radial 16 ((X+1)^(b-a) * headPoly b t) ≤ 2^(212*U)*M := by
    apply (radial_plus _ _ (by norm_num : (0:ℝ) ≤ 16)).trans
    have hm' : (16+1:ℝ)^(b-a) ≤ 2^(180*U) := by
      apply (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16+1)
        (by norm_num : (16+1:ℝ) ≤ 2^5) (b-a)).trans
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    apply (mul_le_mul hm' (hk.trans (mul_le_mul_of_nonneg_left hr (by positivity)))
      (radial_nn (by norm_num) _) (by positivity)).trans
    rw [← mul_assoc,← pow_add,show 180*U+32*U=212*U by omega]
  apply (radial_sub (by norm_num) _ _).trans
  change _ ≤ 2^(212*U+1)*M
  rw [pow_succ]
  linarith

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def ThinCert (s t : Multiset ℕ) (g n : ℕ) : Prop :=
  2^g * radial (thinRad s.sum) (headPoly 0 s - headPoly 0 t) ≤
    2^n * ((max (headCoeff 0 s 0) (headCoeff 0 t 0) : ℤ):ℝ)

variable {s t : Multiset ℕ} {g n i : ℕ}

lemma ThinCert.coeff (h : ThinCert s t g n) (hd : s.sum=t.sum)
    (hp : 0 < s.sum) (hi : i ≤ s.sum) :
    (2:ℤ)^g * |headCoeff 0 s i - headCoeff 0 t i| ≤
      ((2:ℤ)^n * max (headCoeff 0 s 0) (headCoeff 0 t 0)) * (2*s.sum)^i := by
  have hh := (mul_le_mul_of_nonneg_left
    (radial_coeff (thinRad_bound hp).1.le (headPoly 0 s - headPoly 0 t) i)
    (by positivity : (0:ℝ) ≤ 2^g)).trans h
  rw [coeff_sub,headPoly_coeff,headPoly_coeff,if_pos hi,if_pos (hi.trans hd.le),
    ← Int.cast_sub,Complex.norm_intCast,thinRad,inv_pow,← mul_assoc,← div_eq_mul_inv,
    div_le_iff₀ (by positivity)] at hh
  apply (Int.cast_le (R:=ℝ)).mp
  simpa only [Int.cast_mul,Int.cast_pow,Int.cast_abs,Int.cast_natCast,Int.cast_ofNat] using hh

lemma ThinCert.zero (h : ThinCert s t g n) (hd : s.sum=t.sum) (hp : 0 < s.sum) :
    (2:ℤ)^g * |headCoeff 0 s 0 - headCoeff 0 t 0| ≤
      (2:ℤ)^n * max (headCoeff 0 s 0) (headCoeff 0 t 0) := by
  simpa only [pow_zero,mul_one] using h.coeff hd hp (Nat.zero_le _)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma thin_equal_aux {A B M N G F H K z w : ℤ} (hm : 0 < M) (hg : 0 < G)
    (hf : 0 < F) (hK : 0 < K) (hmn : N ≤ M)
    (ha : A*F=M*z) (hb : B*F=N*w) (hw : |w| ≤ F*K)
    (he : G*|M-N| ≤ H*M) (hk : G*|A-B| ≤ H*M*K)
    (hq : 2*H*K*F < G) : z=w := by
  by_contra hn
  have hh : 1 ≤ |z-w| := by have := abs_pos.mpr (sub_ne_zero.mpr hn); omega
  have hx : M*(z-w)=(A-B)*F-(M-N)*w := by linarith
  have hv := abs_sub ( (A-B)*F ) ((M-N)*w)
  rw [← hx,abs_mul,abs_mul,abs_mul,abs_of_pos hm,abs_of_pos hf] at hv
  have hv' := mul_le_mul_of_nonneg_left hv hg.le
  have he' := mul_le_mul_of_nonneg_right he (mul_pos hf hK).le
  have hk' := mul_le_mul_of_nonneg_right hk hf.le
  have hw' := mul_le_mul_of_nonneg_left hw (mul_nonneg hg.le (abs_nonneg (M-N)))
  have hq' := mul_lt_mul_of_pos_right hq hm
  linarith only [hv',he',hk',hw',hq',mul_le_mul_of_nonneg_left hh (mul_pos hg hm).le]

lemma thin_equal {A B M N G F H K z w : ℤ} (hm : 0 < M) (hn : 0 < N) (hg : 0 < G)
    (hf : 0 < F) (hK : 0 < K) (ha : A*F=M*z) (hb : B*F=N*w) (hz : |z| ≤ F*K) (hw : |w| ≤ F*K)
    (he : G*|M-N| ≤ H*max M N) (hk : G*|A-B| ≤ H*max M N*K)
    (hq : 2*H*K*F < G) : z=w := by
  rcases le_total N M with hh | hh
  · rw [max_eq_left hh] at he hk
    exact thin_equal_aux hm hg hf hK hh ha hb hw he hk hq
  · rw [max_eq_right hh,abs_sub_comm] at he hk
    exact (thin_equal_aux hn hg hf hK hh hb ha hz he hk hq).symm

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s : Multiset ℕ} {i : ℕ} {z : ℤ}

lemma full_head_bound (hi : i ≤ s.sum) :
    headCoeff 0 s i ≤ (headCoeff 0 s 0)*(2*(s.sum:ℤ))^i := by
  rw [head_no_top,head_no_top,Nat.sub_zero]
  have he := ladder_binom s (s.sum-i)
  rw [Nat.choose_symm hi,mul_comm] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (ladder_nn _ _)
  have hb := (Nat.choose_le_pow s.sum i).trans (Nat.pow_le_pow_left
    (show s.sum ≤ 2*s.sum by omega) i)
  exact_mod_cast hb

lemma full_head_z (hi : i ≤ s.sum)
    (hz : headCoeff 0 s i * (s.sum.descFactorial i:ℤ) = headCoeff 0 s 0 * z) :
    |z| ≤ (s.sum.descFactorial i:ℤ)*(2*(s.sum:ℤ))^i := by
  apply le_of_mul_le_mul_left _ (head_zero_pos 0 s)
  conv_lhs => rw [← abs_of_pos (head_zero_pos 0 s),← abs_mul,← hz,
    abs_of_nonneg (mul_nonneg (headCoeff_nn _ _ _) (by positivity))]
  rw [mul_left_comm]
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left (full_head_bound hi) (by positivity)

lemma thin_degree_int {d k i g n : ℕ} (hi : i ≤ k)
    (hh : n+1+2*(d.log2+2)*k < g) :
    2*(2:ℤ)^n*(2*(d:ℤ))^i*(d.descFactorial i:ℤ) < 2^g := by
  have hr : d ≤ 2^(d.log2+2) := le_trans (by omega : d ≤ 2*d) wide_two
  have ht : 2*2^n*(2*d)^i*d.descFactorial i ≤ 2^(n+1+2*(d.log2+2)*k) := by
    have hc := Nat.pow_le_pow_left (wide_two (d:=d)) i
    have he := (Nat.descFactorial_le_pow d i).trans (Nat.pow_le_pow_left hr i)
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ hc) he).trans
    rw [← pow_mul,← pow_succ',← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_left (d.log2+2) hi])
  exact_mod_cast ht.trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) hh)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {g n k : ℕ} {u : ℝ}

lemma ThinCert.norm_ladder (h : ThinCert s t g n) (hd : s.sum=t.sum) (hp : 0 < s.sum)
    (hh : n+1+2*(s.sum.log2+2)*k < g) (j : ℕ) (hj : j ≤ s.sum) (hi : s.sum-j ≤ k) :
    normLadder s j = normLadder t j := by
  let i := s.sum-j
  have hs : i ≤ s.sum := Nat.sub_le _ _
  have ht : i ≤ t.sum := hs.trans hd.le
  obtain ⟨z,hz,hz'⟩ := head_multiplier s 0 hs
  obtain ⟨w,hw,hw'⟩ := head_multiplier t 0 ht
  rw [zero_add] at hz hw
  have hz0 := full_head_z hs hz
  have hw0 := full_head_z ht hw
  rw [← hd] at hw hw' hw0
  have hf : 0 < (s.sum.descFactorial i:ℤ) := by exact_mod_cast Nat.descFactorial_pos.mpr hs
  have he := thin_equal (head_zero_pos 0 s) (head_zero_pos 0 t) (by positivity) hf
    (by positivity) hz hw hz0 hw0 (h.zero hd hp) (h.coeff hd hp hs) (thin_degree_int hi hh)
  rw [show s.sum-i=j from Nat.sub_sub_self hj] at hz' hw'
  rw [normLadder,normLadder,hz',hw',he]

lemma MatchAt.grow_ne_general (h : MatchAt s t u) {L : ℕ} (hs : s.card ≤ L) (ht : t.card ≤ L) :
    growPad s L ≠ growPad t L := by
  intro he
  obtain ⟨j,hj,hg⟩ := h.growth_cross
  have hh := (growPad_eval hs hj).symm.trans
    ((congrArg (fun P : ℚ[X] => (Rat.cast (P.eval (j:ℚ)):ℝ)) he).trans (growPad_eval ht hj))
  exact hg.ne' (mul_left_cancel₀ (by positivity : (j:ℝ)^L ≠ 0) hh)

lemma MatchAt.thin_degree (h : MatchAt s t u) (hc : ThinCert s t g n) :
    g ≤ n+1+2*(s.sum.log2+2)*((s+t).dedup.card+1) := by
  by_contra! hk
  have hs := le_max_left s.card t.card
  have ht := le_max_right s.card t.card
  have hn := h.grow_ne_general hs ht
  have hr := monCounts_near h.hd (monCounts_neq hs ht hn)
    (hc.norm_ladder h.hd (by have := h.degree_bounds;omega) hk)
  exact (lt_irrefl _) (grow_distinct_bound hs ht hn (grow_short hs ht hn h.hd hr))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma dedup_extra (s : Multiset ℕ) (a : ℕ) : (a ::ₘ s).dedup.card ≤ s.dedup.card+1 := by
  by_cases h : a ∈ s
  · rw [Multiset.dedup_cons_of_mem h]
    omega
  · rw [Multiset.dedup_cons_of_notMem h,Multiset.card_cons]

lemma dedup_pair (s t : Multiset ℕ) (a b : ℕ) :
    ((a ::ₘ s)+(b ::ₘ t)).dedup.card ≤ (s+t).dedup.card+2 := by
  rw [Multiset.cons_add,Multiset.add_cons]
  exact (dedup_extra _ _).trans (Nat.add_le_add_right (dedup_extra _ _) _)

lemma slim_card {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}
    (h : MatchAt (a ::ₘ s) (b ::ₘ t) u)
    (hr : 5 ≤ t.sum) (ht : s.sum ≤ 2*t.sum) :
    (((a ::ₘ s)+(b ::ₘ t)).dedup.card+1)^2 ≤ 16*t.sum := by
  have hh : ∀ i ∈ s+t, 1 ≤ i := by
    intro i hi
    rcases Multiset.mem_add.mp hi with hm|hm
    · exact h.hs i (Multiset.mem_cons_of_mem hm)
    · exact h.ht i (Multiset.mem_cons_of_mem hm)
  have hl := dedup_weight (s+t) hh
  rw [Multiset.sum_add] at hl
  have hk : (s+t).dedup.card ≤ t.sum := by nlinarith
  apply (Nat.pow_le_pow_left (Nat.add_le_add_right (dedup_pair s t a b) 1) _).trans
  nlinarith

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma slim_U {d R S : ℕ} (hd : 0 < d) (hs : S ≤ 2*R) : S^2 ≤ d * (4*R^2/d + 1) := by
  apply le_trans _ (Nat.lt_mul_div_succ (4*R^2) hd).le
  nlinarith [Nat.pow_le_pow_left hs 2]

variable {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}

lemma MatchAt.slim_base (h : MatchAt s (b ::ₘ t) u) :
    (b ::ₘ t).sum ≤ t.sum*(1+((b ::ₘ t).sum.log2+2)*(minpoly ℤ u).natDegree) := by
  have ha := h.flip.norm_tail (Multiset.mem_cons_self b t)
  rw [show (b ::ₘ t).sum-b=t.sum by rw [Multiset.sum_cons,Nat.add_sub_cancel_left]] at ha
  calc
    _ = t.sum + b := by rw [Multiset.sum_cons,add_comm]
    _ ≤ _ := (Nat.add_le_add_left ha _).trans (le_of_eq (by ring))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {d R g K Z : ℕ}

lemma slim_imp_log (hr : 5 ≤ R) (hd : 144*R*(d.log2+3) ≤ d) : 16 ≤ d.log2+3 := by
  have ht : 2160 ≤ d := by nlinarith [Nat.zero_le (R*d.log2)]
  have hh : 10 ≤ d.log2 := by
    by_contra! he
    have hx := Nat.lt_log2_self (n:=d)
    have hy := Nat.pow_le_pow_right (by decide : 0 < 2) (show d.log2+1 ≤ 10 by omega)
    omega
  have hy : 8192 ≤ d := by nlinarith
  by_contra! he
  have hx := Nat.lt_log2_self (n:=d)
  have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (show d.log2+1 ≤ 13 by omega)
  omega

lemma slim_arith_main (hr : 5 ≤ R) (hz : 16 ≤ Z)
    (hh : 256*R^3*Z^4 ≤ d^2) :
    16*(216*R*Z) ≤ 7*d := by
  have hu : 5*16^2 ≤ R*Z^2 := Nat.mul_le_mul hr (Nat.pow_le_pow_left hz _)
  have hv := Nat.mul_le_mul_left (R^2*Z^2) hu
  have hw : (16*(216*R*Z))^2 ≤ (7*d)^2 := by nlinarith only [hh,hv]
  exact (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp hw

lemma slim_arith_card (hk : K^2 ≤ 16*R)
    (hh : 256*R^3*Z^4 ≤ d^2) :
    16*(2*R*Z^2*K) ≤ 8*d := by
  have hv := Nat.mul_le_mul_left (R^2*Z^4) hk
  have hw : (16*(2*R*Z^2*K))^2 ≤ (8*d)^2 := by nlinarith only [hh,hv]
  exact (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp hw

lemma slim_arith_div (hr : 5 ≤ R) (hz : 16 ≤ Z) (hd : 0 < d)
    (hh : 256*R^3*Z^4 ≤ d^2) :
    16*(212*R*Z*(4*R^2/d)) < d := by
  have hl := Nat.pow_le_pow_left hz 3
  have hu := Nat.mul_le_mul_left (R^3*Z) hl
  have hb := Nat.mul_le_mul_left (R*Z) (Nat.mul_div_le (4*R^2) d)
  apply Nat.lt_of_mul_lt_mul_left _ (a:=d)
  nlinarith only [hh,hu,hb,show 0 < R^3*Z by positivity]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {d R g K Z : ℕ}

lemma slim_strong (hd : 0 < d) (hr : 5 ≤ R) (hz : 16 ≤ Z)
    (hk : K^2 ≤ 16*R) (hl : d ≤ R*(1+Z*g))
    (hg : g ≤ 212*(4*R^2/d+1)+3+2*Z*K) : d^2 < 256*R^3*Z^4 := by
  by_contra! hh
  have hx := slim_arith_main hr hz hh
  have hy := slim_arith_card hk hh
  have hu := slim_arith_div hr hz hd hh
  have ht := Nat.mul_le_mul_left (R*Z) hg
  have hv : R ≤ R*Z := Nat.le_mul_of_pos_right _ (by omega)
  nlinarith only [hx,hy,hu,ht,hv,hl]

lemma slim_final {d R g K : ℕ} (hd : 144*R*(d.log2+3) ≤ d) (hr : 5 ≤ R) (hk : K^2 ≤ 16*R)
    (hl : d ≤ R*(1+(d.log2+2)*g))
    (hg : g ≤ 212*(4*R^2/d+1)+3+2*(d.log2+2)*K) :
    d^2 < 256*R^3*(d.log2+3)^4 := by
  have hv : 0 < d := lt_of_lt_of_le (by positivity) hd
  exact slim_strong (g:=g) hv hr (slim_imp_log hr hd) hk
    (hl.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)))
    (hg.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {a : ℕ}

lemma MatchAt.tail_one (h : MatchAt s t u) (ha : a ∈ s) : a+1 ≤ s.sum := by
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ha
  have hc := h.multi
  rw [Multiset.card_cons] at hc
  have hh := sum_pos (s:=r) (fun i hi => h.hs i (Multiset.mem_cons_of_mem hi)) (by omega)
  rw [Multiset.sum_cons];omega

lemma MatchAt.basic_tenth (h : MatchAt s t u) (hd : 44 ≤ s.sum) : u < 1/10 := by
  have he := radix_eval h.hs h.sn h.hu h.hv h.es
  have hf : aeval (u:ℂ) (radix s) = 0 := by
    have ht := congrArg (algebraMap ℝ ℂ) he
    rw [map_zero,← aeval_algebraMap_apply] at ht
    exact ht
  rw [radix,map_sub,map_pow,map_mul,map_pow,map_sub,map_one,aeval_X,sub_eq_zero,
    ← eulerP_eval] at hf
  have hg := congrArg norm hf
  have hu := h.hu
  have hv := h.hv
  rw [norm_pow,norm_mul,norm_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < 1-u),abs_of_pos hu] at hg
  have hm := (le_mul_of_one_le_right (sq_nonneg u)
    (eulerP_norm s (u:ℂ) (by simpa using hu.le))).trans hg.ge
  by_contra! hx
  have ht := (pow_le_pow_left₀ (by norm_num) hx 2).trans
    (hm.trans ((pow_le_pow_left₀ (by linarith) (by linarith : 1-u ≤ 9/10) _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd)))
  norm_num at ht

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
lemma bare_mag {R d a : ℕ} {y v : ℝ} (he : d=a+R) (hr : 1 ≤ R) (hd : 6*R*(d.log2+3) ≤ d)
    (hy : y^a ≤ v^2 * (2*(d:ℝ))^R) (h1 : 1 ≤ v) (hv : v ≤ 2*y) :
    y^2 < 2 := by
  have hy' : 0 < y := by linarith
  have h₁ : 4+(d.log2+2)*(R*2) < a-2 := by
    have ha : 2 ≤ a := by nlinarith [Nat.zero_le (R*d.log2)]
    nlinarith [Nat.zero_le (R*d.log2),Nat.sub_add_cancel ha]
  have hb : y^(a-2) ≤ 2^2 * (2*(d:ℝ))^R := by
    apply le_of_mul_le_mul_right _ (pow_pos hy' 2)
    rw [← pow_add,Nat.sub_add_cancel (show 2 ≤ a by omega),mul_right_comm,← mul_pow]
    exact hy.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hv _) (by positivity))
  by_contra! hc
  have ht : (2:ℝ)^(a-2) ≤ 2^(4+(d.log2+2)*(R*2)) := by
    apply le_trans (pow_le_pow_left₀ (by norm_num) hc (a-2))
    rw [← pow_mul,mul_comm 2 (a-2),pow_mul]
    apply le_trans (pow_le_pow_left₀ (by positivity) hb 2)
    rw [mul_pow,← pow_mul,← pow_mul,pow_add,pow_mul (2:ℝ) (d.log2+2) (R*2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (wide_two (d:=d)) : 2*(d:ℝ) ≤ 2^(d.log2+2)) _) (by positivity)
  exact ht.not_gt (pow_lt_pow_right₀ (by norm_num) h₁)

lemma bare_disk {a : ℕ} {s : Multiset ℕ} {w : ℂ} (hr : 1 ≤ s.sum)
    (hd : 6*s.sum*((a ::ₘ s).sum.log2+3) ≤ (a ::ₘ s).sum) (hw : 1 ≤ ‖w‖) (hz : aeval w (radix (a ::ₘ s)) = 0) :
    ‖1-w‖^2 ≤ 2 ∧ 0 ≤ w.re ∧ ‖w‖ ≤ 3 := by
  have hm : 2 ≤ (a ::ₘ s).sum := by nlinarith [Nat.zero_le (s.sum*(a ::ₘ s).sum.log2)]
  have he := euler_ratio hm (Multiset.mem_cons_self a s) hz
  rw [show (a ::ₘ s).sum-a = s.sum by rw [Multiset.sum_cons,Nat.add_sub_cancel_left]] at he
  have hg := euler_disk hm hz
  have h₀ := bare_mag (Multiset.sum_cons (a:=a) (s:=s)) hr hd he hw hg
  have ht : ‖1-w‖^2 = 1+‖w‖^2-2*w.re := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im]
    ring
  exact ⟨h₀.le,by nlinarith,by nlinarith⟩
end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
variable {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}

lemma MatchAt.bare_product (h : MatchAt (a ::ₘ s) (b ::ₘ t) u)
    (hd : 6*s.sum*((a ::ₘ s).sum.log2+3) ≤ (a ::ₘ s).sum) :
    (ladder (b ::ₘ t) (b ::ₘ t).sum : ℝ)^2 ≤
      2^t.sum * (3*((b ::ₘ t).sum:ℝ))^(s.sum*2) := by
  have hr := h.tail_one (Multiset.mem_cons_self a s)
  rw [Multiset.sum_cons] at hr
  obtain ⟨w,hw,hz,hst⟩ := h.shared_eval
  obtain ⟨hp,hw'⟩ := (bare_disk (by omega) hd hw hz).2
  have hf := eulerP_lower (b ::ₘ t) w hw hp
  rw [eulerP_one,← hst] at hf
  conv_rhs => rw [← h.hd,pow_mul]
  exact hf.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) (eulerP_degree t b))
    (pow_le_pow_left₀ (norm_nonneg _) (wide_upper a s w hw') _) (by positivity) (by positivity))

lemma MatchAt.bare_le (h : MatchAt (a ::ₘ s) (b ::ₘ t) u)
    (hd : 144*t.sum*((b ::ₘ t).sum.log2+3) ≤ (b ::ₘ t).sum) (hs : ∀ i ∈ s, i ≤ a) :
    72*s.sum ≤ (a ::ₘ s).sum := by
  have he := h.flip.bare_product (by nlinarith [Nat.zero_le (t.sum*(b ::ₘ t).sum.log2),Nat.zero_le t.sum])
  have hh := slim_count (ladder_tail_low s a hs) he
  rw [h.hd] at hh ⊢
  nlinarith

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}

lemma MatchAt.bare_min_bound (h : MatchAt s t u)
    (htenth : u < 1/10) (hd : (eulerP s).roots.card + 2 ≤ s.sum)
    (hy : ∀ w : ℂ, 1 ≤ ‖w‖ → aeval w (minpoly ℤ u) = 0 → ‖1-w‖^2 ≤ 2)
    (hb : ∀ w : ℂ, 1 ≤ ‖w‖ → aeval w (minpoly ℤ u) = 0 → ‖w‖ ≤ 3) :
    ((eulerP s).roots.card:ℝ) ≤ (eulerP t).roots.card + 18*(eMass s+eMass t) := by
  by_contra! hc
  obtain ⟨z,hz,hrz⟩ := unit_outside (minpoly.monic h.integral)
    (minpoly.natDegree_pos h.integral) (factor_unit h.left_dvd)
  obtain ⟨w,hw,hrw,h₁,h₂⟩ := real_min_outside (z:=z) h.integral h.hu htenth
    (factor_unit h.left_dvd) (fun v hv hq => hb v hv hq)
  obtain ⟨haw,hew⟩ := h.circle_transfer hw hrw
  obtain ⟨haz,hez⟩ := h.circle_transfer hz hrz
  have hw' := hy w hw hrw
  have hz' := hy z hz hrz
  have hx := le_antisymm
    (exp_forced hd hc hz hw haz haw hez hew hz' hw')
    (exp_forced hd hc hw hz haw haz hew hez hw' hz')
  have he := le_antisymm (circle_order (by omega) haw haz hx.le)
    (circle_order (by omega) haz haw hx.ge)
  exact (circle_unique hx he).elim h₁ h₂

lemma MatchAt.bare_expo_tail (h : MatchAt (a ::ₘ s) (b ::ₘ t) u)
    (htenth : u < 1/10) (hd : 6*t.sum*((b ::ₘ t).sum.log2+3) ≤ (b ::ₘ t).sum)
    (hs : ∀ i ∈ s, i ≤ a) (ht : ∀ i ∈ t, i ≤ b) (ha : 2 ≤ a) :
    (s.sum:ℝ) ≤ t.sum+18*(eMass (a ::ₘ s)+eMass (b ::ₘ t)) := by
  have hr := h.flip.tail_one (Multiset.mem_cons_self b t)
  rw [Multiset.sum_cons] at hr
  have he (w : ℂ) (hw : 1 ≤ ‖w‖) (hz : aeval w (minpoly ℤ u) = 0) : ‖1-w‖^2 ≤ 2 :=
    (bare_disk (by omega) hd hw (h.flip.conj_radix hz)).1
  have hh := h.bare_min_bound htenth (by rw [eulerP_card s a hs,Multiset.sum_cons]; omega)
    he (by
      intro w hw hz
      have hv := norm_sub_le (1:ℂ) (1-w)
      rw [sub_sub_cancel,norm_one] at hv
      nlinarith [he w hw hz])
  rw [eulerP_card s a hs,eulerP_card t b ht] at hh
  exact hh

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {a : ℕ} {u : ℝ}
lemma MatchAt.norm_bare (h : MatchAt (a ::ₘ s) t u)
    (hd : 6*s.sum*((a ::ₘ s).sum.log2+3) ≤ (a ::ₘ s).sum) :
    ((minpoly ℤ u).eval 1).natAbs ≤ 2^(minpoly ℤ u).natDegree := by
  have hr := h.tail_one (Multiset.mem_cons_self a s)
  rw [Multiset.sum_cons] at hr
  have hx := hd
  have hm := h.norm_tail_power (Multiset.mem_cons_self a s)
  rw [show (a ::ₘ s).sum-a=s.sum by rw [Multiset.sum_cons,Nat.add_sub_cancel_left]] at hm
  have hk : ((a ::ₘ s).sum.log2+2)*s.sum ≤ a := by
    have he : (a ::ₘ s).sum = a+s.sum := Multiset.sum_cons _ _
    nlinarith [Nat.zero_le (s.sum*(a ::ₘ s).sum.log2)]
  have ha := h.hs a (Multiset.mem_cons_self _ _)
  apply le_of_pow_le_pow_left₀ (by omega : a ≠ 0) (Nat.zero_le _)
  apply hm.trans
  apply (Nat.pow_le_pow_left (wide_two (d:=(a ::ₘ s).sum)) _).trans
  rw [← pow_mul,← pow_mul,← mul_assoc,mul_comm _ a]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hk)

lemma MatchAt.radial_bare (h : MatchAt (a ::ₘ s) t u)
    (hd : 6*s.sum*((a ::ₘ s).sum.log2+3) ≤ (a ::ₘ s).sum) (P : ℂ[X])
    (he : ∀ w : ℂ, aeval w (minpoly ℤ u) = 0 → P.eval (outsideZ w) = 0) :
    2^(minpoly ℤ u).natDegree * radial (1/2) P ≤ radial 16 P := by
  have hh := (h.radial_common P he).trans (mul_le_mul_of_nonneg_right
    (show (((minpoly ℤ u).eval 1).natAbs:ℝ) ≤ 2^(minpoly ℤ u).natDegree by
      exact_mod_cast h.norm_bare hd) (radial_nn (by norm_num) P))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^(minpoly ℤ u).natDegree)
  rw [← mul_assoc,← mul_pow]
  norm_num
  exact hh

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}

lemma MatchAt.bare_gap (h : MatchAt (a ::ₘ s) (b ::ₘ t) u)
    (hd : 144*t.sum*((b ::ₘ t).sum.log2+3) ≤ (b ::ₘ t).sum)
    (hs : ∀ i ∈ s, i ≤ a) (ht : ∀ i ∈ t, i ≤ b) :
    (a ::ₘ s).sum*s.sum ≤ (a ::ₘ s).sum*t.sum + 18*(s.sum^2+t.sum^2) := by
  have he := h.bare_le hd hs
  have hr := h.tail_one (Multiset.mem_cons_self a s)
  have hk := h.flip.tail_one (Multiset.mem_cons_self b t)
  rw [Multiset.sum_cons] at he hr hk
  have hgap := h.bare_expo_tail (h.basic_tenth (by
    rw [h.hd]
    nlinarith [Nat.zero_le (t.sum*(b ::ₘ t).sum.log2)])) (slim_drop hd) hs ht (by omega)
  have hh := eMass_bound hs (by omega)
  have hl := eMass_bound ht (by omega)
  rw [← h.hd] at hl
  have hd' := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg (α:=ℝ) (a ::ₘ s).sum)
  exact_mod_cast (show ((a ::ₘ s).sum:ℝ)*s.sum ≤ ((a ::ₘ s).sum:ℝ)*t.sum +
    18*((s.sum:ℝ)^2+(t.sum:ℝ)^2) by linarith)

lemma MatchAt.bare_twice (h : MatchAt (a ::ₘ s) (b ::ₘ t) u)
    (hd : 144*t.sum*((b ::ₘ t).sum.log2+3) ≤ (b ::ₘ t).sum)
    (hs : ∀ i ∈ s, i ≤ a) (ht : ∀ i ∈ t, i ≤ b) :
    s.sum ≤ 2*t.sum := by
  have he := h.bare_le hd hs
  have hg := h.bare_gap hd hs ht
  have hd0 : 0 < (a ::ₘ s).sum := by have := h.degree_bounds;omega
  by_contra! hn
  have hq := Nat.pow_le_pow_left (show t.sum ≤ s.sum by omega) 2
  nlinarith only [hg,hq,Nat.mul_le_mul_right s.sum he,Nat.mul_lt_mul_of_pos_left hn hd0]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {a b U : ℕ} {u : ℝ}

lemma MatchAt.bare_merge (h : MatchAt (a ::ₘ s) (b ::ₘ t) u)
    (hab : a ≤ b)
    (hd : 144*t.sum*((b ::ₘ t).sum.log2+3) ≤ (b ::ₘ t).sum)
    (hs : ∀ i ∈ s, i ≤ a) (ht : ∀ i ∈ t, i ≤ b)
    (hk : s.sum^2 ≤ (a ::ₘ s).sum * U) :
    ThinCert (a ::ₘ s) (b ::ₘ t) (minpoly ℤ u).natDegree (212*U+2) := by
  have hr := h.tail_one (Multiset.mem_cons_self a s)
  have hr' := h.flip.tail_one (Multiset.mem_cons_self b t)
  have hh := h.hd
  rw [Multiset.sum_cons] at hr hr'
  rw [Multiset.sum_cons,Multiset.sum_cons] at hh
  have he := eMass_cap hs (by omega) hk
  have hl := eMass_cap ht (U:=U) (by omega)
    (by rw [← h.hd];exact (Nat.pow_le_pow_left (by omega) 2).trans hk)
  have hg : b-a ≤ 36*U := by
    have hx := h.bare_gap hd hs ht
    have hj := Nat.pow_le_pow_left (show t.sum ≤ s.sum by omega) 2
    have hy : b-a+t.sum=s.sum := by omega
    rw [← hy,mul_add] at hx
    rw [hy] at hx
    apply Nat.le_of_mul_le_mul_left _ (by rw [Multiset.sum_cons]; omega : 0 < (a ::ₘ s).sum)
    nlinarith
  have hp := stripped_bound hs ht he hl hg
  have hm : 6*s.sum*((a ::ₘ s).sum.log2+3) ≤ (a ::ₘ s).sum := by
    rw [h.hd]
    have h₀ := h.bare_twice hd hs ht
    exact (Nat.mul_le_mul_right _ (show 6*s.sum ≤ 144*t.sum by omega)).trans hd
  have ho := (h.radial_bare hm _ (h.stripped_root hab)).trans hp
  rw [ThinCert,stripped_eq s t hab]
  apply (mul_le_mul_of_nonneg_left
    (radial_restore (by rw [Multiset.sum_cons];omega) (by rw [Multiset.sum_cons];omega))
    (by positivity)).trans
  rw [show 212*U+2=212*U+1+1 by omega,pow_succ]
  linarith only [ho]

variable {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}

lemma MatchAt.bare_cert (h : MatchAt (a ::ₘ s) (b ::ₘ t) u)
    (hab : a ≤ b)
    (hd : 144*t.sum*((b ::ₘ t).sum.log2+3) ≤ (b ::ₘ t).sum)
    (hs : ∀ i ∈ s, i ≤ a) (ht : ∀ i ∈ t, i ≤ b) :
    (minpoly ℤ u).natDegree ≤ 212*(4*t.sum^2/(b ::ₘ t).sum+1)+3+
      2*((b ::ₘ t).sum.log2+2)*(((a ::ₘ s)+(b ::ₘ t)).dedup.card+1) := by
  have hv : 0 < (b ::ₘ t).sum := by have := h.flip.degree_bounds;omega
  have he := slim_U hv (h.bare_twice hd hs ht)
  rw [← h.hd] at he
  have hh := h.thin_degree (h.bare_merge hab hd hs ht he)
  rw [h.hd] at hh
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma bare_short {R d : ℕ} (hr : 1 ≤ R) (hd : 5 ≤ d)
    (hh : d < 144*R*(d.log2+3)) : d^2 < 256*R^3*(d.log2+3)^4 := by
  have ht := Nat.lt_log2_self (n:=d)
  by_cases h : d < 64
  · have hz : 5 ≤ d.log2+3 := by
      by_contra! he
      have hu := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show d.log2+1 ≤ 2 by omega)
      omega
    exact (show d^2 < 256*1^3*5^4 by nlinarith).trans_le
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _))
        (Nat.pow_le_pow_left hz _))
  have hz : 9 ≤ d.log2+3 := by
    by_contra! he
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show d.log2+1 ≤ 6 by omega)
    omega
  have hu : 1*9^2 ≤ R*(d.log2+3)^2 := Nat.mul_le_mul hr (Nat.pow_le_pow_left hz _)
  have hv := Nat.mul_le_mul_left (R^2*(d.log2+3)^2) hu
  nlinarith only [Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0),hv]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}

lemma MatchAt.bare_two (h : MatchAt (a ::ₘ s) (b ::ₘ t) u)
    (hab : a ≤ b) (hs : ∀ i ∈ s, i ≤ a) (ht : ∀ i ∈ t, i ≤ b) :
    (b ::ₘ t).sum^2 < 256*t.sum^3*((b ::ₘ t).sum.log2+3)^4 := by
  have hr := h.flip.tail_one (Multiset.mem_cons_self b t)
  rw [Multiset.sum_cons,Nat.add_le_add_iff_left] at hr
  rcases le_or_gt (144*t.sum*((b ::ₘ t).sum.log2+3)) (b ::ₘ t).sum with hd|hd
  · have h₂ := h.bare_twice hd hs ht
    have h₅ : 5 ≤ t.sum := by
      have hg := h.shorter (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _)
      rw [min_eq_left hab,Multiset.sum_cons] at hg
      have ha := h.slim_base
      by_contra! hc
      have h₀ := Nat.mul_le_mul_left ((b ::ₘ t).sum.log2+2)
        (show (minpoly ℤ u).natDegree ≤ 8 by omega)
      nlinarith only [Nat.mul_le_mul_left t.sum h₀,ha,hr,hd,
        Nat.zero_le (t.sum*(b ::ₘ t).sum.log2)]
    exact slim_final hd h₅ (slim_card h h₅ h₂)
      h.slim_base (h.bare_cert hab hd hs ht)
  · exact bare_short hr (by have := h.flip.degree_bounds; omega) hd

lemma MatchAt.bare_max (h : MatchAt s t u) (ha : a ∈ s) (hb : b ∈ t)
    (hs : ∀ i ∈ s, i ≤ a) (ht : ∀ i ∈ t, i ≤ b) :
    s.sum^2 < 256*(s.sum-max a b)^3*(s.sum.log2+3)^4 := by
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ha
  obtain ⟨l,rfl⟩ := Multiset.exists_cons_of_mem hb
  have hr := (Multiset.forall_mem_cons.mp hs).2
  have hl := (Multiset.forall_mem_cons.mp ht).2
  rcases le_total a b with hh|hh
  · rw [h.hd,max_eq_right hh,show (b ::ₘ l).sum-b=l.sum by rw [Multiset.sum_cons,Nat.add_sub_cancel_left]]
    exact h.bare_two hh hr hl
  · rw [max_eq_left hh,show (a ::ₘ r).sum-a=r.sum by rw [Multiset.sum_cons,Nat.add_sub_cancel_left]]
    exact h.flip.bare_two hh hl hr

lemma MatchAt.bare_tail (h : MatchAt s t u) (ha : a ∈ s) :
    s.sum^2 < 256*(s.sum-a)^3*(s.sum.log2+3)^4 := by
  obtain ⟨x,hx,hxs⟩ := s.exists_max_image id h.sn
  obtain ⟨y,hy,hyt⟩ := t.exists_max_image id h.tn
  apply (h.bare_max hx hy hxs hyt).trans_le
  have ht : a ≤ max x y := (hxs _ ha).trans (le_max_left x y)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def medL (g : ℕ) := max (2*backH g) (backJ g * 2^((g+2)/2))

lemma med_base {g : ℕ} (hg : 2 ≤ g) : (2*backH g)^2 ≤ 20*backT g := by
  by_cases hh : g < 6
  · interval_cases g <;> decide
  clear hg
  have hl : 6 ≤ g := by omega
  clear hh
  induction g,hl using Nat.le_induction with
  | base => decide
  | succ g h ih =>
    have ht : 5*(2*backH (g+1)) ≤ 7*(2*backH g) := by
      unfold backH
      nlinarith
    have hv := Nat.pow_le_pow_left ht 2
    have he : 2*backT g ≤ backT (g+1) := by
      unfold backT backJ
      rw [pow_succ 2 (g+1)]
      nlinarith [Nat.zero_le (2^(g+1))]
    nlinarith only [hv,ih,he,Nat.zero_le (backT g)]

lemma med_half (g : ℕ) : backH g ≤ 10*2^((g+1)/2) := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    by_cases h : g < 7
    · interval_cases g <;> decide
    have hh := ih (g-2) (by omega)
    have hv : backH g ≤ 2*backH (g-2) := by
      unfold backH
      nlinarith [show g = g-2+2 by omega,show 5 ≤ g-2 by omega]
    rw [show (g+1)/2=(g-2+1)/2+1 by omega,pow_succ]
    omega

lemma med_size {g : ℕ} (hg : 2 ≤ g) : 2*backH g*medL g ≤ 20*backT g := by
  rw [medL,mul_max_of_nonneg _ _ (Nat.zero_le _)]
  refine max_le (by rw [← sq];exact med_base hg) ?_
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (med_half g))).trans
  unfold backT
  conv_rhs => rw [show g+1=(g+1)/2+(g+2)/2 by omega,pow_add]
  exact le_of_eq (by ring)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma med_choose {m e : ℕ} (h : 16*e ≤ m) : m.choose e ^2 ≤ 2^m := by
  have hb : m.choose e * 4^(m-e) ≤ 5^m := by
    have ht := Finset.single_le_sum (f:=fun i => (1:ℕ)^i*4^(m-i)*m.choose i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : e < m+1))
    have hz := add_pow (1:ℕ) 4 m
    simp only [Nat.cast_id] at hz
    rw [← hz,one_pow,one_mul,mul_comm] at ht
    exact ht
  apply (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (4^(m-e):ℕ)^16)
  rw [← pow_mul,show 2*8=16 by decide,← mul_pow]
  apply (Nat.pow_le_pow_left hb _).trans
  calc
    _ = (5^16)^m := by rw [← pow_mul,mul_comm,pow_mul]
    _ ≤ (2^38)^m := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := by
      rw [← pow_mul,← pow_mul,show (4:ℕ)=2^2 by decide,← pow_mul,← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

lemma med_high {g e : ℕ} (hg : 2 ≤ g) (he : backJ g * 2^((g+2)/2) ≤ e) :
    2^(backH g) ≤ (e+backJ g).choose e ^ 2 := by
  rw [Nat.choose_symm_add]
  have hl : (1:ℝ) ≤ (2:ℝ)^((g+2)/2) := one_le_pow₀ (by norm_num)
  have hi : (2^((g+2)/2))^(backJ g) ≤ (e+backJ g).choose (backJ g) := by
    exact_mod_cast chooseExponential (n:=e+backJ g) (k:=backJ g) hl
      (by exact_mod_cast he.trans (Nat.le_add_right _ (backJ g)))
  apply le_trans _ (Nat.pow_le_pow_left hi _)
  rw [← pow_mul,← pow_mul,← mul_assoc,mul_right_comm _ (backJ g)]
  exact Nat.pow_le_pow_right (by decide) ((backH_le hg).trans (Nat.mul_le_mul_right _ (by omega)))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
lemma med_bin {e m g : ℕ} (hg : 2 ≤ g) (hm : 20*backT g ≤ m) (he : 1 ≤ e) :
    m.choose e ^ backH g ≤ ((e + backJ g).choose e)^m := by
  rcases le_total e (medL g) with hl|hl
  · apply (low_bin (by unfold backH;omega) (show 2*backH g ≤ medL g from le_max_left _ _) ((med_size hg).trans hm) he hl).trans
    have hj : 1 ≤ backJ g := by unfold backJ;omega
    exact Nat.pow_le_pow_left ((Nat.choose_succ_self_right e).symm.le.trans
      (Nat.choose_le_choose _ (by omega))) _
  rcases le_total e (backT g) with he'|he'
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul,mul_comm (backH g) 2,pow_mul]
    apply (Nat.pow_le_pow_left (med_choose (by omega : 16*e ≤ m)) _).trans
    rw [← pow_mul,mul_comm m,pow_mul,← pow_mul _ m 2,mul_comm m 2,pow_mul _ 2]
    exact Nat.pow_le_pow_left (med_high hg ((le_max_right _ _).trans hl)) _
  · apply (Nat.pow_le_pow_left (Nat.choose_le_two_pow m e) (backH g)).trans
    rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (high_bin hg he') _

lemma med_count {s : Multiset ℕ} {m g : ℕ} (hg : 2 ≤ g)
    (hs : ∀ e ∈ s, 1 ≤ e) (hm : 20*backT g ≤ m) :
    backCount s m ^ backH g ≤ sigPolyVal s (backJ g+1)^m := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPolyVal,backCount]
  | cons e s ih =>
    obtain ⟨he,hh⟩ := Multiset.forall_mem_cons.mp hs
    rw [backCount_cons,mul_pow,show sigPolyVal (e ::ₘ s) (backJ g+1) =
      (e+backJ g).choose e * sigPolyVal s (backJ g+1) by simp [sigPolyVal,← add_assoc],mul_pow]
    exact Nat.mul_le_mul (med_bin hg hm he) (ih hh)
end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
lemma med_avoid {s : Multiset ℕ} {a g : ℕ} {w : ℂ}
    (hs : ∀ e ∈ s, 1 ≤ e) (ha : a ∈ s) (hg : 2 ≤ g)
    (he : aeval w (radix s) = 0) (hw : 2 ≤ ‖w‖)
    (hb : (sigPolyVal s (backJ g+1):ℝ) ≤ ‖w‖^(backH g-2)) : a < 20*backT g := by
  by_contra! hm
  have hh : 2 ≤ backH g := by unfold backH;omega
  have ht : 2*backH g ≤ 2*backH g := le_rfl
  obtain ⟨q,hq,hl,hq',hq''⟩ := half_rate hh
  apply back_impossible hw he (backT_pow hh ht) hq hl hq'
  intro m
  rw [norm_negTerm]
  rcases lt_or_ge m (20*backT g) with hl|hl
  · rw [backCount_zero ha (hl.trans_le hm),Nat.cast_zero,zero_div]
    positivity
  apply back_rate hh ht ((by rw [← sq];exact med_base hg : 2*backH g*(2*backH g) ≤ 20*backT g).trans hl) hw hq hq''
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hb m)
  exact_mod_cast med_count hg hs hl
lemma med_lower {a g : ℕ} {s : Multiset ℕ} (ha : a ∈ s) (hg : 2 ≤ g) (hm : 20*backT g ≤ a) :
    2^(backH g) ≤ sigPolyVal s (backJ g+1) := by
  have hl : backT g ≤ a := by
    apply le_trans _ hm
    omega
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ha
  have hp : 0 < sigPolyVal r (backJ g+1) := by exact_mod_cast val_pos r (backJ g)
  have he : sigPolyVal (a ::ₘ r) (backJ g+1) =
      (a+backJ g).choose a * sigPolyVal r (backJ g+1) := by simp [sigPolyVal,← add_assoc]
  rw [he]
  exact (high_bin hg hl).trans (Nat.le_mul_of_pos_right _ hp)

lemma MatchAt.medium_part {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u)
    {a : ℕ} (ha : a ∈ s) : a < 20*backT (minpoly ℤ u).natDegree := by
  let g := (minpoly ℤ u).natDegree
  have hg : 2 ≤ g := h.degree_bounds.1
  obtain ⟨w,he,hw,hl⟩ := h.far_root
  by_contra! hh
  have hb : (2:ℝ)^backH g ≤ sigPolyVal s (backJ g+1) := by exact_mod_cast med_lower ha hg hh
  have hs : (sigPolyVal s (backJ g+1):ℝ) ≤ 5*‖w‖^((backJ g+2)*(g-1)) := by
    rw [mul_comm (backJ g+2),pow_mul]
    have hu := h.hu
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hl _) (by norm_num : (0:ℝ) ≤ 5))
    rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact h.rate_bound _
  obtain ⟨hw',ht⟩ := back_scale (backH_eq hg) hw hb hs
  exact hh.not_gt (med_avoid h.hs ha hg he hw' ht)
end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma med_cube_exp {k : ℕ} (hk : 30 ≤ k) : 2000*k^3 < 2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    have hl := square_step (m:=k) (k:=3) (by omega) (by omega)
    rw [pow_succ 2]
    omega

lemma med_log {d g : ℕ} (hg : 2 ≤ g) (hd : 1 ≤ d)
    (hh : d ≤ 80*2^g*(6+81*g*(Nat.log 2 d+1)^2)) :
    Nat.log 2 d+1 ≤ 16*g := by
  let k := Nat.log 2 d-g
  by_contra! hc
  have ht : 15*g ≤ k := by unfold k;omega
  have hl : Nat.log 2 d+1 ≤ 2*k := by unfold k;omega
  have hx := (Nat.pow_log_le_self 2 (by omega : d ≠ 0)).trans hh
  have hv : 2^k ≤ 80*(6+81*g*(Nat.log 2 d+1)^2) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^g)
    rw [← pow_add,show g+k=Nat.log 2 d by unfold k;omega,mul_left_comm,← mul_assoc]
    exact hx
  apply (med_cube_exp (k:=k) (by omega)).not_ge
  apply hv.trans
  have hp := Nat.mul_le_mul_left g (Nat.pow_le_pow_left hl 2)
  have hi := Nat.mul_le_mul_right (k^2) ht
  nlinarith only [hp,hi,Nat.pow_le_pow_left (by omega : 30 ≤ k) 3]

lemma med_cut {d g : ℕ} (hg : 2 ≤ g) (hd : 1 ≤ d)
    (hh : d ≤ 80*2^g*(6+81*g*(Nat.log 2 d+1)^2)) :
    d ≤ 1660000*g^3*2^g := by
  have hl := med_log hg hd hh
  apply hh.trans
  rw [mul_right_comm 80]
  apply Nat.mul_le_mul_right
  nlinarith only [Nat.mul_le_mul_left g (Nat.pow_le_pow_left hl 2),Nat.pow_le_pow_left hg 3]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.med_divisor (h : MatchAt s t u) :
    sigPolyVal s 2 ≤ 2^(6+81*(minpoly ℤ u).natDegree*(Nat.log 2 s.sum+1)^2) := by
  have hd := h.degree_bounds
  have ht := radius_pow (d := s.sum) (g := (minpoly ℤ u).natDegree) (by omega) (by omega)
  have he : u⁻¹ ≤ (radiusBound s.sum (minpoly ℤ u).natDegree:ℝ) := by
    rw [inv_le_iff_one_le_mul₀ h.hu,mul_comm];exact h.radius_bound
  have hi : sigPolyVal s 2 ≤ 5*radiusBound s.sum (minpoly ℤ u).natDegree^3 := by
    exact_mod_cast h.divisor_upper.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr h.hu.le) he _) (by norm_num))
  apply (hi.trans (Nat.mul_le_mul (by decide : 5 ≤ 2^3) (Nat.pow_le_pow_left ht 3))).trans
  rw [← pow_mul,← pow_add]
  exact le_of_eq (by congr 1;ring)

lemma med_T (g : ℕ) : 20*backT g = 80*2^g*g := by
  unfold backT backJ
  rw [pow_succ]
  ring

lemma MatchAt.med_pre (h : MatchAt s t u) :
    s.sum ≤ 80*2^(minpoly ℤ u).natDegree*
      (6+81*(minpoly ℤ u).natDegree*(Nat.log 2 s.sum+1)^2) := by
  let g := (minpoly ℤ u).natDegree
  have hg : 2 ≤ g := h.degree_bounds.1
  have hv : ∀ i ∈ s, i ≤ 20*backT g := fun i hi => (h.medium_part hi).le
  have ht : 2^g ≤ 20*backT g + 1 := by
    rw [med_T]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 80)).trans
      ((Nat.le_mul_of_pos_right _ (by omega : 0 < g)).trans (Nat.le_succ _))
  have hi := (Nat.pow_le_pow_left ht s.sum).trans ((divisor_mass h.hs hv).trans
    (Nat.pow_le_pow_left h.med_divisor _))
  rw [← pow_mul,← pow_mul,Nat.pow_le_pow_iff_right (by decide : 1 < 2),med_T] at hi
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < g)
  exact hi.trans (le_of_eq (by unfold g;ring))

lemma MatchAt.med_weight (h : MatchAt s t u) :
    s.sum ≤ 1660000*(minpoly ℤ u).natDegree^3*2^(minpoly ℤ u).natDegree :=
  med_cut h.degree_bounds.1 (by have := h.degree_bounds;omega) h.med_pre

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p g k d j i : ℕ} [Fact p.Prime] {s t : Multiset ℕ} {u : ℝ}

lemma shifted_tail_div {Q R : ℤ[X]} (hs : shifted s=Q*R)
    (hg : Q.coeff g=1) (hp : g+k ≤ p+s.sum%p) :
    (p:ℤ)^(s.sum/p-1) ∣ R.coeff k := by
  by_cases hz : R.coeff k=0
  · rw [hz]
    exact dvd_zero _
  have hv := (Fact.out : p.Prime).pos
  apply (ord_power hz).mpr
  by_cases ht : s.sum/p=0
  · omega
  have hh : 1 ≤ s.sum/p := Nat.pos_of_ne_zero ht
  have hx := Nat.mod_add_div s.sum p
  have hl := Nat.mul_sub p (s.sum/p) 1
  rw [mul_one] at hl
  have hn := Nat.mul_le_mul_left p hh
  rw [mul_one] at hn
  have hm : g+k ≤ s.sum := by omega
  have he := (pair_limit (p:=p) (i:=g) (j:=k) hs
    (by rw [hg,one_mul];exact hz)).first hm
  rw [hg,one_mul] at he
  apply le_trans _ he
  rw [Nat.le_div_iff_mul_le hv,mul_comm]
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p i j : ℕ} [Fact p.Prime] {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.drop_individual (h : MatchAt s t u)
    (hw : (minpoly ℤ u).natDegree+j ≤ p+s.sum%p)
    (hb : ∀ i ≤ j, (p:ℤ) ∣ jetCoeff (minpoly ℤ u) i) :
    (p:ℤ)^(s.sum/p) ∣ (shifted s).coeff j := by
  by_cases hz : s.sum/p = 0
  · rw [hz,pow_zero];exact one_dvd _
  obtain ⟨R,hr⟩ := h.shifted_dvd_mp
  have hg := jet_top (minpoly.monic h.integral)
  rw [hr,coeff_mul]
  apply Finset.dvd_sum
  rintro ⟨i,k⟩ hik
  have hi : i+k=j := Finset.HasAntidiagonal.mem_antidiagonal.mp hik
  have hv := shifted_tail_div hr hg (by omega : (minpoly ℤ u).natDegree+k ≤ p+s.sum%p)
  rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hz : 1 ≤ s.sum/p),pow_succ']
  exact mul_dvd_mul (hb i (by omega)) hv

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p i j d : ℕ} [Fact p.Prime] {s t : Multiset ℕ} {u : ℝ}

def normalizedJet (s : Multiset ℕ) (j : ℕ) : ℤ :=
  (shifted s).coeff j / (s.sum-j).factorial

lemma normJet_eq (s : Multiset ℕ) (j : ℕ) :
    ((s.sum-j).factorial:ℤ)*normalizedJet s j = (shifted s).coeff j :=
  Int.mul_ediv_cancel' (shifted_dvd s j)

lemma drop_cancel {x : ℤ} (hp : d < p^2) (hj : d%p < j) (hl : p ≤ d)
    (hd : (p:ℤ)^(d/p) ∣ ((d-j).factorial:ℤ)*x) : (p:ℤ) ∣ x := by
  by_cases he : x=0
  · rw [he];exact dvd_zero _
  have hx := (ord_power (mul_ne_zero (by positivity : ((d-j).factorial:ℤ) ≠ 0) he)).mp hd
  rw [padicValInt.mul (by positivity) he] at hx
  have hh : padicValInt p ((d-j).factorial:ℤ)=(d-j)/p := by
    simpa [padicValInt] using val_neg_factorial (p:=p) (show d-j<p^2 by omega)
  have hv : (d-j)/p < d/p := by
    rw [Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos,mul_comm]
    have hh' := Nat.mod_add_div d p
    have hu := Nat.mod_lt d (Fact.out : p.Prime).pos
    omega
  rw [← pow_one (p:ℤ),ord_power he]
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def dropA (s : Multiset ℕ) := gen s.sum (counts s)

lemma dropA_step (s : Multiset ℕ) (a : ℕ) :
    C ((a:ℤ)+1) * dropA ((a+1) ::ₘ s) =
      (C ((a:ℤ)+1)+C (s.sum : ℤ)*X)*dropA (a ::ₘ s) +
      X*(1-X)*derivative (dropA (a ::ₘ s)) := by
  have he := gen_deriv _ _ ((a:ℤ)+1) (counts_diff (a ::ₘ s))
  have hx : (fun i : ℕ => ((a:ℤ)+1+i)*counts (a ::ₘ s) i) =
      fun i => ((a:ℤ)+1)*counts ((a+1) ::ₘ s) i := by
    funext i
    rw [fraction_step]
    ring
  rw [hx,gen_scalar,show (a ::ₘ s).sum+1=((a+1) ::ₘ s).sum by simp; omega,
    show (((a ::ₘ s).sum : ℤ)+1) = ((a:ℤ)+1)+s.sum by simp; ring,map_add C ((a:ℤ)+1) (s.sum:ℤ),add_sub_cancel_left] at he
  exact he

lemma dropA_push (s : Multiset ℕ) (a : ℕ) :
    ((a:ℤ)+1)*(dropA ((a+1) ::ₘ s)).eval 1 =
      ((a:ℤ)+s.sum+1)*(dropA (a ::ₘ s)).eval 1 ∧
    ((a:ℤ)+1)*((dropA ((a+1) ::ₘ s)).derivative.eval 1) =
      (s.sum:ℤ)*(dropA (a ::ₘ s)).eval 1 +
      ((a:ℤ)+s.sum)*((dropA (a ::ₘ s)).derivative.eval 1) := by
  have he := congrArg (Polynomial.eval 1) (dropA_step s a)
  have hf := congrArg (Polynomial.eval 1) (congrArg derivative (dropA_step s a))
  simp only [derivative_mul,derivative_C,derivative_add,derivative_sub,derivative_one,
    derivative_X,eval_zero,eval_one,eval_C,eval_X,eval_add,eval_sub,eval_mul] at he hf
  constructor
  · linear_combination he
  · linear_combination hf

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def dropSlope (s : Multiset ℕ) : ℤ := (s.sum.choose 2:ℤ) - (cost s:ℤ)

lemma dropSlope_step (s : Multiset ℕ) (a : ℕ) :
    dropSlope ((a+1) ::ₘ s) = dropSlope (a ::ₘ s) + s.sum := by
  simp only [dropSlope,cost,Multiset.sum_cons,Multiset.map_cons]
  rw [show a+1+s.sum=a+s.sum+1 by omega,Nat.choose_succ_succ,Nat.choose_succ_succ,
    Nat.choose_one_right,Nat.choose_one_right]
  push_cast
  ring

lemma dropA_deriv (s : Multiset ℕ) :
    (s.sum:ℤ) * (dropA s).derivative.eval 1 = dropSlope s * (dropA s).eval 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [dropSlope,cost]
  | cons a s ih =>
    induction a with
    | zero =>
      have he : counts (0 ::ₘ s)=counts s := by ext i; simp [counts_cons]
      simpa [dropA,dropSlope,cost,he] using ih
    | succ a ha =>
      obtain ⟨he,hf⟩ := dropA_push s a
      rw [dropSlope_step,Multiset.sum_cons]
      rw [Multiset.sum_cons] at ha
      simp only [Nat.cast_add,Nat.cast_one] at ha ⊢
      apply mul_left_cancel₀ (by omega : (a:ℤ)+1 ≠ 0)
      linear_combination ((a:ℤ)+1+s.sum) * hf -
        (dropSlope (a ::ₘ s)+s.sum) * he + ((a:ℤ)+1+s.sum) * ha

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma drop_coeff (s : Multiset ℕ) (hd : 2 ≤ s.sum) :
    (shifted s).coeff 1 =
      -(denominator s:ℤ) * (2*(dropA s).eval 1+(dropA s).derivative.eval 1) := by
  have he : (shifted s).coeff 1 = (derivative (shifted s)).eval 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative];simp
  have hl : 0 < s.sum-1 := by omega
  rw [he,shifted,derivative_mul,derivative_C,zero_mul,zero_add,derivative_comp,
    radix,derivative_sub,derivative_pow,derivative_mul,derivative_pow]
  simp only [derivative_add,derivative_X,derivative_sub,derivative_one,eval_mul,eval_C,
    eval_pow,eval_comp,eval_add,eval_zero,eval_one,eval_X,eval_sub,zero_add,one_pow,
    sub_self,zero_pow hl.ne',Nat.cast_ofNat,dropA]
  ring

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma jet_cost (s : Multiset ℕ) (hd : 2 ≤ s.sum) :
    normalizedJet s 1 = -(2*(s.sum:ℤ)+dropSlope s) := by
  have ht : (dropA s).eval 1 * (denominator s:ℤ) = s.sum.factorial := top_count s
  have hh := dropA_deriv s
  have hf : (s.sum:ℤ) * ((s.sum-1).factorial:ℤ) = s.sum.factorial := by
    exact_mod_cast (show s.sum * (s.sum-1).factorial = s.sum.factorial by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ s.sum),Nat.factorial_succ]
      rw [Nat.sub_add_cancel (by omega)])
  apply mul_left_cancel₀ (by positivity : ((s.sum-1).factorial:ℤ) ≠ 0)
  rw [normJet_eq,drop_coeff s hd]
  apply mul_left_cancel₀ (by omega : (s.sum:ℤ) ≠ 0)
  linear_combination -(denominator s:ℤ) * hh - (2*(s.sum:ℤ)+dropSlope s) * ht +
    (2*(s.sum:ℤ)+dropSlope s) * hf

variable {p : ℕ} [Fact p.Prime] {s t : Multiset ℕ} {u : ℝ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {j W : ℕ}

lemma MatchAt.quotient_dvd (h : MatchAt s t u) {R : ℤ[X]}
    (hr : shifted s = (minpoly ℤ u).comp (X+1)*R)
    (hw : JetWeight s.sum ((minpoly ℤ u).natDegree+j) W) :
    (s.sum.factorial:ℤ) ∣ R.coeff j * W := by
  by_cases hz : R.coeff j=0
  · rw [hz,zero_mul];exact dvd_zero _
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast]
  apply jet_weight_dual hw (Int.natAbs_pos.mpr hz)
  intro p hp
  have hi := jet_top (minpoly.monic h.integral)
  unfold jetCoeff at hi
  have hq := pair_limit (p:=p) (i:=(minpoly ℤ u).natDegree) (j:=j) hr (by rwa [hi,one_mul])
  rw [hi,one_mul] at hq
  exact hq

lemma drop_coeff_mul (Q R : ℤ[X]) : (Q*R).coeff 1 =
    Q.coeff 0*R.coeff 1 + Q.coeff 1*R.coeff 0 := by
  have hh (P : ℤ[X]) : P.coeff 1 = P.derivative.eval 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative];simp
  rw [hh,derivative_mul,eval_add,eval_mul,eval_mul,← hh,← hh,
    ← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,add_comm]

lemma MatchAt.quotient_eq (h : MatchAt s t u) {R : ℤ[X]}
    (hr : shifted s = (minpoly ℤ u).comp (X+1)*R) :
    ((minpoly ℤ u).eval 1)^2 * R.coeff 1 =
      ((s.sum-1).factorial:ℤ) * ((minpoly ℤ u).eval 1 * normalizedJet s 1 +
        s.sum * jetCoeff (minpoly ℤ u) 1) := by
  have hd := h.degree_bounds
  have hz := shifted_zero (by omega : 0 < s.sum)
  have hi := normJet_eq s 1
  have ht : ((minpoly ℤ u).comp (X+1)).coeff 0=(minpoly ℤ u).eval 1 := jet_zero _
  rw [hr,coeff_mul_zero_idx,ht] at hz
  rw [hr,drop_coeff_mul,ht] at hi
  have hf : (s.sum:ℤ) * ((s.sum-1).factorial:ℤ) = s.sum.factorial := by
    exact_mod_cast (show s.sum * (s.sum-1).factorial = s.sum.factorial by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ s.sum),Nat.factorial_succ]
      rw [Nat.sub_add_cancel (by omega)])
  unfold jetCoeff
  linear_combination -((minpoly ℤ u).eval 1) * hi -
    (((minpoly ℤ u).comp (X+1)).coeff 1) * hz -
    (((minpoly ℤ u).comp (X+1)).coeff 1) * hf

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {W : ℕ}

lemma MatchAt.jet_linear (h : MatchAt s t u)
    (hw : JetWeight s.sum ((minpoly ℤ u).natDegree+1) W) :
    (s.sum:ℤ)*((minpoly ℤ u).eval 1)^2 ∣
      ((minpoly ℤ u).eval 1 * normalizedJet s 1 +
        s.sum * jetCoeff (minpoly ℤ u) 1) * W := by
  have hd := h.degree_bounds
  obtain ⟨R,hr⟩ := h.shifted_dvd_mp
  have hx := h.quotient_eq hr
  have hf : (s.sum:ℤ) * ((s.sum-1).factorial:ℤ) = s.sum.factorial := by
    exact_mod_cast (show s.sum * (s.sum-1).factorial = s.sum.factorial by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ s.sum),Nat.factorial_succ]
      rw [Nat.sub_add_cancel (by omega)])
  obtain ⟨y,hy⟩ := h.quotient_dvd hr hw
  refine ⟨y,?_⟩
  apply mul_left_cancel₀ (by positivity : ((s.sum-1).factorial:ℤ) ≠ 0)
  rw [← mul_assoc,← hx,mul_assoc,hy,← hf]
  ring

lemma MatchAt.cost_global (h : MatchAt s t u)
    (hw : JetWeight s.sum ((minpoly ℤ u).natDegree+1) W) :
    (s.sum:ℤ)*(minpoly ℤ u).eval 1 ∣ ((cost s:ℤ)-cost t)*W := by
  have hd := h.degree_bounds
  have he := h.jet_linear hw
  have ht := h.flip.jet_linear (by rwa [← h.hd] :
    JetWeight t.sum ((minpoly ℤ u).natDegree+1) W)
  rw [← h.hd] at ht
  have hv := dvd_sub he ht
  rw [jet_cost s (by omega),jet_cost t (by rw [← h.hd];omega),dropSlope,dropSlope,← h.hd] at hv
  obtain ⟨y,hy⟩ := hv
  refine ⟨y,?_⟩
  apply mul_left_cancel₀ h.eval_one_ne
  linear_combination hy

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def adjJet (P : ℤ[X]) : ℕ → ℤ[X]
  | 0 => 1
  | j+1 => C (P.coeff 0 ^ (j+1)) + (C (P.coeff 0)-P)*adjJet P j

lemma adjJet_mul (P : ℤ[X]) (j : ℕ) :
    P*adjJet P j = C (P.coeff 0 ^ (j+1)) - (C (P.coeff 0)-P)^(j+1) := by
  induction j with
  | zero => simp [adjJet]
  | succ j ih =>
    rw [adjJet, mul_add, mul_left_comm P,ih,pow_succ (C (P.coeff 0)-P) (j+1),
      pow_succ (P.coeff 0) (j+1),map_mul]
    ring

lemma adjJet_zero (P : ℤ[X]) (j : ℕ) : (adjJet P j).coeff 0 = P.coeff 0 ^ j := by
  cases j with
  | zero => simp [adjJet]
  | succ j => rw [adjJet,coeff_add,coeff_mul_zero_idx,coeff_sub,coeff_C_zero,coeff_C_zero];ring

lemma adjJet_coeff (P R : ℤ[X]) (j : ℕ) :
    (P*R*adjJet P j).coeff j = P.coeff 0 ^ (j+1)*R.coeff j := by
  have hh : X ∣ C (P.coeff 0)-P := by rw [X_dvd_iff];simp
  obtain ⟨T,hT⟩ := hh
  rw [mul_right_comm,adjJet_mul,sub_mul,coeff_sub,coeff_C_mul,hT,mul_pow,mul_assoc,
    mul_comm (X^(j+1)),coeff_mul_X_pow',if_neg (by omega),sub_zero]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def adjValue (d : ℕ) (P : ℤ[X]) (j : ℕ) (a : ℕ → ℤ) : ℤ :=
  ∑ z ∈ Finset.HasAntidiagonal.antidiagonal j,
    (a z.1 * ((d-z.1).descFactorial z.2:ℤ)) * (adjJet P j).coeff z.2

lemma adj_factor {d i k j : ℕ} (h : i+k=j) (hj : j ≤ d) :
    ((d-j).factorial:ℤ) * ((d-i).descFactorial k:ℤ) = (d-i).factorial := by
  have hh := Nat.factorial_mul_descFactorial (by omega : k ≤ d-i)
  rw [show d-i-k=d-j by omega] at hh
  exact_mod_cast hh

lemma adjValue_eq (s : Multiset ℕ) (P : ℤ[X]) {j : ℕ} (hj : j ≤ s.sum) :
    ((s.sum-j).factorial:ℤ)*adjValue s.sum P j (normalizedJet s) =
      (shifted s * adjJet P j).coeff j := by
  rw [adjValue,Finset.mul_sum,coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨i,k⟩ hi
  have hh : i+k=j := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
  dsimp only
  rw [← mul_assoc,← mul_assoc,mul_right_comm _ (normalizedJet s i),adj_factor hh hj,normJet_eq]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {j W : ℕ}

lemma MatchAt.adj_dvd (h : MatchAt s t u) (hj : j ≤ s.sum)
    (hw : JetWeight s.sum ((minpoly ℤ u).natDegree+j) W) :
    (s.sum.descFactorial j:ℤ) * ((minpoly ℤ u).eval 1)^(j+1) ∣
      adjValue s.sum ((minpoly ℤ u).comp (X+1)) j (normalizedJet s) * W := by
  obtain ⟨R,hr⟩ := h.shifted_dvd_mp
  obtain ⟨y,hy⟩ := h.quotient_dvd hr hw
  have hf : ((s.sum-j).factorial:ℤ) * (s.sum.descFactorial j:ℤ) = s.sum.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hj
  refine ⟨y,?_⟩
  apply mul_left_cancel₀ (by positivity : ((s.sum-j).factorial:ℤ) ≠ 0)
  have ht : ((minpoly ℤ u).comp (X+1)).coeff 0=(minpoly ℤ u).eval 1 := jet_zero _
  rw [← mul_assoc,adjValue_eq s _ hj,hr,adjJet_coeff,ht,mul_assoc,hy,← hf]
  ring

lemma adj_difference {d : ℕ} (P : ℤ[X]) {a b : ℕ → ℤ}
    (he : ∀ i < j, a i=b i) :
    adjValue d P j a - adjValue d P j b = P.coeff 0 ^ j * (a j-b j) := by
  rw [adjValue,adjValue,← Finset.sum_sub_distrib,Finset.sum_eq_single (j,0)]
  · dsimp only
    rw [adjJet_zero,Nat.descFactorial_zero,Nat.cast_one]
    ring
  · rintro ⟨i,k⟩ hi hn
    have hh : i+k=j := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
    have hx : i < j := by
      by_contra! hl
      exact hn (Prod.ext (by dsimp;omega) (by dsimp;omega))
    dsimp only
    rw [he i hx,sub_self]
  · intro hh
    exact (hh (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp))).elim

lemma MatchAt.adj_first (h : MatchAt s t u) (hj : j ≤ s.sum)
    (hw : JetWeight s.sum ((minpoly ℤ u).natDegree+j) W)
    (he : ∀ i < j, normalizedJet s i = normalizedJet t i) :
    (s.sum.descFactorial j:ℤ) * (minpoly ℤ u).eval 1 ∣
      (normalizedJet s j - normalizedJet t j) * W := by
  have hh := h.adj_dvd hj hw
  have ht := h.flip.adj_dvd (j:=j) (by rwa [← h.hd])
    (by rwa [← h.hd] : JetWeight t.sum ((minpoly ℤ u).natDegree+j) W)
  rw [← h.hd] at ht
  have hd := dvd_sub hh ht
  rw [← sub_mul,adj_difference _ he,show ((minpoly ℤ u).comp (X+1)).coeff 0 =
    (minpoly ℤ u).eval 1 from jet_zero _] at hd
  obtain ⟨y,hy⟩ := hd
  refine ⟨y,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero j h.eval_one_ne)
  rw [← mul_assoc,hy,pow_succ]
  ring

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.dedup_lt (h : MatchAt s t u) : (s+t).dedup.card+1 < s.sum := by
  have hh := dedup_weight (s+t) (by
    intro i hi
    exact (Multiset.mem_add.mp hi).elim (h.hs i) (h.ht i))
  rw [Multiset.sum_add,← h.hd] at hh
  have hl := h.large_weight
  by_contra! hx
  nlinarith

lemma normLadder_top_eq (s : Multiset ℕ) : normLadder s s.sum = 1 := by
  have hh := top_count s
  rw [gen_at_one] at hh
  rw [normLadder,ladder,hh,Int.cast_natCast,div_self (by positivity)]

lemma MatchAt.ladder_break (h : MatchAt s t u) :
    ∃ j, 0 < j ∧ j ≤ (s+t).dedup.card+1 ∧
      normLadder s (s.sum-j) ≠ normLadder t (s.sum-j) ∧
      ∀ i < j, normLadder s (s.sum-i) = normLadder t (s.sum-i) := by
  classical
  have ex : ∃ i, i ≤ (s+t).dedup.card+1 ∧ normLadder s (s.sum-i) ≠ normLadder t (s.sum-i) := by
    by_contra! hk
    have hs := le_max_left s.card t.card
    have ht := le_max_right s.card t.card
    have hn := h.grow_ne_general hs ht
    have hr := monCounts_near h.hd (monCounts_neq hs ht hn)
      (k:=(s+t).dedup.card+1) (fun j hj hi => by
        simpa only [Nat.sub_sub_self hj] using hk (s.sum-j) hi)
    exact (lt_irrefl _) (grow_distinct_bound hs ht hn (grow_short hs ht hn h.hd hr))
  obtain ⟨hb,hn⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,?_,hb,hn,fun i hi => Classical.byContradiction fun he =>
    Nat.find_min ex hi ⟨hi.le.trans hb,he⟩⟩
  by_contra! hz
  apply hn
  rw [Nat.eq_zero_of_le_zero hz,Nat.sub_zero,normLadder_top_eq,h.hd,normLadder_top_eq]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {j k : ℕ}

lemma normLadder_same (he : normLadder s k = normLadder t k) :
    (denominator s:ℤ) * ladder s k = (denominator t:ℤ) * ladder t k := by
  unfold normLadder at he
  have hh := (div_left_inj' (by positivity : (k.factorial:ℚ) ≠ 0)).mp he
  rw [mul_comm,mul_comm (denominator t:ℤ)]
  exact_mod_cast hh

def shiftBasis (d k : ℕ) (A : ℤ) : ℤ[X] :=
  (C A * ((X+1)^2 * (X+1)^k * (-1)^(d-k))) * X^(d-k)

lemma shiftBasis_start (d k : ℕ) (A : ℤ) :
    (shiftBasis d k A).coeff (d-k) = A * (-1)^(d-k) := by
  simp [shiftBasis,coeff_mul_X_pow',coeff_zero_eq_eval_zero]

lemma shiftBasis_sum (s : Multiset ℕ) (hj : j < s.sum) :
    (shifted s).coeff j = -∑ k ∈ Finset.range (s.sum+1),
      (shiftBasis s.sum k ((denominator s:ℤ)*ladder s k)).coeff j := by
  rw [shifted_formula,coeff_sub,finsetSum_coeff,
    show (-X : ℤ[X])^s.sum = (-1)^s.sum * X^s.sum by rw [← mul_pow];simp,
    ← mul_assoc,coeff_mul_X_pow',if_neg (not_le.mpr hj),zero_sub]
  rfl

lemma shiftBasis_diff (hd : s.sum=t.sum) (hj : j < s.sum)
    (he : ∀ i < j, normLadder s (s.sum-i) = normLadder t (s.sum-i)) :
    (shifted s).coeff j - (shifted t).coeff j =
      -((denominator s:ℤ)*ladder s (s.sum-j) - (denominator t:ℤ)*ladder t (s.sum-j)) *
        (-1)^j := by
  rw [shiftBasis_sum s hj,shiftBasis_sum t (hd ▸ hj),← hd,show ∀ x y : ℤ, -x - -y = -(x-y) from fun x y => by ring,
    ← Finset.sum_sub_distrib,Finset.sum_eq_single (s.sum-j)]
  · have hl := Nat.sub_sub_self hj.le
    have hb := shiftBasis_start s.sum (s.sum-j)
    rw [hl] at hb
    rw [hb,hb];ring
  · intro k hk hn
    have hl := Finset.mem_range.mp hk
    by_cases hi : s.sum-k ≤ j
    · have hw := normLadder_same (he (s.sum-k) (by omega))
      rw [Nat.sub_sub_self (by omega : k ≤ s.sum)] at hw
      rw [hw,sub_self]
    · simp only [shiftBasis,coeff_mul_X_pow',if_neg hi,sub_self]
  · simp

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {j : ℕ}

lemma normJet_delta (hd : s.sum=t.sum) (hj : j < s.sum)
    (he : ∀ i < j, normLadder s (s.sum-i) = normLadder t (s.sum-i)) :
    ((normalizedJet s j - normalizedJet t j:ℤ):ℚ) =
      -(normLadder s (s.sum-j) - normLadder t (s.sum-j)) * (-1)^j := by
  have hh := shiftBasis_diff hd hj he
  rw [← normJet_eq,← normJet_eq,← hd,← mul_sub] at hh
  unfold normLadder
  rw [← sub_div,← neg_div,div_mul_eq_mul_div,eq_div_iff (by positivity)]
  rw [mul_comm]
  simpa only [Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_pow,Int.cast_one,
    Int.cast_natCast,mul_comm, mul_left_comm, mul_assoc] using congrArg (Int.cast (R:=ℚ)) hh

lemma MatchAt.adj_break (h : MatchAt s t u) :
    ∃ j, 0 < j ∧ j ≤ (s+t).dedup.card+1 ∧ j < s.sum ∧
      normalizedJet s j ≠ normalizedJet t j ∧
      (∀ i < j, normalizedJet s i = normalizedJet t i) ∧
      (∀ i < j, normLadder s (s.sum-i) = normLadder t (s.sum-i)) ∧
      ∀ W, JetWeight s.sum ((minpoly ℤ u).natDegree+j) W →
        (s.sum.descFactorial j:ℤ) * (minpoly ℤ u).eval 1 ∣
          (normalizedJet s j - normalizedJet t j)*W := by
  obtain ⟨j,hj,hk,hn,he⟩ := h.ladder_break
  have hl := hk.trans_lt h.dedup_lt
  have ht : ∀ i < j, normalizedJet s i = normalizedJet t i := by
    intro i hi
    have hh := normJet_delta h.hd (hi.trans hl) (fun r hr => he r (hr.trans hi))
    rw [he i hi,sub_self,neg_zero,zero_mul] at hh
    exact sub_eq_zero.mp (Int.cast_eq_zero.mp hh)
  refine ⟨j,hj,hk,hl,?_,ht,he,fun W hw => h.adj_first hl.le hw ht⟩
  intro hh
  have hd := normJet_delta h.hd hl he
  rw [hh,sub_self,Int.cast_zero] at hd
  exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hn)) (by simp) hd.symm

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def runTo (a : ℕ) := (Multiset.range a).map Nat.succ
def heights (s : Multiset ℕ) := s.bind runTo

lemma runTo_succ (a : ℕ) : runTo (a+1) = (a+1) ::ₘ runTo a := by
  simp [runTo,Multiset.range_succ]

lemma heights_cons (s : Multiset ℕ) (a : ℕ) :
    heights (a ::ₘ s) = runTo a + heights s := by simp [heights]

lemma heights_card (s : Multiset ℕ) : (heights s).card = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [heights]
  | cons a s ih => rw [heights_cons,Multiset.card_add,ih,Multiset.sum_cons];simp [runTo]

lemma runTo_grow (a j : ℕ) :
    (growProd (runTo a)).eval (j:ℚ) = ((j+1).ascFactorial a:ℕ) := by
  induction a with
  | zero => simp [growProd,runTo]
  | succ a ih =>
    rw [runTo_succ,grow_cons,eval_mul,eval_add,eval_C,eval_X,ih,Nat.ascFactorial_succ]
    push_cast
    ring

lemma heights_mon (s : Multiset ℕ) : monCounts s = growProd (heights s) := by
  apply rat_nat_eq
  intro j
  rw [monCounts_eval]
  induction s using Multiset.induction_on with
  | empty => simp [heights,growProd,denominator,counts,sigPolyVal]
  | cons a s ih =>
    have hh : denominator (a ::ₘ s) = a.factorial * denominator s := by simp [denominator]
    rw [heights_cons,show ∀ v w, growProd (v+w) = growProd v * growProd w from
      fun v w => by simp [growProd],eval_mul,runTo_grow,← ih,counts_cons,hh,
      Nat.ascFactorial_eq_factorial_mul_choose,Nat.add_comm a j]
    push_cast
    ring

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def elemHeight (v : Multiset ℕ) := (growProd v).reverse

lemma elemHeight_cons (v : Multiset ℕ) (a : ℕ) :
    elemHeight (a ::ₘ v) = elemHeight v + C (a:ℚ) * (X * elemHeight v) := by
  have he : (X+C (a:ℚ)).reverse = 1+C (a:ℚ)*X := by
    ext n
    rcases n with _|n
    · simp only [coeff_reverse,revAt_zero,natDegree_X_add_C];simp [coeff_one]
    rcases n with _|n
    · rw [coeff_reverse,natDegree_X_add_C,revAt_le (by decide)]
      simp [coeff_one]
    have hb : (X+C (a:ℚ)).reverse.natDegree < n+2 := by
      apply (reverse_natDegree_le _).trans_lt
      rw [natDegree_X_add_C];omega
    rw [coeff_eq_zero_of_natDegree_lt hb]
    simp [coeff_one]
  rw [elemHeight,grow_cons,reverse_mul_of_domain,he,add_mul,one_mul,mul_assoc]
  rfl

lemma elemHeight_empty : elemHeight 0 = 1 := by
  simp [elemHeight,growProd,reverse]

lemma elemHeight_zero (v : Multiset ℕ) : (elemHeight v).coeff 0 = 1 := by
  induction v using Multiset.induction_on with
  | empty => simp [elemHeight_empty]
  | cons a v ih => simp [elemHeight_cons,ih]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def mconv (P : ℚ[X]) (f : ℕ → ℚ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), P.coeff (n-i) * f i

lemma mconv_X (P : ℚ[X]) (f : ℕ → ℚ) (n : ℕ) :
    mconv (X*P) f (n+1) = mconv P f n := by
  rw [mconv,Finset.sum_range_succ,Nat.sub_self,coeff_X_mul_zero,zero_mul,add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show n+1-i=n-i+1 by have := Finset.mem_range.mp hi;omega,coeff_X_mul]

lemma mconv_linear (a : ℚ) (P : ℚ[X]) (f : ℕ → ℚ) (n : ℕ) :
    mconv (P+C a*(X*P)) f n = mconv P f n + a*mconv (X*P) f n := by
  simp only [mconv,coeff_add,coeff_C_mul,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

lemma mconv_geom (a : ℚ) (P : ℚ[X]) (n : ℕ) :
    mconv (P+C a*(X*P)) (fun k => (-1)^k*a^(k+1)) n = P.coeff n*a := by
  rw [mconv_linear]
  cases n with
  | zero => simp [mconv]
  | succ n =>
    rw [mconv_X,mconv,Finset.sum_range_succ',mconv,Finset.mul_sum,add_right_comm,← Finset.sum_add_distrib]
    rw [Finset.sum_eq_zero (fun i _ => ?_)]
    · simp
    simp only [Nat.add_sub_add_right]
    ring

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {j : ℕ}

lemma elemHeight_at (hd : s.sum=t.sum) (hj : j ≤ s.sum)
    (he : ∀ i < j, normLadder s (s.sum-i) = normLadder t (s.sum-i)) :
    (elemHeight (heights s)).coeff j - (elemHeight (heights t)).coeff j =
      normLadder s (s.sum-j) - normLadder t (s.sum-j) := by
  rw [elemHeight,elemHeight,← heights_mon,← heights_mon,coeff_reverse,coeff_reverse,
    monCounts_degree,monCounts_degree,← hd,revAt_le hj,← coeff_sub,normNewton_diff hd,
    finsetSum_coeff,Finset.sum_eq_single (s.sum-j)]
  · rw [coeff_C_mul]
    have hh := (monic_descPochhammer ℚ (s.sum-j)).coeff_natDegree
    rw [descPochhammer_natDegree] at hh
    rw [hh,mul_one]
  · intro k hk hn
    have hl := Finset.mem_range.mp hk
    rcases lt_or_gt_of_ne hn with hm|hm
    · rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by rw [descPochhammer_natDegree];omega),mul_zero]
    · have hw := he (s.sum-k) (by omega)
      rw [Nat.sub_sub_self (by omega : k ≤ s.sum)] at hw
      rw [hw,sub_self,map_zero,zero_mul,coeff_zero]
  · simp

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def mPower (v : Multiset ℕ) (j : ℕ) : ℚ := (v.map fun a => (a:ℚ)^j).sum
def mLog (v : Multiset ℕ) (n : ℕ) : ℚ := (-1)^n*mPower v (n+1)

lemma mPower_cons (v : Multiset ℕ) (a j : ℕ) :
    mPower (a ::ₘ v) j = (a:ℚ)^j + mPower v j := by simp [mPower]

lemma mconv_log_cons (P : ℚ[X]) (v : Multiset ℕ) (a n : ℕ) :
    mconv P (mLog (a ::ₘ v)) n =
      mconv P (fun k => (-1)^k*(a:ℚ)^(k+1)) n + mconv P (mLog v) n := by
  simp only [mconv,mLog,mPower_cons,mul_add,Finset.sum_add_distrib]

lemma mNewton (v : Multiset ℕ) (n : ℕ) :
    mconv (elemHeight v) (mLog v) n = (derivative (elemHeight v)).coeff n := by
  induction v using Multiset.induction_on generalizing n with
  | empty => simp [elemHeight_empty,mconv,mLog,mPower]
  | cons a v ih =>
    rw [elemHeight_cons,mconv_log_cons,mconv_geom,mconv_linear,ih,map_add,derivative_mul,
      derivative_C,zero_mul,zero_add,derivative_mul,derivative_X,one_mul,coeff_add,coeff_C_mul,coeff_add]
    cases n with
    | zero => simp [mconv];ring
    | succ n => rw [mconv_X,ih,coeff_X_mul];ring

lemma mNewton_coeff (v : Multiset ℕ) (n : ℕ) :
    (elemHeight v).coeff (n+1) * ((n:ℚ)+1) =
      (∑ i ∈ Finset.range n, (elemHeight v).coeff (n-i) * mLog v i) + mLog v n := by
  have hh := mNewton v n
  rw [mconv,Finset.sum_range_succ,Nat.sub_self,elemHeight_zero,one_mul,coeff_derivative] at hh
  simpa using hh.symm

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {v w s t : Multiset ℕ} {n : ℕ}

lemma mNewton_diff (he : ∀ i ≤ n, (elemHeight v).coeff i = (elemHeight w).coeff i) :
    ((elemHeight v).coeff (n+1) - (elemHeight w).coeff (n+1)) * ((n:ℚ)+1) =
    mLog v n - mLog w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [sub_mul,mNewton_coeff,mNewton_coeff]
    have hs : (∑ i ∈ Finset.range n, (elemHeight v).coeff (n-i) * mLog v i) =
        ∑ i ∈ Finset.range n, (elemHeight w).coeff (n-i) * mLog w i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hl := Finset.mem_range.mp hi
      have hh := ih i hl (fun k hk => he k (by omega))
      rw [he (i+1) hl,sub_self,zero_mul] at hh
      rw [he (n-i) (Nat.sub_le _ _),sub_eq_zero.mp hh.symm]
    rw [hs]
    ring

lemma heights_diff (hd : s.sum=t.sum) (hj : n+1 < s.sum)
    (he : ∀ i < n+1, normLadder s (s.sum-i) = normLadder t (s.sum-i)) :
    mPower (heights s) (n+1) - mPower (heights t) (n+1) =
      ((n:ℚ)+1)*((normalizedJet s (n+1) - normalizedJet t (n+1):ℤ):ℚ) := by
  have hm : ∀ i ≤ n, (elemHeight (heights s)).coeff i = (elemHeight (heights t)).coeff i := by
    intro i hi
    apply sub_eq_zero.mp
    rw [elemHeight_at hd (by omega) (fun k hk => he k (by omega)),he i (by omega),sub_self]
  have hh := mNewton_diff hm
  rw [elemHeight_at hd hj.le he,mLog,mLog,← mul_sub] at hh
  apply mul_left_cancel₀ (by simp : (-1:ℚ)^n ≠ 0)
  rw [← hh,normJet_delta hd hj he,pow_succ]
  have hw : (-1:ℚ)^n * (-1:ℚ)^n = 1 := by rw [← mul_pow];simp
  linear_combination ((normLadder t (s.sum-(n+1)) - normLadder s (s.sum-(n+1))) * ((n:ℚ)+1)) * hw

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def triCoeff (j i : ℕ) : ℚ := -((-1:ℚ)^((j+1)-i) * ((j+1).choose i:ℚ))

lemma tri_last (j : ℕ) : triCoeff j j = (j:ℚ)+1 := by
  simp [triCoeff,Nat.choose_succ_self_right]

lemma tri_step (j : ℕ) (x : ℚ) :
    ∑ i ∈ Finset.range (j+1), x^i * triCoeff j i = x^(j+1) - (x-1)^(j+1) := by
  rw [sub_eq_add_neg x 1,add_pow,Finset.sum_range_succ _ (j+1),Nat.sub_self,pow_zero,
    Nat.choose_self,Nat.cast_one,mul_one,mul_one]
  simp only [triCoeff,mul_neg,← mul_assoc,Finset.sum_neg_distrib]
  ring

lemma tri_run (j a : ℕ) :
    ∑ i ∈ Finset.range (j+1), mPower (runTo a) i * triCoeff j i = (a:ℚ)^(j+1) := by
  induction a with
  | zero => simp [mPower,runTo]
  | succ a ih =>
    simp only [runTo_succ,mPower_cons,add_mul,Finset.sum_add_distrib]
    rw [ih,tri_step,Nat.cast_succ,add_sub_cancel_right,sub_add_cancel]

lemma mPower_add (v w : Multiset ℕ) (i : ℕ) :
    mPower (v+w) i = mPower v i + mPower w i := by simp [mPower]

lemma tri_sum (j : ℕ) (s : Multiset ℕ) :
    ∑ i ∈ Finset.range (j+1), mPower (heights s) i * triCoeff j i = mPower s (j+1) := by
  induction s using Multiset.induction_on with
  | empty => simp [heights,mPower]
  | cons a s ih =>
    simp only [heights_cons,mPower_add,add_mul,Finset.sum_add_distrib,tri_run,ih,mPower_cons]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {j : ℕ}

lemma heights_lower (hd : s.sum=t.sum) (hj : j < s.sum)
    (he : ∀ i < j, normLadder s (s.sum-i) = normLadder t (s.sum-i)) (i : ℕ) (hi : i < j) :
    mPower (heights s) i = mPower (heights t) i := by
  cases i with
  | zero => simp [mPower,heights_card,hd]
  | succ i =>
    have hh := heights_diff hd (hi.trans hj) (fun r hr => he r (hr.trans hi))
    rw [normJet_delta hd (hi.trans hj) (fun r hr => he r (hr.trans hi)),he _ hi,sub_self,
      neg_zero,zero_mul,mul_zero] at hh
    exact sub_eq_zero.mp hh

lemma mPower_delta (hd : s.sum=t.sum) (hp : 0 < j) (hj : j < s.sum)
    (he : ∀ i < j, normLadder s (s.sum-i) = normLadder t (s.sum-i)) :
    mPower s (j+1) - mPower t (j+1) =
      (j:ℚ)*((j:ℚ)+1)*((normalizedJet s j - normalizedJet t j:ℤ):ℚ) := by
  rw [← tri_sum,← tri_sum,← Finset.sum_sub_distrib,Finset.sum_range_succ,
    Finset.sum_eq_zero (fun i hi => by
      rw [heights_lower hd hj he i (Finset.mem_range.mp hi),sub_self]),
    zero_add,← sub_mul,tri_last]
  cases j with
  | zero => omega
  | succ j => rw [heights_diff hd hj he,Nat.cast_succ];ring

lemma mPower_same (hd : s.sum=t.sum) (hj : j < s.sum)
    (he : ∀ i < j, normLadder s (s.sum-i) = normLadder t (s.sum-i)) (k : ℕ) (hk : k < j) :
    mPower s (k+1) = mPower t (k+1) := by
  rw [← tri_sum,← tri_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [heights_lower hd hj he i (by have := Finset.mem_range.mp hi;omega)]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {j M : ℕ}

lemma mPower_bound (s : Multiset ℕ) (h : ∀ a ∈ s, a ≤ M) (j : ℕ) :
    0 ≤ mPower s (j+1) ∧ mPower s (j+1) ≤ (s.sum:ℚ)*M^j := by
  induction s using Multiset.induction_on with
  | empty => simp [mPower]
  | cons a s ih =>
    obtain ⟨hp,hl⟩ := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    rw [mPower_cons,Multiset.sum_cons,Nat.cast_add,add_mul,pow_succ']
    exact ⟨by positivity,add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h a (Multiset.mem_cons_self _ _)) _)
        (by positivity)) hl⟩

lemma mPower_size (hd : s.sum=t.sum) (hp : 0 < j) (hj : j < s.sum)
    (he : ∀ i < j, normLadder s (s.sum-i) = normLadder t (s.sum-i))
    (hs : ∀ a ∈ s, a ≤ M) (ht : ∀ a ∈ t, a ≤ M) :
    j*(j+1)*(normalizedJet s j - normalizedJet t j).natAbs ≤ s.sum*M^j := by
  obtain ⟨ha,hb⟩ := mPower_bound s hs j
  obtain ⟨hc,hd'⟩ := mPower_bound t ht j
  rw [← hd] at hd'
  have hh : |mPower s (j+1) - mPower t (j+1)| ≤ (s.sum:ℚ)*M^j :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  rw [mPower_delta hd hp hj he,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ (j:ℚ)*((j:ℚ)+1)),← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at hh
  exact_mod_cast hh

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.moment_break (h : MatchAt s t u) :
    ∃ j, 0 < j ∧ j ≤ (s+t).dedup.card+1 ∧ j < s.sum ∧
      (∀ k < j, mPower s (k+1) = mPower t (k+1)) ∧
      mPower s (j+1) ≠ mPower t (j+1) ∧
      ∀ M, (∀ a ∈ s, a ≤ M) → (∀ a ∈ t, a ≤ M) →
      ∀ W, JetWeight s.sum ((minpoly ℤ u).natDegree+j) W → 0 < W →
      j*(j+1)*(s.sum.descFactorial j * ((minpoly ℤ u).eval 1).natAbs) ≤ s.sum*M^j*W := by
  obtain ⟨j,hp,hk,hj,hn,_,he,hw⟩ := h.adj_break
  refine ⟨j,hp,hk,hj,mPower_same h.hd hj he,?_,?_⟩
  · apply sub_ne_zero.mp
    rw [mPower_delta h.hd hp hj he]
    exact mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hn))
  intro M hs ht W hx hy
  have hh := Int.natAbs_dvd_natAbs.mpr (hw W hx)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at hh
  have hl := Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr (sub_ne_zero.mpr hn)) hy) hh
  apply (Nat.mul_le_mul_left (j*(j+1)) hl).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (mPower_size h.hd hp hj he hs ht)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def Whole (a : ℚ) := ∃ z : ℤ, a=z
def ZCong (p : ℕ) (a b : ℚ) := ∃ z : ℤ, a-b=p*(z:ℚ)

variable {p : ℕ} {a b x y : ℚ}

lemma Whole.mul (ha : Whole a) (hb : Whole b) : Whole (a*b) := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  exact ⟨u*v,by simp⟩

lemma Whole.add (ha : Whole a) (hb : Whole b) : Whole (a+b) := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  exact ⟨u+v,by simp⟩

lemma whole_nat (a : ℕ) : Whole a := ⟨a,by simp⟩

lemma whole_sign (i : ℕ) : Whole ((-1:ℚ)^i) := ⟨(-1)^i,by simp⟩

lemma ZCong.ident (p : ℕ) (a : ℚ) : ZCong p a a := ⟨0,by simp⟩

lemma ZCong.add (h : ZCong p a b) (k : ZCong p x y) : ZCong p (a+x) (b+y) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  exact ⟨u+v,by rw [Int.cast_add];linear_combination hu+hv⟩

lemma ZCong.sub (h : ZCong p a b) (k : ZCong p x y) : ZCong p (a-x) (b-y) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  exact ⟨u-v,by rw [Int.cast_sub];linear_combination hu-hv⟩

lemma ZCong.mul_right (h : ZCong p a b) (k : Whole x) : ZCong p (a*x) (b*x) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨u*v,by rw [Int.cast_mul];linear_combination v*hu⟩

lemma ZCong.mul_left (h : ZCong p a b) (k : Whole x) : ZCong p (x*a) (x*b) := by
  rw [mul_comm,mul_comm x b]
  exact h.mul_right k

lemma ZCong.trans (h : ZCong p a b) (k : ZCong p b x) : ZCong p a x := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  exact ⟨u+v,by rw [Int.cast_add];linear_combination hu+hv⟩

lemma ZCong.sum {f g : ℕ → ℚ} {S : Finset ℕ} (h : ∀ i ∈ S, ZCong p (f i) (g i)) :
    ZCong p (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ZCong.ident _ _
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h _ (Finset.mem_insert_of_mem hi))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {p k j : ℕ}

lemma ZCong.int_iff {a b : ℤ} : ZCong p a b ↔ (p:ℤ) ∣ a-b := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,by exact_mod_cast hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,by exact_mod_cast hz⟩

lemma normLadder_z :
    ZCong p (normLadder s k) (normLadder t k) ↔
      (k.factorial:ℤ)*p ∣ (denominator s:ℤ)*ladder s k - (denominator t:ℤ)*ladder t k := by
  rw [ZCong,normLadder,normLadder,← sub_div,mul_comm (ladder s k),mul_comm (ladder t k)]
  constructor
  · rintro ⟨z,hz⟩
    rw [div_eq_iff (by positivity),mul_comm _ (k.factorial:ℚ),← mul_assoc] at hz
    exact ⟨z,by exact_mod_cast hz⟩
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    rw [div_eq_iff (by positivity),mul_comm _ (k.factorial:ℚ),← mul_assoc]
    exact_mod_cast hz

lemma shiftBasis_z {A B D : ℤ} {d : ℕ} (hh : D ∣ A-B) :
    D ∣ (shiftBasis d k A).coeff j - (shiftBasis d k B).coeff j := by
  simp only [shiftBasis,coeff_mul_X_pow']
  split
  · rw [coeff_C_mul,coeff_C_mul,← sub_mul]
    exact dvd_mul_of_dvd_left hh _
  · simp

lemma shiftBasis_z_end {A B D : ℤ} {d : ℕ}
    (hh : D ∣ (shiftBasis d k A).coeff (d-k) - (shiftBasis d k B).coeff (d-k)) : D ∣ A-B := by
  rw [shiftBasis_start,shiftBasis_start,← sub_mul] at hh
  exact ((isUnit_one.neg : IsUnit (-1:ℤ)).pow (d-k)).dvd_mul_right.mp hh

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {p k j : ℕ}

lemma normLadder_of_jet (hd : s.sum=t.sum) (hj : j < s.sum)
    (he : ∀ i ≤ j, (p:ℤ) ∣ normalizedJet s i - normalizedJet t i) :
    ZCong p (normLadder s (s.sum-j)) (normLadder t (s.sum-j)) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hh := mul_dvd_mul_left ((s.sum-j).factorial:ℤ) (he j le_rfl)
    rw [mul_sub,normJet_eq,hd,normJet_eq,← hd,shiftBasis_sum s hj,shiftBasis_sum t (hd ▸ hj),← hd,
      show ∀ x y : ℤ, -x - -y = -(x-y) from fun x y => by ring,dvd_neg,← Finset.sum_sub_distrib] at hh
    let S := Finset.range (s.sum+1)
    have hm : s.sum-j ∈ S := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase S _ hm] at hh
    rw [normLadder_z]
    apply shiftBasis_z_end (d:=s.sum)
    rw [Nat.sub_sub_self hj.le]
    refine (dvd_add_left ?_).mp hh
    apply Finset.dvd_sum
    intro k hk
    obtain ⟨hn,hk⟩ := Finset.mem_erase.mp hk
    have hl := Finset.mem_range.mp hk
    by_cases hi : s.sum-k ≤ j
    · have hu : s.sum-k < j := by omega
      have hw := ih (s.sum-k) hu (by omega) (fun i hi => he i (by omega))
      rw [Nat.sub_sub_self (by omega : k ≤ s.sum),normLadder_z] at hw
      apply shiftBasis_z
      apply dvd_trans _ hw
      apply mul_dvd_mul_right
      exact_mod_cast Nat.factorial_dvd_factorial (by omega : s.sum-j ≤ k)
    · simp only [shiftBasis,coeff_mul_X_pow',if_neg hi,sub_self,dvd_zero]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma whole_desc (k i : ℕ) : Whole ((descPochhammer ℚ k).coeff i) := by
  refine ⟨(descPochhammer ℤ k).coeff i,?_⟩
  rw [← descPochhammer_map (Int.castRingHom ℚ),coeff_map]
  rfl

lemma whole_mPower (v : Multiset ℕ) (i : ℕ) : Whole (mPower v i) := by
  induction v using Multiset.induction_on with
  | empty => exact ⟨0,by simp [mPower]⟩
  | cons a s ih => rw [mPower_cons];exact Whole.add ⟨(a:ℤ)^i,by simp⟩ ih

lemma whole_mLog (v : Multiset ℕ) (i : ℕ) : Whole (mLog v i) :=
  (whole_sign _).mul (whole_mPower _ _)

lemma whole_elemHeight (v : Multiset ℕ) (i : ℕ) : Whole ((elemHeight v).coeff i) := by
  induction v using Multiset.induction_on generalizing i with
  | empty =>
    rw [elemHeight_empty,coeff_one];split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  | cons a s ih =>
    rw [elemHeight_cons,coeff_add,coeff_C_mul]
    apply (ih i).add
    apply (whole_nat _).mul
    cases i with
    | zero => exact ⟨0,by simp⟩
    | succ i => rw [coeff_X_mul];exact ih i

lemma whole_tri (j i : ℕ) : Whole (triCoeff j i) :=
  ⟨-((-1:ℤ)^((j+1)-i) * ((j+1).choose i:ℤ)),by simp [triCoeff]⟩

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t v w : Multiset ℕ} {p j n : ℕ}

lemma elemHeight_z (hd : s.sum=t.sum) (hj : j < s.sum)
    (he : ∀ i ≤ j, (p:ℤ) ∣ normalizedJet s i - normalizedJet t i) :
    ZCong p ((elemHeight (heights s)).coeff j) ((elemHeight (heights t)).coeff j) := by
  rw [elemHeight,elemHeight,← heights_mon,← heights_mon,coeff_reverse,coeff_reverse,
    monCounts_degree,monCounts_degree,← hd,revAt_le hj.le,normNewton,normNewton,← hd,
    finsetSum_coeff,finsetSum_coeff]
  apply ZCong.sum
  intro k hk
  rw [coeff_C_mul,coeff_C_mul]
  rcases lt_or_ge k (s.sum-j) with hl|hl
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [descPochhammer_natDegree];exact hl),mul_zero,mul_zero]
    exact ZCong.ident _ _
  have h₁ := Finset.mem_range.mp hk
  have hh := normLadder_of_jet hd (by omega : s.sum-k < s.sum)
    (fun i hi => he i (by omega))
  rw [Nat.sub_sub_self (by omega : k ≤ s.sum)] at hh
  exact hh.mul_right (whole_desc _ _)

lemma mNewton_z (he : ∀ i ≤ n+1, ZCong p ((elemHeight v).coeff i) ((elemHeight w).coeff i)) :
    ZCong p (mLog v n) (mLog w n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hh := (he (n+1) le_rfl).mul_right (show Whole ((n:ℚ)+1) from ⟨(n:ℤ)+1,by simp⟩)
    rw [mNewton_coeff,mNewton_coeff] at hh
    have hs : ZCong p (∑ i ∈ Finset.range n, (elemHeight v).coeff (n-i) * mLog v i)
        (∑ i ∈ Finset.range n, (elemHeight w).coeff (n-i) * mLog w i) := by
      apply ZCong.sum
      intro i hi
      have hl := Finset.mem_range.mp hi
      exact ((he (n-i) (by omega)).mul_right (whole_mLog v i)).trans
        ((ih i hl (fun r hr => he r (by omega))).mul_left (whole_elemHeight _ _))
    simpa only [add_sub_cancel_left] using hh.sub hs

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {p j : ℕ}

lemma mPower_z (hd : s.sum=t.sum) (hj : j < s.sum)
    (he : ∀ i ≤ j, (p:ℤ) ∣ normalizedJet s i - normalizedJet t i) :
    ZCong p (mPower s (j+1)) (mPower t (j+1)) := by
  rw [← tri_sum,← tri_sum]
  apply ZCong.sum
  intro i hi
  have hh := Finset.mem_range.mp hi
  apply ZCong.mul_right _ (whole_tri _ _)
  cases i with
  | zero => simpa [mPower,heights_card,hd] using ZCong.ident p (t.sum:ℚ)
  | succ i =>
    have hm := mNewton_z (p:=p) (n:=i) (v:=heights s) (w:=heights t) (fun k hk =>
      elemHeight_z hd (by omega) (fun r hr => he r (by omega)))
    have hl := hm.mul_left (whole_sign i)
    simpa only [mLog,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow] using hl

def momentZ (s : Multiset ℕ) (i : ℕ) := (s.map fun a => (a:ℤ)^i).sum

lemma mPower_eq_z (s : Multiset ℕ) (i : ℕ) : mPower s i = (momentZ s i:ℚ) := by
  induction s using Multiset.induction_on with
  | empty => simp [mPower,momentZ]
  | cons a s ih => rw [mPower_cons,ih];simp [momentZ]

lemma momentZ_congr (hd : s.sum=t.sum) (hj : j < s.sum)
    (he : ∀ i ≤ j, (p:ℤ) ∣ normalizedJet s i - normalizedJet t i) :
    (p:ℤ) ∣ momentZ s (j+1) - momentZ t (j+1) := by
  have hh := mPower_z hd hj he
  rwa [mPower_eq_z,mPower_eq_z,ZCong.int_iff] at hh

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s : Multiset ℕ} {p d i j : ℕ}

lemma normJet_start (hs : 0 < s.sum) : normalizedJet s 0 = -1 := by
  apply mul_left_cancel₀ (by positivity : ((s.sum-0).factorial:ℤ) ≠ 0)
  rw [normJet_eq,shifted_zero hs,Nat.sub_zero,mul_neg_one]

lemma normJet_single (hd : 0 < d) (hi : 0 < i) : (d:ℤ) ∣ normalizedJet {d} i := by
  have hh := normJet_eq {d} i
  rw [shifted,coeff_C_mul,show denominator {d}=d.factorial by simp [denominator],
    Multiset.sum_singleton] at hh
  have ht : (d-i).factorial ∣ (d-1).factorial := Nat.factorial_dvd_factorial (by omega)
  have hf : d.factorial = d * (d-1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hd,Nat.factorial_succ,Nat.sub_add_cancel hd]
  have hc : ((d-i).factorial:ℤ)*d ∣ (d.factorial:ℤ) := by
    rw [mul_comm,hf,Nat.cast_mul]
    exact mul_dvd_mul_left _ (by exact_mod_cast ht)
  apply (mul_dvd_mul_iff_left (by positivity : ((d-i).factorial:ℤ) ≠ 0)).mp
  rw [hh]
  exact dvd_mul_of_dvd_left hc _

lemma momentZ_vanish (hd : p ∣ s.sum) (hj : j < s.sum)
    (he : ∀ i ≤ j, 0 < i → (p:ℤ) ∣ normalizedJet s i) :
    (p:ℤ) ∣ momentZ s (j+1) := by
  have hp : 0 < s.sum := by omega
  have hw : (p:ℤ) ∣ s.sum := by exact_mod_cast hd
  have ht : 0 < ({s.sum}:Multiset ℕ).sum := by simpa
  have hf := momentZ_congr (t:={s.sum}) (p:=p) (by simp) hj (fun i hi => by
    by_cases hz : i=0
    · rw [hz,normJet_start hp,normJet_start ht,sub_self];exact dvd_zero _
    · exact dvd_sub (he i hi (by omega)) (hw.trans (normJet_single hp (by omega))))
  apply (dvd_sub_left ?_).mp hf
  simpa [momentZ] using dvd_pow hw (Nat.succ_ne_zero j)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {p j : ℕ} [Fact p.Prime] {u : ℝ}

lemma MatchAt.momentZ_drop (h : MatchAt s t u) (hp : s.sum < p^2) (hd : p ∣ s.sum)
    (hg : (minpoly ℤ u).natDegree + j ≤ p)
    (he : ∀ i ≤ j, (p:ℤ) ∣ jetCoeff (minpoly ℤ u) i) :
    (p:ℤ) ∣ momentZ s (j+1) := by
  have hh := h.degree_bounds
  have hl := Nat.le_of_dvd (by omega : 0 < s.sum) hd
  apply momentZ_vanish hd (by omega)
  intro i hi hz
  apply drop_cancel (j:=i) hp (by rw [Nat.mod_eq_zero_of_dvd hd];exact hz) hl
  rw [normJet_eq]
  exact h.drop_individual (by omega) (fun r hr => he r (by omega))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {p j : ℕ}

lemma shifted_residue (hd : s.sum=t.sum) (hj : j < s.sum)
    (he : ∀ i < j, (p:ℤ) ∣ normalizedJet s i - normalizedJet t i) :
    ((s.sum-j).factorial:ℤ)*p ∣
      (shifted s).coeff j - (shifted t).coeff j +
        ((denominator s:ℤ)*ladder s (s.sum-j)-(denominator t:ℤ)*ladder t (s.sum-j))*(-1)^j := by
  rw [shiftBasis_sum s hj,shiftBasis_sum t (hd ▸ hj),← hd,
    show ∀ x y : ℤ, -x - -y = -(x-y) from fun x y => by ring,← Finset.sum_sub_distrib]
  let S := Finset.range (s.sum+1)
  have hm : s.sum-j ∈ S := Finset.mem_range.mpr (by omega)
  have hb := shiftBasis_start s.sum (s.sum-j)
  rw [Nat.sub_sub_self hj.le] at hb
  rw [← Finset.add_sum_erase S _ hm,hb,hb,← sub_mul,neg_add_rev,add_assoc,neg_add_cancel,add_zero,dvd_neg]
  apply Finset.dvd_sum
  intro k hk
  obtain ⟨hn,hk⟩ := Finset.mem_erase.mp hk
  have hl := Finset.mem_range.mp hk
  by_cases hi : s.sum-k ≤ j
  · have hu : s.sum-k < j := by omega
    have hw := normLadder_of_jet hd (by omega : s.sum-k < s.sum)
      (fun i hi => he i (by omega))
    rw [Nat.sub_sub_self (by omega : k ≤ s.sum),normLadder_z] at hw
    apply shiftBasis_z
    apply dvd_trans _ hw
    apply mul_dvd_mul_right
    exact_mod_cast Nat.factorial_dvd_factorial (by omega : s.sum-j ≤ k)
  · simp only [shiftBasis,coeff_mul_X_pow',if_neg hi,sub_self,dvd_zero]

lemma normLadder_clear (s : Multiset ℕ) (k : ℕ) :
    (k.factorial:ℚ)*normLadder s k = (((denominator s:ℤ)*ladder s k:ℤ):ℚ) := by
  rw [normLadder,mul_comm (ladder s k),mul_div_cancel₀ _ (by positivity)]

lemma jet_residue (hd : s.sum=t.sum) (hj : j < s.sum)
    (he : ∀ i < j, (p:ℤ) ∣ normalizedJet s i - normalizedJet t i) :
    ZCong p ((normalizedJet s j - normalizedJet t j:ℤ):ℚ)
      (-(normLadder s (s.sum-j)-normLadder t (s.sum-j))*(-1)^j) := by
  obtain ⟨z,hz⟩ := shifted_residue hd hj he
  rw [← normJet_eq,← normJet_eq,← hd,← mul_sub] at hz
  refine ⟨z,?_⟩
  apply mul_left_cancel₀ (by positivity : ((s.sum-j).factorial:ℚ) ≠ 0)
  rw [neg_mul,sub_neg_eq_add,mul_add,← mul_assoc _ (_-_ : ℚ),mul_sub,normLadder_clear,normLadder_clear,
    ← mul_assoc]
  exact_mod_cast hz

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t v w : Multiset ℕ} {p j n : ℕ}

lemma ZCong.symm {a b : ℚ} (h : ZCong p a b) : ZCong p b a := by
  obtain ⟨z,hz⟩ := h
  exact ⟨-z,by rw [Int.cast_neg];linear_combination -hz⟩

lemma elem_residue (hd : s.sum=t.sum) (hj : j < s.sum)
    (he : ∀ i < j, (p:ℤ) ∣ normalizedJet s i - normalizedJet t i) :
    ZCong p ((elemHeight (heights s)).coeff j - (elemHeight (heights t)).coeff j)
      (normLadder s (s.sum-j)-normLadder t (s.sum-j)) := by
  rw [elemHeight,elemHeight,← heights_mon,← heights_mon,coeff_reverse,coeff_reverse,
    monCounts_degree,monCounts_degree,← hd,revAt_le hj.le,← coeff_sub,normNewton_diff hd,
    finsetSum_coeff,← Finset.add_sum_erase _ _ (show s.sum-j ∈ Finset.range (s.sum+1)
      from Finset.mem_range.mpr (by omega)),coeff_C_mul]
  have hh := (monic_descPochhammer ℚ (s.sum-j)).coeff_natDegree
  rw [descPochhammer_natDegree] at hh
  rw [hh,mul_one]
  suffices hx : ZCong p (∑ k ∈ (Finset.range (s.sum+1)).erase (s.sum-j),
      (C (normLadder s k - normLadder t k)*descPochhammer ℚ k).coeff (s.sum-j)) 0 by
    simpa using (ZCong.ident p (normLadder s (s.sum-j)-normLadder t (s.sum-j))).add hx
  rw [← Finset.sum_const_zero (s:=(Finset.range (s.sum+1)).erase (s.sum-j))]
  apply ZCong.sum
  intro k hk
  obtain ⟨hn,hk⟩ := Finset.mem_erase.mp hk
  have hl := Finset.mem_range.mp hk
  rw [coeff_C_mul]
  rcases lt_or_gt_of_ne hn with hm|hm
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [descPochhammer_natDegree];omega),mul_zero]
    exact ZCong.ident _ _
  have hw := normLadder_of_jet hd (by omega : s.sum-k < s.sum) (fun i hi => he i (by omega))
  rw [Nat.sub_sub_self (by omega : k ≤ s.sum)] at hw
  obtain ⟨z,hz⟩ := hw.mul_right (whole_desc k (s.sum-j))
  exact ⟨z,by rw [sub_zero,sub_mul,hz]⟩

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t v w : Multiset ℕ} {p n : ℕ}

lemma mNewton_residue (he : ∀ i ≤ n, ZCong p ((elemHeight v).coeff i) ((elemHeight w).coeff i)) :
    ZCong p (mLog v n - mLog w n)
      (((elemHeight v).coeff (n+1)-(elemHeight w).coeff (n+1))*((n:ℚ)+1)) := by
  rw [sub_mul,mNewton_coeff,mNewton_coeff]
  have hs : ZCong p (∑ i ∈ Finset.range n, (elemHeight v).coeff (n-i) * mLog v i)
      (∑ i ∈ Finset.range n, (elemHeight w).coeff (n-i) * mLog w i) := by
    apply ZCong.sum
    intro i hi
    have hl := Finset.mem_range.mp hi
    exact ((he (n-i) (by omega)).mul_right (whole_mLog v i)).trans
      ((mNewton_z (n:=i) (fun r hr => he r (by omega))).mul_left (whole_elemHeight _ _))
  obtain ⟨z,hz⟩ := hs
  exact ⟨-z,by rw [Int.cast_neg];linear_combination -hz⟩

lemma heights_residue (hd : s.sum=t.sum) (hj : n+1 < s.sum)
    (he : ∀ i < n+1, (p:ℤ) ∣ normalizedJet s i - normalizedJet t i) :
    ZCong p (mPower (heights s) (n+1) - mPower (heights t) (n+1))
      (((n:ℚ)+1)*((normalizedJet s (n+1) - normalizedJet t (n+1):ℤ):ℚ)) := by
  have hm := mNewton_residue (n:=n) (v:=heights s) (w:=heights t) (p:=p) (fun i hi =>
    elemHeight_z hd (by omega) (fun r hr => he r (by omega)))
  have ht := hm.trans ((elem_residue hd hj he).mul_right
    (show Whole ((n:ℚ)+1) from ⟨(n:ℤ)+1,by simp⟩))
  have hw : (-1:ℚ)^n * (-1:ℚ)^n = 1 := by rw [← mul_pow];simp
  have hh := ht.mul_left (whole_sign n)
  rw [mLog,mLog,← mul_sub,← mul_assoc,hw,one_mul] at hh
  apply hh.trans
  have hf := (jet_residue hd hj he).symm.mul_left
    (show Whole ((n:ℚ)+1) from ⟨(n:ℤ)+1,by simp⟩)
  rw [pow_succ] at hf
  convert hf using 1
  ring

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {p j : ℕ}

lemma mPower_residue (hd : s.sum=t.sum) (hp : 0 < j) (hj : j < s.sum)
    (he : ∀ i < j, (p:ℤ) ∣ normalizedJet s i - normalizedJet t i) :
    ZCong p (mPower s (j+1) - mPower t (j+1))
      ((j:ℚ)*((j:ℚ)+1)*((normalizedJet s j - normalizedJet t j:ℤ):ℚ)) := by
  rw [← tri_sum,← tri_sum,Finset.sum_range_succ,Finset.sum_range_succ,tri_last]
  have hs : ZCong p (∑ i ∈ Finset.range j, mPower (heights s) i * triCoeff j i)
      (∑ i ∈ Finset.range j, mPower (heights t) i * triCoeff j i) := by
    apply ZCong.sum
    intro i hi
    have hh := Finset.mem_range.mp hi
    apply ZCong.mul_right _ (whole_tri _ _)
    cases i with
    | zero => simpa [mPower,heights_card,hd] using ZCong.ident p (t.sum:ℚ)
    | succ i =>
      have hm := mNewton_z (p:=p) (n:=i) (v:=heights s) (w:=heights t) (fun k hk =>
        elemHeight_z hd (by omega) (fun r hr => he r (by omega)))
      have hl := hm.mul_left (whole_sign i)
      simpa only [mLog,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow] using hl
  have ht : ZCong p (mPower (heights s) j - mPower (heights t) j)
      ((j:ℚ)*((normalizedJet s j - normalizedJet t j:ℤ):ℚ)) := by
    cases j with
    | zero => omega
    | succ j => rw [Nat.cast_succ];exact heights_residue hd hj he
  obtain ⟨z,hz⟩ := hs
  obtain ⟨w,hw⟩ := ht
  refine ⟨z+((j:ℤ)+1)*w,?_⟩
  push_cast at *
  linear_combination hz + ((j:ℚ)+1)*hw

lemma momentZ_residue (hd : s.sum=t.sum) (hp : 0 < j) (hj : j < s.sum)
    (he : ∀ i < j, (p:ℤ) ∣ normalizedJet s i - normalizedJet t i) :
    (p:ℤ) ∣ (momentZ s (j+1) - momentZ t (j+1)) -
      (j:ℤ)*(j+1)*(normalizedJet s j - normalizedJet t j) := by
  have hh := mPower_residue hd hp hj he
  rw [mPower_eq_z,mPower_eq_z,← Int.cast_sub] at hh
  apply ZCong.int_iff.mp
  simpa only [Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_natCast] using hh

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s : Multiset ℕ} {p j : ℕ}

lemma momentZ_single_residue (hd : p ∣ s.sum) (hp : 0 < j) (hj : j < s.sum)
    (he : ∀ i < j, 0 < i → (p:ℤ) ∣ normalizedJet s i) :
    (p:ℤ) ∣ momentZ s (j+1) - (j:ℤ)*(j+1)*normalizedJet s j := by
  have h₀ : 0 < s.sum := by omega
  have hw : (p:ℤ) ∣ s.sum := by exact_mod_cast hd
  have ht : 0 < ({s.sum}:Multiset ℕ).sum := by simpa
  have hf := momentZ_residue (t:={s.sum}) (p:=p) (by simp) hp hj (fun i hi => by
    by_cases hz : i=0
    · rw [hz,normJet_start h₀,normJet_start ht,sub_self];exact dvd_zero _
    · exact dvd_sub (he i hi (by omega)) (hw.trans (normJet_single h₀ (by omega))))
  have hm : (p:ℤ) ∣ momentZ {s.sum} (j+1) := by
    simpa [momentZ] using dvd_pow hw (Nat.succ_ne_zero j)
  have hl := dvd_sub (dvd_add hf hm) (dvd_mul_of_dvd_right
    (hw.trans (normJet_single h₀ hp)) ((j:ℤ)*(j+1)))
  rw [show ∀ a b c x y : ℤ, a-b-c*(x-y)+b-c*y=a-c*x from fun a b c x y => by ring] at hl
  exact hl

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {p j d : ℕ} [Fact p.Prime] {u : ℝ}

lemma MatchAt.jet_residual_factor (h : MatchAt s t u) {R : ℤ[X]}
    (hr : shifted s = (minpoly ℤ u).comp (X+1)*R)
    (hw : (minpoly ℤ u).natDegree+j ≤ p+s.sum%p)
    (hb : ∀ i < j, (p:ℤ) ∣ jetCoeff (minpoly ℤ u) i) :
    (p:ℤ)^(s.sum/p) ∣ (shifted s).coeff j - jetCoeff (minpoly ℤ u) j * R.coeff 0 := by
  by_cases hz : s.sum/p = 0
  · rw [hz,pow_zero];exact one_dvd _
  have hg := jet_top (minpoly.monic h.integral)
  have hm : (j,0) ∈ Finset.HasAntidiagonal.antidiagonal j :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)
  rw [hr,coeff_mul,← Finset.add_sum_erase _ _ hm]
  simp only [jetCoeff,add_sub_cancel_left]
  apply Finset.dvd_sum
  rintro ⟨i,k⟩ hik
  obtain ⟨hn,hi⟩ := Finset.mem_erase.mp hik
  have hh : i+k=j := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
  have hl : i < j := by
    by_contra! he
    exact hn (Prod.ext (by dsimp;omega) (by dsimp;omega))
  have hv := shifted_tail_div hr hg (by omega : (minpoly ℤ u).natDegree+k ≤ p+s.sum%p)
  rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hz : 1 ≤ s.sum/p),pow_succ']
  exact mul_dvd_mul (hb i hl) hv

lemma drop_cancel_extra {x : ℤ} (hp : d < p^2) (hj : d%p < j) (hl : p ≤ d)
    (hd : (p:ℤ)^(d/p+1) ∣ ((d-j).factorial:ℤ)*x) : (p:ℤ)^2 ∣ x := by
  by_cases he : x=0
  · rw [he];exact dvd_zero _
  have hx := (ord_power (mul_ne_zero (by positivity : ((d-j).factorial:ℤ) ≠ 0) he)).mp hd
  rw [padicValInt.mul (by positivity) he] at hx
  have hh : padicValInt p ((d-j).factorial:ℤ)=(d-j)/p := by
    simpa [padicValInt] using val_neg_factorial (p:=p) (show d-j<p^2 by omega)
  have hv : (d-j)/p < d/p := by
    rw [Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos,mul_comm]
    have hh' := Nat.mod_add_div d p
    have hu := Nat.mod_lt d (Fact.out : p.Prime).pos
    omega
  rw [ord_power he]
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {p j : ℕ} [Fact p.Prime] {u : ℝ}

lemma MatchAt.jet_residual_sq (h : MatchAt s t u)
    (hp : s.sum < p^2) (hl : p ≤ s.sum) (hj : s.sum%p < j)
    (hw : (minpoly ℤ u).natDegree+j ≤ p+s.sum%p)
    (hb : ∀ i < j, (p:ℤ) ∣ jetCoeff (minpoly ℤ u) i) :
    (p:ℤ)^2 ∣ (minpoly ℤ u).eval 1 * normalizedJet s j +
      jetCoeff (minpoly ℤ u) j * (s.sum.descFactorial j:ℤ) := by
  obtain ⟨R,hr⟩ := h.shifted_dvd_mp
  have hh := h.jet_residual_factor hr hw hb
  have hz := hb 0 (by omega)
  rw [jet_zero] at hz
  have hd := h.degree_bounds
  have he := shifted_zero (by omega : 0 < s.sum)
  rw [hr,coeff_mul_zero_idx,show ((minpoly ℤ u).comp (X+1)).coeff 0 =
    (minpoly ℤ u).eval 1 from jet_zero _] at he
  have hf : ((s.sum-j).factorial:ℤ) * (s.sum.descFactorial j:ℤ) = s.sum.factorial := by
    have hv := Nat.mod_add_div s.sum p
    have ht : p ≤ p*(s.sum/p) := by
      simpa using Nat.mul_le_mul_left p (Nat.div_pos hl (Fact.out : p.Prime).pos)
    exact_mod_cast Nat.factorial_mul_descFactorial (by omega : j ≤ s.sum)
  apply drop_cancel_extra (j:=j) hp hj hl
  rw [pow_succ']
  obtain ⟨y,hy⟩ := mul_dvd_mul hz hh
  refine ⟨y,?_⟩
  rw [← hy,← normJet_eq]
  linear_combination (jetCoeff (minpoly ℤ u) j) * he + (jetCoeff (minpoly ℤ u) j) * hf

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {p j : ℕ} [Fact p.Prime] {u : ℝ}

lemma combine_jet_residue {p Z A c M B : ℤ}
    (hz : p ∣ Z) (hh : p ∣ M-c*A) (ht : p^2 ∣ Z*A+B) :
    p^2 ∣ Z*M+c*B := by
  obtain ⟨x,hx⟩ := mul_dvd_mul hz hh
  obtain ⟨y,hy⟩ := ht
  refine ⟨x+c*y,?_⟩
  linear_combination hx+c*hy

lemma MatchAt.momentZ_sq (h : MatchAt s t u)
    (hp : s.sum < p^2) (hd : p ∣ s.sum) (hj : 0 < j)
    (hw : (minpoly ℤ u).natDegree+j ≤ p)
    (hb : ∀ i < j, (p:ℤ) ∣ jetCoeff (minpoly ℤ u) i) :
    (p:ℤ)^2 ∣ (minpoly ℤ u).eval 1 * momentZ s (j+1) +
      (j:ℤ)*(j+1)*(jetCoeff (minpoly ℤ u) j * (s.sum.descFactorial j:ℤ)) := by
  have hh := h.degree_bounds
  have hl := Nat.le_of_dvd (by omega : 0 < s.sum) hd
  have hz := hb 0 hj
  rw [jet_zero] at hz
  refine combine_jet_residue hz (momentZ_single_residue hd hj (by omega) ?_)
    (h.jet_residual_sq hp hl (by rw [Nat.mod_eq_zero_of_dvd hd];exact hj) (by omega) hb)
  intro i hi h₀
  apply drop_cancel (j:=i) hp (by rw [Nat.mod_eq_zero_of_dvd hd];exact h₀) hl
  rw [normJet_eq]
  exact h.drop_individual (by omega) (fun r hr => hb r (by omega))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {p j d : ℕ} [Fact p.Prime] {u : ℝ}

lemma falling_not_sq (hp : d < p^2) (hl : p ≤ d) (hj : j ≤ p) :
    ¬ (p:ℤ)^2 ∣ (d.descFactorial j:ℤ) := by
  have hh := large_falling (p:=p) hp (hj.trans hl)
  have ht : d/p ≤ (d-j)/p + 1 := by
    have hv := Nat.div_le_div_right (show d ≤ (d-j)+p by omega) (c:=p)
    rwa [Nat.add_div_right _ (Fact.out : p.Prime).pos] at hv
  have he : (d.descFactorial j:ℤ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (hj.trans hl)).ne'
  rw [ord_power he,padicValInt,Int.natAbs_natCast]
  omega

lemma lead_nonzero {Z M Q : ℤ} (hp : d < p^2) (hl : p ≤ d)
    (hj : 0 < j) (hw : j+1 < p) (hz : (p:ℤ) ∣ Z) (hq : ¬ (p:ℤ) ∣ Q)
    (hh : (p:ℤ)^2 ∣ Z*M+(j:ℤ)*(j+1)*(Q*(d.descFactorial j:ℤ))) :
    ¬ (p:ℤ) ∣ M := by
  intro hm
  have hd := (dvd_add_right (by rw [sq];exact mul_dvd_mul hz hm :
    (p:ℤ)^2 ∣ Z*M)).mp hh
  rw [← mul_assoc] at hd
  have h₁ : ¬ (p:ℤ) ∣ (j:ℤ) := by exact_mod_cast Nat.not_dvd_of_pos_of_lt hj (by omega : j<p)
  have h₂ : ¬ (p:ℤ) ∣ ((j:ℤ)+1) := by exact_mod_cast Nat.not_dvd_of_pos_of_lt (by omega) hw
  have hpr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  have hn : ¬ (p:ℤ) ∣ (j:ℤ)*(j+1)*Q :=
    fun h => (hpr.dvd_or_dvd h).elim (fun h' => (hpr.dvd_or_dvd h').elim h₁ h₂) hq
  exact falling_not_sq hp hl (by omega : j ≤ p) (hpr.pow_dvd_of_dvd_mul_left 2 hn hd)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def funMoment (s : Multiset ℕ) (f : ℕ → ℤ) (j : ℕ) :=
  (s.map fun a => f a * (a:ℤ)^j).sum

lemma funMoment_cons (s : Multiset ℕ) (f : ℕ → ℤ) (a j : ℕ) :
    funMoment (a ::ₘ s) f j = f a * (a:ℤ)^j + funMoment s f j := by simp [funMoment]

lemma funMoment_shift (s : Multiset ℕ) (f : ℕ → ℤ) (b j : ℕ) :
    funMoment s (fun a => f a * ((a:ℤ)-b)) j =
      funMoment s f (j+1) - (b:ℤ)*funMoment s f j := by
  induction s using Multiset.induction_on with
  | empty => simp [funMoment]
  | cons a s ih => rw [funMoment_cons,funMoment_cons,funMoment_cons,ih,pow_succ];ring

lemma funMoment_zero {p : ℕ} (s : Multiset ℕ) (f : ℕ → ℤ) (j : ℕ)
    (hf : ∀ a ∈ s, (p:ℤ) ∣ f a) : (p:ℤ) ∣ funMoment s f j := by
  induction s using Multiset.induction_on with
  | empty => simp [funMoment]
  | cons a s ih =>
    rw [funMoment_cons]
    exact dvd_add (dvd_mul_of_dvd_left (hf a (Multiset.mem_cons_self _ _)) _)
      (ih fun x hx => hf x (Multiset.mem_cons_of_mem hx))

lemma funMoment_last {p : ℕ} (s r : Multiset ℕ) (f : ℕ → ℤ) (j : ℕ)
    (hf : ∀ a ∈ s, a ∈ r ∨ (p:ℤ) ∣ f a)
    (hj : r.card ≤ j) (he : ∀ k < j, (p:ℤ) ∣ funMoment s f k) :
    (p:ℤ) ∣ funMoment s f j := by
  induction r using Multiset.induction_on generalizing f j with
  | empty => exact funMoment_zero _ _ _ (fun a ha => (hf a ha).resolve_left (by simp))
  | cons b r ih =>
    rw [Multiset.card_cons] at hj
    cases j with
    | zero => omega
    | succ j =>
      have hx := ih (fun a => f a * ((a:ℤ)-b)) j (by
        intro a ha
        rcases hf a ha with h|h
        · rcases Multiset.mem_cons.mp h with rfl|h
          · right;simp
          · exact Or.inl h
        · exact Or.inr (dvd_mul_of_dvd_left h _)) (by omega)
        (fun k hk => by
          rw [funMoment_shift]
          exact dvd_sub (he (k+1) (by omega)) (dvd_mul_of_dvd_right (he k (by omega)) _))
      rw [funMoment_shift] at hx
      exact (dvd_sub_left (dvd_mul_of_dvd_right (he j (by omega)) _)).mp hx

lemma momentZ_last {p : ℕ} (s : Multiset ℕ) (j : ℕ)
    (hj : s.dedup.card ≤ j) (he : ∀ k < j, (p:ℤ) ∣ momentZ s (k+1)) :
    (p:ℤ) ∣ momentZ s (j+1) := by
  have hh : ∀ i, funMoment s (fun a => (a:ℤ)) i = momentZ s (i+1) :=
    fun i => by simp [funMoment,momentZ,pow_succ']
  rw [← hh]
  exact funMoment_last s s.dedup _ j (fun a ha => Or.inl (Multiset.mem_dedup.mpr ha))
    hj (fun k hk => by rw [hh];exact he k hk)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {p j : ℕ} [Fact p.Prime] {u : ℝ}

lemma MatchAt.momentZ_limit (h : MatchAt s t u)
    (hp : s.sum < p^2) (hd : p ∣ s.sum) (hj : 0 < j)
    (hw : (minpoly ℤ u).natDegree+j ≤ p)
    (hb : ∀ i < j, (p:ℤ) ∣ jetCoeff (minpoly ℤ u) i)
    (hn : ¬ (p:ℤ) ∣ jetCoeff (minpoly ℤ u) j) :
    (∀ k < j, (p:ℤ) ∣ momentZ s (k+1)) ∧
      ¬ (p:ℤ) ∣ momentZ s (j+1) ∧ j < s.dedup.card := by
  have hh := h.degree_bounds
  have hl := Nat.le_of_dvd (by omega : 0 < s.sum) hd
  have hz := hb 0 hj
  rw [jet_zero] at hz
  have he : ∀ k < j, (p:ℤ) ∣ momentZ s (k+1) :=
    fun k hk => h.momentZ_drop hp hd (by omega) (fun i hi => hb i (by omega))
  have ht := lead_nonzero hp hl hj (by omega) hz hn (h.momentZ_sq hp hd hj hw hb)
  exact ⟨he,ht,lt_of_not_ge fun hr => ht (momentZ_last s j hr he)⟩

lemma MatchAt.momentZ_full (h : MatchAt s t u)
    (hp : s.sum < p^2) (hd : p ∣ s.sum)
    (hw : 2*(minpoly ℤ u).natDegree ≤ p)
    (hb : ∀ i < (minpoly ℤ u).natDegree, (p:ℤ) ∣ jetCoeff (minpoly ℤ u) i) :
    (minpoly ℤ u).natDegree < min s.dedup.card t.dedup.card := by
  have hh := h.degree_bounds
  have hn : ¬ (p:ℤ) ∣ jetCoeff (minpoly ℤ u) (minpoly ℤ u).natDegree := by
    rw [jet_top (minpoly.monic h.integral)]
    exact_mod_cast (Fact.out : p.Prime).not_dvd_one
  apply lt_min
  · exact (h.momentZ_limit hp hd (by omega) (by omega) hb hn).2.2
  · exact (h.flip.momentZ_limit (p:=p) (by rwa [← h.hd]) (by rwa [← h.hd])
      (by omega) (by omega) hb hn).2.2

end
end Granvik


theorem OMA.solution : OMA.R_oeis_a275345_R1.H2 := by
  apply Granvik.reduce_to_large
  intro s t u h hs ht hlarge hred htotal
  have hw := h.large_weight
  have hn := h.norm_floor
  have htail : ∀ a ∈ s, s.sum^2 < 256*(s.sum-a)^3*(s.sum.log2+3)^4 := fun a ha => h.bare_tail ha
  have htail' : ∀ a ∈ t, t.sum^2 < 256*(t.sum-a)^3*(t.sum.log2+3)^4 := fun a ha => h.flip.bare_tail ha
  have hsize := h.med_weight
  have hparts : ∀ a ∈ s, a < 20*Granvik.backT (minpoly ℤ u).natDegree := fun a ha => h.medium_part ha
  have hcost := h.loss_bound
  have hdg := h.degree_bounds
  have hw₁ := Granvik.ratNorm_weight (d:=s.sum) (m:=(minpoly ℤ u).natDegree+1)
    (by omega) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s.sum)
    (fun p => p-1) (fun _ => 1) (fun p hp => Nat.sub_pos_of_lt hp.one_lt)
  have hdiv := h.cost_global hw₁
  have hlin := h.jet_linear hw₁
  have hadj := fun {j W : ℕ} => h.adj_dvd (j:=j) (W:=W)
  have hmom := h.moment_break
  have hfull := fun (p : ℕ) [Fact p.Prime] => h.momentZ_full (p:=p)
  obtain ⟨q, hm, hir, hunit, hlow, hupp, hleft, hright, hroot⟩ := h.proper_factor
