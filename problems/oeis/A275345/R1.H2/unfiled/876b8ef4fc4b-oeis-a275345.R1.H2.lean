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

local instance : Std.Commutative (fun x y : ℕ => x ||| y) := ⟨Nat.or_comm⟩
local instance : Std.Associative (fun x y : ℕ => x ||| y) := ⟨Nat.or_assoc⟩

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

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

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

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s : Multiset ℕ} {p : ℕ} [Fact p.Prime]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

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

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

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

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}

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

variable {p a i : ℕ} {s : Multiset ℕ} [Fact p.Prime]

lemma fraction_step (s : Multiset ℕ) (a i : ℕ) :
    ((a : ℤ)+1) * counts ((a+1) ::ₘ s) i = (a+i+1 : ℤ) * counts (a ::ₘ s) i := by
  rw [counts_cons, counts_cons, show a+1+i = a+i+1 by omega,
      ← mul_assoc, ← mul_assoc]
  have h := Nat.add_one_mul_choose_eq (a+i) a
  rw [mul_comm _ (a+1)] at h
  congr 1
  exact_mod_cast h.symm

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b i : ℕ} {s : Multiset ℕ} [Fact p.Prime]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p : ℕ} {s t : Multiset ℕ} [Fact p.Prime]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b c e : ℕ} {s t : Multiset ℕ} {u : ℝ} [Fact p.Prime]

omit [Fact p.Prime] in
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

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {n : ℕ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u v : ℝ} {n : ℕ}

lemma half_sum : HasSum (fun j : ℕ => (1/2 : ℝ)^j) 2 := by
  convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) using 1
  norm_num

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {n j m r : ℕ} {v u : ℝ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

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

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p K : ℕ} [Fact p.Prime]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p K d : ℕ} [Fact p.Prime]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p i d K : ℕ} [Fact p.Prime]

variable {s t : Multiset ℕ} {u : ℝ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

lemma MatchAt.eval_one_ne (h : MatchAt s t u) :
    (minpoly ℤ u).eval 1 ≠ 0 := by
  have hd := h.degree_bounds
  have ht := radix_at_one (s := s) (by omega)
  obtain ⟨R,hr⟩ := h.left_dvd
  intro hz
  rw [hr,eval_mul,hz,zero_mul,zero_mul] at ht
  exact (show (s.sum.factorial : ℤ) ≠ 0 by positivity) (neg_eq_zero.mp ht.symm)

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

lemma ladder_big (s : Multiset ℕ) : 1 ≤ (ladder s s.sum : ℝ) := by
  have he : 1 ≤ ladder s s.sum := by
    have := ladder_top s
    have := ladder_nn s s.sum
    omega
  exact_mod_cast he

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma ladder_norm (s : Multiset ℕ) (k : ℕ) : ‖(ladder s k : ℂ)‖ = (ladder s k : ℝ) := by
  rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast ladder_nn s k : 0 ≤ (ladder s k : ℝ))]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p : ℕ} [Fact p.Prime] {Q R : ℤ[X]} {a b : ℕ}

lemma ord_power {x : ℤ} (hx : x ≠ 0) {k : ℕ} :
    (p : ℤ)^k ∣ x ↔ k ≤ padicValInt p x := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast,
    padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hx)]
  rfl

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b c d : ℕ} [Fact p.Prime] {Q R S : ℤ[X]} {s t : Multiset ℕ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b : ℕ} [Fact p.Prime] {Q R : ℤ[X]} {s t : Multiset ℕ} {u : ℝ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b i j : ℕ} [Fact p.Prime] {Q R : ℤ[X]}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b : ℕ} [Fact p.Prime] {Q R : ℤ[X]} {s t : Multiset ℕ} {u : ℝ}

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

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {a : ℕ}

lemma sum_parts {s : Multiset ℕ} {a : ℕ} (hm : ∀ e ∈ s, e ≤ a) : s.sum ≤ s.card*a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.sum_cons,Multiset.card_cons,add_mul,one_mul,add_comm _ a]
    exact Nat.add_le_add (hm _ (Multiset.mem_cons_self _ _))
      (ih (fun i hi => hm _ (Multiset.mem_cons_of_mem hi)))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {p m : ℕ} [Fact p.Prime] {x y : ℝ} {f g : ℕ → ℝ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {l : Filter ℕ} {p m : ℕ} {r a b x : ℝ} {f g : ℕ → ℝ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {l : Filter ℕ} {r a b x : ℝ} {f g : ℕ → ℝ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {p m : ℕ} [Fact p.Prime] {l : Filter ℕ} {r v a b c d : ℝ} {F G : ℕ → ℝ → ℝ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {p m : ℕ} [Fact p.Prime] {l : Filter ℕ} [l.NeBot]
  {r v a b c d z : ℝ} {F : ℕ → ℝ → ℝ} {u x : ℕ → ℝ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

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

variable {s t r w : Multiset ℕ} {u B v : ℝ} {n i : ℕ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {l : Filter ℕ} {s r : Multiset ℕ} {B v z : ℝ} {u : ℕ → ℝ} {j : ℕ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {l : Filter ℕ} {s r : Multiset ℕ} {B v z : ℝ} {u : ℕ → ℝ} {j p m : ℕ} [Fact p.Prime]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {l : Filter ℕ} [l.NeBot] {s r t w : Multiset ℕ} {B v z : ℝ} {u : ℕ → ℝ}
  {j k p m : ℕ} [Fact p.Prime]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {p m a b N : ℕ} [Fact p.Prime] {B x : ℝ} {r : Multiset ℕ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {l : Filter ℕ} [l.NeBot] {s r t w : Multiset ℕ} {B v : ℝ} {u : ℕ → ℝ}
  {a b : ℕ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {l : Filter ℕ} [l.NeBot] {s r t w : Multiset ℕ} {B v : ℝ} {u : ℕ → ℝ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {s r t w : Multiset ℕ} {B : ℝ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

def Quartet (s : Multiset ℕ) := ∀ e ∈ s, 1 ≤ e ∧ e ≤ 4

lemma Quartet.cons {a : ℕ} {s : Multiset ℕ} (h : Quartet (a ::ₘ s)) :
    (1 ≤ a ∧ a ≤ 4) ∧ Quartet s :=
  ⟨h _ (Multiset.mem_cons_self _ _),fun _ he => h _ (Multiset.mem_cons_of_mem he)⟩

lemma value_cons (s : Multiset ℕ) (e j : ℕ) :
    sigPolyVal (e ::ₘ s) j = (e+j-1).choose e * sigPolyVal s j := by simp [sigPolyVal]

lemma Quartet.weight {s : Multiset ℕ} (h : Quartet s) :
    s.sum = s.count 1 + 2*s.count 2 + 3*s.count 3 + 4*s.count 4 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons e s ih =>
    obtain ⟨⟨he,hf⟩,hh⟩ := h.cons
    interval_cases e <;> norm_num [Multiset.count_cons,ih hh] <;> omega

lemma Quartet.values {s : Multiset ℕ} (h : Quartet s) :
    sigPolyVal s 4 = 2^(2*s.count 1+s.count 2+2*s.count 3) *
      5^(s.count 2+s.count 3+s.count 4) * 7^s.count 4 := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    obtain ⟨⟨he,hf⟩,hh⟩ := h.cons
    rw [value_cons,ih hh]
    interval_cases e <;> norm_num [Nat.choose,Multiset.count_cons,mul_add,pow_add] <;> ring

lemma prime_exponents {a b c x y z : ℕ} (he : 2^a * 5^b * 7^c = 2^x * 5^y * 7^z) :
    a=x ∧ b=y ∧ c=z := by
  have hf (i j k : ℕ) : (2^i * 5^j * 7^k).factorization =
      i • Finsupp.single 2 1 + j • Finsupp.single 5 1 + k • Finsupp.single 7 1 := by
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
      Nat.factorization_pow, Nat.factorization_pow,
      Nat.Prime.factorization (by decide : Nat.Prime 2),
      Nat.Prime.factorization (by decide : Nat.Prime 5),
      Nat.Prime.factorization (by decide : Nat.Prime 7)]
  have hr := congrArg Nat.factorization he
  rw [hf,hf] at hr
  have hh (p : ℕ) := congrArg (fun n : ℕ →₀ ℕ => n p) hr
  have h1 := hh 2
  have h2 := hh 5
  have h3 := hh 7
  norm_num [Finsupp.single_apply] at h1 h2 h3
  exact ⟨h1,h2,h3⟩

lemma Quartet.injective {s t : Multiset ℕ} (h : Quartet s) (k : Quartet t)
    (hd : s.sum = t.sum) (he : sigPolyVal s 4 = sigPolyVal t 4) : s=t := by
  rw [h.values,k.values] at he
  obtain ⟨h1,h2,h3⟩ := prime_exponents he
  rw [h.weight,k.weight] at hd
  ext i
  by_cases hi : 1 ≤ i ∧ i ≤ 4
  · obtain ⟨hi,hj⟩ := hi
    interval_cases i <;> omega
  rw [Multiset.count_eq_zero.mpr (fun hh => hi (h i hh)),
    Multiset.count_eq_zero.mpr (fun hh => hi (k i hh))]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {s t : Multiset ℕ} {u : ℝ} {k j : ℕ}

lemma Quartet.early (h : Quartet s) (hj : 1 ≤ j) (hj' : j ≤ 3) :
    (sigPolyVal s j : ℝ)^5 ≤ (19/20:ℝ)^s.card * (sigPolyVal s 4 : ℝ)^(j+1) := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    obtain ⟨⟨he,hf⟩,hh⟩ := h.cons
    have hl : ((e+j-1).choose e : ℝ)^5 ≤ 19/20 * ((e+4-1).choose e : ℝ)^(j+1) := by
      interval_cases e <;> interval_cases j <;> norm_num [Nat.choose]
    rw [value_cons,value_cons,Nat.cast_mul,Nat.cast_mul,mul_pow,mul_pow,
      Multiset.card_cons,pow_succ' (19/20:ℝ),mul_mul_mul_comm (19/20:ℝ)]
    exact mul_le_mul hl (ih hh) (by positivity) (by positivity)

lemma Quartet.late (h : Quartet s) (hj : 4 ≤ j) :
    (growth s j)^5 ≤ (19/20:ℝ)^s.card * sigPolyVal s 4 := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPolyVal,growth]
  | cons e s ih =>
    obtain ⟨⟨he,hf⟩,hh⟩ := h.cons
    have hl : (1+(e:ℝ)/j)^5 ≤ 19/20 * ((e+4-1).choose e : ℝ) := by
      have h4 : (4:ℝ) ≤ j := by exact_mod_cast hj
      calc
        _ ≤ (1+(e:ℝ)/4)^5 := by gcongr
        _ ≤ _ := by interval_cases e <;> norm_num [Nat.choose]
    have hp := growth_min s j
    have hn : 0 ≤ growth s j := le_trans (by positivity) hp
    rw [show growth (e ::ₘ s) j = (1+(e:ℝ)/j) * growth s j by simp [growth],
      value_cons,Nat.cast_mul,mul_pow,Multiset.card_cons,pow_succ' (19/20:ℝ),mul_mul_mul_comm (19/20:ℝ)]
    exact mul_le_mul hl (ih hh) (by positivity) (by positivity)

lemma four_power {n : ℕ} (hn : 100*(k+1) ≤ n) :
    (19/20:ℝ)^n * 5 ≤ ((1/2:ℝ)^k)^5 := by
  have hm : (19/20:ℝ)^100 ≤ (1/2:ℝ)^5 := by norm_num
  calc
    _ ≤ (19/20:ℝ)^(100*(k+1))*5 := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by norm_num)
    _ ≤ ((1/2:ℝ)^5)^(k+1)*5 := by rw [pow_mul]; gcongr
    _ ≤ _ := by
      rw [pow_succ,← pow_mul,mul_comm 5 k,pow_mul]
      linarith [show 0 ≤ ((1/2:ℝ)^k)^5 by positivity]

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

lemma MatchAt.four_early (h : MatchAt s t u) (hs : Quartet s)
    (hn : 100*(k+1) ≤ s.card) (hj : j ≤ 2) :
    rayRate s u j ≤ 5*(1/2:ℝ)^k := by
  have hu := h.hu
  have hl := hs.early (j := j+1) (by omega) (by omega)
  have hp := rayRate_pos s h.hu 3
  have ht : rayRate s u 3 ^ (j+2) ≤ (5:ℝ)^5 :=
    (pow_le_pow_left₀ hp.le (h.rate_bound 3) _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hh : (19/20:ℝ)^s.card ≤ ((1/2:ℝ)^k)^5 := by
    linarith [four_power hn, show 0 ≤ (19/20:ℝ)^s.card by positivity]
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ (19/20:ℝ)^s.card * rayRate s u 3 ^ (j+2) := by
      unfold rayRate
      rw [mul_pow,mul_pow,← mul_assoc,← pow_mul,← pow_mul,mul_comm (j+2) 5]
      exact mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ _ := by
      rw [mul_pow, mul_comm ((5:ℝ)^5)]
      exact mul_le_mul hh ht (by positivity) (by positivity)

lemma MatchAt.four_late (h : MatchAt s t u) (hs : Quartet s)
    (hn : 100*(k+1) ≤ s.card) (hj : 3 ≤ j) :
    rayRate s u (j+1) ≤ rayRate s u j * (1/2:ℝ)^k := by
  have hu := h.hu
  have hg : growth s (j+1) * u ≤ (1/2:ℝ)^k := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
    rw [mul_pow]
    calc
      _ ≤ (19/20:ℝ)^s.card * rayRate s u 3 := by
        rw [rayRate,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hs.late (by omega)) (by positivity)
      _ ≤ (19/20:ℝ)^s.card * 5 := mul_le_mul_of_nonneg_left (h.rate_bound _) (by positivity)
      _ ≤ _ := four_power hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (rayRate_pos s hu j).le)
  unfold rayRate
  rw [growth_step s (j+1) (by omega),show j+1+2=j+2+1 by omega,pow_succ u (j+2)]
  exact le_of_eq (by ring)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {s t : Multiset ℕ} {u : ℝ} {k j : ℕ}

lemma MatchAt.four_tail (h : MatchAt s t u) (hs : Quartet s)
    (hk : 1 ≤ k) (hn : 100*(k+1) ≤ s.card) (i : ℕ) :
    rayRate s u (i+4) ≤ 5*(1/2:ℝ)^k * (1/2:ℝ)^i := by
  induction i with
  | zero =>
    rw [pow_zero,mul_one]
    exact (h.four_late hs hn (j := 3) (by decide)).trans
      (mul_le_mul_of_nonneg_right (h.rate_bound 3) (by positivity))
  | succ i ih =>
    rw [pow_succ _ i,← mul_assoc,show i+1+4=i+4+1 by omega]
    exact (h.four_late hs hn (j := i+4) (by omega)).trans
      (mul_le_mul ih (pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
        (by positivity) (by positivity))

lemma MatchAt.four_sum (h : MatchAt s t u) (hs : Quartet s)
    (hk : 1 ≤ k) (hn : 100*(k+1) ≤ s.card) :
    (1-u)⁻¹ ≤ rayRate s u 3 + 25*(1/2:ℝ)^k := by
  have hh := (hasSum_nat_add_iff' 4).mpr h.rate_sum
  have he := hasSum_le (h.four_tail hs hk hn) hh (half_sum.mul_left _)
  norm_num [Finset.sum_range_succ] at he
  linarith [h.four_early hs hn (j := 0) (by decide),
    h.four_early hs hn (j := 1) (by decide),h.four_early hs hn (j := 2) (by decide)]

lemma MatchAt.four_lower (h : MatchAt s t u) (hs : Quartet s)
    (hk : 6 ≤ k) (hn : 100*(k+1) ≤ s.card) :
    (1/2:ℝ) ≤ rayRate s u 3 := by
  have ha : (1/2:ℝ)^k ≤ (1/2:ℝ)^6 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have hu := h.hu
  have hv := h.hv
  have hb : 1 ≤ (1-u)⁻¹ := by rw [← one_div,le_div_iff₀ (by linarith)]; linarith
  linarith [h.four_sum hs (by omega) hn]

lemma MatchAt.four_error (h : MatchAt s t u) (ht : Quartet t)
    (hk : 1 ≤ k) (hn : 100*(k+1) ≤ t.card) :
    rayRate s u 3 ≤ rayRate t u 3 + 25*(1/2:ℝ)^k :=
  (h.rate_upper 3).1.trans (h.flip.four_sum ht hk hn)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {s t x y w : Multiset ℕ} {u v δ : ℝ} {k j : ℕ}

lemma Quartet.length (h : Quartet s) (hd : 400*(k+1) ≤ s.sum) :
    100*(k+1) ≤ s.card := by
  have hw := sum_parts (s := s) (a := 4) (fun i hi => (h i hi).2)
  omega

lemma split_rate (w x : Multiset ℕ) (u : ℝ) :
    rayRate (w+x) u 3 = sigPolyVal x 4 * rayRate w u 3 := by
  unfold rayRate
  rw [sigPolyVal_add,Nat.cast_mul,mul_comm (sigPolyVal w _ : ℝ),mul_assoc]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {s t a b x y w : Multiset ℕ} {u v : ℝ} {k : ℕ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {s t a b : Multiset ℕ} {u v : ℝ} {d : ℕ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {p a b c d δ j : ℕ} [Fact p.Prime] {Q R S : ℤ[X]} {s t : Multiset ℕ}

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

variable {p e : ℕ} [Fact p.Prime] {s t : Multiset ℕ} {u : ℝ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {p w a b i j m n : ℕ} [Fact p.Prime] {x y : ℤ} {u v : ZMod p}

def Slice (p w a i : ℕ) (x : ℤ) (u : ZMod p) : Prop :=
  ∃ m : ℕ, ∃ b : ℤ, x = (p:ℤ)^m*b ∧ a ≤ w*m+i ∧ u = if w*m+i = a then (b : ZMod p) else 0

omit [Fact p.Prime] in
lemma slice_zero (p w a i : ℕ) (hp : 0 < w) : Slice p w a i 0 0 :=
  ⟨a,0,by simp,by have := Nat.le_mul_of_pos_left a hp; omega,by simp⟩

lemma slice_shift (hm : m < n) (ha : a ≤ w*m+i) (hp : 0 < w)
    (hy : y=(p:ℤ)^n*x) (hv : v = if w*n+i = a then (x : ZMod p) else 0) :
    ∃ c : ℤ, y = (p:ℤ)^m*c ∧ v = if w*m+i=a then (c : ZMod p) else 0 := by
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ n from hm)
  have hn := Nat.mul_lt_mul_of_pos_left hm hp
  rw [if_neg (by omega : w*n+i ≠ a)] at hv
  refine ⟨(p:ℤ)*((p:ℤ)^l*x),?_,?_⟩
  · rw [hy,hl,pow_add,pow_succ]; ring
  simp [hv]

lemma Slice.align (h : Slice p w a i x u) (k : Slice p w a i y v) (hp : 0 < w) :
    ∃ m : ℕ, ∃ b c : ℤ, x=(p:ℤ)^m*b ∧ y=(p:ℤ)^m*c ∧ a ≤ w*m+i ∧
      u=(if w*m+i=a then (b:ZMod p) else 0) ∧ v=(if w*m+i=a then (c:ZMod p) else 0) := by
  obtain ⟨m,b,hx,hm,hu⟩ := h
  obtain ⟨n,c,hy,hn,hv⟩ := k
  rcases lt_trichotomy m n with hl|hl|hl
  · obtain ⟨z,hz,hz'⟩ := slice_shift hl hm hp hy hv
    exact ⟨m,b,z,hx,hz,hm,hu,hz'⟩
  · subst n
    exact ⟨m,b,c,hx,hy,hm,hu,hv⟩
  · obtain ⟨z,hz,hz'⟩ := slice_shift hl hn hp hx hu
    exact ⟨n,z,c,hz,hy,hn,hz',hv⟩

lemma Slice.unique (hw : 0 < w) (h : Slice p w a i x u) (k : Slice p w a i x v) : u=v := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨m,b,c,hx,hy,_,hu,hv⟩ := h.align k hw
  have he : b=c := mul_left_cancel₀ (by positivity : (p:ℤ)^m≠0) (hx.symm.trans hy)
  rw [hu,hv,he]

lemma Slice.add (hw : 0 < w) (h : Slice p w a i x u) (k : Slice p w a i y v) :
    Slice p w a i (x+y) (u+v) := by
  obtain ⟨m,b,c,hx,hy,hm,hu,hv⟩ := h.align k hw
  refine ⟨m,b+c,by rw [hx,hy,mul_add],hm,?_⟩
  rw [hu,hv]
  split <;> simp

lemma Slice.mul (h : Slice p w a i x u) (k : Slice p w b j y v) :
    Slice p w (a+b) (i+j) (x*y) (u*v) := by
  obtain ⟨m,c,hx,hm,hu⟩ := h
  obtain ⟨n,d,hy,hn,hv⟩ := k
  refine ⟨m+n,c*d,by rw [hx,hy,pow_add,mul_mul_mul_comm],by rw [mul_add]; omega,?_⟩
  rw [hu,hv,mul_add]
  split_ifs <;> first | omega | simp

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {p a b i j : ℕ} [Fact p.Prime] {x y : ℤ} {u v : ZMod p} {Q R : ℤ[X]}

lemma slice_sum {w : ℕ} (hw : 0 < w) {ι : Type} (S : Finset ι) (f : ι → ℤ) (g : ι → ZMod p)
    (h : ∀ l ∈ S, Slice p w a i (f l) (g l)) :
    Slice p w a i (∑ l ∈ S, f l) (∑ l ∈ S, g l) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using slice_zero p w a i hw
  | @insert l S hl ih =>
    rw [Finset.sum_insert hl,Finset.sum_insert hl]
    exact (h l (Finset.mem_insert_self _ _)).add hw (ih fun z hz => h z (Finset.mem_insert_of_mem hz))

def digitAt (p a i : ℕ) (x : ℤ) : ZMod p :=
  if p*padicValInt p x+i=a then ((x / (p:ℤ)^padicValInt p x : ℤ) : ZMod p) else 0

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {p a i : ℕ} [Fact p.Prime] {x : ℤ} {Q R : ℤ[X]}

lemma digitAt_ne (hx : x ≠ 0) (hi : p*padicValInt p x+i=a) :
    digitAt p a i x ≠ 0 := by
  rw [digitAt,if_pos hi]
  intro hz
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  have hd : (p:ℤ)^padicValInt p x ∣ x := (ord_power hx).mpr le_rfl
  have ht : (p:ℤ)^(padicValInt p x+1) ∣ x := by
    rw [pow_succ]
    have hh := mul_dvd_mul (dvd_refl ((p:ℤ)^padicValInt p x)) hz
    rwa [Int.mul_ediv_cancel' hd] at hh
  rw [ord_power hx] at ht
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {p a b i j : ℕ} [Fact p.Prime] {Q R : ℤ[X]} {s t : Multiset ℕ} {u : ℝ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {p i j m n : ℕ} [Fact p.Prime] {s t : Multiset ℕ} {u : ℝ}
    {A B : (ZMod p)[X]}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {p k r a b i : ℕ} [Fact p.Prime] {Q R : ℤ[X]} {A B : (ZMod p)[X]}

def Active (p k r : ℕ) (Q : ℤ[X]) (A : (ZMod p)[X]) : Prop :=
  A ≠ 0 ∧ ∃ a, ∀ i, Slice p k a (r*i) (Q.coeff i) (A.coeff i)

lemma Active.mul (h : Active p k r Q A) (g : Active p k r R B) (hk : 0 < k) :
    Active p k r (Q*R) (A*B) := by
  obtain ⟨ha,a,hh⟩ := h
  obtain ⟨hb,b,gg⟩ := g
  refine ⟨mul_ne_zero ha hb,a+b,fun i => ?_⟩
  rw [coeff_mul,coeff_mul]
  apply slice_sum hk
  rintro ⟨m,n⟩ hmn
  have he : m+n=i := Finset.HasAntidiagonal.mem_antidiagonal.mp hmn
  rw [← he,mul_add]
  exact (hh m).mul (gg n)

def tiltedDigit (p k r a i : ℕ) (x : ℤ) : ZMod p :=
  if k*padicValInt p x+r*i=a then ((x / (p:ℤ)^padicValInt p x : ℤ) : ZMod p) else 0

def tilted (p k r a : ℕ) (Q : ℤ[X]) : (ZMod p)[X] :=
  ∑ i ∈ Finset.range (a+1), monomial i (tiltedDigit p k r a i (Q.coeff i))

lemma tilted_coeff (hr : 0 < r) (Q : ℤ[X]) (p k a i : ℕ) :
    (tilted p k r a Q).coeff i = tiltedDigit p k r a i (Q.coeff i) := by
  rw [tilted,finsetSum_coeff,Finset.sum_eq_single i]
  · rw [coeff_monomial,if_pos rfl]
  · intro j _ hne
    simp [coeff_monomial,hne]
  · intro hi
    rw [Finset.mem_range] at hi
    have := Nat.le_mul_of_pos_left i hr
    rw [coeff_monomial,if_pos rfl,tiltedDigit,if_neg (by omega)]

lemma tilted_ne (hr : 0 < r) (hx : Q.coeff i ≠ 0)
    (hi : k*padicValInt p (Q.coeff i)+r*i=a) : (tilted p k r a Q).coeff i ≠ 0 := by
  rw [tilted_coeff hr,tiltedDigit,if_pos hi]
  have hn := digitAt_ne (p := p) (i := 0) hx rfl
  rw [digitAt,if_pos rfl] at hn
  exact hn

lemma tilted_active (hk : 0 < k) (hr : 0 < r)
    (h : ∀ i, Q.coeff i ≠ 0 → a ≤ k*padicValInt p (Q.coeff i)+r*i)
    (hx : Q.coeff i ≠ 0) (hi : k*padicValInt p (Q.coeff i)+r*i=a) :
    Active p k r Q (tilted p k r a Q) := by
  have hn := tilted_ne hr hx hi
  refine ⟨fun hz => hn (by simp [hz]),a,fun j => ?_⟩
  rw [tilted_coeff hr]
  by_cases hz : Q.coeff j = 0
  · rw [hz,show tiltedDigit p k r a j 0 = 0 by simp [tiltedDigit]]
    exact slice_zero p k a _ hk
  have hd : (p:ℤ)^padicValInt p (Q.coeff j) ∣ Q.coeff j := (ord_power hz).mpr le_rfl
  exact ⟨_,_, (Int.mul_ediv_cancel' hd).symm,h j hz,rfl⟩

lemma active_exists (p : ℕ) [Fact p.Prime] (hk : 0 < k) (hr : 0 < r) (h : Q ≠ 0) :
    ∃ A, Active p k r Q A := by
  classical
  let D := fun n => ∃ i, Q.coeff i ≠ 0 ∧ k*padicValInt p (Q.coeff i)+r*i=n
  have hex : ∃ n, D n := ⟨_,Q.natDegree,leadingCoeff_ne_zero.mpr h,rfl⟩
  obtain ⟨i,hi,he⟩ := Nat.find_spec hex
  exact ⟨_,tilted_active hk hr (fun j hj => Nat.find_min' hex ⟨j,hj,rfl⟩) hi he⟩

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {p k r a b i : ℕ} [Fact p.Prime] {Q R : ℤ[X]} {A B : (ZMod p)[X]}

lemma choose_edge (hm : Q.Monic) (hv : 0 < padicValInt p (Q.coeff 0)) :
    ∃ k r, 0 < k ∧ k ≤ Q.natDegree ∧ 0 < r ∧ r ≤ padicValInt p (Q.coeff 0) ∧
      Q.coeff k ≠ 0 ∧ k*padicValInt p (Q.coeff k) + r*k = k*padicValInt p (Q.coeff 0) ∧
      ∀ i, Q.coeff i ≠ 0 →
        k*padicValInt p (Q.coeff 0) ≤ k*padicValInt p (Q.coeff i)+r*i := by
  classical
  let v := fun i => padicValInt p (Q.coeff i)
  let S := Q.support.filter fun i => v i < v 0
  have ht : Q.natDegree ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hm.ne_zero),?_⟩
    unfold v
    rw [hm.coeff_natDegree,padicValInt.eq_zero_of_not_dvd (by
      exact_mod_cast (Fact.out : p.Prime).not_dvd_one)]
    exact hv
  obtain ⟨k,hk,hmin⟩ := S.exists_min_image
    (fun i => (i:ℚ) / ((v 0-v i : ℕ):ℚ)) ⟨_,ht⟩
  obtain ⟨hn,hlt⟩ := Finset.mem_filter.mp hk
  have hpos : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hlt
  refine ⟨k,v 0-v k,hpos,le_natDegree_of_ne_zero (mem_support_iff.mp hn),
    Nat.sub_pos_of_lt hlt,Nat.sub_le _ _,mem_support_iff.mp hn,?_,?_⟩
  · change k*v k+(v 0-v k)*k=k*v 0
    rw [mul_comm (v 0-v k),← mul_add,Nat.add_sub_of_le hlt.le]
  · intro i hi
    change k*v 0 ≤ k*v i+(v 0-v k)*i
    by_cases hvi : v i < v 0
    · have hh := hmin i (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hi,hvi⟩)
      have hx : 0 < v 0-v k := by omega
      have hy : 0 < v 0-v i := by omega
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at hh
      have hu : k*(v 0-v i) ≤ i*(v 0-v k) := by exact_mod_cast hh
      rw [Nat.mul_sub] at hu
      rw [mul_comm (v 0-v k)]
      omega
    · exact (Nat.mul_le_mul_left k (le_of_not_gt hvi)).trans (by omega)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {p k r a b i : ℕ} [Fact p.Prime] {Q R : ℤ[X]} {A B : (ZMod p)[X]}

lemma weight_min (hk : 0 < k) (ha : A ≠ 0)
    (h : ∀ i, Slice p k a (r*i) (Q.coeff i) (A.coeff i))
    (g : ∀ i, Slice p k b (r*i) (Q.coeff i) (B.coeff i)) : b ≤ a := by
  by_contra! he
  apply ha
  ext i
  obtain ⟨m,x,hx,hm,_⟩ := g i
  exact (h i).unique hk ⟨m,x,hx,by omega,by rw [coeff_zero,if_neg (by omega)]⟩

lemma Active.unique (h : Active p k r Q A) (g : Active p k r Q B) (hk : 0 < k) :
    A=B := by
  obtain ⟨ha,a,hh⟩ := h
  obtain ⟨hb,b,gg⟩ := g
  have hab := le_antisymm (weight_min hk hb gg hh) (weight_min hk ha hh gg)
  subst b
  ext i
  exact (hh i).unique hk (gg i)

lemma Active.dvd (h : Active p k r Q A) (g : Active p k r R B) (hk : 0 < k)
    (hr : 0 < r) (hn : R ≠ 0) (hd : Q ∣ R) : A ∣ B := by
  obtain ⟨S,rfl⟩ := hd
  obtain ⟨C,hC⟩ := active_exists p hk hr (right_ne_zero_of_mul hn)
  exact ⟨C,g.unique (h.mul hC hk) hk⟩

lemma active_factor (hm : Q.Monic) (hn : Q.coeff 0 ≠ 0)
    (hv : 0 < padicValInt p (Q.coeff 0)) :
    ∃ k r, 0 < k ∧ k ≤ Q.natDegree ∧ 0 < r ∧ r ≤ padicValInt p (Q.coeff 0) ∧
      ∃ H, Active p k r Q H ∧ IsCoprime H X ∧ k ≤ H.natDegree := by
  obtain ⟨k,r,hk,hd,hr,he,hx,hi,h⟩ := choose_edge hm hv
  refine ⟨k,r,hk,hd,hr,he,_,tilted_active hk hr h hx hi,?_,
    le_natDegree_of_ne_zero (tilted_ne hr hx hi)⟩
  apply IsCoprime.symm
  apply irreducible_X.coprime_iff_not_dvd.mpr
  rw [X_dvd_iff]
  exact tilted_ne hr hn (by simp)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {p k r a b i : ℕ} [Fact p.Prime] {Q R : ℤ[X]} {A B H : (ZMod p)[X]}
    {s t : Multiset ℕ} {u : ℝ}

def moved (s : Multiset ℕ) := (radix s).comp (X+1)

lemma moved_ne (s : Multiset ℕ) : moved s ≠ 0 := by
  intro he
  have hh := congrArg (eval (-1)) he
  simp [moved,radix_at_zero] at hh

lemma moved_dvd (hd : Q ∣ radix s) : Q.comp (X+1) ∣ moved s := by
  obtain ⟨R,hR⟩ := hd
  unfold moved
  rw [hR,mul_comp]
  exact dvd_mul_right _ _

lemma MatchAt.val_bound (h : MatchAt s t u) (p : ℕ) [Fact p.Prime] :
    padicValInt p ((minpoly ℤ u).eval 1) ≤ padicValInt p ((radix s).eval 1) := by
  have hn : (radix s).eval 1 ≠ 0 := by
    have ht := radix_at_one (s := s) (by have := h.degree_bounds; omega)
    intro hz
    rw [hz,zero_mul] at ht
    exact (show (s.sum.factorial : ℤ) ≠ 0 by positivity) (neg_eq_zero.mp ht.symm)
  rw [← ord_power hn]
  obtain ⟨R,hR⟩ := h.left_dvd
  rw [hR,eval_mul]
  exact dvd_mul_of_dvd_left ((ord_power h.eval_one_ne).mpr le_rfl) _

def CommonSize (p g : ℕ) [Fact p.Prime] (A B : (ZMod p)[X]) : Prop :=
  ∃ H : (ZMod p)[X], H ∣ A ∧ H ∣ B ∧ IsCoprime H X ∧ g ≤ H.natDegree

def SharedEdge (s t : Multiset ℕ) (p k r : ℕ) [Fact p.Prime] :=
  ∃ A B, Active p k r (moved s) A ∧ Active p k r (moved t) B ∧ CommonSize p k A B

lemma MatchAt.shared_edge (h : MatchAt s t u)
    (hv : 0 < padicValInt p ((minpoly ℤ u).eval 1)) :
    ∃ k r, 0 < k ∧ k ≤ (minpoly ℤ u).natDegree ∧
      0 < r ∧ r ≤ padicValInt p ((minpoly ℤ u).eval 1) ∧ SharedEdge s t p k r := by
  have hm : (X+1 : ℤ[X]).Monic := by simpa using monic_X_add_C (1:ℤ)
  have hx : (X+1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1:ℤ)
  have hc : ((minpoly ℤ u).comp (X+1)).coeff 0 = (minpoly ℤ u).eval 1 := by
    rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_one,zero_add]
  have hn := h.eval_one_ne
  rw [← hc] at hn hv ⊢
  obtain ⟨k,r,hk,hg,hr,he,H,hH,ho,hsize⟩ :=
    active_factor ((minpoly.monic h.integral).comp hm (by omega)) hn hv
  rw [natDegree_comp,hx,mul_one] at hg
  obtain ⟨A,hA⟩ := active_exists p hk hr (moved_ne s)
  obtain ⟨B,hB⟩ := active_exists p hk hr (moved_ne t)
  exact ⟨k,r,hk,hg,hr,he,A,B,hA,hB,H,hH.dvd hA hk hr (moved_ne s) (moved_dvd h.left_dvd),
    hH.dvd hB hk hr (moved_ne t) (moved_dvd h.flip.left_dvd),ho,hsize⟩

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {p k r m n : ℕ} [Fact p.Prime] {A B U V : (ZMod p)[X]}
    {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.edge_or_reduction (h : MatchAt s t u) (p : ℕ) [Fact p.Prime] :
    CommonSize p (minpoly ℤ u).natDegree (red p (moved s)) (red p (moved t)) ∨
    ∃ k r, 0 < k ∧ k+3 ≤ s.sum ∧ 0 < r ∧ r ≤ padicValInt p ((radix s).eval 1) ∧
      r ≤ padicValInt p ((radix t).eval 1) ∧ SharedEdge s t p k r := by
  by_cases hv : (p:ℤ) ∣ (minpoly ℤ u).eval 1
  · have hh : 0 < padicValInt p ((minpoly ℤ u).eval 1) :=
      (ord_power h.eval_one_ne).mp (by simpa using hv)
    obtain ⟨k,r,hk,hg,hr,he,hh⟩ := h.shared_edge hh
    have hd := h.degree_bounds
    exact Or.inr ⟨k,r,hk,by omega,hr,he.trans (h.val_bound p),he.trans (h.flip.val_bound p),hh⟩
  left
  refine ⟨red p ((minpoly ℤ u).comp (X+1)),Polynomial.map_dvd _ (moved_dvd h.left_dvd),
    Polynomial.map_dvd _ (moved_dvd h.flip.left_dvd),?_,?_⟩
  · apply IsCoprime.symm
    apply irreducible_X.coprime_iff_not_dvd.mpr
    intro hx
    rw [X_dvd_iff,red,coeff_map,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_one,
      zero_add,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    exact hv hx
  · have hm : (X+1 : ℤ[X]).Monic := by simpa using monic_X_add_C (1:ℤ)
    have hx : (X+1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1:ℤ)
    rw [red,((minpoly.monic h.integral).comp hm (by omega)).natDegree_map,
      natDegree_comp,hx,mul_one]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

lemma supporting_cut (S : Finset ℕ) (v : ℕ → ℕ) {l d : ℕ}
    (h0 : 0 ∈ S) (hd : d ∈ S) (hv : v d = 0) (hl : 0 < l) (hle : l ≤ d)
    (hn : ∀ i ∈ S, i < l → 0 < v i) :
    ∃ i ∈ S, ∃ j ∈ S, i < l ∧ l ≤ j ∧ v j < v i ∧
      ∀ x ∈ S, (j-i)*v i+(v i-v j)*i ≤ (j-i)*v x+(v i-v j)*x := by
  let A := S.filter (· < l)
  let B := S.filter (l ≤ ·)
  have ha : A.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨h0,hl⟩⟩
  have hb : B.Nonempty := ⟨d,Finset.mem_filter.mpr ⟨hd,hle⟩⟩
  let z := fun i j => ((v i-v j : ℕ):ℚ) / ((j-i : ℕ):ℚ)
  choose f hf hm using fun i => B.exists_max_image (z i) hb
  obtain ⟨i,hi,hmin⟩ := A.exists_min_image (fun i => z i (f i)) ha
  let j := f i
  obtain ⟨hiS,hil⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjS,hjl⟩ := Finset.mem_filter.mp (show j ∈ B from hf i)
  have hz : 0 < z i j := by
    apply lt_of_lt_of_le _ (hm i d (Finset.mem_filter.mpr ⟨hd,hle⟩))
    have h1 := hn i hiS hil
    unfold z
    rw [hv,Nat.sub_zero]
    have h2 : 0 < d-i := by omega
    positivity
  have hij : v j < v i := by
    by_contra! h
    simp [z,Nat.sub_eq_zero_of_le h] at hz
  let k := j-i
  let r := v i-v j
  have hk : 0 < k := by unfold k; omega
  have hr : 0 < r := by unfold r; omega
  have right (x : ℕ) (hx : x ∈ B) : k*v i+r*i ≤ k*v x+r*x := by
    have hxl := (Finset.mem_filter.mp hx).2
    have hpx : 0 < x-i := by omega
    have hxz : z i x ≤ z i j := hm i x hx
    unfold z at hxz
    rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hk)] at hxz
    have hh : (v i-v x)*k ≤ r*(x-i) := by exact_mod_cast hxz
    rw [mul_comm _ k,Nat.mul_sub,Nat.mul_sub] at hh
    have hxi := Nat.mul_le_mul_left r (show i ≤ x by omega)
    omega
  refine ⟨i,hiS,j,hjS,hil,hjl,hij,fun x hx => ?_⟩
  change k*v i+r*i ≤ k*v x+r*x
  by_cases hxl : l ≤ x
  · exact right x (Finset.mem_filter.mpr ⟨hx,hxl⟩)
  have hxz : z i j ≤ z x (f x) := hmin x (Finset.mem_filter.mpr ⟨hx,by omega⟩)
  have hf' := (Finset.mem_filter.mp (hf x)).2
  have hpx : 0 < f x-x := by omega
  unfold z at hxz
  rw [div_le_div_iff₀ (by exact_mod_cast hk) (by positivity)] at hxz
  have hh : r*(f x-x) ≤ (v x-v (f x))*k := by exact_mod_cast hxz
  have hp := lt_of_lt_of_le (Nat.mul_pos hr hpx) hh
  have hp' : 0 < v x-v (f x) := Nat.pos_of_mul_pos_right hp
  rw [mul_comm _ k,Nat.mul_sub,Nat.mul_sub] at hh
  have hxi := Nat.mul_le_mul_left r (show x ≤ f x by omega)
  have hxv := Nat.mul_le_mul_left k (show v (f x) ≤ v x by omega)
  have := right _ (hf x)
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {p l k r : ℕ} [Fact p.Prime] {Q : ℤ[X]}

lemma cut_tilt (hm : Q.Monic) (hn : Q.coeff 0 ≠ 0)
    (hl : l < Q.natDegree) (hv : ∀ i ≤ l, Q.coeff i ≠ 0 → 0 < padicValInt p (Q.coeff i)) :
    ∃ k r, 0 < k ∧ k ≤ Q.natDegree ∧ 0 < r ∧ r ≤ padicValInt p (Q.coeff 0) ∧
      ∃ H, Active p k r Q H ∧ l < H.natDegree ∧ ∃ i ≤ l, H.coeff i ≠ 0 := by
  let v := fun i => padicValInt p (Q.coeff i)
  have hd : v Q.natDegree = 0 := by
    unfold v
    rw [hm.coeff_natDegree,padicValInt.eq_zero_of_not_dvd (by
      exact_mod_cast (Fact.out : p.Prime).not_dvd_one)]
  have h0 := mem_support_iff.mpr hn
  obtain ⟨i,hi,j,hj,hil,hjl,hv',hh⟩ := supporting_cut Q.support v h0
    (mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hm.ne_zero)) hd
    (Nat.succ_pos l) hl (fun i hi hi' => hv i (by omega) (mem_support_iff.mp hi))
  let k := j-i
  let r := v i-v j
  let a := k*v i+r*i
  have hk : 0 < k := by unfold k; omega
  have hr : 0 < r := by unfold r; omega
  have ht := hh 0 h0
  change k*v i+r*i ≤ k*v 0+r*0 at ht
  have hj' := mem_support_iff.mp hj
  have hi' := mem_support_iff.mp hi
  have hle : k ≤ Q.natDegree := (Nat.sub_le j i).trans (le_natDegree_of_ne_zero hj')
  have hr' : r ≤ v 0 := by
    have he : k*v i ≤ k*v 0 := by omega
    exact (Nat.sub_le (v i) _).trans (Nat.le_of_mul_le_mul_left he hk)
  have he : k*v j+r*j=a := by
    have hh1 : j=i+k := by unfold k; omega
    have hh2 : v i=v j+r := by unfold r; omega
    change k*v j+r*j=k*v i+r*i
    rw [hh2,hh1,mul_add,mul_add,mul_comm k r]
    ring
  have ha : ∀ x, Q.coeff x ≠ 0 → a ≤ k*padicValInt p (Q.coeff x)+r*x :=
    fun x hx => hh x (mem_support_iff.mpr hx)
  refine ⟨k,r,hk,hle,hr,hr',_,tilted_active hk hr ha hi' rfl,?_,i,by omega,
    tilted_ne hr hi' rfl⟩
  exact lt_of_lt_of_le hjl (le_natDegree_of_ne_zero (tilted_ne hr hj' he))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {p k r l : ℕ} [Fact p.Prime] {Q : ℤ[X]} {A B H : (ZMod p)[X]}

def startIdx (H : (ZMod p)[X]) := sInf {i : ℕ | H.coeff i ≠ 0}

lemma start_le (hh : H.coeff l ≠ 0) : startIdx H ≤ l :=
  Nat.sInf_le (s := {i : ℕ | H.coeff i ≠ 0}) hh

lemma cut_size (h : H ≠ 0) (ha : H ∣ A) (hb : H ∣ B) (hl : l < H.natDegree) :
    CommonSize p (l+1-startIdx H) A B := by
  obtain ⟨m,hm,T,hT,h0⟩ := first_nonzero h
  have hle : m ≤ startIdx H := by
    apply le_csInf (show {i : ℕ | H.coeff i ≠ 0}.Nonempty from ⟨m,hm⟩)
    intro i hi
    by_contra! hh
    exact hi (X_pow_dvd_iff.mp (show X^m ∣ H from ⟨T,hT⟩) i hh)
  have ht : T ≠ 0 := by intro hz; simp [hz] at h0
  have hd : T ∣ H := by rw [hT]; exact dvd_mul_left _ _
  refine ⟨T,hd.trans ha,hd.trans hb,?_,?_⟩
  · apply IsCoprime.symm
    apply irreducible_X.coprime_iff_not_dvd.mpr
    rwa [X_dvd_iff,coeff_zero_eq_eval_zero]
  · rw [hT,natDegree_mul (pow_ne_zero _ X_ne_zero) ht,natDegree_X_pow] at hl
    omega

open scoped Classical
def cutStart (p : ℕ) [Fact p.Prime] (Q : ℤ[X]) (k r : ℕ) :=
  if h : ∃ H, Active p k r Q H then startIdx h.choose else 0

lemma cutStart_eq (hk : 0 < k) (h : Active p k r Q H) : cutStart p Q k r = startIdx H := by
  have he : ∃ H, Active p k r Q H := ⟨H,h⟩
  rw [cutStart,dif_pos he,he.choose_spec.unique h hk]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {p k r l : ℕ} [Fact p.Prime] {Q : ℤ[X]} {s t : Multiset ℕ} {u : ℝ}

def EdgeCover (s t : Multiset ℕ) (p g : ℕ) [Fact p.Prime] :=
  ∃ (m : ℕ) (f : ℕ → ℕ → ℕ), ∀ l < g,
    (m ≤ l ∧ CommonSize p (l+1-m) (red p (moved s)) (red p (moved t))) ∨
    ∃ k r, 0 < k ∧ k ≤ g ∧ 0 < r ∧ r ≤ padicValInt p ((radix s).eval 1) ∧
      r ≤ padicValInt p ((radix t).eval 1) ∧ f k r ≤ l ∧
      ∃ A B, Active p k r (moved s) A ∧ Active p k r (moved t) B ∧
        CommonSize p (l+1-f k r) A B

lemma MatchAt.edge_cover (h : MatchAt s t u) (p : ℕ) [Fact p.Prime] :
    EdgeCover s t p (minpoly ℤ u).natDegree := by
  let Q := (minpoly ℤ u).comp (X+1)
  have hm : (X+1 : ℤ[X]).Monic := by simpa using monic_X_add_C (1:ℤ)
  have hx : (X+1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1:ℤ)
  have hq : Q.Monic := (minpoly.monic h.integral).comp hm (by omega)
  have hd : Q.natDegree = (minpoly ℤ u).natDegree := by
    unfold Q
    rw [natDegree_comp,hx,mul_one]
  have hc : Q.coeff 0 = (minpoly ℤ u).eval 1 := by
    unfold Q
    rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_one,zero_add]
  have hn : Q.coeff 0 ≠ 0 := hc ▸ h.eval_one_ne
  have hs : Q ∣ moved s := moved_dvd h.left_dvd
  have ht : Q ∣ moved t := moved_dvd h.flip.left_dvd
  refine ⟨startIdx (red p Q),cutStart p Q,fun l hl => ?_⟩
  rw [← hd] at hl
  by_cases hle : startIdx (red p Q) ≤ l
  · left
    have hne : red p Q ≠ 0 := (hq.map _).ne_zero
    have hlt : l < (red p Q).natDegree := by rwa [red,hq.natDegree_map]
    exact ⟨hle,cut_size hne (Polynomial.map_dvd _ hs) (Polynomial.map_dvd _ ht) hlt⟩
  right
  have hv (i : ℕ) (hi : i ≤ l) (hne : Q.coeff i ≠ 0) :
      0 < padicValInt p (Q.coeff i) := by
    have hz : (red p Q).coeff i = 0 := by
      by_contra hh
      exact hle ((start_le hh).trans hi)
    rw [red,coeff_map,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    exact (ord_power hne).mp (by simpa using hz)
  obtain ⟨k,r,hk,hg,hr,he,H,hH,hhl,i,hi,hi'⟩ := cut_tilt hq hn hl hv
  rw [hc] at he
  obtain ⟨A,hA⟩ := active_exists p hk hr (moved_ne s)
  obtain ⟨B,hB⟩ := active_exists p hk hr (moved_ne t)
  refine ⟨k,r,hk,hg.trans hd.le,hr,he.trans (h.val_bound p),he.trans (h.flip.val_bound p),?_⟩
  rw [cutStart_eq hk hH]
  exact ⟨(start_le hi').trans hi,A,B,hA,hB,cut_size hH.1
    (hH.dvd hA hk hr (moved_ne s) hs) (hH.dvd hB hk hr (moved_ne t) ht) hhl⟩

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {p g b : ℕ} [Fact p.Prime] {s t : Multiset ℕ} {u : ℝ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {p k r t l : ℕ} [Fact p.Prime] {Q : ℤ[X]} {A : (ZMod p)[X]}

lemma Active.scale (h : Active p k r Q A) (ht : 0 < t) :
    Active p (t*k) (t*r) Q A := by
  obtain ⟨ha,a,hh⟩ := h
  refine ⟨ha,t*a,fun i => ?_⟩
  obtain ⟨m,b,hx,hm,hu⟩ := hh i
  refine ⟨m,b,hx,?_,?_⟩
  · rw [mul_assoc,mul_assoc,← mul_add]
    exact Nat.mul_le_mul_left t hm
  rw [mul_assoc,mul_assoc,← mul_add]
  simp only [Nat.mul_left_cancel_iff ht]
  exact hu

lemma Active.reduce (h : Active p k r Q A) (hk : 0 < k) (hr : 0 < r) (hq : Q ≠ 0) :
    ∃ x y, 0 < x ∧ x ≤ k ∧ 0 < y ∧ y ≤ r ∧ x.Coprime y ∧ Active p x y Q A := by
  obtain ⟨x,y,hxy,hx,hy⟩ := Nat.exists_coprime k r
  have hd := Nat.gcd_pos_of_pos_left r hk
  have h1 : 0 < x := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hx; omega
  have h2 : 0 < y := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hy; omega
  obtain ⟨B,hB⟩ := active_exists p h1 h2 hq
  have hs := hB.scale hd
  rw [mul_comm _ x,mul_comm _ y,← hx,← hy] at hs
  rw [h.unique hs hk]
  exact ⟨x,y,h1,(Nat.le_mul_of_pos_right x hd).trans hx.ge,
    h2,(Nat.le_mul_of_pos_right y hd).trans hy.ge,hxy,hB⟩

lemma primitive_cut (hm : Q.Monic) (hn : Q.coeff 0 ≠ 0)
    (hl : l < Q.natDegree) (hv : ∀ i ≤ l, Q.coeff i ≠ 0 → 0 < padicValInt p (Q.coeff i)) :
    ∃ k r, 0 < k ∧ k ≤ Q.natDegree ∧ 0 < r ∧ r ≤ padicValInt p (Q.coeff 0) ∧ k.Coprime r ∧
      ∃ H, Active p k r Q H ∧ l < H.natDegree ∧ ∃ i ≤ l, H.coeff i ≠ 0 := by
  obtain ⟨k,r,hk,hg,hr,he,H,hH,hh⟩ := cut_tilt hm hn hl hv
  obtain ⟨x,y,hx,hx',hy,hy',hc,ha⟩ := hH.reduce hk hr hm.ne_zero
  exact ⟨x,y,hx,hx'.trans hg,hy,hy'.trans he,hc,H,ha,hh⟩

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {p k r l : ℕ} [Fact p.Prime] {Q : ℤ[X]} {s t : Multiset ℕ} {u : ℝ}

def PrimitiveCover (s t : Multiset ℕ) (p g : ℕ) [Fact p.Prime] :=
  ∃ (m : ℕ) (f : ℕ → ℕ → ℕ), ∀ l < g,
    (m ≤ l ∧ CommonSize p (l+1-m) (red p (moved s)) (red p (moved t))) ∨
    ∃ k r, 0 < k ∧ k ≤ g ∧ 0 < r ∧ r ≤ padicValInt p ((radix s).eval 1) ∧
      r ≤ padicValInt p ((radix t).eval 1) ∧ k.Coprime r ∧ f k r ≤ l ∧
      ∃ A B, Active p k r (moved s) A ∧ Active p k r (moved t) B ∧
        CommonSize p (l+1-f k r) A B

lemma MatchAt.primitive_cover (h : MatchAt s t u) (p : ℕ) [Fact p.Prime] :
    PrimitiveCover s t p (minpoly ℤ u).natDegree := by
  let Q := (minpoly ℤ u).comp (X+1)
  have hm : (X+1 : ℤ[X]).Monic := by simpa using monic_X_add_C (1:ℤ)
  have hx : (X+1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1:ℤ)
  have hq : Q.Monic := (minpoly.monic h.integral).comp hm (by omega)
  have hd : Q.natDegree = (minpoly ℤ u).natDegree := by
    unfold Q
    rw [natDegree_comp,hx,mul_one]
  have hc : Q.coeff 0 = (minpoly ℤ u).eval 1 := by
    unfold Q
    rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_one,zero_add]
  have hn : Q.coeff 0 ≠ 0 := hc ▸ h.eval_one_ne
  have hs : Q ∣ moved s := moved_dvd h.left_dvd
  have ht : Q ∣ moved t := moved_dvd h.flip.left_dvd
  refine ⟨startIdx (red p Q),cutStart p Q,fun l hl => ?_⟩
  rw [← hd] at hl
  by_cases hle : startIdx (red p Q) ≤ l
  · left
    have hne : red p Q ≠ 0 := (hq.map _).ne_zero
    have hlt : l < (red p Q).natDegree := by rwa [red,hq.natDegree_map]
    exact ⟨hle,cut_size hne (Polynomial.map_dvd _ hs) (Polynomial.map_dvd _ ht) hlt⟩
  right
  have hv (i : ℕ) (hi : i ≤ l) (hne : Q.coeff i ≠ 0) :
      0 < padicValInt p (Q.coeff i) := by
    have hz : (red p Q).coeff i = 0 := by
      by_contra hh
      exact hle ((start_le hh).trans hi)
    rw [red,coeff_map,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    exact (ord_power hne).mp (by simpa using hz)
  obtain ⟨k,r,hk,hg,hr,he,hcop,H,hH,hhl,i,hi,hi'⟩ := primitive_cut hq hn hl hv
  rw [hc] at he
  obtain ⟨A,hA⟩ := active_exists p hk hr (moved_ne s)
  obtain ⟨B,hB⟩ := active_exists p hk hr (moved_ne t)
  refine ⟨k,r,hk,hg.trans hd.le,hr,he.trans (h.val_bound p),he.trans (h.flip.val_bound p),hcop,?_⟩
  rw [cutStart_eq hk hH]
  exact ⟨(start_le hi').trans hi,A,B,hA,hB,cut_size hH.1
    (hH.dvd hA hk hr (moved_ne s) hs) (hH.dvd hB hk hr (moved_ne t) ht) hhl⟩

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology

variable {p g b : ℕ} [Fact p.Prime] {s t : Multiset ℕ} {u : ℝ}

lemma PrimitiveCover.total (hc : PrimitiveCover s t p g)
    (E : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℕ)
    (h0 : ∀ i, CommonSize p i (red p (moved s)) (red p (moved t)) → i ≤ b)
    (he : ∀ k r i, 0 < k → k ≤ g → 0 < r → r ≤ padicValInt p ((radix s).eval 1) →
      r ≤ padicValInt p ((radix t).eval 1) → k.Coprime r → 0 < i → ∀ A B,
      Active p k r (moved s) A → Active p k r (moved t) B →
      CommonSize p i A B → (k,r) ∈ E ∧ i ≤ w (k,r)) :
    g ≤ b + ∑ z ∈ E, w z := by
  obtain ⟨m,f,h⟩ := hc
  let F := fun z : ℕ × ℕ => Finset.Ico (f z.1 z.2) (f z.1 z.2+w z)
  have hsub : Finset.range g ⊆ Finset.Ico m (m+b) ∪ E.biUnion F := by
    intro l hl
    rw [Finset.mem_union,Finset.mem_Ico,Finset.mem_biUnion]
    rcases h l (Finset.mem_range.mp hl) with ⟨hlm,hh⟩ | ⟨k,r,hk,hg,hr,hs,ht,hcop,hf,A,B,ha,hb,hh⟩
    · have := h0 _ hh
      exact Or.inl ⟨hlm,by omega⟩
    obtain ⟨hz,hw⟩ := he k r (l+1-f k r) hk hg hr hs ht hcop (by omega) A B ha hb hh
    exact Or.inr ⟨(k,r),hz,Finset.mem_Ico.mpr ⟨hf,by dsimp; omega⟩⟩
  have hh := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_biUnion_le) _))
  simpa [F,Nat.card_Ico] using hh

lemma MatchAt.primitive_total (h : MatchAt s t u)
    (E : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℕ)
    (h0 : ∀ i, CommonSize p i (red p (moved s)) (red p (moved t)) → i ≤ b)
    (he : ∀ k r i, 0 < k → k+3 ≤ s.sum → 0 < r → r ≤ padicValInt p ((radix s).eval 1) →
      r ≤ padicValInt p ((radix t).eval 1) → k.Coprime r → 0 < i → ∀ A B,
      Active p k r (moved s) A → Active p k r (moved t) B →
      CommonSize p i A B → (k,r) ∈ E ∧ i ≤ w (k,r)) :
    (minpoly ℤ u).natDegree ≤ b + ∑ z ∈ E, w z := by
  have hd := h.degree_bounds
  exact (h.primitive_cover p).total E w h0 (fun k r i hk hg => he k r i hk (by omega))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma vertical_support (S : Finset ℕ) (v : ℕ → ℕ) {l d : ℕ}
    (h0 : 0 ∈ S) (hd : d ∈ S) (hv : v d = 0) (hl : l < v 0) :
    ∃ i ∈ S, ∃ j ∈ S, i < j ∧ v j ≤ l ∧ l < v i ∧
      ∀ x ∈ S, (j-i)*v i+(v i-v j)*i ≤ (j-i)*v x+(v i-v j)*x := by
  let T := S.image v
  let w := fun (y : ℕ) => sInf {x | x ∈ S ∧ v x = y}
  have hy (y : ℕ) (h : y ∈ T) : w y ∈ S ∧ v (w y) = y := by
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    exact Nat.sInf_mem (s := {x | x ∈ S ∧ v x = y}) ⟨i,hi,he⟩
  have hw (x : ℕ) (h : x ∈ S) : w (v x) ≤ x :=
    Nat.sInf_le (s := {i | i ∈ S ∧ v i = v x}) ⟨h,rfl⟩
  have ht : 0 ∈ T := Finset.mem_image.mpr ⟨d,hd,hv⟩
  have htop : v 0 ∈ T := Finset.mem_image_of_mem _ h0
  have hz : w (v 0) = 0 := Nat.eq_zero_of_le_zero (hw _ h0)
  have hpos (y : ℕ) (h : y ∈ T) (hy' : y < l+1) : 0 < w y := by
    have he := (hy y h).2
    by_contra! hle
    rw [Nat.eq_zero_of_le_zero hle] at he
    omega
  obtain ⟨a,ha,b,hb,hal,hbl,hab,hline⟩ := supporting_cut T w ht htop hz
    (Nat.succ_pos l) hl hpos
  obtain ⟨hi,hi'⟩ := hy b hb
  obtain ⟨hj,hj'⟩ := hy a ha
  refine ⟨w b,hi,w a,hj,hab,by omega,by omega,?_⟩
  have he : (w a-w b)*b + (b-a)*w b = (b-a)*w a+(w a-w b)*a := by
    have e1 : w a-w b+w b=w a := by omega
    have e2 : b-a+a=b := by omega
    generalize hx : w a - w b = k at *
    generalize hr : b-a = r at *
    rw [← e1,← e2]
    ring
  intro x hx
  rw [hi',hj',he,add_comm _ ((b-a)*x)]
  exact (hline _ (Finset.mem_image_of_mem _ hx)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hw x hx)) _)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {p k r l : ℕ} [Fact p.Prime] {Q : ℤ[X]} {A : (ZMod p)[X]}

lemma vertical_cut (hm : Q.Monic) (hn : Q.coeff 0 ≠ 0)
    (hl : l < padicValInt p (Q.coeff 0)) :
    ∃ k r, 0 < k ∧ k ≤ Q.natDegree ∧ 0 < r ∧ r ≤ padicValInt p (Q.coeff 0) ∧ k.Coprime r ∧
      ∃ H, Active p k r Q H ∧ ∃ i j, i < j ∧ H.coeff i ≠ 0 ∧ H.coeff j ≠ 0 ∧
        padicValInt p (Q.coeff j) ≤ l ∧ l < padicValInt p (Q.coeff i) := by
  let v := fun i => padicValInt p (Q.coeff i)
  have hd : v Q.natDegree = 0 := by
    unfold v
    rw [hm.coeff_natDegree,padicValInt.eq_zero_of_not_dvd (by
      exact_mod_cast (Fact.out : p.Prime).not_dvd_one)]
  have h0 := mem_support_iff.mpr hn
  obtain ⟨i,hi,j,hj,hij,hjl,hil,hh⟩ := vertical_support Q.support v h0
    (mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hm.ne_zero)) hd hl
  let k := j-i
  let r := v i-v j
  let a := k*v i+r*i
  have hk : 0 < k := by unfold k; omega
  have hr : 0 < r := by unfold r; omega
  have ht := hh 0 h0
  change k*v i+r*i ≤ k*v 0+r*0 at ht
  have hj' := mem_support_iff.mp hj
  have hi' := mem_support_iff.mp hi
  have hle : k ≤ Q.natDegree := (Nat.sub_le j i).trans (le_natDegree_of_ne_zero hj')
  have hr' : r ≤ v 0 := by
    have he : k*v i ≤ k*v 0 := by omega
    exact (Nat.sub_le (v i) _).trans (Nat.le_of_mul_le_mul_left he hk)
  have he : k*v j+r*j=a := by
    have hh1 : j=i+k := by unfold k; omega
    have hh2 : v i=v j+r := by unfold r; omega
    change k*v j+r*j=k*v i+r*i
    rw [hh2,hh1]
    ring
  have ha : ∀ x, Q.coeff x ≠ 0 → a ≤ k*padicValInt p (Q.coeff x)+r*x :=
    fun x hx => hh x (mem_support_iff.mpr hx)
  have hu := tilted_active hk hr ha hi' rfl
  obtain ⟨x,y,hx,hx',hy,hy',hc,hactive⟩ := hu.reduce hk hr hm.ne_zero
  exact ⟨x,y,hx,hx'.trans hle,hy,hy'.trans hr',hc,_,hactive,i,j,hij,
    tilted_ne hr hi' rfl,tilted_ne hr hj' he,hjl,hil⟩

lemma Slice.exact_weight {x : ℤ} {y : ZMod p} {a i : ℕ}
    (h : Slice p k a i x y) (hk : 0 < k) (hy : y ≠ 0) :
    k*padicValInt p x+i=a := by
  have hx : x ≠ 0 := by
    intro he
    rw [he] at h
    exact hy (h.unique hk (slice_zero p k a i hk))
  have hle : a ≤ k*padicValInt p x+i := by
    obtain ⟨m,b,hx',hm,_⟩ := h
    have hv := (ord_power hx).mp (show (p:ℤ)^m ∣ x from ⟨b,hx'⟩)
    exact hm.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hv) _)
  by_contra hne
  have hd : (p:ℤ)^padicValInt p x ∣ x := (ord_power hx).mpr le_rfl
  exact hy (h.unique hk ⟨_,_,(Int.mul_ediv_cancel' hd).symm,hle,by rw [if_neg hne]⟩)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {p k r l i j : ℕ} [Fact p.Prime] {Q : ℤ[X]} {A B H : (ZMod p)[X]}

open scoped Classical

def lowVal (p : ℕ) [Fact p.Prime] (Q : ℤ[X]) (k r : ℕ) :=
  if h : ∃ H, Active p k r Q H then padicValInt p (Q.coeff h.choose.natDegree) else 0

lemma lowVal_eq (hk : 0 < k) (h : Active p k r Q H) :
    lowVal p Q k r = padicValInt p (Q.coeff H.natDegree) := by
  have he : ∃ H, Active p k r Q H := ⟨H,h⟩
  rw [lowVal,dif_pos he,he.choose_spec.unique h hk]

lemma Active.vertical_width (h : Active p k r Q H) (hk : 0 < k)
    (hij : i < j) (hi : H.coeff i ≠ 0) (hj : H.coeff j ≠ 0)
    (hjl : padicValInt p (Q.coeff j) ≤ l) (hil : l < padicValInt p (Q.coeff i))
    (ha : H ∣ A) (hb : H ∣ B) :
    lowVal p Q k r ≤ l ∧ ∃ w, 0 < w ∧ CommonSize p w A B ∧
      k * (l+1-lowVal p Q k r) ≤ r*w := by
  rw [lowVal_eq hk h]
  obtain ⟨hn,a,hh⟩ := h
  have htop := (hh _).exact_weight hk (leadingCoeff_ne_zero.mpr hn)
  change k*padicValInt p (Q.coeff H.natDegree)+r*H.natDegree=a at htop
  have hi' := (hh i).exact_weight hk hi
  have hj' := (hh j).exact_weight hk hj
  have hlow := start_le hi
  have hhigh := le_natDegree_of_ne_zero hj
  have hsize := cut_size hn ha hb (l := H.natDegree-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hsize
  refine ⟨?_,_,by omega,hsize,?_⟩
  · have hv := Nat.mul_le_mul_left r hhigh
    have hx : k*padicValInt p (Q.coeff H.natDegree) ≤ k*padicValInt p (Q.coeff j) := by omega
    exact (Nat.le_of_mul_le_mul_left hx hk).trans hjl
  · rw [Nat.mul_sub,Nat.mul_sub]
    have := Nat.mul_le_mul_left r hlow
    have := Nat.mul_le_mul_left k (show l+1 ≤ padicValInt p (Q.coeff i) from hil)
    omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {p : ℕ} [Fact p.Prime] {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.vertical_total (h : MatchAt s t u) (p : ℕ) [Fact p.Prime]
    (E : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℕ)
    (he : ∀ k r i, 0 < k → k+3 ≤ s.sum → 0 < r → r ≤ padicValInt p ((radix s).eval 1) →
      r ≤ padicValInt p ((radix t).eval 1) → k.Coprime r → 0 < i → ∀ A B,
      Active p k r (moved s) A → Active p k r (moved t) B →
      CommonSize p i A B → (k,r) ∈ E ∧ i ≤ w (k,r)) :
    padicValInt p ((minpoly ℤ u).eval 1) ≤ ∑ z ∈ E, z.2 * w z / z.1 := by
  let Q := (minpoly ℤ u).comp (X+1)
  have hm : (X+1 : ℤ[X]).Monic := by simpa using monic_X_add_C (1:ℤ)
  have hx : (X+1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1:ℤ)
  have hq : Q.Monic := (minpoly.monic h.integral).comp hm (by omega)
  have hd : Q.natDegree = (minpoly ℤ u).natDegree := by
    unfold Q
    rw [natDegree_comp,hx,mul_one]
  have hc : Q.coeff 0 = (minpoly ℤ u).eval 1 := by
    unfold Q
    rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_one,zero_add]
  have hn : Q.coeff 0 ≠ 0 := hc ▸ h.eval_one_ne
  have hs : Q ∣ moved s := moved_dvd h.left_dvd
  have ht : Q ∣ moved t := moved_dvd h.flip.left_dvd
  let f := fun z : ℕ × ℕ => lowVal p Q z.1 z.2
  let F := fun z : ℕ × ℕ => Finset.Ico (f z) (f z+z.2*w z/z.1)
  have hsub : Finset.range (padicValInt p (Q.coeff 0)) ⊆ E.biUnion F := by
    intro l hl
    obtain ⟨k,r,hk,hg,hr,hv,hcop,H,hH,i,j,hij,hi,hj,hjl,hil⟩ :=
      vertical_cut hq hn (Finset.mem_range.mp hl)
    rw [hc] at hv
    obtain ⟨A,hA⟩ := active_exists p hk hr (moved_ne s)
    obtain ⟨B,hB⟩ := active_exists p hk hr (moved_ne t)
    obtain ⟨hlow,b,hh,hsz,hb⟩ := hH.vertical_width hk hij hi hj hjl hil
      (hH.dvd hA hk hr (moved_ne s) hs) (hH.dvd hB hk hr (moved_ne t) ht)
    have hdeg := h.degree_bounds
    obtain ⟨hz,hw⟩ := he k r b hk (by omega) hr (hv.trans (h.val_bound p))
      (hv.trans (h.flip.val_bound p)) hcop hh A B hA hB hsz
    have hx' : l+1-lowVal p Q k r ≤ r*w (k,r) / k := by
      rw [Nat.le_div_iff_mul_le hk,mul_comm]
      exact hb.trans (Nat.mul_le_mul_left r hw)
    exact Finset.mem_biUnion.mpr ⟨(k,r),hz,Finset.mem_Ico.mpr ⟨hlow,by dsimp [f]; omega⟩⟩
  have hh := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  simpa [F,Nat.card_Ico,hc] using hh

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def jet (P : ℝ[X]) (x : ℝ) (i : ℕ) := (taylor x P).coeff i

def Divided (P Q : ℝ[X]) (x : ℝ) := P = C (P.eval x) + (X-C x)*Q

lemma divide_at (P : ℝ[X]) (x : ℝ) : ∃ Q, Divided P Q x := by
  refine ⟨P /ₘ (X-C x),?_⟩
  rw [Divided,← modByMonic_X_sub_C_eq_C_eval,modByMonic_add_div]

variable {P Q : ℝ[X]} {x y R A E : ℝ}

lemma Divided.expand (h : Divided P Q x) (y : ℝ) :
    taylor y P = C (P.eval x) + (X*taylor y Q + C (y-x)*taylor y Q) := by
  conv_lhs => rw [h]
  rw [map_add,taylor_C,taylor_mul,map_sub,taylor_X,taylor_C,map_sub]
  ring

lemma Divided.zero (h : Divided P Q x) (y : ℝ) :
    jet P y 0 = jet P x 0 + (y-x)*jet Q y 0 := by
  unfold jet
  rw [h.expand,coeff_add,coeff_add,coeff_C_zero,coeff_X_mul_zero,zero_add,coeff_C_mul,taylor_coeff_zero x]

lemma Divided.succ (h : Divided P Q x) (y : ℝ) (n : ℕ) :
    jet P y (n+1) = jet Q y n + (y-x)*jet Q y (n+1) := by
  unfold jet
  rw [h.expand,coeff_add,coeff_add,coeff_C,if_neg (by omega),zero_add,coeff_X_mul,coeff_C_mul]

lemma Divided.same (h : Divided P Q x) (n : ℕ) :
    jet P x (n+1) = jet Q x n := by rw [h.succ,sub_self,zero_mul,add_zero]

lemma Divided.near (h : Divided P Q x) (hx : |jet P x 0| ≤ E)
    (hxy : 4 ≤ |y-x|) {n : ℕ} (hy : ∀ i ≤ n, |jet P y i| ≤ E) : |jet Q y n| ≤ E := by
  have hE := (abs_nonneg _).trans hx
  induction n with
  | zero =>
    have hh : (y-x)*jet Q y 0 = jet P y 0 - jet P x 0 := by rw [h.zero]; ring
    have hl := (abs_sub (jet P y 0) (jet P x 0)).trans (add_le_add (hy 0 le_rfl) hx)
    rw [← hh,abs_mul] at hl
    linarith [mul_le_mul_of_nonneg_right hxy (abs_nonneg (jet Q y 0))]
  | succ n ih =>
    have hh : (y-x)*jet Q y (n+1) = jet P y (n+1)-jet Q y n := by rw [h.succ]; ring
    have hl := (abs_sub (jet P y (n+1)) (jet Q y n)).trans
      (add_le_add (hy _ le_rfl) (ih fun i hi => hy i (by omega)))
    rw [← hh,abs_mul] at hl
    linarith [mul_le_mul_of_nonneg_right hxy (abs_nonneg (jet Q y (n+1)))]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {P Q : ℝ[X]} {x y R A E W U : ℝ}

lemma Divided.wide (h : Divided P Q x) (hR : 0 < R) (hxy : 2*|y-x| ≤ R)
    (hy : ∀ i, |jet P y i| *R^i ≤ A) (n : ℕ) : |jet Q y n| *R^n ≤ 2/R*A := by
  have hA : 0 ≤ A := le_trans (by positivity) (hy 0)
  suffices hh : ∀ u i : ℕ, (taylor y Q).natDegree < i+u →
      |jet Q y i| *R^i ≤ 2/R*A from hh ((taylor y Q).natDegree+1) n (by omega)
  intro u
  induction u with
  | zero =>
    intro i hi
    rw [jet,coeff_eq_zero_of_natDegree_lt (by omega),abs_zero,zero_mul]
    positivity
  | succ u ih =>
    intro i hi
    have hl := ih (i+1) (by omega)
    have hle : |jet Q y i| ≤ |jet P y (i+1)| + |y-x| *|jet Q y (i+1)| := by
      rw [← abs_mul]
      apply le_trans _ (abs_sub _ _)
      rw [h.succ,add_sub_cancel_right]
    have hh := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ R^(i+1))
    have hb := mul_le_mul_of_nonneg_left hl (abs_nonneg (y-x))
    have hc := mul_le_mul_of_nonneg_right hxy (by positivity : 0 ≤ A/R)
    rw [div_mul_eq_mul_div,le_div_iff₀ hR]
    rw [add_mul] at hh
    have hw := hy (i+1)
    rw [pow_succ] at hh hw hb
    rw [show 2/R*A=2*(A/R) by ring] at hb
    linarith [show R*(A/R) = A by field_simp]

lemma Divided.restore (h : Divided P Q x) (hW : |y-x| ≤ W)
    (hx : |jet P x 0| ≤ U) (hy : ∀ i, |jet Q y i| ≤ U)
    (n : ℕ) : |jet P y n| ≤ (W+1)*U := by
  have hW' := (abs_nonneg _).trans hW
  cases n with
  | zero =>
    rw [h.zero]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,add_mul,one_mul]
    linarith [mul_le_mul hW (hy 0) (abs_nonneg _) hW']
  | succ i =>
    rw [h.succ]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul]
    linarith [hy i,mul_le_mul hW (hy (i+1)) (abs_nonneg _) hW']

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {P : ℝ[X]} {y R A E W : ℝ}

lemma jet_interpolation {ι : Type} [Fintype ι] (z : ι → ℝ)
    (hsep : ∀ i j, i ≠ j → 4 ≤ |z i-z j|) (hW : 1 ≤ W) (hR : 2*W ≤ R)
    (hz : ∀ i, |y-z i| + 1 ≤ W) (he : 0 ≤ E)
    (D : ℕ) (u : ι → ℕ) (hD : ∑ i, u i = D)
    (hu : ∀ i j, j < u i → |jet P (z i) j| ≤ E)
    (hy : ∀ i, |jet P y i| * R^i ≤ A) :
    ∀ n, |jet P y n| ≤ W^D * ((2/R)^D*A+E) := by
  classical
  have hR' : 1 ≤ R := by linarith
  induction D generalizing P u A with
  | zero =>
    intro n
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR')).trans
      ((hy n).trans (le_add_of_nonneg_right he))
  | succ D ih =>
    have hx : ∃ i, 0 < u i := by
      by_contra! hx
      have hh : ∑ i, u i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hx i)
      omega
    obtain ⟨i,hi⟩ := hx
    let v := fun j => if j=i then u j-1 else u j
    have hv : ∑ j, v j = D := by
      have hh : (∑ j, v j) + ∑ j : ι, (if j=i then 1 else 0 : ℕ) = ∑ j, u j := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        unfold v
        split <;> subst_vars <;> omega
      simp at hh
      omega
    obtain ⟨Q,hq⟩ := divide_at P (z i)
    have hx0 := hu i 0 hi
    have hv' (j : ι) (m : ℕ) (hm : m < v j) : |jet Q (z j) m| ≤ E := by
      by_cases hh : j=i
      · subst j
        simp [v] at hm
        rw [← hq.same]
        exact hu i _ (by omega)
      simp [v,hh] at hm
      exact hq.near hx0 (hsep j i hh) (fun k hk => hu j k (by omega))
    have hh := hq.wide (by linarith : 0 < R) (y := y) (by linarith [hz i]) hy
    have hle := ih v hv hv' hh
    have hA : 0 ≤ A := le_trans (by positivity) (hy 0)
    have hE : E ≤ W^D * ((2/R)^D*(2/R*A)+E) :=
      le_trans (le_add_of_nonneg_left (by positivity))
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hW))
    intro n
    have hm := hq.restore (le_sub_iff_add_le.mpr (hz i)) (hx0.trans hE) hle n
    apply hm.trans
    exact le_of_eq (by rw [pow_succ,pow_succ]; ring)

lemma jet_grid {L M : ℕ} (z : Fin L → ℝ)
    (hsep : ∀ i j, i ≠ j → 4 ≤ |z i-z j|) (hW : 1 ≤ W) (hR : 2*W ≤ R)
    (hz : ∀ i, |y-z i| + 1 ≤ W) (he : 0 ≤ E)
    (hu : ∀ i j, j < M → |jet P (z i) j| ≤ E)
    (hy : ∀ i, |jet P y i| * R^i ≤ A) (n : ℕ) :
    |jet P y n| ≤ W^(L*M) * ((2/R)^(L*M)*A+E) :=
  jet_interpolation z hsep hW hR hz he _ (fun _ => M) (by simp) hu hy n

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma nat_box {ι τ : Type} [Fintype ι] [Fintype τ] {C K V : ℕ} (A : ι → τ → ℕ)
    (ha : ∀ i j, A i j ≤ K) (hv : Fintype.card ι * (C*K) < V)
    (hc : V^(Fintype.card τ) < C^(Fintype.card ι)) :
    ∃ c : ι → ℤ, c ≠ 0 ∧ (∀ i, (c i).natAbs ≤ C) ∧
      ∀ j, ∑ i, c i * (A i j : ℤ) = 0 := by
  classical
  have hsum (x : ι → Fin C) (j : τ) : ∑ i, (x i).val * A i j < V := by
    refine lt_of_le_of_lt (Finset.sum_le_sum (g := fun _ => C*K)
      (fun i _ => Nat.mul_le_mul (x i).isLt.le (ha i j))) ?_
    simpa using hv
  let F := fun (x : ι → Fin C) (j : τ) => (⟨_,hsum x j⟩ : Fin V)
  obtain ⟨x,y,hxy,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F
    (by simpa only [Fintype.card_fun,Fintype.card_fin] using hc)
  refine ⟨fun i => ((x i).val : ℤ)-(y i).val,?_,?_,?_⟩
  · intro hz
    apply hxy
    funext i
    have := congrFun hz i
    simp at this
    exact Fin.ext (by omega)
  · intro i
    have := (x i).isLt
    have := (y i).isLt
    dsimp only
    omega
  · intro j
    have hh : ∑ i, (x i).val * A i j = ∑ i, (y i).val * A i j :=
      congrArg Fin.val (congrFun he j)
    simp only [sub_mul,Finset.sum_sub_distrib,sub_eq_zero]
    exact_mod_cast hh

lemma aux_box {ι : Type} [Fintype ι] {B M : ℕ} (A : ι → ℕ → ℕ → ℕ)
    (hB : 2 ≤ B) (hM : 0 < M) (hJ : Fintype.card ι = 1024*M)
    (hJ' : Fintype.card ι ≤ B^M)
    (ha : ∀ i l m, l < 128 → m < M → A i l m ≤ B^(13*M)) :
    ∃ c : ι → ℤ, c ≠ 0 ∧ (∀ i, (c i).natAbs ≤ B^(4*M)) ∧
      ∀ l m, l < 128 → m < M → ∑ i, c i * (A i l m : ℤ) = 0 := by
  have hv : Fintype.card ι * (B^(4*M)*B^(13*M)) < B^(20*M) := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ hJ') ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_lt_pow_right hB (by omega)
  have hc : (B^(20*M))^(Fintype.card (Fin 128 × Fin M)) < (B^(4*M))^(Fintype.card ι) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hJ,← pow_mul,← pow_mul]
    apply Nat.pow_lt_pow_right hB
    nlinarith [sq_pos_of_pos hM]
  obtain ⟨c,hc,hb,hh⟩ := nat_box (fun i (z : Fin 128 × Fin M) => A i z.1 z.2)
    (fun i z => ha i _ _ z.1.isLt z.2.isLt) hv hc
  exact ⟨c,hc,hb,fun l m hl hm => hh (⟨l,hl⟩,⟨m,hm⟩)⟩

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def sizeM (B : ℕ) := B^4
def sizeN (B : ℕ) := 32*B^2

structure GapBase (B a : ℕ) : Prop where
  big : 2^64 ≤ B
  low : B^8 ≤ a
  top : a ≤ B^9

variable {B a : ℕ}

lemma GapBase.bmin (h : GapBase B a) : 2 ≤ B := by have := h.big; omega
lemma GapBase.bpos (h : GapBase B a) : 0 < B := by have := h.bmin; omega
lemma GapBase.apos (h : GapBase B a) : 0 < a :=
  lt_of_lt_of_le (by have := h.bpos; positivity) h.low

lemma GapBase.amin (h : GapBase B a) : 65536 ≤ a := by
  have := (Nat.le_self_pow (by decide : 8 ≠ 0) B).trans h.low
  have := h.big
  omega

lemma GapBase.mmin (h : GapBase B a) : 65536 ≤ sizeM B := by
  have hh := Nat.le_self_pow (by decide : 4 ≠ 0) B
  have := h.big
  unfold sizeM; omega

lemma GapBase.mpos (h : GapBase B a) : 0 < sizeM B := by have := h.mmin; omega

lemma GapBase.length_bound (h : GapBase B a) : 65536*sizeN B ≤ sizeM B := by
  have hh : 65536*32 ≤ B^2 := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) B
    have := h.big
    omega
  rw [sizeN,← mul_assoc,sizeM,show B^4=B^2*B^2 by ring]
  exact Nat.mul_le_mul_right _ hh

lemma GapBase.card_bound (h : GapBase B a) : 1024*sizeM B ≤ B^(sizeM B) := by
  have hh : 1024 ≤ B := by have := h.big; omega
  calc
    _ ≤ B * sizeM B := Nat.mul_le_mul_right _ hh
    _ = B^5 := by rw [sizeM]; ring
    _ ≤ _ := Nat.pow_le_pow_right h.bpos (by have := h.mmin; omega)

lemma GapBase.exponent_bound (h : GapBase B a) : 2*a*sizeN B ≤ B^12 := by
  have h64 : 64 ≤ B := by have := h.big; omega
  rw [sizeN,show 2*a*(32*B^2)=64*a*B^2 by ring,show B^12=B*B^9*B^2 by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h64 h.top)

lemma GapBase.table_bound (h : GapBase B a) {s t l m : ℕ} (hs : s ≤ 2*a*sizeN B)
    (ht : t ≤ B^(sizeN B)) (hl : l < 65536) :
    s.choose m * t^l ≤ B^(12*m+sizeM B) := by
  rw [pow_add]
  apply Nat.mul_le_mul
  · rw [pow_mul]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (hs.trans h.exponent_bound) _)
  · refine (Nat.pow_le_pow_left ht _).trans ?_
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right h.bpos ((Nat.mul_le_mul_right _ hl.le).trans h.length_bound)

lemma GapBase.table_box (h : GapBase B a) {ι : Type} [Fintype ι] (s t : ι → ℕ)
    (hj : Fintype.card ι = 1024*sizeM B)
    (hs : ∀ i, s i ≤ 2*a*sizeN B) (ht : ∀ i, t i ≤ B^sizeN B) :
    ∃ c : ι → ℤ, c ≠ 0 ∧ (∀ i, (c i).natAbs ≤ B^(4*sizeM B)) ∧
      ∀ l m, l < 128 → m < sizeM B → ∑ i, c i * (((s i).choose m * (t i)^l : ℕ) : ℤ) = 0 := by
  apply aux_box _ h.bmin h.mpos hj (hj.le.trans h.card_bound)
  intro i l m hl hm
  exact (h.table_bound (hs i) (ht i) (by omega : l < 65536)).trans
    (Nat.pow_le_pow_right h.bpos (by omega))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def gridNode (a : ℕ) (q : ℝ) (l : ℕ) := 4*(a:ℝ)*(q^l-1)

def unitPoly (a n : ℕ) : ℝ[X] :=
  C (((4*(a:ℝ))⁻¹)^n)*(X+C (4*(a:ℝ)))^n

lemma unit_jet (a n : ℕ) (q : ℝ) (l m : ℕ) :
    jet (unitPoly a n) (gridNode a q l) m =
    ((4*(a:ℝ))⁻¹)^n * ((4*a*q^l)^(n-m) * n.choose m) := by
  rw [jet,unitPoly,taylor_mul,taylor_C,coeff_C_mul,taylor_apply,pow_comp,
    add_comp,X_comp,C_comp,add_assoc,← map_add,coeff_X_add_C_pow]
  rw [show gridNode a q l + 4*(a:ℝ) = 4*(a:ℝ)*q^l by rw [gridNode]; ring]

lemma scaled_unit {a : ℕ} (ha : 0 < a) (n : ℕ) (q : ℝ) (l m : ℕ) :
    (4*(a:ℝ)*q^l)^m * jet (unitPoly a n) (gridNode a q l) m =
      (n.choose m : ℝ) * (q^n)^l := by
  rw [unit_jet]
  by_cases hm : m ≤ n
  · rw [show ∀ x y z w : ℝ, x*(y*(z*w))=w*(y*(x*z)) by intros; ring,
      ← pow_add,Nat.add_sub_of_le hm,← mul_pow,
      inv_mul_cancel_left₀ (by positivity),← pow_mul,← pow_mul,mul_comm l n]
  simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hm)]

lemma unit_bound {a : ℕ} (ha : 0 < a) (n : ℕ) {q R : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ R)
    (l m : ℕ) :
    |jet (unitPoly a n) (gridNode a q l) m| * R^m ≤ (q^l + R/(4*a))^n := by
  rw [unit_jet,abs_of_nonneg (by positivity)]
  by_cases hm : m ≤ n
  · have hx := Finset.single_le_sum (f := fun i => R^i * (4*(a:ℝ)*q^l)^(n-i) * n.choose i)
      (fun i _ => by positivity) (Finset.mem_range.mpr (show m<n+1 by omega))
    rw [← add_pow] at hx
    have hh := mul_le_mul_of_nonneg_left hx (show 0 ≤ ((4*(a:ℝ))⁻¹)^n by positivity)
    rw [← mul_pow,show (4*(a:ℝ))⁻¹ * (R+4*a*q^l) = q^l + R/(4*a) by field_simp; ring] at hh
    exact le_trans (le_of_eq (by ring)) hh
  rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hm),Nat.cast_zero,mul_zero,mul_zero,zero_mul]
  positivity

variable {ι : Type} [Fintype ι]

def gridPoly (a : ℕ) (s : ι → ℕ) (c : ι → ℤ) :=
  ∑ i, C (c i : ℝ) * unitPoly a (s i)

lemma grid_jet (a : ℕ) (s : ι → ℕ) (c : ι → ℤ) (x : ℝ) (m : ℕ) :
    jet (gridPoly a s c) x m = ∑ i, (c i : ℝ) * jet (unitPoly a (s i)) x m := by
  simp only [gridPoly,jet,map_sum,finsetSum_coeff,taylor_mul,taylor_C,coeff_C_mul]

lemma scaled_grid {a : ℕ} (ha : 0 < a) (s : ι → ℕ) (c : ι → ℤ) (q : ℝ) (l m : ℕ) :
    (4*(a:ℝ)*q^l)^m * jet (gridPoly a s c) (gridNode a q l) m =
      ∑ i, (c i : ℝ) * ((s i).choose m * (q^(s i))^l) := by
  rw [grid_jet,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm,scaled_unit ha]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

structure GapRoot (B a : ℕ) (q : ℝ) : Prop extends GapBase B a where
  pos : 0 < q
  eq : q^a = 5

variable {B a l i j : ℕ} {q : ℝ}

lemma GapRoot.step (h : GapRoot B a q) : 1 ≤ (a:ℝ)*(q-1) ∧ (a:ℝ)*(q-1) ≤ 4 := by
  have ha : 0 < (a:ℝ) := by exact_mod_cast h.apos
  have hq : 1+1/(a:ℝ) < q := by
    apply (pow_lt_pow_iff_left₀ (by positivity) h.pos.le h.apos.ne').mp
    have he : 1+1/(a:ℝ) ≤ Real.exp (1/a) := by linarith [Real.add_one_le_exp (1/(a:ℝ))]
    refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) he a) ?_
    rw [← Real.exp_nat_mul,mul_one_div_cancel ha.ne',h.eq]
    linarith [Real.exp_one_lt_three]
  have hx := one_add_mul_le_pow (by linarith [h.pos] : -2 ≤ q-1) a
  rw [show 1+(q-1)=q by ring,h.eq] at hx
  exact ⟨by rw [mul_comm,← div_le_iff₀ ha]; linarith,by linarith⟩

lemma GapRoot.one (h : GapRoot B a q) : 1 ≤ q := by
  by_contra! he
  have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) a) (sub_nonpos.mpr he.le)
  linarith [h.step.1]

lemma GapRoot.smallpow (h : GapRoot B a q) (hl : l < 65536) : q^l ≤ 5 :=
  (pow_le_pow_right₀ h.one (hl.le.trans h.amin)).trans h.eq.le

lemma GapRoot.upper (h : GapRoot B a q) (hl : l < 65536) :
    (a:ℝ)*(q^l-1) ≤ 20*l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have he := mul_le_mul h.step.2 (h.smallpow (l := l) (by omega))
      (pow_nonneg h.pos.le l) (by norm_num)
    rw [pow_succ,Nat.cast_succ]
    linarith [ih (by omega)]

lemma GapRoot.space (h : GapRoot B a q) (hij : i < j) :
    4 ≤ gridNode a q j - gridNode a q i := by
  have hx := pow_le_pow_right₀ h.one hij
  have hh := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) a)
  rw [pow_succ] at hh
  have ht := mul_le_mul_of_nonneg_right (one_le_pow₀ h.one (n := i))
    (le_trans zero_le_one h.step.1)
  unfold gridNode
  linarith [h.step.1]

lemma GapRoot.sep (h : GapRoot B a q) (hne : i ≠ j) :
    4 ≤ |gridNode a q i - gridNode a q j| := by
  rcases lt_or_gt_of_ne hne with hx|hx
  · rw [abs_sub_comm]
    exact (h.space hx).trans (le_abs_self _)
  exact (h.space hx).trans (le_abs_self _)

lemma GapRoot.bounded (h : GapRoot B a q) (hl : l < 65536) :
    0 ≤ gridNode a q l ∧ gridNode a q l ≤ 2^23 := by
  have hm : (l:ℝ) < 65536 := by exact_mod_cast hl
  unfold gridNode
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ h.one)),
    by linarith [h.upper hl]⟩

lemma GapRoot.distance (h : GapRoot B a q) (hi : i < 65536) (hj : j < 65536) :
    |gridNode a q i - gridNode a q j|+1 ≤ 2^24 := by
  rw [← le_sub_iff_add_le,abs_le]
  constructor <;> linarith [(h.bounded hi).1,(h.bounded hi).2,(h.bounded hj).1,(h.bounded hj).2]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def mag (B : ℕ) : ℝ := (B:ℝ)^(sizeM B)

variable {B a l s : ℕ} {q : ℝ}

lemma GapBase.large (h : GapBase B a) : (2:ℝ)^64 ≤ B := by exact_mod_cast h.big

lemma GapBase.ge (h : GapBase B a) : 3 ≤ (B:ℝ) := by linarith [h.large]

lemma GapBase.mag_ge (h : GapBase B a) : (B:ℝ) ≤ mag B :=
  le_self_pow₀ (by linarith [h.ge]) h.mpos.ne'

lemma GapBase.pos_mag (h : GapBase B a) : 0 < mag B := by linarith [h.ge,h.mag_ge]

lemma GapBase.one_mag (h : GapBase B a) : 1 ≤ mag B := by linarith [h.ge,h.mag_ge]

lemma GapBase.mag_pow (B n : ℕ) : mag B ^ n = (B:ℝ)^(n*sizeM B) := by
  rw [mag,← pow_mul,mul_comm]

lemma GapBase.compact (h : GapBase B a) : 2*B*sizeN B ≤ sizeM B := by
  have h64 : 64 ≤ B := by have := h.big; omega
  rw [sizeN,sizeM,show 2*B*(32*B^2)=64*B^3 by ring,show B^4=B*B^3 by ring]
  exact Nat.mul_le_mul_right _ h64

lemma GapRoot.shift (h : GapRoot B a q) (hl : l < 65536) :
    q^l + B/(4*(a:ℝ)) ≤ 1+(B:ℝ)/a := by
  have ha : 0 < (a:ℝ) := by exact_mod_cast h.apos
  have hr := h.upper hl
  have hm : (l:ℝ) < 65536 := by exact_mod_cast hl
  field_simp
  linarith [h.large]

lemma GapRoot.coeff_bound (h : GapRoot B a q) (hl : l < 65536)
    (hs : s ≤ 2*a*sizeN B) (m : ℕ) :
    |jet (unitPoly a s) (gridNode a q l) m| * B^m ≤ mag B := by
  have ha : 0 < (a:ℝ) := by exact_mod_cast h.apos
  have hq := h.pos
  have he : 1+(B:ℝ)/a ≤ Real.exp (B/a) := by linarith [Real.add_one_le_exp ((B:ℝ)/a)]
  refine (unit_bound h.apos s h.pos.le (Nat.cast_nonneg B) l m).trans ?_
  calc
    _ ≤ (Real.exp (B/a))^s := pow_le_pow_left₀ (by positivity) ((h.shift hl).trans he) _
    _ ≤ Real.exp 1 ^ sizeM B := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,mul_one,Real.exp_le_exp]
      have hs' : (s:ℝ) ≤ 2*a*sizeN B := by exact_mod_cast hs
      have hc : 2*(B:ℝ)*sizeN B ≤ sizeM B := by exact_mod_cast h.compact
      refine (mul_le_mul_of_nonneg_right hs' (by positivity : 0 ≤ (B:ℝ)/a)).trans ?_
      refine le_trans (le_of_eq ?_) hc
      field_simp <;> ring
    _ ≤ mag B := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_three.le.trans h.ge) _

lemma GapRoot.poly_bound (h : GapRoot B a q) (hl : l < 65536) {ι : Type} [Fintype ι]
    {s : ι → ℕ} {c : ι → ℤ} (hj : Fintype.card ι = 1024*sizeM B)
    (hs : ∀ i, s i ≤ 2*a*sizeN B) (hc : ∀ i, (c i).natAbs ≤ B^(4*sizeM B)) (m : ℕ) :
    |jet (gridPoly a s c) (gridNode a q l) m| * B^m ≤ mag B ^ 6 := by
  have hm := h.pos_mag
  rw [grid_jet]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _i : ι, mag B ^ 4 * mag B := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,mul_assoc]
      have hx : |(c i : ℝ)| ≤ mag B^4 := by
        rw [GapBase.mag_pow,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
        exact_mod_cast hc i
      exact mul_le_mul hx (h.coeff_bound hl (hs i) m) (by positivity) (by positivity)
    _ ≤ mag B^6 := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have he : (Fintype.card ι : ℝ) ≤ mag B := by
        unfold mag; exact_mod_cast (hj.le.trans h.card_bound)
      exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (le_of_eq (by ring))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {B a s t l m : ℕ} {q : ℝ}

lemma GapBase.m_small (h : GapBase B a) (hl : l < 65536) : (l:ℝ) ≤ mag B := by
  have hm : (l:ℝ) < 65536 := by exact_mod_cast hl
  linarith [h.large,h.mag_ge]

lemma GapBase.short_power (h : GapBase B a) (hl : l ≤ 65536) :
    ((B:ℝ)^sizeN B)^l ≤ mag B := by
  rw [← pow_mul,mul_comm]
  exact pow_le_pow_right₀ (by linarith [h.ge] : 1 ≤ (B:ℝ))
    ((Nat.mul_le_mul_right _ hl).trans h.length_bound)

lemma GapBase.mag_choose (h : GapBase B a) (hs : s ≤ 2*a*sizeN B)
    (hm : m < 1024*sizeM B) :
    ((s.choose m):ℝ) ≤ mag B ^ 12288 := by
  rw [GapBase.mag_pow]
  have hh := (Nat.choose_le_pow s m).trans (Nat.pow_le_pow_left (hs.trans h.exponent_bound) m)
  rw [← pow_mul] at hh
  exact_mod_cast hh.trans (Nat.pow_le_pow_right h.bpos (show 12*m ≤ 12288*sizeM B by omega))

lemma GapRoot.error_power (h : GapRoot B a q) (hl : l < 65536)
    (hx : q^s ≤ (B:ℝ)^sizeN B) (ht : t ≤ B^sizeN B)
    (he : |q^s-t| * mag B^200000 ≤ 1) :
    |(q^s)^l-(t:ℝ)^l| * mag B^200000 ≤ mag B^2 := by
  have hp := h.pos_mag
  have hq := h.pos
  have hb : (t:ℝ) ≤ (B:ℝ)^sizeN B := by exact_mod_cast ht
  have hle : max |q^s| |(t:ℝ)| ≤ (B:ℝ)^sizeN B := by
    rw [abs_of_nonneg (pow_nonneg hq.le _),abs_of_nonneg (Nat.cast_nonneg _)]
    exact max_le hx hb
  have hm := (pow_le_pow_left₀ (by positivity) hle (l-1)).trans (h.short_power (by omega))
  refine (mul_le_mul_of_nonneg_right (abs_pow_sub_pow_le _ _ _) (by positivity)).trans ?_
  rw [mul_right_comm _ (max _ _ ^ _),mul_right_comm _ (l:ℝ),sq]
  exact mul_le_mul ((mul_le_mul_of_nonneg_right he (Nat.cast_nonneg l)).trans
    (by rw [one_mul]; exact h.m_small hl)) hm (by positivity) hp.le

variable {ι : Type} [Fintype ι]

def gridInt (s t : ι → ℕ) (c : ι → ℤ) (l m : ℕ) :=
  ∑ i, c i * (((s i).choose m * (t i)^l : ℕ) : ℤ)

structure Auxiliary (B a : ℕ) (q : ℝ) (s t : ι → ℕ) (c : ι → ℤ) : Prop
    extends GapRoot B a q where
  card : Fintype.card ι = 1024*sizeM B
  hs : ∀ i, s i ≤ 2*a*sizeN B
  ht : ∀ i, t i ≤ B^sizeN B
  hx : ∀ i, q^(s i) ≤ (B:ℝ)^sizeN B
  hc : ∀ i, (c i).natAbs ≤ B^(4*sizeM B)
  error : ∀ i, |q^(s i)-t i| * mag B^200000 ≤ 1

variable {s t : ι → ℕ} {c : ι → ℤ}

lemma Auxiliary.term_error (h : Auxiliary B a q s t c) (hl : l < 65536)
    (hm : m < 1024*sizeM B) (i : ι) :
    |(c i:ℝ)*((s i).choose m*((q^(s i))^l-(t i:ℝ)^l))| * mag B^200000 ≤ mag B^12294 := by
  have hp := h.pos_mag
  have hc : |(c i : ℝ)| ≤ mag B^4 := by
    rw [GapBase.mag_pow,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast h.hc i
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((s i).choose m)),mul_assoc,mul_assoc]
  have he := h.error_power hl (h.hx i) (h.ht i) (h.error i)
  have hh := h.mag_choose (h.hs i) hm
  refine le_trans (mul_le_mul hc (mul_le_mul hh he (by positivity) (by positivity))
    (by positivity) (by positivity)) ?_
  rw [← pow_add,← pow_add]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {ι : Type} [Fintype ι] {B a l m : ℕ} {q : ℝ} {s t : ι → ℕ} {c : ι → ℤ}

lemma Auxiliary.err (h : Auxiliary B a q s t c) (hl : l < 65536)
    (hm : m < 1024*sizeM B) :
    |(4*(a:ℝ)*q^l)^m * jet (gridPoly a s c) (gridNode a q l) m - (gridInt s t c l m : ℝ)| ≤
      (mag B ^ 100000)⁻¹ := by
  let f := fun i => (c i:ℝ) * ((s i).choose m * ((q^(s i))^l - (t i:ℝ)^l))
  have hp := h.pos_mag
  have hh : |∑ i, f i| * mag B^200000 ≤ mag B^100000 := by
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.term_error hl hm i)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hj : (Fintype.card ι : ℝ) ≤ mag B := by
      unfold mag
      exact_mod_cast (h.card.le.trans h.card_bound)
    refine (mul_le_mul_of_nonneg_right hj (by positivity)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ h.one_mag (by decide)
  have hi : |∑ i, f i| ≤ (mag B ^ 100000)⁻¹ := by
    rw [show 200000=100000+100000 by decide,pow_add,← mul_assoc] at hh
    rw [← one_div,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < mag B^100000)
    rwa [one_mul]
  rw [scaled_grid h.apos,gridInt]
  simp only [Int.cast_pow,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,Nat.cast_pow,
    ← Finset.sum_sub_distrib]
  simpa only [f,mul_sub] using hi

lemma Auxiliary.small_jet (h : Auxiliary B a q s t c) (hl : l < 65536) (hm : m < 1024*sizeM B)
    (he : gridInt s t c l m = 0) :
    |jet (gridPoly a s c) (gridNode a q l) m| ≤ (mag B ^ 100000)⁻¹ := by
  have hh := h.err hl hm
  rw [he,Int.cast_zero,sub_zero,abs_mul] at hh
  have ha : 1 ≤ (a:ℝ) := by exact_mod_cast h.apos
  have hp : 1 ≤ 4*(a:ℝ)*q^l :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ h.one)
  exact (le_mul_of_one_le_left (abs_nonneg _) ((one_le_pow₀ hp).trans (le_abs_self _))).trans hh

lemma Auxiliary.zero_of_bound (h : Auxiliary B a q s t c)
    (hl : l < 65536) (hm : m < 1024*sizeM B)
    (hb : |jet (gridPoly a s c) (gridNode a q l) m| * (4*(a:ℝ)*q^l)^m ≤ 1/3) :
    gridInt s t c l m = 0 := by
  have hh := h.err hl hm
  have hp := h.pos_mag
  have he : (mag B ^ 100000)⁻¹ ≤ 1/3 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((h.ge.trans h.mag_ge).trans (le_self_pow₀ h.one_mag (by decide)))
  let z := (4*(a:ℝ)*q^l)^m * jet (gridPoly a s c) (gridNode a q l) m
  have hq := h.pos
  have hz : |z| ≤ 1/3 := by
    unfold z
    rw [abs_mul,abs_of_nonneg (by positivity),mul_comm]
    exact hb
  have hy : |z-(gridInt s t c l m : ℝ)| ≤ 1/3 := hh.trans he
  have hx := abs_sub z (z-(gridInt s t c l m : ℝ))
  rw [sub_sub_cancel] at hx
  have hi : |(gridInt s t c l m : ℝ)| < 1 := by linarith
  rw [← Int.cast_abs] at hi
  have := show |gridInt s t c l m| < 1 by exact_mod_cast hi
  rw [abs_lt] at this
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {B a l m d k : ℕ} {q : ℝ}

lemma GapBase.tiny (h : GapBase B a) {u v : ℕ} (hu : u < v) :
    (mag B ^ v)⁻¹ * mag B ^ u ≤ 1/6 := by
  have hp := h.pos_mag
  rw [← div_eq_inv_mul,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  calc
    _ ≤ mag B^u * mag B := by gcongr; linarith [h.large,h.mag_ge]
    _ ≤ _ := by rw [← pow_succ]; exact pow_le_pow_right₀ h.one_mag hu

lemma GapBase.shrink (h : GapBase B a) (d : ℕ) :
    ((2:ℝ)^24)^(2*d*sizeM B) * (2/B)^(2*d*sizeM B) ≤ (mag B ^ d)⁻¹ := by
  have hb : 0 < (B:ℝ) := by linarith [h.ge]
  have hs : ((2:ℝ)^24*(2/B))^2 ≤ (B:ℝ)⁻¹ := by
    field_simp
    linarith [h.large]
  rw [← mul_pow,mul_assoc,pow_mul,GapBase.mag_pow,← inv_pow]
  exact pow_le_pow_left₀ (by positivity) hs _

lemma GapBase.threshold (h : GapBase B a) (hd : 6+k < d) (hk : 2*d+k < 100000) :
    ((2:ℝ)^24)^(2*d*sizeM B) * ((2/B)^(2*d*sizeM B)*mag B^6+
      (mag B ^ 100000)⁻¹) * mag B^k ≤ 1/3 := by
  have hp := h.pos_mag
  have hu := h.shrink d
  have hw : ((2:ℝ)^24)^(2*d*sizeM B) ≤ mag B^(2*d) := by
    rw [GapBase.mag_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [h.large]) _
  rw [mul_add,add_mul]
  have hx := mul_le_mul_of_nonneg_right hu (show 0 ≤ mag B^(6+k) by positivity)
  have hy := mul_le_mul_of_nonneg_right hw (show 0 ≤ (mag B^100000)⁻¹ * mag B^k by positivity)
  have htt := hx.trans (h.tiny hd)
  have hss := h.tiny hk
  rw [pow_add] at htt hss
  linarith

lemma GapRoot.multiplier (h : GapRoot B a q) (hl : l < 65536) :
    4*(a:ℝ)*q^l ≤ (B:ℝ)^10 := by
  have ha : (a:ℝ) ≤ (B:ℝ)^9 := by exact_mod_cast h.top
  have he := mul_le_mul_of_nonneg_left (h.smallpow hl) (show 0 ≤ 4*(a:ℝ) by positivity)
  refine he.trans ?_
  rw [pow_succ]
  have hc : (20:ℝ) ≤ B := by linarith [h.large]
  exact le_trans (le_of_eq (show 4*(a:ℝ)*5 = a*20 by ring)) (mul_le_mul ha hc (by norm_num) (by positivity))

lemma GapRoot.scaling (h : GapRoot B a q) (hl : l < 65536) (hm : m < k*sizeM B) :
    (4*(a:ℝ)*q^l)^m ≤ mag B ^ (10*k) := by
  have hq := h.pos
  refine (pow_le_pow_left₀ (by positivity) (h.multiplier hl) _).trans ?_
  rw [← pow_mul,GapBase.mag_pow,mul_assoc 10 k]
  exact pow_le_pow_right₀ (by linarith [h.ge]) (Nat.mul_le_mul_left _ hm.le)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {ι : Type} [Fintype ι] {B a l m d k : ℕ} {q : ℝ} {s t : ι → ℕ} {c : ι → ℤ}

lemma Auxiliary.extrapolate (h : Auxiliary B a q s t c)
    (hl : l < 65536) (hm : m < k*sizeM B) (hk : k ≤ 1024)
    (hd : 6+10*k < d) (hd' : 2*d ≤ 65536)
    (hz : ∀ i j, i < 2*d → j < sizeM B → gridInt s t c i j = 0) :
    gridInt s t c l m = 0 := by
  let z := fun i : Fin (2*d) => gridNode a q i.val
  have hsep (i j : Fin (2*d)) (hij : i ≠ j) : 4 ≤ |z i-z j| :=
    h.sep (fun he => hij (Fin.ext he))
  have hy (i : Fin (2*d)) : |gridNode a q l-z i|+1 ≤ 2^24 :=
    h.distance hl (lt_of_lt_of_le i.isLt hd')
  have hu (i : Fin (2*d)) (j : ℕ) (hj : j < sizeM B) :
      |jet (gridPoly a s c) (z i) j| ≤ (mag B ^ 100000)⁻¹ :=
    h.small_jet (i.isLt.trans_le hd') (by omega) (hz _ _ i.isLt hj)
  have hp := h.pos_mag
  have hb := jet_grid z hsep (by norm_num) (by linarith [h.large] : 2*2^24 ≤ (B:ℝ))
    hy (by positivity) hu (h.poly_bound hl h.card h.hs h.hc) m
  have hq := h.pos
  apply h.zero_of_bound hl (hm.trans_le (Nat.mul_le_mul_right _ hk))
  exact (mul_le_mul hb (h.scaling hl hm) (by positivity) (by positivity)).trans
    (h.threshold hd (by omega))

lemma Auxiliary.all_zero (h : Auxiliary B a q s t c)
    (hz : ∀ i j, i < 128 → j < sizeM B → gridInt s t c i j = 0) :
    ∀ m < Fintype.card ι, ∑ i, c i * ((s i).choose m : ℤ) = 0 := by
  have h1 : ∀ i j, i < 65536 → j < sizeM B → gridInt s t c i j = 0 :=
    fun i j hi hj => h.extrapolate (d := 64) (k := 1) hi (by simpa using hj)
      (by decide) (by decide) (by decide) hz
  intro m hm
  rw [h.card] at hm
  have h2 := h.extrapolate (l := 0) (d := 32768) (by decide) hm le_rfl
    (by decide) (by decide) h1
  simpa [gridInt] using h2

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma choose_reweight (n k : ℕ) :
    ((n:ℤ)-k)*n.choose k = ((k:ℤ)+1)*n.choose (k+1) := by
  by_cases h : k ≤ n
  · have hh := congrArg (fun a : ℕ => (a : ℤ)) (Nat.choose_succ_right_eq n k)
    simp only [Nat.cast_mul,Nat.cast_sub h,Nat.cast_succ] at hh
    rw [mul_comm,← hh,mul_comm]
  simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h),Nat.choose_eq_zero_of_lt (show n<k+1 by omega)]

lemma moment_unique {ι : Type} (s : ι → ℕ) (hs : Function.Injective s) (I : Finset ι)
    (c : ι → ℤ) (h : ∀ m < I.card, ∑ i ∈ I, c i * ((s i).choose m : ℤ) = 0) :
    ∀ i ∈ I, c i = 0 := by
  classical
  induction I using Finset.induction_on generalizing c with
  | empty => simp
  | @insert j I hj ih =>
    rw [Finset.card_insert_of_notMem hj] at h
    let d := fun i => c i * ((s i:ℤ) - s j)
    have hd : ∀ m < I.card, ∑ i ∈ I, d i * ((s i).choose m : ℤ) = 0 := by
      intro m hm
      have hv : ∑ i ∈ insert j I, d i * ((s i).choose m : ℤ) = 0 := by
        calc
          _ = ((m:ℤ)+1)*(∑ i ∈ insert j I, c i * ((s i).choose (m+1) : ℤ)) +
              ((m:ℤ)-s j)*(∑ i ∈ insert j I, c i * ((s i).choose m : ℤ)) := by
            rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            unfold d
            linear_combination (c i)*choose_reweight (s i) m
          _ = 0 := by rw [h _ (by omega),h _ (by omega)]; ring
      rw [Finset.sum_insert hj,show d j = 0 by simp [d],zero_mul,zero_add] at hv
      exact hv
    have hh (i : ι) (hi : i ∈ I) : c i = 0 := by
      have hne : s i ≠ s j := fun he => hj ((hs he) ▸ hi)
      exact (mul_eq_zero.mp (ih d hd i hi)).resolve_right (sub_ne_zero.mpr
        (by exact_mod_cast hne))
    intro i hi
    rcases Finset.mem_insert.mp hi with hi|hi
    · subst i
      have hz := h 0 (by omega)
      rw [Finset.sum_insert hj,Finset.sum_eq_zero (fun i hi => by rw [hh i hi,zero_mul])] at hz
      simpa using hz
    exact hh i hi

lemma Auxiliary.exit {ι : Type} [Fintype ι] {B a : ℕ} {q : ℝ} {s t : ι → ℕ} {c : ι → ℤ}
    (h : Auxiliary B a q s t c) (hs : Function.Injective s)
    (hz : ∀ i j, i < 128 → j < sizeM B → gridInt s t c i j = 0) : c = 0 := by
  funext i
  exact moment_unique s hs Finset.univ c (by rw [Finset.card_univ]; exact h.all_zero hz)
    i (Finset.mem_univ i)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {B a b l i j : ℕ} {q : ℝ}

lemma GapBase.sizeN_small (h : GapBase B a) (hi : i ≤ sizeN B) : (i:ℝ) ≤ mag B := by
  have h1 : i ≤ sizeM B := by have := h.length_bound; omega
  have h2 : sizeM B ≤ B^sizeM B :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 1024)).trans h.card_bound
  unfold mag
  exact_mod_cast h1.trans h2

lemma GapBase.small_five (h : GapBase B a) (hi : i ≤ sizeN B) : (5:ℝ)^i ≤ mag B := by
  have h5 : (5:ℝ) ≤ B := by linarith [h.large]
  exact (pow_le_pow_left₀ (by norm_num) h5 i).trans (pow_le_pow_right₀
    (by linarith [h.ge]) (by have := h.length_bound; omega : i ≤ sizeM B))

lemma GapRoot.five_b (h : GapRoot B a q) (hb : b ≤ a) : q^b ≤ 5 :=
  (pow_le_pow_right₀ h.one hb).trans h.eq.le

lemma GapRoot.term (h : GapRoot B a q) (hb : b ≤ a)
    (hi : i ≤ sizeN B) (hj : j ≤ sizeN B) :
    q^(a*i+b*j) ≤ (B:ℝ)^sizeN B ∧ 5^i*2^j ≤ B^sizeN B := by
  have hq := h.pos
  have hh : (5:ℝ)^i * 5^j ≤ (B:ℝ)^sizeN B := by
    have h25 : (5:ℝ)*5 ≤ B := by linarith [h.large]
    exact (mul_le_mul (pow_le_pow_right₀ (by norm_num) hi)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) hj) (by positivity)
      (by positivity)).trans (by rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) h25 _)
  constructor
  · rw [pow_add,pow_mul,pow_mul,h.eq]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (h.five_b hb) j) (by positivity)).trans hh
  · have h2 : (5:ℝ)^i * 2^j ≤ (B:ℝ)^sizeN B := by
      refine le_trans ?_ hh
      gcongr
      norm_num
    exact_mod_cast h2

lemma GapRoot.close (h : GapRoot B a q) (hb : b ≤ a)
    (hi : i ≤ sizeN B) (hj : j ≤ sizeN B)
    (he : |q^b-2| * mag B^200003 ≤ 1) :
    |q^(a*i+b*j)-((5^i*2^j : ℕ):ℝ)| * mag B^200000 ≤ 1 := by
  have hq := h.pos
  have hp := h.pos_mag
  rw [pow_add,pow_mul,pow_mul,h.eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_ofNat,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (5:ℝ)^i)]
  have hx : max |q^b| |(2:ℝ)| ≤ 5 := by
    rw [abs_of_nonneg (pow_nonneg hq.le _),abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact max_le (h.five_b hb) (by norm_num)
  have hh := (abs_pow_sub_pow_le (q^b) 2 j).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (h.sizeN_small hj) (abs_nonneg _))
      ((pow_le_pow_left₀ (by positivity) hx _).trans (h.small_five (show j-1 ≤ sizeN B by omega)))
      (by positivity) (by positivity))
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul (h.small_five hi) hh
    (abs_nonneg _) hp.le) (by positivity)) ?_
  rw [show 200003=200000+3 by decide,pow_add] at he
  exact le_trans (le_of_eq (by ring)) he

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {B a b : ℕ} {q : ℝ}

lemma GapRoot.gap (h : GapRoot B a q) (hb : b ≤ a) :
    1 < |q^b-2| * mag B ^ 200003 := by
  by_contra! he
  let ι := Fin (sizeN B) × Fin (sizeN B)
  let s := fun z : ι => a*z.1.val+b*z.2.val
  let t := fun z : ι => 5^z.1.val*2^z.2.val
  have hj : Fintype.card ι = 1024*sizeM B := by
    unfold ι
    rw [Fintype.card_prod,Fintype.card_fin,sizeN,sizeM]
    ring
  have hs (z : ι) : s z ≤ 2*a*sizeN B := by
    unfold s
    have h1 := Nat.mul_le_mul_left a z.1.isLt.le
    have h2 := Nat.mul_le_mul hb z.2.isLt.le
    rw [mul_assoc]; omega
  have ht (z : ι) : t z ≤ B^sizeN B := (h.term hb z.1.isLt.le z.2.isLt.le).2
  have herr (z : ι) : |q^(s z)-(t z:ℝ)| * mag B^200000 ≤ 1 :=
    h.close hb z.1.isLt.le z.2.isLt.le he
  have hp := h.pos_mag
  have hi : Function.Injective s := by
    intro z y hzy
    have hc := herr z
    rw [hzy] at hc
    have hf := herr y
    have hlt : |(t z:ℝ)-t y| < 1 := by
      have hm := le_self_pow₀ h.one_mag (by decide : (200000:ℕ)≠0)
      have hw : 2 < mag B^200000 := by linarith [h.ge,h.mag_ge]
      have hx : |(t z:ℝ)-t y| ≤ |q^s y-t z| + |q^s y-t y| := by
        have := abs_sub (q^s y-t z) (q^s y-t y)
        rwa [sub_sub_sub_cancel_left,abs_sub_comm (t y:ℝ)] at this
      have hh := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ mag B^200000)
      apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ mag B^200000)
      linarith
    have heq : t z = t y := by
      rw [abs_lt] at hlt
      have h1 : (t z:ℝ) < t y+1 := by linarith
      have h2 : (t y:ℝ) < t z+1 := by linarith
      have hn1 : t z < t y+1 := by exact_mod_cast h1
      have hn2 : t y < t z+1 := by exact_mod_cast h2
      omega
    have hx := prime_exponents (a := z.2.val) (b := z.1.val) (c := 0)
      (x := y.2.val) (y := y.1.val) (z := 0) (by simpa [t,mul_comm] using heq)
    exact Prod.ext (Fin.ext hx.2.1) (Fin.ext hx.1)
  obtain ⟨c,hc,hb',hz⟩ := h.table_box s t hj hs ht
  have aux : Auxiliary B a q s t c := ⟨h,hj,hs,ht,
    fun z => (h.term hb z.1.isLt.le z.2.isLt.le).1,hb',herr⟩
  exact hc (aux.exit hi hz)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma base_exists {a : ℕ} (ha : 2^512 ≤ a) : ∃ B, GapBase B a := by
  have h1 := Nat.le_log_of_pow_le (by decide : 1 < 2) ha
  let j := Nat.log 2 a / 8
  refine ⟨2^j,Nat.pow_le_pow_right (by decide) (by unfold j; omega),?_,?_⟩
  · rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans
      (Nat.pow_log_le_self _ (by omega))
  · rw [← pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold j; omega))

lemma GapBase.cost {B a k : ℕ} (h : GapBase B a) (hak : a ≤ 1000000*k) :
    2 * mag B ^ 200003 ≤ (2:ℝ)^k := by
  have hb := h.big
  have hh : 1000000*(1+200003*B^5) ≤ B^8 := by
    have h1 : 1000000*200004 ≤ B^3 := by have := Nat.le_self_pow (by decide : 3 ≠ 0) B; omega
    have h2 : 1 ≤ B^5 := by have := Nat.le_self_pow (by decide : 5 ≠ 0) B; omega
    have h3 := Nat.mul_le_mul_right (B^5) h1
    rw [show B^8=B^3*B^5 by ring]
    omega
  have hl : 1+200003*B^5 ≤ k :=
    Nat.le_of_mul_le_mul_left (hh.trans (h.low.trans hak)) (by decide)
  have hp : 1+B*(200003*sizeM B) ≤ k := by
    rw [sizeM,show B*(200003*B^4) = 200003*B^5 by ring]
    exact hl
  rw [GapBase.mag_pow]
  have hn : 2*B^(200003*sizeM B) ≤ 2^k := by
    refine (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := B)).le _)).trans ?_
    rw [← pow_mul,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast hn

lemma root_separation {x : ℝ} (hx : 0 ≤ x) {a : ℕ} (ha : 0 < a) :
    |x-2| * 2^a ≤ 2 * |x^a-2^a| := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [pow_succ,pow_succ]
  rcases le_total x 2 with h|h
  · have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h n) hx
    rw [abs_of_nonpos (by linarith : x-2 ≤ 0)]
    linarith [neg_le_abs (x^n*x-2^n*2)]
  · have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h n) hx
    rw [abs_of_nonneg (by linarith : 0 ≤ x-2)]
    linarith [le_abs_self (x^n*x-2^n*2)]

theorem large_two_five {a k : ℕ} (ha : 2^512 ≤ a) (hk : a ≤ 1000000*k) (b : ℕ) (hb : b ≤ a) :
    (2:ℝ)^a < |(5:ℝ)^b-2^a| * 2^k := by
  obtain ⟨B,hB⟩ := base_exists ha
  let q : ℝ := (5:ℝ)^((a:ℝ)⁻¹)
  have hq : GapRoot B a q :=
    ⟨hB,Real.rpow_pos_of_pos (by norm_num) _,Real.rpow_inv_natCast_pow (by norm_num) hB.apos.ne'⟩
  have hg := hq.gap hb
  have hs := root_separation (pow_nonneg hq.pos.le b) hB.apos
  rw [← pow_mul,mul_comm b a,pow_mul,hq.eq] at hs
  have hm := hB.pos_mag
  have h1 := mul_lt_mul_of_pos_right hg (by positivity : (0:ℝ)<2^a)
  have h2 := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ mag B ^ 200003)
  have h3 := mul_le_mul_of_nonneg_left (hB.cost hk) (abs_nonneg ((5:ℝ)^b-2^a))
  linarith

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def dyad (U : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (U,U)
  | n+1,p,q =>
    let b := dyad U n (p/2) (q/2)
    (b.1*b.1*5^(q%2)/(U*2^(p%2)),b.2*b.2*5^(q%2)/(U*2^(p%2))+1)

def DyadCert (A k n p q U : ℕ) : Prop :=
  0 < U ∧ p < 2^n ∧ q < 2^n ∧ A < q ∧ 5*q ≤ 2^k ∧ p.Coprime q ∧
    5*A*U ≤ 5*A*(dyad U n p q).1+U ∧ 5*A*(dyad U n p q).2 ≤ 5*A*U+U

instance (A k n p q U : ℕ) : Decidable (DyadCert A k n p q U) := by unfold DyadCert; infer_instance

def rq (p q : ℕ) : ℝ := (5:ℝ)^q/2^p

lemma rq_pos (p q : ℕ) : 0 < rq p q := by unfold rq; positivity

lemma rq_step (p q : ℕ) :
    rq p q = rq (p/2) (q/2)*rq (p/2) (q/2)*5^(q%2)/2^(p%2) := by
  unfold rq
  conv_lhs =>
    rw [← Nat.div_add_mod p 2,← Nat.div_add_mod q 2,mul_comm 2 (p/2),mul_comm 2 (q/2),pow_add,pow_add,pow_mul,pow_mul]
  field_simp

lemma dyad_bounds (U n p q : ℕ) (hu : 0 < U) (hp : p < 2^n) (hq : q < 2^n) :
    ((dyad U n p q).1:ℝ) ≤ U * rq p q ∧ U * rq p q ≤ ((dyad U n p q).2:ℝ) := by
  induction n generalizing p q with
  | zero =>
    simp only [pow_zero] at hp hq
    simp [show p=0 by omega,show q=0 by omega,dyad,rq]
  | succ n ih =>
    rw [pow_succ] at hp hq
    obtain ⟨hl,hr⟩ := ih (p/2) (q/2) (by omega) (by omega)
    let x := (dyad U n (p/2) (q/2)).1
    let y := (dyad U n (p/2) (q/2)).2
    let V := U*2^(p%2)
    have hv : 0 < V := by unfold V; positivity
    have hv' : 0 < (V:ℝ) := by exact_mod_cast hv
    have hm : U*rq p q*V = (U*rq (p/2) (q/2))*(U*rq (p/2) (q/2))*5^(q%2) := by
      rw [rq_step p q]
      unfold V
      push_cast
      field_simp
    have hb := rq_pos (p/2) (q/2)
    constructor
    · apply le_of_mul_le_mul_right _ hv'
      rw [hm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (mul_le_mul hl hl (by positivity) (by positivity)) (by positivity))
      rw [dyad]
      exact_mod_cast Nat.div_mul_le_self (x*x*5^(q%2)) V
    · apply le_of_mul_le_mul_right _ hv'
      rw [hm]
      refine le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hr hr (by positivity) (by positivity)) (by positivity)) ?_
      rw [dyad]
      have := (Nat.lt_mul_div_succ (y*y*5^(q%2)) hv).le
      rw [mul_comm V] at this
      exact_mod_cast this

end
end Granvik

namespace Granvik

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma approx_20000 : DyadCert 20000 17 16 49471 21306 (2^62) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma approx_500 : DyadCert 500 12 11 1493 643 (2^52) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma approx_top : DyadCert 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096 517 516 146083754752989966625036332862429455339360390501309035017233375988639440058535904937843881638257682750170699438781980664549966267546523253335480117496881951 62914848687455391449271138381825790481493474161614179786498632260657575213865048858433847750239301559107822515666871015111030041845946085216103367371444391 (2^1062) := by decide +kernel
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {A k n p q U a b : ℕ}

lemma DyadCert.close (h : DyadCert A k n p q U) (hb : b ≤ A) :
    5*(b:ℝ)*|rq p q-1| ≤ 1 := by
  obtain ⟨hu,hp,hq,_,_,_,hl,hr⟩ := h
  obtain ⟨hx,hy⟩ := dyad_bounds U n p q hu hp hq
  have h1 : 5*(A:ℝ)*U ≤ 5*A*(dyad U n p q).1+U := by exact_mod_cast hl
  have h2 : 5*(A:ℝ)*(dyad U n p q).2 ≤ 5*A*U+U := by exact_mod_cast hr
  have hA := show 0 ≤ 5*(A:ℝ) by positivity
  have hU : 0 < (U:ℝ) := by exact_mod_cast hu
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) (by norm_num : (0:ℝ) ≤ 5)) (abs_nonneg _))
  rw [← abs_of_nonneg hA,← abs_mul,abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hU
    linarith [mul_le_mul_of_nonneg_left hx hA]
  · apply le_of_mul_le_mul_left _ hU
    linarith [mul_le_mul_of_nonneg_left hy hA]

lemma near_pow {x : ℝ} (hx : 0 < x) (hn : 5*(n:ℝ)*|x-1| ≤ 1) :
    4/5 ≤ x^n ∧ x^n ≤ 5/4 := by
  have low (y : ℝ) (hy : 0 < y) (he : -|x-1| ≤ y-1) : 4/5 ≤ y^n := by
    have hh := one_add_mul_le_pow (by linarith : -2 ≤ y-1) n
    rw [show 1+(y-1)=y by ring] at hh
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)]
  refine ⟨low _ hx (neg_abs_le _),?_⟩
  have hu : -|x-1| ≤ x⁻¹-1 := by
    rw [le_sub_iff_add_le,← one_div,le_div_iff₀ hx]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (x-1)) hx.le,sq_nonneg (x-1)]
  have hh := low _ (inv_pos.mpr hx) hu
  rw [inv_pow,← one_div (x^n),le_div_iff₀ (by positivity)] at hh
  linarith

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {A k n p q U a b : ℕ}

lemma pow_integer_match {u v : ℝ} {i j : ℕ}
    (hu : 4/5 ≤ u ∧ u ≤ 5/4) (hv : 4/5 ≤ v ∧ v ≤ 5/4)
    (he : u * 2^i = v * 2^j) : i=j := by
  have hh {x y : ℝ} {l m : ℕ} (hx : x ≤ 5/4) (hy : 4/5 ≤ y)
      (hm : x * 2^l = y * 2^m) : m ≤ l := by
    by_contra! hl
    have hb := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl
    rw [pow_succ] at hb
    linarith [mul_le_mul_of_nonneg_right hx (by positivity : (0:ℝ) ≤ 2^l),
      mul_le_mul_of_nonneg_right hy (by positivity : (0:ℝ) ≤ 2^m),
      show (0:ℝ)<2^l by positivity]
  exact le_antisymm (hh hv.2 hu.1 he.symm) (hh hu.2 hv.1 he)

lemma DyadCert.gap (h : DyadCert A k n p q U) (hb : 0 < b) (hb' : b ≤ A) (a : ℕ) :
    (2:ℝ)^a < |(5:ℝ)^b-2^a| * 2^k := by
  by_contra! he
  have h1 := near_pow (rq_pos p q) (h.close hb')
  obtain ⟨_,_,_,hq,hk,hcop,_⟩ := h
  have h2 : 5*(q:ℝ)*|rq a b-1| ≤ 1 := by
    rw [rq,div_sub_one (by positivity),abs_div,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^a),
      ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hl : 5*(q:ℝ) ≤ 2^k := by exact_mod_cast hk
    linarith [mul_le_mul_of_nonneg_right hl (abs_nonneg ((5:ℝ)^b-2^a))]
  have heq : a*q=p*b := by
    apply pow_integer_match (near_pow (rq_pos a b) h2) h1
    rw [rq,rq,div_pow,div_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
      div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity),mul_comm b q]
  have hd : q ∣ p*b := heq ▸ dvd_mul_left _ _
  have he := hcop.symm.dvd_of_dvd_mul_left hd
  exact (Nat.le_of_dvd hb he).not_gt (hb'.trans_lt hq)

lemma all_two_five {a b k : ℕ} (hb : 0 < b) (hba : b ≤ a)
    (hk : 517 ≤ k) (ha : a ≤ 1000000*k) :
    (2:ℝ)^a < |(5:ℝ)^b-2^a| * 2^k := by
  rcases le_total (2^512) a with h|h
  · exact large_two_five h ha b hba
  exact (approx_top.gap hb (hba.trans (h.trans (by decide +kernel))) a).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) (abs_nonneg _))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def Trio (s : Multiset ℕ) := ∀ i ∈ s, 1 ≤ i ∧ i ≤ 3

def tr (x y z : ℕ) : Multiset ℕ :=
  Multiset.replicate x 1 + Multiset.replicate y 2 + Multiset.replicate z 3

variable {s t w : Multiset ℕ} {n b : ℕ} {u : ℝ}

lemma Trio.four (h : Trio s) : Quartet s := fun i hi =>
  ⟨(h i hi).1,(h i hi).2.trans (by decide)⟩

lemma Trio.left (h : Trio (s+t)) : Trio s :=
  fun i hi => h i (Multiset.mem_add.mpr (.inl hi))
lemma Trio.right (h : Trio (s+t)) : Trio t :=
  fun i hi => h i (Multiset.mem_add.mpr (.inr hi))

lemma tr_parts (x y z : ℕ) : Trio (tr x y z) := by
  intro i hi
  simp [tr,Multiset.mem_replicate] at hi
  omega

lemma tr_counts (x y z i : ℕ) :
    (tr x y z).count i = (if i=1 then x else 0)+(if i=2 then y else 0)+(if i=3 then z else 0) := by
  simp [tr,Multiset.count_replicate,eq_comm]

lemma Trio.form (h : Trio s) : s = tr (s.count 1) (s.count 2) (s.count 3) := by
  ext i
  rw [tr_counts]
  by_cases hi : 1 ≤ i ∧ i ≤ 3
  · obtain ⟨hl,hr⟩ := hi
    interval_cases i <;> norm_num
  rw [Multiset.count_eq_zero.mpr (fun hx => hi (h _ hx))]
  split_ifs <;> omega

lemma tr_formulas (x y z : ℕ) :
    (tr x y z).sum = x+2*y+3*z ∧ loss (tr x y z) = y+2*z ∧ cost (tr x y z) = y+3*z := by
  norm_num [tr,loss,cost,Multiset.sum_replicate,Nat.choose] ; omega

lemma tr_value (x y z j : ℕ) :
    sigPolyVal (tr x y z) j = j^x * (j+1).choose 2 ^ y * (j+2).choose 3 ^ z := by
  simp [tr,sigPolyVal,Multiset.prod_replicate,show 1+j-1=j by omega,
    show 2+j-1=j+1 by omega,show 3+j-1=j+2 by omega]

def twos (n b : ℕ) := tr 0 (b+n) 0
def threes (n b : ℕ) := tr (2*b-n) 0 n

lemma trio_disjoint (h : MatchAt (s+w) (t+w) u) (hs : Trio s) (ht : Trio t)
    (hd : ∀ i, s.count i = 0 ∨ t.count i = 0) (hc : t.count 3 ≥ s.count 3) :
    ∃ n b, n < b ∧ b < 2*n ∧ s=twos n b ∧ t=threes n b := by
  have hf := h.hd
  rw [Multiset.sum_add,Multiset.sum_add] at hf
  have hg := shifted_loss h
  have hh := shifted_loss h.flip
  rw [hs.form,ht.form] at hf hg hh
  obtain ⟨hs1,hs2,hs3⟩ := tr_formulas (s.count 1) (s.count 2) (s.count 3)
  obtain ⟨ht1,ht2,ht3⟩ := tr_formulas (t.count 1) (t.count 2) (t.count 3)
  rw [hs1,ht1] at hf
  rw [hs2,ht3] at hg
  rw [ht2,hs3] at hh
  have := hd 1
  have := hd 2
  have := hd 3
  refine ⟨t.count 3,s.count 2-t.count 3,by omega,by omega,?_,?_⟩
  · exact hs.form.trans (by unfold twos; congr 1 <;> omega)
  · exact ht.form.trans (by unfold threes; congr 1 <;> omega)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {s t w : Multiset ℕ} {n b : ℕ} {u : ℝ}

lemma MatchAt.trio_split (h : MatchAt s t u) (hs : Trio s) (ht : Trio t) :
    ∃ w n b, Trio w ∧ n < b ∧ b < 2*n ∧
      MatchAt (twos n b+w) (threes n b+w) u := by
  let W := s ∩ t
  have h1 : s = s-t+W := (Multiset.sub_add_inter _ _).symm
  have h2 : t = t-s+W := by unfold W; rw [Multiset.inter_comm,Multiset.sub_add_inter]
  have hh : MatchAt (s-t+W) (t-s+W) u := by rw [← h1,← h2]; exact h
  have ha : Trio (s-t+W) := by rw [← h1]; exact hs
  have hb : Trio (t-s+W) := by rw [← h2]; exact ht
  have hd (i : ℕ) : (s-t).count i = 0 ∨ (t-s).count i = 0 := by
    rw [Multiset.count_sub,Multiset.count_sub]; omega
  rcases le_total ((s-t).count 3) ((t-s).count 3) with hc|hc
  · obtain ⟨n,b,hn,hl,hx,hy⟩ := trio_disjoint hh ha.left hb.left hd hc
    exact ⟨W,n,b,ha.right,hn,hl,by rw [← hx,← hy]; exact hh⟩
  · obtain ⟨n,b,hn,hl,hx,hy⟩ := trio_disjoint hh.flip hb.left ha.left (fun i => (hd i).symm) hc
    exact ⟨W,n,b,ha.right,hn,hl,by rw [← hx,← hy]; exact hh.flip⟩

lemma growth_sum (s t : Multiset ℕ) (j : ℕ) :
    growth (s+t) j = growth s j * growth t j := by simp [growth]

lemma growth_antitone (s : Multiset ℕ) {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) :
    growth s j ≤ growth s i := by
  induction s using Multiset.induction_on with
  | empty => simp [growth]
  | cons e s ih =>
    rw [growth_cons,growth_cons]
    exact mul_le_mul (by gcongr) ih (growth_pos _ _).le (by positivity)

structure Mode (s : Multiset ℕ) (c : ℝ) : Prop where
  early : ∀ {j : ℕ}, 1 ≤ j → j ≤ 3 →
    (sigPolyVal s j : ℝ)^5 ≤ c * (sigPolyVal s 4 : ℝ)^(j+1)
  fourth : (growth s 4)^5 ≤ c * sigPolyVal s 4

variable {c d : ℝ}

lemma Mode.late (h : Mode s c) {j : ℕ} (hj : 4 ≤ j) :
    (growth s j)^5 ≤ c * sigPolyVal s 4 :=
  (pow_le_pow_left₀ (growth_pos _ _).le (growth_antitone s (by decide) hj) 5).trans h.fourth

lemma Mode.add (h : Mode s c) (g : Mode t d) : Mode (s+t) (c*d) := by
  constructor
  · intro j hj hj'
    rw [sigPolyVal_add,sigPolyVal_add,Nat.cast_mul,Nat.cast_mul,mul_pow,mul_pow,
      mul_mul_mul_comm c d]
    have hc := h.early hj hj'
    exact mul_le_mul hc (g.early hj hj') (by positivity) (le_trans (by positivity) hc)
  · rw [growth_sum,sigPolyVal_add,Nat.cast_mul,mul_pow,mul_mul_mul_comm c d]
    have hn := growth_pos s 4
    have hp := growth_pos t 4
    exact mul_le_mul h.fourth g.fourth (by positivity) (le_trans (by positivity) h.fourth)

lemma Mode.mono (h : Mode s c) (hc : c ≤ d) : Mode s d :=
  ⟨fun hj hj' => (h.early hj hj').trans (mul_le_mul_of_nonneg_right hc (by positivity)),
   h.fourth.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩

lemma Quartet.mode (h : Quartet s) : Mode s 1 :=
  (show Mode s ((19/20:ℝ)^s.card) from ⟨fun hj hj' => h.early hj hj',h.late le_rfl⟩).mono
    (pow_le_one₀ (by norm_num) (by norm_num))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {s t w : Multiset ℕ} {n b : ℕ} {u : ℝ}

lemma tr_join (x y z i j k : ℕ) :
    tr x y z + tr i j k = tr (x+i) (y+j) (z+k) := by
  ext a
  rw [Multiset.count_add,tr_counts,tr_counts,tr_counts]
  split_ifs <;> omega

lemma tr_growth (x y z j : ℕ) : growth (tr x y z) j =
    (1+1/(j:ℝ))^x*(1+2/(j:ℝ))^y*(1+3/(j:ℝ))^z := by
  simp [tr,growth,Multiset.prod_replicate]

lemma block_pair : Mode (tr 0 2 0) (2/3) ∧ Mode (tr 1 0 1) (2/3) := by
  constructor <;> constructor
  all_goals first | (intro j hj hj'; interval_cases j <;> norm_num [tr_value,Nat.choose]) |
    norm_num [tr_growth,tr_value,Nat.choose]

lemma repeat_mode {x y z : ℕ} {c : ℝ} (h : Mode (tr x y z) c) (n : ℕ) :
    Mode (tr (x*n) (y*n) (z*n)) (c^n) := by
  induction n with
  | zero =>
    simp only [mul_zero,pow_zero]
    exact (tr_parts _ _ _).four.mode
  | succ n ih =>
    have hh := ih.add h
    rw [tr_join] at hh
    rw [pow_succ,mul_add,mul_add,mul_add,mul_one,mul_one,mul_one]
    exact hh

lemma twos_mode (hw : Trio w) (hn : n < b) : Mode (twos n b+w) ((2/3:ℝ)^n) := by
  have h := repeat_mode block_pair.1 n
  rw [zero_mul] at h
  have hh := (h.add (tr_parts 0 (b-n) 0).four.mode).add hw.four.mode
  rw [tr_join,mul_one,mul_one,show 2*n+(b-n)=b+n by omega] at hh
  exact hh

lemma threes_mode (hw : Trio w) (hn : n < b) : Mode (threes n b+w) ((2/3:ℝ)^n) := by
  have h := repeat_mode block_pair.2 n
  rw [zero_mul,one_mul] at h
  have hh := (h.add (tr_parts (2*b-2*n) 0 0).four.mode).add hw.four.mode
  rw [tr_join,mul_one,mul_one,show n+(2*b-2*n)=2*b-n by omega] at hh
  exact hh

lemma reduced_four (hn : n < b) :
    sigPolyVal (twos n b) 4 * 2^(3*b-n) = sigPolyVal (threes n b) 4 * 5^b := by
  norm_num [twos,threes,tr_value,Nat.choose]
  rw [show (10:ℕ) = 2*5 by decide,show (20:ℕ)=2^2*5 by decide,
    show (4:ℕ)=2^2 by decide,mul_pow,mul_pow,← pow_mul,← pow_mul,pow_add,pow_add]
  have he : 2^b * 2^n * 2^(3*b-n) = (2:ℕ)^(2*(2*b-n)) * 2^(2*n) := by
    rw [← pow_add,← pow_add,← pow_add,show b+n+(3*b-n)=2*(2*b-n)+2*n by omega]
  rw [show 2^b*2^n*(5^b*5^n)*2^(3*b-n) =
    2^b * 2^n * 2^(3*b-n) * (5^b*5^n) by ring,he]
  ring

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {s t : Multiset ℕ} {u : ℝ} {k j n : ℕ}

lemma mode_power {n : ℕ} (hn : 9*(k+1) ≤ n) :
    (2/3:ℝ)^n * 5 ≤ ((1/2:ℝ)^k)^5 := by
  have hm : (2/3:ℝ)^9 ≤ (1/2:ℝ)^5 := by norm_num
  calc
    _ ≤ (2/3:ℝ)^(9*(k+1))*5 := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by norm_num)
    _ ≤ ((1/2:ℝ)^5)^(k+1)*5 := by rw [pow_mul]; gcongr
    _ ≤ _ := by
      rw [pow_succ,← pow_mul,mul_comm 5 k,pow_mul]
      linarith [show 0 ≤ ((1/2:ℝ)^k)^5 by positivity]
lemma MatchAt.mode_early (h : MatchAt s t u) (hs : Mode s ((2/3:ℝ)^n))
    (hn : 9*(k+1) ≤ n) (hj : j ≤ 2) :
    rayRate s u j ≤ 5*(1/2:ℝ)^k := by
  have hu := h.hu
  have hl := hs.early (j := j+1) (by omega) (by omega)
  have hp := rayRate_pos s h.hu 3
  have ht : rayRate s u 3 ^ (j+2) ≤ (5:ℝ)^5 :=
    (pow_le_pow_left₀ hp.le (h.rate_bound 3) _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hh : (2/3:ℝ)^n ≤ ((1/2:ℝ)^k)^5 := by
    linarith [mode_power hn, show 0 ≤ (2/3:ℝ)^n by positivity]
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ (2/3:ℝ)^n * rayRate s u 3 ^ (j+2) := by
      unfold rayRate
      rw [mul_pow,mul_pow,← mul_assoc,← pow_mul,← pow_mul,mul_comm (j+2) 5]
      exact mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ _ := by
      rw [mul_pow, mul_comm ((5:ℝ)^5)]
      exact mul_le_mul hh ht (by positivity) (by positivity)

lemma MatchAt.mode_late (h : MatchAt s t u) (hs : Mode s ((2/3:ℝ)^n))
    (hn : 9*(k+1) ≤ n) (hj : 3 ≤ j) :
    rayRate s u (j+1) ≤ rayRate s u j * (1/2:ℝ)^k := by
  have hu := h.hu
  have hg : growth s (j+1) * u ≤ (1/2:ℝ)^k := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
    rw [mul_pow]
    calc
      _ ≤ (2/3:ℝ)^n * rayRate s u 3 := by
        rw [rayRate,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hs.late (by omega)) (by positivity)
      _ ≤ (2/3:ℝ)^n * 5 := mul_le_mul_of_nonneg_left (h.rate_bound _) (by positivity)
      _ ≤ _ := mode_power hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (rayRate_pos s hu j).le)
  unfold rayRate
  rw [growth_step s (j+1) (by omega),show j+1+2=j+2+1 by omega,pow_succ u (j+2)]
  exact le_of_eq (by ring)
lemma MatchAt.mode_tail (h : MatchAt s t u) (hs : Mode s ((2/3:ℝ)^n))
    (hk : 1 ≤ k) (hn : 9*(k+1) ≤ n) (i : ℕ) :
    rayRate s u (i+4) ≤ 5*(1/2:ℝ)^k * (1/2:ℝ)^i := by
  induction i with
  | zero =>
    rw [pow_zero,mul_one]
    exact (h.mode_late hs hn (j := 3) (by decide)).trans
      (mul_le_mul_of_nonneg_right (h.rate_bound 3) (by positivity))
  | succ i ih =>
    rw [pow_succ _ i,← mul_assoc,show i+1+4=i+4+1 by omega]
    exact (h.mode_late hs hn (j := i+4) (by omega)).trans
      (mul_le_mul ih (pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
        (by positivity) (by positivity))

lemma MatchAt.mode_sum (h : MatchAt s t u) (hs : Mode s ((2/3:ℝ)^n))
    (hk : 1 ≤ k) (hn : 9*(k+1) ≤ n) :
    (1-u)⁻¹ ≤ rayRate s u 3 + 25*(1/2:ℝ)^k := by
  have hh := (hasSum_nat_add_iff' 4).mpr h.rate_sum
  have he := hasSum_le (h.mode_tail hs hk hn) hh (half_sum.mul_left _)
  norm_num [Finset.sum_range_succ] at he
  linarith [h.mode_early hs hn (j := 0) (by decide),
    h.mode_early hs hn (j := 1) (by decide),h.mode_early hs hn (j := 2) (by decide)]

lemma MatchAt.mode_lower (h : MatchAt s t u) (hs : Mode s ((2/3:ℝ)^n))
    (hk : 6 ≤ k) (hn : 9*(k+1) ≤ n) :
    (1/2:ℝ) ≤ rayRate s u 3 := by
  have ha : (1/2:ℝ)^k ≤ (1/2:ℝ)^6 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have hu := h.hu
  have hv := h.hv
  have hb : 1 ≤ (1-u)⁻¹ := by rw [← one_div,le_div_iff₀ (by linarith)]; linarith
  linarith [h.mode_sum hs (by omega) hn]

lemma MatchAt.mode_error (h : MatchAt s t u) (ht : Mode t ((2/3:ℝ)^n))
    (hk : 1 ≤ k) (hn : 9*(k+1) ≤ n) :
    rayRate s u 3 ≤ rayRate t u 3 + 25*(1/2:ℝ)^k :=
  (h.rate_upper 3).1.trans (h.flip.mode_sum ht hk hn)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {w : Multiset ℕ} {n b k : ℕ} {u : ℝ}

lemma MatchAt.trio_close (h : MatchAt (twos n b+w) (threes n b+w) u)
    (hw : Trio w) (hn : n < b) (hk : 9*(k+7) ≤ n) :
    |(5:ℝ)^b-2^(3*b-n)| * 2^k < 2^(3*b-n) := by
  let S := rayRate (twos n b+w) u 3
  let T := rayRate (threes n b+w) u 3
  let a := 3*b-n
  have hs := twos_mode hw hn
  have ht := threes_mode hw hn
  have hh : 9*((k+6)+1) ≤ n := hk
  have he : |S-T| ≤ 25*(1/2:ℝ)^(k+6) := by
    have h1 : S ≤ T + 25*(1/2:ℝ)^(k+6) := h.mode_error ht (by omega) hh
    have h2 : T ≤ S + 25*(1/2:ℝ)^(k+6) := h.flip.mode_error hs (by omega) hh
    rw [abs_le]
    constructor <;> linarith
  have hr : (1/2:ℝ) ≤ T := h.flip.mode_lower ht (by omega) hh
  have hx : S*2^a = T*5^b := by
    have hm : (sigPolyVal (twos n b) 4 : ℝ)*2^a = sigPolyVal (threes n b) 4 * 5^b :=
      by exact_mod_cast reduced_four hn
    unfold S T
    rw [add_comm (twos n b),add_comm (threes n b),split_rate,split_rate,
      mul_right_comm,mul_right_comm _ _ ((5:ℝ)^b),hm]
  have hl : |S-T| * 2^k ≤ (25:ℝ)/64 := by
    refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
    rw [pow_add,div_pow,one_pow]
    have hp : (2:ℝ)^k ≠ 0 := by positivity
    field_simp
    <;> norm_num
  have hm : T*|(5:ℝ)^b-2^a| = |S-T| *2^a := by
    conv_lhs => rw [← abs_of_nonneg (by linarith : 0 ≤ T),← abs_mul]
    rw [
      show T*((5:ℝ)^b-2^a)=(S-T)*2^a by linear_combination -hx,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^a)]
  change |(5:ℝ)^b-2^a| * 2^k < 2^a
  apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ T)
  rw [← mul_assoc,hm,mul_right_comm]
  exact mul_lt_mul_of_pos_right (by linarith) (by positivity)

lemma MatchAt.trio_bound (h : MatchAt (twos n b+w) (threes n b+w) u)
    (hw : Trio w) (hn : n < b) (hb : b < 2*n) : n < 171 := by
  by_contra! hn'
  by_cases h1 : n < 216
  · exact (approx_500.gap (b := b) (by omega) (by omega) (3*b-n)).not_ge
      (h.trio_close hw hn (k := 12) (by omega)).le
  by_cases h2 : n < 9*(517+7)
  · exact (approx_20000.gap (b := b) (by omega) (by omega) (3*b-n)).not_ge
      (h.trio_close hw hn (k := 17) (by omega)).le
  let k := n/9-7
  have hk : 517 ≤ k := by unfold k; omega
  have ha : 3*b-n ≤ 1000000*k := by unfold k; omega
  exact (all_two_five (b := b) (by omega) (by omega) hk ha).not_ge
    (h.trio_close hw hn (k := k) (by unfold k; omega)).le

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {s t : Multiset ℕ} {u : ℝ}

lemma Trio.card (hs : Trio s) : s.sum ≤ s.card*3 := sum_parts fun x hx => (hs x hx).2

lemma Trio.val (hs : Trio s) :
    (20:ℝ)^s.sum ≤ (sigPolyVal s 4 : ℝ)^3 := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    obtain ⟨⟨h1,h2⟩,ht⟩ := Multiset.forall_mem_cons.mp hs
    rw [Multiset.sum_cons,pow_add,value_cons,Nat.cast_mul,mul_pow]
    exact mul_le_mul (by interval_cases e <;> norm_num [Nat.choose])
      (ih ht) (by positivity) (by positivity)

lemma Trio.tenth (hs : Trio s) :
    growth s 10 ^ 5 ≤ (1/2:ℝ)^s.card * sigPolyVal s 4 := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPolyVal,growth]
  | cons e s ih =>
    obtain ⟨⟨h1,h2⟩,ht⟩ := Multiset.forall_mem_cons.mp hs
    have hp := growth_pos s 10
    rw [growth_cons,mul_pow,value_cons,Nat.cast_mul,Multiset.card_cons,pow_succ' (1/2:ℝ),
      mul_mul_mul_comm (1/2:ℝ)]
    exact mul_le_mul (by interval_cases e <;> norm_num [Nat.choose]) (ih ht)
      (by positivity) (by positivity)

lemma MatchAt.trio_u (h : MatchAt s t u) (hs : Trio s) : u ≤ 1/10 := by
  have he : 500000 < (sigPolyVal s 4 : ℝ) := by
    apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
    exact lt_of_lt_of_le (by norm_num : (500000:ℝ)^3 < 20^18)
      ((pow_le_pow_right₀ (by norm_num) h.large_weight).trans hs.val)
  by_contra! hu
  have hh := h.rate_bound 3
  rw [rayRate] at hh
  change (sigPolyVal s 4 : ℝ) * u^5 ≤ 5 at hh
  have ht := pow_le_pow_left₀ (by norm_num) hu.le 5
  linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (sigPolyVal s 4:ℝ))]

lemma MatchAt.trio_upper (h : MatchAt s t u) (hs : Trio s) :
    rayRate s u 3 ≤ 10/9 := by
  apply (h.rate_upper 3).1.trans
  have hv := h.hv
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  linarith [h.trio_u hs]

lemma rayRate_step (s : Multiset ℕ) (u : ℝ) (j : ℕ) :
    rayRate s u (j+1) = rayRate s u j * (growth s (j+1)*u) := by
  unfold rayRate
  rw [growth_step _ _ (by omega),show j+1+2=j+2+1 by omega,pow_succ u (j+2)]
  ring

lemma MatchAt.after_ten (h : MatchAt s t u) (hs : Trio s) {j : ℕ} (hj : 9 ≤ j) :
    rayRate s u (j+1) ≤ rayRate s u j * (1/2:ℝ) := by
  rw [rayRate_step]
  apply mul_le_mul_of_nonneg_left _ (rayRate_pos s h.hu _).le
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by norm_num)
  rw [mul_pow]
  have hu := h.hu
  have hc : 6 ≤ s.card := by have := hs.card; have := h.large_weight; omega
  calc
    _ ≤ (1/2:ℝ)^s.card * rayRate s u 3 := by
      rw [rayRate,← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (growth_pos _ _).le
        (growth_antitone s (i:=10) (by decide) (by omega)) _).trans hs.tenth) (by positivity)
    _ ≤ (1/2:ℝ)^6 * (10/9) := mul_le_mul
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc)
      (h.trio_upper hs) (rayRate_pos _ hu _).le (by norm_num)
    _ ≤ _ := by norm_num

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {s t : Multiset ℕ} {u c : ℝ} {j m : ℕ}

lemma MatchAt.tail_ceiling (h : MatchAt s t u) (hc : 0 ≤ c) (hc' : c < 1)
    (hm : ∀ i ≥ m, rayRate s u (i+1) ≤ rayRate s u i * c) :
    (1-u)⁻¹ ≤ (∑ i ∈ Finset.range m, rayRate s u i) + rayRate s u m * (1-c)⁻¹ := by
  have hh := (hasSum_nat_add_iff' m).mpr h.rate_sum
  have hu (i : ℕ) : rayRate s u (i+m) ≤ rayRate s u m * c^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show i+1+m=i+m+1 by omega,pow_succ,← mul_assoc]
      exact (hm (i+m) (by omega)).trans (mul_le_mul_of_nonneg_right ih hc)
  have he := hasSum_le hu hh ((hasSum_geometric_of_lt_one hc hc').mul_left _)
  linarith

lemma MatchAt.partial_floor (h : MatchAt s t u) (m : ℕ) :
    (∑ i ∈ Finset.range m, rayRate s u i) ≤ (1-u)⁻¹ := by
  rw [← h.rate_sum.tsum_eq]
  exact h.rate_sum.summable.sum_le_tsum _ (fun i _ => (rayRate_pos _ h.hu _).le)

lemma MatchAt.tail_tenth (h : MatchAt s t u) (hs : Trio s) :
    (1-u)⁻¹ ≤ (∑ i ∈ Finset.range 9, rayRate s u i) + 2*rayRate s u 9 := by
  have he := h.tail_ceiling (m := 9) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (fun _ hi => h.after_ten hs hi)
  norm_num at he
  linarith

lemma MatchAt.low_head (h : MatchAt s t u) (hs : Trio s) (hj : j ≤ 2)
    (hl : rayRate s u 3 ≤ (2/3:ℝ)^5) :
    rayRate s u j ≤ (2/3:ℝ)^(j+2) := by
  have he := hs.four.mode.early (j:=j+1) (by omega) (by omega)
  rw [one_mul] at he
  have hu := h.hu
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ rayRate s u 3 ^ (j+2) := by
      unfold rayRate
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm (j+2) 5]
      exact mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ ((2/3:ℝ)^5)^(j+2) := pow_le_pow_left₀ (rayRate_pos _ hu _).le hl _
    _ = _ := by rw [← pow_mul,← pow_mul,mul_comm 5]

lemma MatchAt.trio_lower (h : MatchAt s t u) (hs : Trio s) :
    (2/3:ℝ)^5 ≤ rayRate s u 3 := by
  by_contra! hl
  have hu := h.hu
  have hv := h.hv
  have hm (i : ℕ) (hi : 3 ≤ i) : rayRate s u (i+1) ≤ rayRate s u i * (2/3:ℝ) := by
    rw [rayRate_step]
    apply mul_le_mul_of_nonneg_left _ (rayRate_pos _ hu _).le
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by norm_num)
    rw [mul_pow]
    have he := hs.four.mode.late (j:=i+1) (by omega)
    rw [one_mul] at he
    exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ u^5)).trans hl.le
  have he := h.tail_ceiling (by norm_num) (by norm_num) hm
  have h0 : rayRate s u 0 ≤ 1/100 := by
    rw [rayRate,zero_add,sigPolyVal_one,Nat.cast_one,one_mul]
    exact (pow_le_pow_left₀ hu.le (h.trio_u hs) _).trans (by norm_num)
  have hone : 1 ≤ (1-u)⁻¹ := by rw [← one_div,le_div_iff₀ (by linarith)]; linarith
  norm_num [Finset.sum_range_succ] at he
  linarith [h.low_head hs (j := 1) (by decide) hl.le,h.low_head hs (j := 2) (by decide) hl.le]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def upperNum (j : ℕ) := 3^(4-j)*21^(j-4)
def upperDen (j : ℕ) := 2^(4-j)*20^(j-4)

lemma fourth_scale {x : ℝ} (hl : (2/3:ℝ)^5 ≤ x) (hr : x ≤ (21/20:ℝ)^5) (j : ℕ) :
    x^(j+1)*(upperDen j : ℝ)^5 ≤ x^5*(upperNum j : ℝ)^5 := by
  have hx : 0 ≤ x := le_trans (by norm_num) hl
  unfold upperDen upperNum
  push_cast
  rcases le_total j 4 with hj|hj
  · rw [Nat.sub_eq_zero_of_le hj,pow_zero,pow_zero,mul_one,mul_one,
      show x^5=x^(j+1)*x^(4-j) by rw [← pow_add,show j+1+(4-j)=5 by omega],
      mul_assoc,← pow_mul,← pow_mul,mul_comm (4-j) 5,pow_mul,pow_mul,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  · rw [Nat.sub_eq_zero_of_le hj,pow_zero,pow_zero,one_mul,one_mul,
      show x^(j+1)=x^5*x^(j-4) by rw [← pow_add,show 5+(j-4)=j+1 by omega],
      mul_assoc,← pow_mul,← pow_mul,mul_comm (j-4) 5,pow_mul,pow_mul,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

lemma charge_algebra {A B W V T N H F G u : ℝ} {p : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hW : 0 < W) (hV : 0 ≤ V) (hT : 0 < T)
    (hN : 0 < N) (hH : 0 < H) (hF : 0 ≤ F) (hG : 0 < G) (hu : 0 < u)
    (hv : V^5*G ≤ F*W^p)
    (hs : (T*W*u^5)^p*H^5 ≤ (T*W*u^5)^5*N^5)
    (hc : (A*N*T)^5*F ≤ (B*H)^5*T^p*G) :
    A*V*u^p ≤ B*W*u^5 := by
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity) 
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (N*T)^5*G)
  calc
    _ = ((A*N*T)^5 * (V^5*G)) * (u^5)^p := by rw [← pow_mul,mul_comm 5 p,pow_mul]; ring
    _ ≤ ((A*N*T)^5 * (F*W^p)) * (u^5)^p := by gcongr
    _ = (A*N*T)^5*F * (W^p*(u^5)^p) := by ring
    _ ≤ (B*H)^5*T^p*G * (W^p*(u^5)^p) := by gcongr
    _ = (B^5*G) * ((T*W*u^5)^p*H^5) := by simp only [mul_pow]; ring
    _ ≤ (B^5*G) * ((T*W*u^5)^5*N^5) := by gcongr
    _ = _ := by ring

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {w : Multiset ℕ} {j n : ℕ}

lemma Quartet.every (h : Quartet w) (hj : 1 ≤ j) :
    (sigPolyVal w j : ℝ)^5 ≤ (sigPolyVal w 4 : ℝ)^(j+1) := by
  rcases le_or_gt j 3 with hh|hh
  · simpa only [one_mul] using h.mode.early hj hh
  induction j,hh using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj' ih =>
    have he := h.mode.late (j:=j) (by omega)
    rw [one_mul] at he
    have hp := growth_pos w j
    rw [growth_step _ _ (by omega),mul_pow,pow_succ _ (j+1)]
    exact mul_le_mul (ih (by omega)) he (by positivity) (by positivity)

def trioWeight (w : Multiset ℕ) := w.count 1 + 4*w.count 2 + 9*w.count 3

lemma Trio.third (h : Trio w) :
    (sigPolyVal w 3 : ℝ)^5 ≤ (19/20:ℝ)^trioWeight w * (sigPolyVal w 4 : ℝ)^4 := by
  induction w using Multiset.induction_on with
  | empty => simp [trioWeight,sigPolyVal]
  | cons i w ih =>
    obtain ⟨⟨hi,hj⟩,hw⟩ := Multiset.forall_mem_cons.mp h
    let e := if i=1 then 1 else if i=2 then 4 else 9
    have ht : trioWeight (i ::ₘ w) = e+trioWeight w := by
      unfold e trioWeight
      interval_cases i <;> norm_num [Multiset.count_cons] <;> omega
    have he : ((i+3-1).choose i : ℝ)^5 ≤ (19/20:ℝ)^e * ((i+4-1).choose i : ℝ)^4 := by
      unfold e
      interval_cases i <;> norm_num [Nat.choose]
    rw [ht,pow_add,value_cons,value_cons,Nat.cast_mul,Nat.cast_mul,mul_pow,mul_pow,
      mul_mul_mul_comm ((19/20:ℝ)^e)]
    exact mul_le_mul he (ih hw) (by positivity) (by positivity)

def gainN (n j : ℕ) := if j = 3 then 19^n else 1
def gainD (n j : ℕ) := if j = 3 then 20^n else 1

lemma Trio.credit (h : Trio w) (hj : 1 ≤ j) (hn : n ≤ trioWeight w) :
    (sigPolyVal w j : ℝ)^5 * gainD n j ≤ (gainN n j:ℝ) * (sigPolyVal w 4 : ℝ)^(j+1) := by
  by_cases h3 : j = 3
  · subst j
    simp only [gainN,gainD,if_true,Nat.cast_pow,Nat.cast_ofNat]
    have he := h.third.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by positivity))
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at he
    exact he
  simpa [gainN,gainD,h3] using h.four.every hj

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def pays (n j O T D k : ℕ) : Bool :=
  decide (((100*O)*upperNum j*T)^5 * gainN n j ≤ (D*k*upperDen j)^5*T^(j+1)*gainD n j)

variable {s t w : Multiset ℕ} {u : ℝ} {n j k O D : ℕ}

lemma MatchAt.paid (h : MatchAt (t+w) s u) (ht : Trio (t+w)) (hn : n ≤ trioWeight w)
    (hj : 1 ≤ j) (hc : pays n j O (sigPolyVal t 4) D k = true) :
    (100:ℝ)*O*sigPolyVal w j*u^(j+1) ≤ (D:ℝ)*k*sigPolyVal w 4*u^5 := by
  have hu := h.hu
  have hw : 0 < (sigPolyVal w 4 : ℝ) := val_pos _ 3
  have ht' : 0 < (sigPolyVal t 4 : ℝ) := val_pos _ 3
  have hn' : 0 < (upperNum j : ℝ) := by unfold upperNum; positivity
  have hd' : 0 < (upperDen j : ℝ) := by unfold upperDen; positivity
  have hF : 0 ≤ (gainN n j:ℝ) := by positivity
  have hG : 0 < (gainD n j:ℝ) := by unfold gainD; split <;> positivity
  have hh := fourth_scale (h.trio_lower ht)
    ((h.trio_upper ht).trans (by norm_num)) j
  rw [rayRate,sigPolyVal_add,Nat.cast_mul] at hh
  simp only [pays,decide_eq_true_eq] at hc
  exact charge_algebra (by positivity) (by positivity) hw (by positivity) ht' hn' hd' hF hG hu
    (ht.right.credit hj hn) hh (by exact_mod_cast hc)

def paysAt (n : ℕ) (f g : ℕ → ℕ) (c : ℕ → ℕ) (i : ℕ) : Bool :=
  if i=3 then true else
  pays n (i+1) (g (i+1)-f (i+1)) (g 4) (f 4-g 4) (c (i+1))

def lead (s t w : Multiset ℕ) (u : ℝ) :=
  ((sigPolyVal s 4 - sigPolyVal t 4 : ℕ) : ℝ)*sigPolyVal w 4*u^5

lemma MatchAt.leading (h : MatchAt (s+w) (t+w) u)
    (hp : sigPolyVal t 4 < sigPolyVal s 4) :
    0 < lead s t w u ∧ rayRate (s+w) u 3-rayRate (t+w) u 3 = lead s t w u := by
  unfold lead
  have hu := h.hu
  have hw : 0 < (sigPolyVal w 4 : ℝ) := val_pos _ 3
  constructor
  · exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp)) hw) (by positivity)
  rw [Nat.cast_sub hp.le,rayRate,rayRate,sigPolyVal_add,sigPolyVal_add,Nat.cast_mul,Nat.cast_mul]
  ring

lemma MatchAt.paid_term (h : MatchAt (s+w) (t+w) u) (ht : Trio (t+w))
    (hn : n ≤ trioWeight w) {c : ℕ → ℕ} {i : ℕ} (hi : i≠3)
    (hc : paysAt n (sigPolyVal s) (sigPolyVal t) c i = true) :
    100*(rayRate (t+w) u i - rayRate (s+w) u i) ≤ c (i+1)*lead s t w u := by
  rw [paysAt,if_neg hi] at hc
  have hh := h.flip.paid ht hn (by omega) hc
  have hu := h.hu
  have he : (sigPolyVal t (i+1) : ℝ) - sigPolyVal s (i+1) ≤
      ((sigPolyVal t (i+1)-sigPolyVal s (i+1) : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (by omega : sigPolyVal t (i+1) ≤ _ + sigPolyVal s (i+1))
  rw [rayRate,rayRate,sigPolyVal_add,sigPolyVal_add,Nat.cast_mul,Nat.cast_mul,lead]
  have he' := mul_le_mul_of_nonneg_right he
    (show 0 ≤ 100*(sigPolyVal w (i+1):ℝ)*u^(i+1+1) by positivity)
  linarith

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def cheap (c : ℕ → ℕ) : Prop :=
  c 1 + c 2 + c 3 + c 5 + c 6 + c 7 + c 8 + c 9 + 2*c 10 < 100

def wins (n : ℕ) (f g c : ℕ → ℕ) : Bool :=
  decide (g 4 < f 4) && (List.range 9).all (paysAt n f g c) &&
  pays n 10 (g 10) (g 4) (f 4-g 4) (c 10)

set_option maxHeartbeats 1000000 in
lemma MatchAt.no_win {s t w : Multiset ℕ} {u : ℝ} {n : ℕ} {c : ℕ → ℕ}
    (h : MatchAt (s+w) (t+w) u) (ht : Trio (t+w)) (hn : n ≤ trioWeight w)
    (hc : cheap c) (hw : wins n (sigPolyVal s) (sigPolyVal t) c = true) : False := by
  simp only [wins,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hw
  obtain ⟨⟨hp,ha⟩,hb⟩ := hw
  obtain ⟨hl,he⟩ := h.leading hp
  have hv : 100*rayRate (t+w) u 9 ≤ c 10 * lead s t w u := by
    have hh := h.flip.paid ht hn (by decide) hb
    rw [rayRate,sigPolyVal_add,Nat.cast_mul,lead]
    norm_num at hh ⊢
    linarith
  have hd := h.partial_floor 9
  have hu := h.flip.tail_tenth ht
  norm_num [Finset.sum_range_succ] at hd hu
  have hg : (c 1 : ℝ)+c 2+c 3+c 5+c 6+c 7+c 8+c 9+2*c 10 < 100 := by
    unfold cheap at hc
    exact_mod_cast hc
  have hr := mul_lt_mul_of_pos_right hg hl
  have h0 := h.paid_term ht hn (by decide : 0 ≠ 3) (ha _ (by decide))
  have h1 := h.paid_term ht hn (by decide : 1 ≠ 3) (ha _ (by decide))
  have h2 := h.paid_term ht hn (by decide : 2 ≠ 3) (ha _ (by decide))
  have h4 := h.paid_term ht hn (by decide : 4 ≠ 3) (ha _ (by decide))
  have h5 := h.paid_term ht hn (by decide : 5 ≠ 3) (ha _ (by decide))
  have h6 := h.paid_term ht hn (by decide : 6 ≠ 3) (ha _ (by decide))
  have h7 := h.paid_term ht hn (by decide : 7 ≠ 3) (ha _ (by decide))
  have h8 := h.paid_term ht hn (by decide : 8 ≠ 3) (ha _ (by decide))
  linarith only [h0,h1,h2,h4,h5,h6,h7,h8,he,hv,hd,hu,hr]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def polN (x y z j : ℕ) := j^x * (j+1).choose 2 ^ y * (j+2).choose 3 ^ z

lemma polN_eq (x y z : ℕ) : sigPolyVal (tr x y z) = polN x y z :=
  funext (tr_value x y z)

def costA : ℕ → ℕ
  | 1 => 0
  | 3 => 88
  | _ => 1

def costB : ℕ → ℕ
  | 1 => 0
  | 5 => 67
  | 6 => 4
  | 7 => 3
  | _ => 1

def costC : ℕ → ℕ
  | 6 => 10
  | 7 => 14
  | 8 => 8
  | 9 => 4
  | 10 => 29
  | _ => 0

def twoCost (n : ℕ) := if n=2 then costC else costB

lemma twoCost_cheap (n : ℕ) : cheap (twoCost n) := by
  unfold twoCost
  split <;> unfold cheap <;> decide

def bonus (n b : ℕ) := if n=19 ∧ b=28 then 125 else 0

def checkPair (n b : ℕ) : Bool :=
  let f := polN 0 (b+n) 0
  let g := polN (2*b-n) 0 n
  if 10*g 4 ≤ f 4 ∨ 10*f 4 ≤ g 4 then true
  else if g 4 < f 4 then wins (bonus n b) f g costA
  else wins (bonus n b) g f (twoCost n)

def pairRow (n : ℕ) : Bool := (List.range (n-1)).all fun i => checkPair n (n+1+i)

variable {s t w : Multiset ℕ} {n b : ℕ} {u : ℝ}

lemma Trio.add (hs : Trio s) (ht : Trio t) : Trio (s+t) := by
  intro i hi
  rcases Multiset.mem_add.mp hi with h|h
  · exact hs i h
  · exact ht i h

lemma MatchAt.ten_ratio (h : MatchAt (s+w) (t+w) u)
    (hs : Trio (s+w)) (ht : Trio (t+w)) : ¬ 10*sigPolyVal t 4 ≤ sigPolyVal s 4 := by
  intro he
  have hr : 10*rayRate (t+w) u 3 ≤ rayRate (s+w) u 3 := by
    rw [rayRate,rayRate,sigPolyVal_add,sigPolyVal_add,Nat.cast_mul,Nat.cast_mul,←mul_assoc,←mul_assoc]
    have hu := h.hu
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast he) (by positivity)) (by positivity)
  linarith [h.trio_upper hs,h.flip.trio_lower ht]

lemma MatchAt.checked_pair (h : MatchAt (twos n b+w) (threes n b+w) u)
    (hw : Trio w) (hc : checkPair n b = true) : trioWeight w < bonus n b := by
  have hs := (tr_parts 0 (b+n) 0).add hw
  have ht := (tr_parts (2*b-n) 0 n).add hw
  unfold twos threes at h
  unfold checkPair at hc
  dsimp only at hc
  rw [← polN_eq,← polN_eq] at hc
  rw [if_neg (not_or.mpr ⟨h.ten_ratio hs ht,h.flip.ten_ratio ht hs⟩)] at hc
  by_contra! hl
  split at hc
  · exact h.no_win ht hl (by unfold cheap; decide : cheap costA) hc
  · exact h.flip.no_win hs hl (twoCost_cheap _) hc

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem all_pair_rows : (List.range 171).all pairRow = true := by decide +kernel

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma MatchAt.trio_remains {n b : ℕ} {w : Multiset ℕ} {u : ℝ}
    (h : MatchAt (twos n b+w) (threes n b+w) u) (hw : Trio w)
    (hn : n < b) (hb : b < 2*n) : n=19 ∧ b=28 ∧ trioWeight w < 125 := by
  have hr := List.all_eq_true.mp all_pair_rows n (List.mem_range.mpr (h.trio_bound hw hn hb))
  unfold pairRow at hr
  have hk := List.all_eq_true.mp hr (b-(n+1)) (List.mem_range.mpr (by omega))
  rw [show n+1+(b-(n+1)) = b by omega] at hk
  have hh := h.checked_pair hw hk
  unfold bonus at hh
  split at hh <;> omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def score10 (f : ℕ → ℕ) (L k : ℕ) : ℕ :=
  (L-1)*(f 1*L^9+f 2*L^8+f 3*L^7+f 4*L^6+f 5*L^5+f 6*L^4+f 7*L^3+f 8*L^2+f 9*L^1+k*f 10)

def subSeries (s : Multiset ℕ) (v : ℝ) (k : ℕ) :=
  (1-v)*((∑ i ∈ Finset.range 9, rayRate s v i) + k*rayRate s v 9)

lemma subSeries_mono (s : Multiset ℕ) (k : ℕ) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1/2) :
    subSeries s u k ≤ subSeries s v k := by
  have hm (i : ℕ) : (1-u)*rayRate s u i ≤ (1-v)*rayRate s v i := by
    have h1 : (1-u)*u ≤ (1-v)*v := by nlinarith
    have h2 := pow_le_pow_left₀ hu huv (i+1)
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul h1 h2 (by positivity) (mul_nonneg (by linarith) (by linarith)))
      (Nat.cast_nonneg (α := ℝ) (sigPolyVal s (i+1)))
    unfold rayRate
    rw [show i+2=i+1+1 by omega,pow_succ _ (i+1),pow_succ v (i+1)]
    linarith
  unfold subSeries
  rw [mul_add,mul_add,Finset.mul_sum,Finset.mul_sum,mul_left_comm _ (k:ℝ),
    mul_left_comm (1-v) (k:ℝ)]
  exact add_le_add (Finset.sum_le_sum fun i _ => hm i)
    (mul_le_mul_of_nonneg_left (hm _) (by positivity))

set_option maxHeartbeats 1000000 in
lemma score10_eq (s : Multiset ℕ) (k : ℕ) {L : ℕ} (hL : 2 ≤ L) :
    (score10 (sigPolyVal s) L k : ℝ) = subSeries s (1/(L:ℝ)) k * (L:ℝ)^12 := by
  have hp : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  unfold score10 subSeries
  rw [Nat.cast_mul,Nat.cast_sub (by omega)]
  norm_num [Finset.sum_range_succ,rayRate]
  field_simp

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def splits10 (f g : ℕ → ℕ) (L : ℕ) : Bool :=
  decide (2 ≤ L ∧ L^12 < score10 f L 0 ∧ score10 g L 2 < L^12)

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.series_lower (h : MatchAt s t u) : subSeries s u 0 ≤ 1 := by
  have hu : 0 < 1-u := sub_pos.mpr h.hv
  simpa [subSeries,hu.ne'] using mul_le_mul_of_nonneg_left (h.partial_floor 9) hu.le

lemma MatchAt.series_upper (h : MatchAt s t u) (hs : Trio s) : 1 ≤ subSeries s u 2 := by
  have hu : 0 < 1-u := sub_pos.mpr h.hv
  simpa [subSeries,hu.ne'] using mul_le_mul_of_nonneg_left (h.tail_tenth hs) hu.le

lemma MatchAt.no_split10 (h : MatchAt s t u) (ht : Trio t) {L : ℕ}
    (hh : splits10 (sigPolyVal s) (sigPolyVal t) L = true) : False := by
  obtain ⟨hL,hi,hj⟩ := of_decide_eq_true hh
  have hp : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hv : 1/(L:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hp
  have hp' : (0:ℝ) < L := by linarith
  rcases le_total u (1/(L:ℝ)) with hu|hu
  · have hb : 1 ≤ subSeries t (1/(L:ℝ)) 2 :=
      (h.flip.series_upper ht).trans (subSeries_mono _ _ h.hu.le hu hv)
    have hc : (score10 (sigPolyVal t) L 2 : ℝ) < (L:ℝ)^12 := by exact_mod_cast hj
    rw [score10_eq _ _ hL] at hc
    exact (not_lt_of_ge (le_mul_of_one_le_left (by positivity) hb)) hc
  · have hv' : u ≤ 1/2 := (h.flip.trio_u ht).trans (by norm_num)
    have hb : subSeries s (1/(L:ℝ)) 0 ≤ 1 :=
      (subSeries_mono _ _ (by positivity) hu hv').trans h.series_lower
    have hc : (L:ℝ)^12 < (score10 (sigPolyVal s) L 0 : ℝ) := by exact_mod_cast hi
    rw [score10_eq _ _ hL] at hc
    exact (not_lt_of_ge (mul_le_of_le_one_left (by positivity) hb)) hc

lemma tr_sum (x y z a b c : ℕ) :
    tr x y z + tr a b c = tr (x+a) (y+b) (z+c) := by
  ext i
  simp only [Multiset.count_add,tr_counts]
  split_ifs <;> omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {x y z a b : ℕ} {u : ℝ}

end
end Granvik

namespace Granvik
noncomputable section

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

open Module
abbrev PlaneP := MvPolynomial Bool ℚ
abbrev PlanePt := Bool → ℚ
abbrev planeD (p : PlaneP) := p.totalDegree
abbrev planeV (n : ℕ) := MvPolynomial.restrictTotalDegree Bool ℚ n

def pairMon (i j : ℕ) : Bool →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun b => if b then i else j)

lemma mon_sum (s : Bool →₀ ℕ) : (s.sum fun _ e => e) = s true + s false := by
  rw [Finsupp.sum_fintype _ _ (by simp),Fintype.sum_bool]

@[simp] lemma pairMon_true (i j : ℕ) : pairMon i j true = i := by simp [pairMon]
@[simp] lemma pairMon_false (i j : ℕ) : pairMon i j false = j := by simp [pairMon]

def totalIndex (n : ℕ) := {s : Bool →₀ ℕ // (s.sum fun _ e => e) ≤ n}

def totalEquiv (n : ℕ) : totalIndex n ≃ Σ i : Fin (n+1), Fin (i.val+1) where
  toFun s := ⟨⟨s.val true+s.val false,by have h := s.property; rw [mon_sum] at h; omega⟩,
    ⟨s.val true,by dsimp; omega⟩⟩
  invFun r := ⟨pairMon r.2.val (r.1.val-r.2.val), by
    rw [mon_sum,pairMon_true,pairMon_false]; omega⟩
  left_inv := by
    intro s
    apply Subtype.ext
    ext i
    cases i <;> simp
  right_inv := by
    rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    dsimp at hj
    simp only [pairMon_true]
    have he : j+(i-j)=i := by omega
    simp [he]
    exact (Fin.heq_ext_iff (by simp [he])).mpr rfl

lemma planeV_dim (n : ℕ) : finrank ℚ (planeV n) * 2 = (n+1)*(n+2) := by
  have he : finrank ℚ (planeV n) = Nat.card (totalIndex n) :=
    finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport ℚ {s : Bool →₀ ℕ |
      (s.sum fun _ e => e) ≤ n})
  rw [he,Nat.card_congr (totalEquiv n),Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card,Fintype.card_fin,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i)]
  have hm := Finset.sum_range_id_mul_two (n+1)
  simp only [Nat.add_sub_cancel] at hm
  nlinarith

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

open Module
abbrev planeM (p : PlaneP) (k : ℕ) := (planeV k).map (LinearMap.mulLeft ℚ p)
variable {p q r : PlaneP} {k : ℕ}

lemma planeM_dim (hp : p ≠ 0) (k : ℕ) :
    finrank ℚ (planeM p k) * 2 = (k+1)*(k+2) := by
  have he : Function.Injective (LinearMap.mulLeft ℚ p) := fun _ _ h => mul_left_cancel₀ hp h
  rw [planeM,← (Submodule.equivMapOfInjective _ he _).finrank_eq,planeV_dim]

lemma planeM_mem (hp : p ≠ 0) :
    r ∈ planeM p k ↔ p ∣ r ∧ planeD r ≤ planeD p+k := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    refine ⟨⟨f,rfl⟩,(MvPolynomial.totalDegree_mul p f).trans
      (Nat.add_le_add_left ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hf) _)⟩
  · rintro ⟨⟨f,rfl⟩,hf⟩
    refine ⟨f,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr ?_,rfl⟩
    by_cases he : f=0
    · simp [he]
    unfold planeD at hf
    rw [MvPolynomial.totalDegree_mul_of_isDomain hp he] at hf
    omega

lemma planeM_inf (hp : p ≠ 0) (hq : q ≠ 0) (hc : IsRelPrime p q) (k : ℕ) :
    planeM p (planeD q+k) ⊓ planeM q (planeD p+k) = planeM (p*q) k := by
  ext r
  rw [Submodule.mem_inf,planeM_mem hp,planeM_mem hq,planeM_mem (mul_ne_zero hp hq)]
  unfold planeD
  rw [MvPolynomial.totalDegree_mul_of_isDomain hp hq]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    exact ⟨hc.mul_dvd a c,by omega⟩
  · rintro ⟨a,b⟩
    exact ⟨⟨(dvd_mul_right _ _).trans a,by omega⟩,(dvd_mul_left _ _).trans a,by omega⟩

lemma planeM_dim_sup (hp : p ≠ 0) (hq : q ≠ 0) (hc : IsRelPrime p q) (k : ℕ) :
    finrank ℚ ↥(planeM p (planeD q+k) ⊔ planeM q (planeD p+k)) + planeD p * planeD q =
    finrank ℚ (planeV (planeD p+planeD q+k)) := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq
    (planeM p (planeD q+k)) (planeM q (planeD p+k))
  rw [planeM_inf hp hq hc] at he
  nlinarith [planeM_dim hp (planeD q+k),planeM_dim hq (planeD p+k),
    planeM_dim (mul_ne_zero hp hq) k, planeV_dim (planeD p+planeD q+k)]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

open Module
variable {ι : Type} [Fintype ι] {pt : ι → PlanePt} {k : ℕ}

abbrev planeAt (x : PlanePt) := MvPolynomial.aeval (R := ℚ) x

def planeEval (pt : ι → PlanePt) : PlaneP →ₗ[ℚ] (ι → ℚ) :=
  LinearMap.pi fun i => (planeAt (pt i)).toLinearMap

lemma plane_selector (hi : Function.Injective pt) (i : ι) :
    ∃ p : PlaneP, planeD p ≤ Fintype.card ι ∧ planeAt (pt i) p = 1 ∧
      ∀ j, j ≠ i → planeAt (pt j) p = 0 := by
  classical
  let T := Finset.univ.erase i
  have hd : ∀ j, ∃ b, j ≠ i → pt i b ≠ pt j b := by
    intro j
    by_cases hj : j = i
    · exact ⟨true,fun h => (h hj).elim⟩
    obtain ⟨b,hb⟩ := Function.ne_iff.mp (hi.ne (Ne.symm hj))
    exact ⟨b,fun _ => hb⟩
  choose b hb using hd
  let f : ι → PlaneP := fun j =>
    (MvPolynomial.X (b j) - MvPolynomial.C (pt j (b j))) *
      MvPolynomial.C ((pt i (b j)-pt j (b j))⁻¹)
  refine ⟨∏ j ∈ T, f j, ?_,?_,?_⟩
  · refine (MvPolynomial.totalDegree_finsetProd T f).trans ?_
    have h1 (j : ι) : planeD (f j) ≤ 1 := by
      unfold f
      apply (MvPolynomial.totalDegree_mul _ _).trans
      simp only [MvPolynomial.totalDegree_C,add_zero]
      exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
    exact (Finset.sum_le_card_nsmul T _ 1 (fun j _ => h1 j)).trans
      (by simpa using Finset.card_le_univ T)
  · rw [map_prod]
    refine Finset.prod_eq_one fun j hj => ?_
    have hne := sub_ne_zero.mpr (hb j (Finset.mem_erase.mp hj).1)
    simp [f,planeAt,hne]
  · intro j hj
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩) (by simp [f,planeAt])

lemma planeEval_onto (hi : Function.Injective pt) (hk : Fintype.card ι ≤ k) :
    Function.Surjective ((planeEval pt).domRestrict (planeV k)) := by
  classical
  intro g
  choose p hp he hz using plane_selector hi
  refine ⟨⟨∑ i, g i • p i,Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)⟩,?_⟩
  · exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr ((hp i).trans hk)
  · funext j
    change planeAt (pt j) (∑ i, g i • p i) = g j
    rw [map_sum,Finset.sum_eq_single j]
    · rw [map_smul,he,smul_eq_mul,mul_one]
    · intro i _ hij
      rw [map_smul,hz i j hij.symm,smul_zero]
    · simp

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

open Module
variable {ι : Type} [Fintype ι] {pt : ι → PlanePt} {p q : PlaneP} {k l : ℕ}

omit [Fintype ι] in
lemma planeM_vanish (hp : p ≠ 0) (hz : ∀ i, planeAt (pt i) p = 0)
    (hk : planeD p+l ≤ k) :
    planeM p l ≤ (LinearMap.ker ((planeEval pt).domRestrict (planeV k))).map (planeV k).subtype := by
  intro r hr
  obtain ⟨hd,he⟩ := (planeM_mem hp).mp hr
  refine ⟨⟨r,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (he.trans hk)⟩,?_,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext i
  change planeAt (pt i) r = 0
  obtain ⟨f,rfl⟩ := hd
  rw [map_mul,hz,zero_mul]

lemma plane_intersection (hi : Function.Injective pt)
    (hp : p ≠ 0) (hq : q ≠ 0) (hc : IsRelPrime p q)
    (hz : ∀ i, planeAt (pt i) p = 0) (hw : ∀ i, planeAt (pt i) q = 0) :
    Fintype.card ι ≤ planeD p * planeD q := by
  let n := Fintype.card ι
  let k := planeD p + planeD q + n
  let E := (planeEval pt).domRestrict (planeV k)
  have he : LinearMap.range E = ⊤ :=
    LinearMap.range_eq_top.mpr (planeEval_onto hi (show n ≤ k by unfold k; omega))
  have hm := E.finrank_range_add_finrank_ker
  rw [he,finrank_top,finrank_pi] at hm
  have hs : planeM p (planeD q+n) ⊔ planeM q (planeD p+n) ≤
      (LinearMap.ker E).map (planeV k).subtype :=
    sup_le (planeM_vanish hp hz (by unfold k; omega)) (planeM_vanish hq hw (by unfold k; omega))
  have hh := Submodule.finrank_mono hs
  rw [← (Submodule.equivMapOfInjective _ (planeV k).subtype_injective _).finrank_eq] at hh
  have hv := planeM_dim_sup hp hq hc n
  change _ + _ = finrank ℚ (planeV k) at hv
  change _ + _ = finrank ℚ (planeV k) at hm
  exact Nat.le_of_add_le_add_right (calc
    Fintype.card ι + finrank ℚ E.ker = _ := hm
    _ = _ := hv.symm
    _ ≤ planeD p * planeD q + finrank ℚ E.ker := by rw [add_comm]; exact Nat.add_le_add_left hh _)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {ι : Type} [Fintype ι] {pt : ι → PlanePt} {p q : PlaneP} {n : ℕ}

def planeZeros (pt : ι → PlanePt) (p : PlaneP) : Finset ι :=
  Finset.univ.filter (fun i => planeAt (pt i) p = 0)

@[simp] lemma planeZeros_mem (i : ι) :
    i ∈ planeZeros pt p ↔ planeAt (pt i) p = 0 := by simp only [planeZeros,Finset.mem_filter,Finset.mem_univ,true_and]

lemma plane_factor_many (hp : p ≠ 0)
    (hh : planeD p*n < (planeZeros pt p).card) :
    ∃ f : PlaneP, Irreducible f ∧ f ∣ p ∧ planeD f*n < (planeZeros pt f).card := by
  classical
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit u hu =>
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hh)
    exact ((hu.map (planeAt (pt i))).ne_zero (planeZeros_mem i |>.mp hi)).elim
  | mul a f ha hf ih =>
    by_cases he : planeD f * n < (planeZeros pt f).card
    · exact ⟨f,hf,dvd_mul_right _ _,he⟩
    have hz : planeZeros pt (f*a) ⊆ planeZeros pt f ∪ planeZeros pt a := by
      intro i hi
      simpa only [planeZeros_mem,Finset.mem_union,map_mul,mul_eq_zero] using hi
    have hu := (Finset.card_le_card hz).trans (Finset.card_union_le _ _)
    have hd : planeD (f*a) = planeD f + planeD a :=
      MvPolynomial.totalDegree_mul_of_isDomain hf.ne_zero ha
    rw [hd,add_mul] at hh
    obtain ⟨g,hg,hga,hz'⟩ := ih ha (by omega)
    exact ⟨g,hg,hga.trans (dvd_mul_left _ _),hz'⟩

lemma many_forces_factor (hi : Function.Injective pt)
    (hp : Irreducible p) (hq : q ≠ 0) (hd : planeD q ≤ n)
    (hh : planeD p*n < (planeZeros pt p).card)
    (hw : ∀ i, planeAt (pt i) q = 0) : p ∣ q := by
  by_contra he
  have hu := plane_intersection (pt := fun i : planeZeros pt p => pt i.val)
    (hi.comp Subtype.val_injective) hp.ne_zero hq (hp.isRelPrime_iff_not_dvd.mpr he)
    (fun i => (planeZeros_mem _).mp i.property) (fun i => hw i.val)
  rw [Fintype.card_coe] at hu
  exact hh.not_ge (hu.trans (Nat.mul_le_mul_left _ hd))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def planeShift (z : PlanePt) : PlaneP →ₐ[ℚ] PlaneP :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (z i))

lemma planeAt_shift (x z : PlanePt) (p : PlaneP) :
    planeAt x (planeShift z p) = planeAt (x+z) p := by
  have he : (planeAt x).comp (planeShift z) = planeAt (x+z) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [planeAt,planeShift]
  exact DFunLike.congr_fun he p

lemma planeShift_zero (p : PlaneP) : planeShift 0 p = p := by
  apply MvPolynomial.funext
  intro x
  simpa only [MvPolynomial.aeval_eq_eval,add_zero,planeAt] using planeAt_shift x 0 p

lemma planeShift_add (x z : PlanePt) (p : PlaneP) :
    planeShift x (planeShift z p) = planeShift (x+z) p := by
  apply MvPolynomial.funext
  intro a
  change planeAt a _ = planeAt a _
  rw [planeAt_shift,planeAt_shift,planeAt_shift,add_assoc]

lemma planeShift_inv (x : PlanePt) (p : PlaneP) : planeShift (-x) (planeShift x p) = p := by
  rw [planeShift_add,neg_add_cancel,planeShift_zero]

def planeEquiv (z : PlanePt) : PlaneP ≃ₐ[ℚ] PlaneP where
  toFun := planeShift z
  invFun := planeShift (-z)
  left_inv := planeShift_inv z
  right_inv p := by rw [planeShift_add,add_neg_cancel,planeShift_zero]
  map_add' := map_add _
  map_mul' := map_mul _
  commutes' := (planeShift z).commutes

lemma planeShift_le (z : PlanePt) (p : PlaneP) : planeD (planeShift z p) ≤ planeD p := by
  let f : Bool → PlaneP := fun i => MvPolynomial.X i + MvPolynomial.C (z i)
  have hf (i : Bool) (n : ℕ) : planeD (f i ^ n) ≤ n := by
    have hh : (f i).totalDegree ≤ 1 := (MvPolynomial.totalDegree_add _ _).trans (by simp)
    exact (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left n hh).trans (by simp))
  conv_lhs => rw [MvPolynomial.as_sum p,map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro s hs
  change planeD ((MvPolynomial.aeval f) _) ≤ _
  rw [MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_bool]
  have hm := MvPolynomial.le_totalDegree hs
  rw [mon_sum] at hm
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  change (MvPolynomial.C _ : PlaneP).totalDegree + _ ≤ _
  rw [MvPolynomial.totalDegree_C,zero_add]
  exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add (hf _ _) (hf _ _)).trans hm)

lemma planeShift_degree (z : PlanePt) (p : PlaneP) : planeD (planeShift z p) = planeD p :=
  le_antisymm (planeShift_le _ _) (by simpa only [planeShift_inv] using planeShift_le (-z) (planeShift z p))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def planeDet (x y : PlanePt) := x true * y false - x false * y true

lemma plane_basis {v w : PlanePt} (hd : planeDet v w ≠ 0) (x y : PlanePt) :
    ∃ a b : ℚ, y = x + a • v + b • w := by
  refine ⟨planeDet (y-x) w / planeDet v w,planeDet v (y-x)/planeDet v w,?_⟩
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  cases i <;> simp only [planeDet,Pi.sub_apply] <;> ring

lemma plane_line {p : PlaneP} {x v : PlanePt}
    (h : ∀ n : ℕ, planeAt (x + (n:ℚ) • v) p = 0) (a : ℚ) :
    planeAt (x + a • v) p = 0 := by
  let f := MvPolynomial.aeval (R := ℚ) (fun i => C (x i) + X * C (v i))
  have he (t : ℚ) : (f p).eval t = planeAt (x + t • v) p := by
    have ht : (Polynomial.aeval t).comp f = planeAt (x+t • v) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [f,planeAt]; ring
    have he := DFunLike.congr_fun ht p
    rw [AlgHom.comp_apply,Polynomial.aeval_def] at he
    exact he
  have hz : f p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_
    rintro _ ⟨n,rfl⟩
    exact (he _).trans ((h n).trans Polynomial.eval_zero.symm)
  rw [← he,hz,Polynomial.eval_zero]

def preserves (p : PlaneP) (v : PlanePt) : Prop :=
  ∀ x, planeAt x p = 0 → planeAt (x+v) p = 0

lemma preserves.line {p : PlaneP} {x v : PlanePt} (h : preserves p v)
    (hx : planeAt x p = 0) (a : ℚ) : planeAt (x + a • v) p = 0 := by
  apply plane_line _ a
  intro n
  induction n with
  | zero => simpa
  | succ n ih => simpa only [Nat.cast_succ,add_smul,one_smul,← add_assoc] using h _ ih

lemma preserves.flat {p : PlaneP} {x v w : PlanePt} (hp : p ≠ 0) (hx : planeAt x p = 0)
    (hv : preserves p v) (hw : preserves p w) : planeDet v w = 0 := by
  by_contra hd
  apply hp
  apply MvPolynomial.funext
  intro y
  obtain ⟨a,b,rfl⟩ := plane_basis hd x y
  rw [map_zero]
  exact hw.line (hv.line hx a) b

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

open scoped Classical

variable {ι : Type} [Fintype ι] {pt : ι → PlanePt} {p f : PlaneP} {n : ℕ}

def planeHits (pt : ι → PlanePt) (f p : PlaneP) :=
  Finset.univ.filter fun i => f ∣ planeShift (pt i) p

@[simp] lemma planeHits_mem (i : ι) :
    i ∈ planeHits pt f p ↔ f ∣ planeShift (pt i) p := by
  simp only [planeHits,Finset.mem_filter,Finset.mem_univ,true_and]

omit [Fintype ι] in
lemma plane_preserve {x y : PlanePt} (hf : Irreducible f) (hp : Irreducible p)
    (hx : f ∣ planeShift x p) (hy : f ∣ planeShift y p) : preserves p (y-x) := by
  have hk : planeShift x p ∣ f := hf.dvd_symm (hp.map (planeEquiv x)) hx
  have hh := map_dvd (planeShift (-x)) (hk.trans hy)
  rw [planeShift_inv,planeShift_add,add_comm (-x),← sub_eq_add_neg] at hh
  intro z hz
  rw [← planeAt_shift]
  exact zero_dvd_iff.mp (hz ▸ map_dvd (planeAt z) hh)

def fewOnLines (pt : ι → PlanePt) (n : ℕ) : Prop :=
  ∀ T : Finset ι, (∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T,
    planeDet (pt j - pt i) (pt k - pt i) = 0) → T.card ≤ n

lemma plane_hits_irred (hf : Irreducible f) (hp : Irreducible p)
    (hz : ∃ x, planeAt x f = 0) (hl : fewOnLines pt n) :
    (planeHits pt f p).card ≤ n := by
  obtain ⟨x,hx⟩ := hz
  apply hl
  intro i hi j hj k hk
  have hu := (planeHits_mem _).mp hi
  have ht : planeAt (x+pt i) p = 0 := by
    rw [← planeAt_shift]
    exact zero_dvd_iff.mp (hx ▸ map_dvd (planeAt x) hu)
  exact preserves.flat hp.ne_zero ht
    (plane_preserve hf hp hu ((planeHits_mem _).mp hj))
    (plane_preserve hf hp hu ((planeHits_mem _).mp hk))

lemma irred_plane_degree (hp : Irreducible p) : 1 ≤ planeD p := by
  by_contra! hh
  have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hh))
  have hc : MvPolynomial.coeff 0 p ≠ 0 := by
    intro h
    rw [h,map_zero] at he
    exact hp.ne_zero he
  exact hp.not_isUnit (he.symm ▸ ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C))

lemma plane_hits (hf : Irreducible f) (hp : p ≠ 0)
    (hz : ∃ x, planeAt x f = 0) (hl : fewOnLines pt n) :
    (planeHits pt f p).card ≤ planeD p * n := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit u hu =>
    have hem : planeHits pt f u = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      exact hf.not_isUnit (isUnit_of_dvd_unit ((planeHits_mem i).mp hi) (hu.map _))
    simp [hem]
  | mul a g ha hg ih =>
    have hs : planeHits pt f (g*a) ⊆ planeHits pt f g ∪ planeHits pt f a := by
      intro i hi
      simp only [planeHits_mem,Finset.mem_union,map_mul] at hi ⊢
      exact hf.prime.dvd_or_dvd hi
    have hd : planeD (g*a) = planeD g + planeD a :=
      MvPolynomial.totalDegree_mul_of_isDomain hg.ne_zero ha
    rw [hd,add_mul]
    have hh := (plane_hits_irred hf hg hz hl).trans
      (Nat.le_mul_of_pos_left n (irred_plane_degree hg))
    exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add hh (ih ha)))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma plane_grid {ι : Type} [Fintype ι] {pt : ι → PlanePt} {p : PlaneP} {n d : ℕ}
    (hi : Function.Injective pt) (hl : fewOnLines pt n)
    (hc : d*d < Fintype.card ι) (hd : d*n < Fintype.card ι)
    (hp : planeD p ≤ d) (hz : ∀ i j, planeAt (pt i + pt j) p = 0)
    (ho : ∃ i, pt i = 0) : p = 0 := by
  by_contra he
  obtain ⟨o,ho⟩ := ho
  have hu : planeZeros pt p = Finset.univ := by
    ext i
    simpa only [planeZeros_mem,Finset.mem_univ,iff_true,ho,add_zero] using
      (show planeAt (pt i) p = 0 by simpa only [ho,add_zero] using hz i o)
  have hh : planeD p*d < (planeZeros pt p).card := by
    rw [hu,Finset.card_univ]
    exact (Nat.mul_le_mul_right _ hp).trans_lt hc
  obtain ⟨f,hf,hfp,hg⟩ := plane_factor_many he hh
  obtain ⟨i,hi'⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hg)
  have hb := plane_hits hf he ⟨pt i,(planeZeros_mem _).mp hi'⟩ hl
  have hs : planeHits pt f p = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    apply (planeHits_mem _).mpr
    have hj : planeShift (pt j) p ≠ 0 := (planeEquiv (pt j)).map_ne_zero_iff.mpr he
    apply many_forces_factor hi hf hj ((planeShift_degree _ _).le.trans hp) hg
    intro k
    rw [planeAt_shift,hz]
  rw [hs,Finset.card_univ] at hb
  exact hd.not_ge (hb.trans (Nat.mul_le_mul_right _ hp))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

abbrev TBox (N : ℕ) := Fin N × Fin N × Fin N
abbrev TIndex := ℕ × ℕ × ℕ
def unbox {N : ℕ} (i : TBox N) : TIndex := (i.1.val,i.2.1.val,i.2.2.val)
def projN (a b c : ℕ) (i : TIndex) : PlanePt := fun d =>
  if d then ((a*i.1+b*i.2.2 : ℕ) : ℚ) else ((a*i.2.1+c*i.2.2 : ℕ) : ℚ)

def noShort (a b c r : ℕ) : Prop :=
  ∀ x y z : ℤ, |x| ≤ r → |y| ≤ r → |z| ≤ r →
    a*x+b*y+c*z = 0 → x=0 ∧ y=0 ∧ z=0

variable {a b c N : ℕ}

lemma projN_add (a b c : ℕ) (i j : TIndex) :
    projN a b c (i+j) = projN a b c i + projN a b c j := by
  funext d
  cases d <;> simp [projN] <;> ring

def tripleDiff (i j : Fin N) : ℤ := (i.val:ℤ) - j.val

lemma tripleDiff_bound (i j : Fin N) : |tripleDiff i j| ≤ N := by
  unfold tripleDiff; rw [abs_le]; omega

lemma tripleDiff_eq {i j : Fin N} : tripleDiff i j = 0 ↔ i = j := by
  simp [tripleDiff,sub_eq_zero,Fin.ext_iff]

lemma minor_bound {x y z w : ℤ} (hx : |x| ≤ N) (hy : |y| ≤ N)
    (hz : |z| ≤ N) (hw : |w| ≤ N) : |x*y-z*w| ≤ ((2*N^2 : ℕ):ℤ) := by
  have h1 := mul_le_mul hx hy (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul hz hw (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h1 h2
  push_cast
  nlinarith [abs_sub (x*y) (z*w)]

lemma projN_injective (h : noShort a b c (2*N^2)) :
    Function.Injective (fun i : TBox N => projN a b c (unbox i)) := by
  intro i j he
  have h1 := congrFun he true
  have h2 := congrFun he false
  simp [projN,unbox] at h1 h2
  have hn : (N:ℤ) ≤ ((2*N^2 : ℕ):ℤ) := by push_cast; nlinarith [i.1.isLt]
  have hu (x y : Fin N) := (tripleDiff_bound x y).trans hn
  have h0 : |(0:ℤ)| ≤ ((2*N^2 : ℕ):ℤ) := by simp
  have he1 : (a:ℤ)*tripleDiff i.1 j.1 + b*tripleDiff i.2.2 j.2.2 + c*0 = 0 := by
    unfold tripleDiff
    rw [mul_zero,add_zero,mul_sub,mul_sub,sub_add_sub_comm,sub_eq_zero]
    exact_mod_cast h1
  have he2 : (a:ℤ)*tripleDiff i.2.1 j.2.1 + b*0 + c*tripleDiff i.2.2 j.2.2 = 0 := by
    unfold tripleDiff
    rw [mul_zero,add_zero,mul_sub,mul_sub,sub_add_sub_comm,sub_eq_zero]
    exact_mod_cast h2
  have ha := h _ _ _ (hu _ _) (hu _ _) h0 he1
  have hb := h _ _ _ (hu _ _) h0 (hu _ _) he2
  exact Prod.ext (tripleDiff_eq.mp ha.1) (Prod.ext (tripleDiff_eq.mp hb.1)
    (tripleDiff_eq.mp ha.2.1))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {a b c N : ℕ} {i j k : TBox N}

lemma projN_flat (ha : 0 < a) (h : noShort a b c (2*N^2))
    (he : planeDet (projN a b c (unbox j) - projN a b c (unbox i))
      (projN a b c (unbox k) - projN a b c (unbox i)) = 0) :
    let d := tripleDiff (N := N)
    d j.1 i.1 * d k.2.1 i.2.1 = d j.2.1 i.2.1 * d k.1 i.1 ∧
    d j.2.2 i.2.2 * d k.2.1 i.2.1 = d j.2.1 i.2.1 * d k.2.2 i.2.2 ∧
    d j.1 i.1 * d k.2.2 i.2.2 = d j.2.2 i.2.2 * d k.1 i.1 := by
  let d := tripleDiff (N := N)
  let x := d j.1 i.1 * d k.2.1 i.2.1 - d j.2.1 i.2.1 * d k.1 i.1
  let y := d j.2.2 i.2.2 * d k.2.1 i.2.1 - d j.2.1 i.2.1 * d k.2.2 i.2.2
  let z := d j.1 i.1 * d k.2.2 i.2.2 - d j.2.2 i.2.2 * d k.1 i.1
  have hg : (a:ℤ)*x + b*y+c*z = 0 := by
    apply (Int.cast_eq_zero (α := ℚ)).mp
    apply (mul_eq_zero.mp (show (a:ℚ) * (((a:ℤ)*x + b*y + c*z : ℤ):ℚ) = 0 from ?_)).resolve_left (by positivity)
    unfold planeDet projN unbox at he
    unfold x y z d tripleDiff
    simp at he
    push_cast
    linear_combination he
  have hx : |x| ≤ ((2*N^2 : ℕ):ℤ) := minor_bound
    (tripleDiff_bound ..) (tripleDiff_bound ..) (tripleDiff_bound ..) (tripleDiff_bound ..)
  have hy : |y| ≤ ((2*N^2 : ℕ):ℤ) := minor_bound
    (tripleDiff_bound ..) (tripleDiff_bound ..) (tripleDiff_bound ..) (tripleDiff_bound ..)
  have hz : |z| ≤ ((2*N^2 : ℕ):ℤ) := minor_bound
    (tripleDiff_bound ..) (tripleDiff_bound ..) (tripleDiff_bound ..) (tripleDiff_bound ..)
  obtain ⟨hu,hv,hw⟩ := h _ _ _ hx hy hz hg
  exact ⟨sub_eq_zero.mp hu,sub_eq_zero.mp hv,sub_eq_zero.mp hw⟩

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {a b c N d : ℕ}
lemma dif_inj {a b u v : Fin N} {x y : ℤ} (ha : a ≠ b)
    (hu : tripleDiff a b * tripleDiff u v = x)
    {w : Fin N} (hw : tripleDiff a b * tripleDiff w v = y) (he : x=y) : u=w := by
  have hf := mul_left_cancel₀ (mt tripleDiff_eq.mp ha) (hu.trans (he.trans hw.symm))
  simpa [tripleDiff,Fin.ext_iff] using hf

lemma triple_lines (ha : 0 < a) (h : noShort a b c (2*N^2)) :
    fewOnLines (fun i : TBox N => projN a b c (unbox i)) N := by
  intro T ht
  have hd (f : TBox N → Fin N) (hf : Set.InjOn f ↑T) : T.card ≤ N := by
    rw [← Finset.card_image_of_injOn hf]
    simpa using Finset.card_le_univ (T.image f)
  by_cases hs : ∀ i ∈ T, ∀ j ∈ T, i.1 = j.1
  · by_cases hr : ∀ i ∈ T, ∀ j ∈ T, i.2.1 = j.2.1
    · exact hd (fun i => i.2.2) (fun i hi j hj he =>
        Prod.ext (hs i hi j hj) (Prod.ext (hr i hi j hj) he))
    push Not at hr
    obtain ⟨j,hj,i,hi,hne⟩ := hr
    apply hd (fun i => i.2.1)
    intro k hk l hl he
    change k.2.1 = l.2.1 at he
    have hv := (projN_flat ha h (ht i hi j hj k hk)).2.1
    have hw := (projN_flat ha h (ht i hi j hj l hl)).2.1
    exact Prod.ext (hs k hk l hl)
      (Prod.ext he (dif_inj hne hv.symm hw.symm (by rw [he])))
  push Not at hs
  obtain ⟨j,hj,i,hi,hne⟩ := hs
  apply hd (fun i => i.1)
  intro k hk l hl he
  change k.1 = l.1 at he
  have hv := projN_flat ha h (ht i hi j hj k hk)
  have hw := projN_flat ha h (ht i hi j hj l hl)
  exact Prod.ext he (Prod.ext (dif_inj hne hv.1 hw.1 (by rw [he]))
    (dif_inj hne hv.2.2 hw.2.2 (by rw [he])))

def inside (n : ℕ) (i : TIndex) := i.1 < n ∧ i.2.1 < n ∧ i.2.2 < n

lemma triple_grid (ha : 0 < a) (h : noShort a b c (2*N^2))
    (hc : d*d < N^3) (hd : d*N < N^3) {p : PlaneP} (hp : planeD p ≤ d)
    (hz : ∀ i, inside (2*N) i → planeAt (projN a b c i) p = 0) : p = 0 := by
  have hcard : Fintype.card (TBox N) = N^3 := by
    simp [TBox,pow_succ,mul_assoc]
  have hn : 0 < N := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hc)
  refine plane_grid (projN_injective h) (triple_lines ha h)
    (hc.trans_eq hcard.symm) (hd.trans_eq hcard.symm) hp ?_ ?_
  · intro i j
    rw [← projN_add]
    apply hz
    simp only [inside,unbox,Prod.fst_add,Prod.snd_add]
    omega
  · let o : Fin N := ⟨0,hn⟩
    refine ⟨(o,o,o),?_⟩
    funext i
    cases i <;> simp [o,projN,unbox]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def planeSlice (x v : PlanePt) : PlaneP →ₐ[ℚ] ℚ[X] :=
  MvPolynomial.aeval (fun i => C (x i) + X*C (v i))

lemma planeSlice_at (x v : PlanePt) (p : PlaneP) (t : ℚ) :
    (planeSlice x v p).eval t = planeAt (x+t • v) p := by
  have ht : (Polynomial.aeval t).comp (planeSlice x v) = planeAt (x+t • v) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [planeSlice,planeAt]
    ring
  exact DFunLike.congr_fun ht p

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def expRows (L : ℕ) (P : ℕ → PlaneP) (x : PlanePt) (u : ℚ) :=
  ∑ i ∈ Finset.range L, u^i * planeAt x (P i)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def expStep : TIndex := (1,0,0)

lemma inside_mono {n m : ℕ} {i : TIndex} (h : inside n i) (he : n ≤ m) : inside m i := by
  unfold inside at *; omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma choose_columns {ι τ : Type} [Fintype ι] [Fintype τ]
    (A : ι → τ → ℚ) (h : LinearIndependent ℚ A) :
    ∃ f : ι → τ, LinearIndependent ℚ (fun i j => A j (f i)) := by
  classical
  let B : Matrix ι τ ℚ := Matrix.of A
  have he : Fintype.card ι = B.transpose.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact linearIndependent_iff_card_eq_finrank_span.mp h
  rw [Matrix.rank_transpose,Matrix.rank_eq_finrank_span_cols] at he
  obtain ⟨b,hsub,hspan,hind⟩ := exists_linearIndependent ℚ (Set.range B.col)
  haveI : Fintype b := (Set.finite_range B.col |>.subset hsub).fintype
  have hc := linearIndependent_iff_card_eq_finrank_span.mp hind
  change Fintype.card b = Module.finrank ℚ (Submodule.span ℚ (Set.range (Subtype.val : b → _))) at hc
  rw [Subtype.range_val,hspan] at hc
  let e := Fintype.equivOfCardEq (he.trans hc.symm)
  choose f hf using (fun i : ι => hsub (e i).property)
  refine ⟨f,?_⟩
  have hr : (fun i j => A j (f i)) = (fun i => (e i).val) := by
    funext i
    exact hf i
  rw [hr]
  exact hind.comp e e.injective

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

abbrev MPair (M : ℕ) := Fin M × Fin M
abbrev MRow (L M : ℕ) := Fin L × MPair M

variable {L M : ℕ}

def monIndex (i : MPair M) := pairMon i.1.val i.2.val

lemma monIndex_inj : Function.Injective (@monIndex M) := by
  intro i j h
  apply Prod.ext <;> apply Fin.ext
  · simpa [monIndex] using DFunLike.congr_fun h true
  · simpa [monIndex] using DFunLike.congr_fun h false

def monPack (c : MPair M → ℚ) : PlaneP :=
  ∑ i, MvPolynomial.monomial (monIndex i) (c i)

lemma monPack_zero {c : MPair M → ℚ} (he : monPack c = 0) (i : MPair M) : c i = 0 := by
  have hh := congrArg (MvPolynomial.coeff (monIndex i)) he
  rw [monPack,MvPolynomial.coeff_sum,Finset.sum_eq_single i] at hh
  · simpa using hh
  · intro j _ hij
    simp [MvPolynomial.coeff_monomial,monIndex_inj.ne hij]
  · simp

lemma monPack_degree (c : MPair M → ℚ) : planeD (monPack c) ≤ 2*M := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro i _
  by_cases h : c i = 0
  · simp [h]
  rw [MvPolynomial.totalDegree_monomial _ h,mon_sum,monIndex,pairMon_true,pairMon_false]
  omega

lemma monPack_eval (c : MPair M → ℚ) (x : PlanePt) :
    planeAt x (monPack c) = ∑ i, c i * (x true)^i.1.val * (x false)^i.2.val := by
  unfold monPack
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [planeAt,MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (by simp),
    Fintype.prod_bool,monIndex,pairMon_true,pairMon_false]
  exact (mul_assoc _ _ _).symm

def packRows (c : MRow L M → ℚ) (l : ℕ) : PlaneP :=
  if h : l < L then monPack (fun i => c (⟨l,h⟩,i)) else 0

def jetEntry (x : PlanePt) (u : ℚ) (i : MRow L M) :=
  u^i.1.val * (x true)^i.2.1.val * (x false)^i.2.2.val

lemma pack_eval (c : MRow L M → ℚ) (x : PlanePt) (u : ℚ) :
    expRows L (packRows c) x u = ∑ i, c i * jetEntry x u i := by
  rw [expRows,← Fin.sum_univ_eq_sum_range,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  rw [packRows,dif_pos l.isLt,monPack_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold jetEntry
  ring

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {a b c N L M : ℕ}

lemma rows_integer {ι : Type} [Fintype ι] {x y t : ι → ℕ}
    (hind : LinearIndependent ℚ (fun i j => jetEntry (fun k => if k then (x i:ℚ) else y i)
      (t i:ℚ) (j : MRow L M))) {z : ι → ℤ}
    (hz : ∀ l < L, ∀ m < M, ∀ n < M,
      ∑ i, z i * (t i : ℤ)^l * (x i:ℤ)^m * (y i:ℤ)^n = 0) : z = 0 := by
  have hh : ∑ i, (z i:ℚ) • (fun j : MRow L M => jetEntry
      (fun k => if k then (x i:ℚ) else y i) (t i:ℚ) j) = 0 := by
    funext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply,jetEntry,if_true,
      Bool.false_eq_true,if_false,← mul_assoc]
    exact_mod_cast hz _ j.1.isLt _ j.2.1.isLt _ j.2.2.isLt
  funext i
  exact Int.cast_eq_zero.mp ((Fintype.linearIndependent_iff.mp hind _ hh) i)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

structure Mesh (B H : ℕ) (q : ℝ) : Prop extends GapBase B (B^8) where
  high : 65536 ≤ H
  pos : 0 < q
  eq : q = Real.exp (1/(H:ℝ))

variable {B H l i j : ℕ} {q : ℝ}

lemma Mesh.hpos (h : Mesh B H q) : 0 < H := by have := h.high; omega
lemma Mesh.one (h : Mesh B H q) : 1 ≤ q := by
  rw [h.eq,Real.one_le_exp_iff]
  positivity
lemma Mesh.smallpow (h : Mesh B H q) (hl : l < 65536) : q^l ≤ 3 := by
  have hp : (0:ℝ) < H := by exact_mod_cast h.hpos
  rw [h.eq,← Real.exp_nat_mul,mul_one_div]
  refine le_trans (Real.exp_le_exp.mpr ?_) Real.exp_one_lt_three.le
  rw [div_le_one hp]
  exact_mod_cast hl.le.trans h.high

lemma Mesh.step (h : Mesh B H q) : 1 ≤ (H:ℝ)*(q-1) ∧ (H:ℝ)*(q-1) ≤ 4 := by
  have hp : (0:ℝ) < H := by exact_mod_cast h.hpos
  have he := Real.add_one_le_exp (1/(H:ℝ))
  have hx := one_add_mul_le_pow (by linarith [h.pos] : -2 ≤ q-1) H
  rw [show 1+(q-1)=q by ring,h.eq,← Real.exp_nat_mul,mul_one_div_cancel hp.ne'] at hx
  rw [h.eq]
  exact ⟨by rw [mul_comm,← div_le_iff₀ hp]; linarith,by linarith [Real.exp_one_lt_three]⟩

lemma Mesh.upper (h : Mesh B H q) (hl : l < 65536) :
    (H:ℝ)*(q^l-1) ≤ 20*l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have he := mul_le_mul h.step.2 (h.smallpow (l := l) (by omega))
      (pow_nonneg h.pos.le l) (by norm_num)
    rw [pow_succ,Nat.cast_succ]
    linarith [ih (by omega)]

lemma Mesh.space (h : Mesh B H q) (hij : i < j) :
    4 ≤ gridNode H q j - gridNode H q i := by
  have hx := pow_le_pow_right₀ h.one hij
  have hh := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) H)
  rw [pow_succ] at hh
  have ht := mul_le_mul_of_nonneg_right (one_le_pow₀ h.one (n := i))
    (le_trans zero_le_one h.step.1)
  unfold gridNode
  linarith [h.step.1]

lemma Mesh.sep (h : Mesh B H q) (hne : i ≠ j) :
    4 ≤ |gridNode H q i - gridNode H q j| := by
  rcases lt_or_gt_of_ne hne with hx|hx
  · rw [abs_sub_comm]
    exact (h.space hx).trans (le_abs_self _)
  exact (h.space hx).trans (le_abs_self _)

lemma Mesh.bounded (h : Mesh B H q) (hl : l < 65536) :
    0 ≤ gridNode H q l ∧ gridNode H q l ≤ 2^23 := by
  have hm : (l:ℝ) < 65536 := by exact_mod_cast hl
  unfold gridNode
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ h.one)),
    by linarith [h.upper hl]⟩

lemma Mesh.distance (h : Mesh B H q) (hi : i < 65536) (hj : j < 65536) :
    |gridNode H q i - gridNode H q j|+1 ≤ 2^24 := by
  rw [← le_sub_iff_add_le,abs_le]
  constructor <;> linarith [(h.bounded hi).1,(h.bounded hi).2,(h.bounded hj).1,(h.bounded hj).2]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {B H l s t m : ℕ} {q : ℝ}

lemma Mesh.shift (h : Mesh B H q) (hl : l < 65536) :
    q^l + B/(4*(H:ℝ)) ≤ 1+(B:ℝ)/H := by
  have ha : 0 < (H:ℝ) := by exact_mod_cast h.hpos
  have hr := h.upper hl
  have hm : (l:ℝ) < 65536 := by exact_mod_cast hl
  field_simp
  linarith [h.large]

lemma Mesh.unit_bound (h : Mesh B H q) (hl : l < 65536)
    (hs : (s:ℝ)/H ≤ 64*(B:ℝ)^3) (m : ℕ) :
    |jet (unitPoly H s) (gridNode H q l) m| * B^m ≤ mag B^64 := by
  have ha : 0 < (H:ℝ) := by exact_mod_cast h.hpos
  have hq := h.pos
  have he : 1+(B:ℝ)/H ≤ Real.exp (B/H) := by linarith [Real.add_one_le_exp ((B:ℝ)/H)]
  refine (Granvik.unit_bound h.hpos s h.pos.le (Nat.cast_nonneg B) l m).trans ?_
  rw [GapBase.mag_pow]
  calc
    _ ≤ (Real.exp (B/H))^s := pow_le_pow_left₀ (by positivity) ((h.shift hl).trans he) _
    _ ≤ Real.exp 1 ^ (64*sizeM B) := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,mul_one,Real.exp_le_exp]
      have hg := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) B)
      unfold sizeM
      push_cast
      rw [← mul_div_assoc, ← div_mul_eq_mul_div]
      exact hg.trans (le_of_eq (by ring))
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_three.le.trans h.ge) _

lemma GapBase.log_small {a : ℕ} (h : GapBase B a) (hl : l < 65536)
    (ht : 0 < t) (hs : Real.log t ≤ 32*(B:ℝ)^3) : (t:ℝ)^l ≤ mag B := by
  have hp : 0 < (t:ℝ) := by positivity
  have hm : (l:ℝ) < 65536 := by exact_mod_cast hl
  have hg := mul_le_mul hm.le hs (Real.log_nonneg (show (1:ℝ) ≤ t by exact_mod_cast ht))
    (by norm_num)
  have hb : 65536*(32*(B:ℝ)^3) ≤ (B:ℝ)^4 := by
    calc
      _ = (65536*32)*(B:ℝ)^3 := by ring
      _ ≤ B*(B:ℝ)^3 := mul_le_mul_of_nonneg_right (by linarith [h.large]) (by positivity)
      _ = _ := by ring
  calc
    _ = Real.exp ((l:ℝ)*Real.log t) := by rw [Real.exp_nat_mul,Real.exp_log hp]
    _ ≤ Real.exp 1 ^ sizeM B := by
      rw [← Real.exp_nat_mul,mul_one,Real.exp_le_exp,sizeM,Nat.cast_pow]
      exact hg.trans hb
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_three.le.trans h.ge) _

lemma Mesh.choose_bound (h : Mesh B H q)
    (hs : (s:ℝ)/H ≤ 64*(B:ℝ)^3) (hm : m < sizeM B) (l : ℕ) :
    (s.choose m:ℝ) ≤ mag B^4 * (4*H*q^l)^m := by
  have hp : (0:ℝ) < H := by exact_mod_cast h.hpos
  have hb : 64*(B:ℝ)^3 ≤ (B:ℝ)^4 := by
    rw [pow_succ' _ 3]
    exact mul_le_mul_of_nonneg_right (by linarith [h.large]) (by positivity)
  have ht : (s:ℝ) ≤ (B:ℝ)^4 * (4*H*q^l) :=
    ((div_le_iff₀ hp).mp (hs.trans hb)).trans (mul_le_mul_of_nonneg_left
      (by nlinarith [one_le_pow₀ h.one (n := l)]) (by positivity))
  calc
    _ ≤ (s:ℝ)^m := by exact_mod_cast Nat.choose_le_pow s m
    _ ≤ ((B:ℝ)^4 * (4*H*q^l))^m := pow_le_pow_left₀ (by positivity) ht _
    _ ≤ _ := by
      have hq := h.pos
      rw [mul_pow,← pow_mul,GapBase.mag_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [h.ge])
        (Nat.mul_le_mul_left _ hm.le)) (by positivity)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {B H s t l m : ℕ} {q : ℝ}

lemma GapBase.weak {a : ℕ} (h : GapBase B a) {v u w : ℕ} (hp : u+w < v) :
    (mag B^v)⁻¹ * mag B^u ≤ (mag B^w)⁻¹ := by
  have hm := h.pos_mag
  rw [← one_div (mag B^w),le_div_iff₀ (by positivity),mul_assoc,← pow_add]
  exact (h.tiny hp).trans (by norm_num)

lemma Mesh.error (h : Mesh B H q) (hl : l < 65536)
    (ht : 0 < t) (ht' : Real.log t ≤ 32*(B:ℝ)^3)
    (hs : |(s:ℝ)/H-Real.log t| ≤ (mag B^9000)⁻¹) :
    |(q^s)^l-(t:ℝ)^l| ≤ (mag B^8000)⁻¹ := by
  let w := (l:ℝ)*(s/(H:ℝ) - Real.log t)
  have hp := h.pos_mag
  have hw : |w| ≤ (mag B^8500)⁻¹ := by
    unfold w
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg l),mul_comm]
    have hx := mul_le_mul hs (h.m_small hl) (Nat.cast_nonneg _) (by positivity)
    exact hx.trans (by simpa only [pow_one] using h.weak (by decide : 1+8500 < 9000))
  have hv : |w| ≤ 1 :=
    hw.trans (inv_le_one_of_one_le₀ (one_le_pow₀ h.one_mag))
  have he : (q^s)^l-(t:ℝ)^l = (Real.exp w-1)*(t:ℝ)^l := by
    have hq : (q^s)^l = Real.exp w*(t:ℝ)^l := by
      conv_rhs => rhs; rw [← Real.exp_log (show 0 < (t:ℝ) by positivity),← Real.exp_nat_mul]
      rw [h.eq,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
      congr 1
      unfold w
      ring
    rw [hq,sub_mul,one_mul]
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (t:ℝ)^l)]
  have h1 : |Real.exp w-1| ≤ (mag B^8200)⁻¹ := by
    apply (Real.abs_exp_sub_one_le hv).trans
    have ha := mul_le_mul hw (show (2:ℝ) ≤ mag B by linarith [h.ge,h.mag_ge])
      (by norm_num) (by positivity)
    rw [mul_comm]
    exact ha.trans (by simpa only [pow_one] using h.weak (by decide : 1+8200 < 8500))
  exact (mul_le_mul h1 (h.log_small hl ht ht') (by positivity) (by positivity)).trans
    (by simpa only [pow_one] using h.weak (by decide : 1+8000 < 8200))

lemma Mesh.jet_error (h : Mesh B H q) (hl : l < 65536) (hm : m < sizeM B)
    (ht : 0 < t) (ht' : Real.log t ≤ 32*(B:ℝ)^3)
    (hs : |(s:ℝ)/H-Real.log t| ≤ (mag B^9000)⁻¹)
    (hb : (s:ℝ)/H ≤ 64*(B:ℝ)^3) :
    |jet (unitPoly H s) (gridNode H q l) m -
      (s.choose m:ℝ)*(t:ℝ)^l / (4*H*q^l)^m| ≤ (mag B^7000)⁻¹ := by
  have hp := h.pos_mag
  have hq := h.pos
  have hH := h.hpos
  have he : 0 < (4*(H:ℝ)*q^l)^m := by positivity
  apply le_of_mul_le_mul_left _ he
  conv_lhs => lhs; rw [← abs_of_pos he]
  rw [← abs_mul,mul_sub,scaled_unit h.hpos,mul_div_cancel₀ _ he.ne',
    ← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have hx := mul_le_mul (h.choose_bound hb hm l) (h.error hl ht ht' hs)
    (abs_nonneg _) (by positivity)
  exact hx.trans (by
    rw [mul_comm (mag B^4),mul_assoc,mul_comm (mag B^4)]
    exact mul_le_mul_of_nonneg_left (h.weak (by decide : 4+7000<8000)) he.le)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {ι : Type} [Fintype ι] {B H l m : ℕ} {q : ℝ} {s t : ι → ℕ} {c : ι → ℤ}

structure MeshData (B H : ℕ) (q : ℝ) (s t : ι → ℕ) (c : ι → ℤ) : Prop extends
    Mesh B H q where
  card : Fintype.card ι ≤ B^(sizeM B)
  coeff : ∀ i, (c i).natAbs ≤ B^(128*sizeM B)
  tpos : ∀ i, 0 < t i
  tlog : ∀ i, Real.log (t i) ≤ 32*(B:ℝ)^3
  sb : ∀ i, (s i:ℝ)/H ≤ 64*(B:ℝ)^3
  near : ∀ i, |(s i:ℝ)/H-Real.log (t i)| ≤ (mag B^9000)⁻¹

lemma MeshData.control (h : MeshData B H q s t c) (z : ι → ℝ) {A R : ℝ}
    (hr : 0 ≤ R) (ha : 0 ≤ A) (hz : ∀ i, |z i| * R ≤ A) :
    |∑ i, (c i:ℝ)*z i| * R ≤ mag B^129 * A := by
  have hp := h.pos_mag
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hr).trans ?_
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _i : ι, mag B^128 * A := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,mul_assoc]
      have hc : |(c i:ℝ)| ≤ mag B^128 := by
        rw [GapBase.mag_pow,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
        exact_mod_cast h.coeff i
      exact mul_le_mul hc (hz i) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,pow_succ' _ 128]
      have hj : (Fintype.card ι:ℝ) ≤ mag B := by unfold mag; exact_mod_cast h.card
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj (by positivity)) ha

lemma MeshData.wide (h : MeshData B H q s t c) (hl : l < 65536) (m : ℕ) :
    |jet (gridPoly H s c) (gridNode H q l) m| * B^m ≤ mag B^200 := by
  have hp := h.pos_mag
  rw [grid_jet]
  have hu := h.control (fun i => jet (unitPoly H (s i)) (gridNode H q l) m)
    (by positivity : 0 ≤ (B:ℝ)^m) (by positivity : 0 ≤ mag B^64)
    (fun i => h.unit_bound hl (h.sb i) m)
  rw [← pow_add] at hu
  exact hu.trans (pow_le_pow_right₀ h.one_mag (by decide))

lemma MeshData.estimate (h : MeshData B H q s t c) (hl : l < 65536) (hm : m < sizeM B) :
    |jet (gridPoly H s c) (gridNode H q l) m -
      (gridInt s t c l m:ℝ)/(4*H*q^l)^m| ≤ (mag B^6000)⁻¹ := by
  have hp := h.pos_mag
  rw [grid_jet,gridInt,Int.cast_sum,Finset.sum_div,← Finset.sum_sub_distrib]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,Nat.cast_mul,Nat.cast_pow,mul_div_assoc,
    ← mul_sub]
  let z := fun i => jet (unitPoly H (s i)) (gridNode H q l) m -
    ((s i).choose m:ℝ)*(t i:ℝ)^l / (4*H*q^l)^m
  have he : ∀ i, |z i| * 1 ≤ (mag B^7000)⁻¹ := fun i => by
    rw [mul_one]
    exact h.jet_error hl hm (h.tpos i) (h.tlog i) (h.near i) (h.sb i)
  have hu := h.control z zero_le_one (by positivity) he
  rw [mul_one,mul_comm (mag B^129)] at hu
  simpa only [z,mul_div_assoc] using hu.trans (h.weak (by decide : 129+6000 < 7000))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {ι : Type} [Fintype ι] {B H l : ℕ} {q : ℝ} {s t : ι → ℕ} {c : ι → ℤ}

lemma GapBase.mesh_threshold {a : ℕ} (h : GapBase B a) :
    ((2:ℝ)^24)^(1024*sizeM B) * ((2/B)^(1024*sizeM B)*mag B^200+
      (mag B ^ 6000)⁻¹) ≤ 1/3 := by
  have hp := h.pos_mag
  have hu := h.shrink 512
  have hw : ((2:ℝ)^24)^(1024*sizeM B) ≤ mag B^1024 := by
    rw [GapBase.mag_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [h.large]) _
  rw [mul_add,← mul_assoc]
  have hx := (mul_le_mul_of_nonneg_right hu (show 0 ≤ mag B^200 by positivity)).trans
    (h.tiny (by decide : 200<512))
  have hy := mul_le_mul_of_nonneg_left hw (show 0 ≤ (mag B^6000)⁻¹ by positivity)
  rw [show 2*512=1024 by decide] at hx
  rw [mul_comm _ ((mag B^6000)⁻¹)]
  exact (add_le_add hx (hy.trans (h.tiny (by decide : 1024<6000)))).trans (by norm_num)

lemma MeshData.transfer (h : MeshData B H q s t c)
    (hl : l < 65536) (hz : ∀ i < 1024, ∀ j < sizeM B, gridInt s t c i j = 0) :
    ∑ i, c i * (t i:ℤ)^l = 0 := by
  let z := fun i : Fin 1024 => gridNode H q i.val
  have hsep (i j : Fin 1024) (hij : i ≠ j) : 4 ≤ |z i-z j| :=
    h.sep (fun he => hij (Fin.ext he))
  have hy (i : Fin 1024) : |gridNode H q l-z i|+1 ≤ 2^24 :=
    h.distance hl (by omega)
  have hu (i : Fin 1024) (j : ℕ) (hj : j < sizeM B) :
      |jet (gridPoly H s c) (z i) j| ≤ (mag B ^ 6000)⁻¹ := by
    have hh := h.estimate (l := i.val) (by omega) hj
    rw [hz _ i.isLt _ hj,Int.cast_zero,zero_div,sub_zero] at hh
    exact hh
  have hp := h.pos_mag
  have hb := (jet_grid z hsep (by norm_num) (by linarith [h.large] : 2*2^24 ≤ (B:ℝ))
    hy (by positivity) hu (h.wide hl) 0).trans h.mesh_threshold
  have hh := h.estimate hl h.mpos
  rw [pow_zero,div_one] at hh
  have he : (mag B ^ 6000)⁻¹ ≤ 1/6 := by simpa using h.tiny (by decide : 0<6000)
  have hc : |(gridInt s t c l 0:ℝ)| < 1 := by
    rw [abs_lt]
    rw [abs_le] at hh hb
    constructor <;> linarith
  have ht : |gridInt s t c l 0| < 1 := by exact_mod_cast hc
  have ht' : gridInt s t c l 0 = 0 := abs_eq_zero.mp (by
    have := abs_nonneg (gridInt s t c l 0); omega)
  simpa [gridInt] using ht'

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {ι : Type} [Fintype ι] {B H : ℕ} {x y t : ι → ℕ} {c : ι → ℤ}
    {α β : ℝ}

structure MeshCoord (B : ℕ) (x y t : ι → ℕ) (α β : ℝ) : Prop extends GapBase B (B^8) where
  card : Fintype.card ι ≤ B^(sizeM B)
  ha : 0 ≤ α
  hb : 0 ≤ β
  bx : ∀ i, x i ≤ B^40
  by' : ∀ i, y i ≤ B^40
  tpos : ∀ i, 0 < t i
  tlog : ∀ i, Real.log (t i) ≤ 32*(B:ℝ)^3
  near : ∀ i, |α*x i+β*y i-Real.log (t i)| ≤ (mag B^10000)⁻¹

lemma MeshCoord.round (h : MeshCoord B x y t α β) (hH : mag B^12000 ≤ (H:ℝ)) :
    ∃ p r : ℕ, ∀ i, |((p*x i+r*y i:ℕ):ℝ)/H-Real.log (t i)| ≤ (mag B^9000)⁻¹ := by
  have hp := h.pos_mag
  have he : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) hH
  have hu (z : ℝ) (hz : 0 ≤ z) (w : ℕ) (hw : w ≤ B^40) :
      |((⌊z*H⌋₊:ℕ):ℝ)*w/H-z*w| ≤ (mag B^9000)⁻¹ * (1/6) := by
    have hw' : (w:ℝ) ≤ mag B^40 := (show (w:ℝ) ≤ (B:ℝ)^40 by exact_mod_cast hw).trans
      (pow_le_pow_left₀ (by positivity) h.mag_ge _)
    have hd := Nat.floor_le (show 0 ≤ z*H by positivity)
    have hf := Nat.lt_floor_add_one (z*H)
    have hl : |((⌊z*H⌋₊:ℕ):ℝ)*w/H-z*w| ≤ (w:ℝ)/H := by
      rw [abs_le]
      constructor
      · have hy := mul_le_mul_of_nonneg_right hf.le (Nat.cast_nonneg (α := ℝ) w)
        rw [← mul_le_mul_iff_left₀ he,neg_mul,div_mul_cancel₀ _ he.ne',sub_mul,div_mul_cancel₀ _ he.ne']
        linarith
      · have hy := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) w)
        rw [← mul_le_mul_iff_left₀ he,sub_mul,div_mul_cancel₀ _ he.ne',div_mul_cancel₀ _ he.ne']
        linarith
    refine hl.trans (((div_le_div_of_nonneg_right hw' he.le).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hH)).trans ?_)
    rw [← div_eq_inv_mul,div_le_div_iff₀ (by positivity) (by positivity),← pow_add]
    have hh := h.tiny (by decide : 40+9000<12000)
    rwa [← div_eq_inv_mul,div_le_iff₀ (by positivity)] at hh
  refine ⟨⌊α*H⌋₊,⌊β*H⌋₊,?_⟩
  intro i
  have hx := hu α h.ha _ (h.bx i)
  have hy := hu β h.hb _ (h.by' i)
  have hl : (mag B^10000)⁻¹ ≤ (mag B^9000)⁻¹ * (1/6) := by
    have hm := h.tiny (by decide : 9000 < 10000)
    rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    exact hm
  have hz := (h.near i).trans hl
  push_cast
  rw [add_div]
  rw [abs_le] at hx hy hz ⊢
  constructor <;> linarith [show 0 < (mag B^9000)⁻¹ by positivity]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {ι : Type} [Fintype ι] {B H l m n : ℕ} {x y t : ι → ℕ} {c : ι → ℤ}
    {α β : ℝ}

def mixed (x y t : ι → ℕ) (c : ι → ℤ) (l m n : ℕ) :=
  ∑ i, c i * (t i:ℤ)^l * (x i:ℤ)^m * (y i:ℤ)^n

def weighXY (x y : ι → ℕ) (c : ι → ℤ) (m n : ℕ) (i : ι) :=
  c i * (x i:ℤ)^m * (y i:ℤ)^n

lemma mixed_vanish (p r : ℕ) (hz : ∀ u < 2*B, ∀ v < 2*B, mixed x y t c l u v = 0)
    (k : ℕ) (hm : m+k < 2*B) (hn : n+k < 2*B) :
    gridInt (fun i => p*x i+r*y i) t (weighXY x y c m n) l k = 0 := by
  let s := fun i => p*x i+r*y i
  let F := fun u v j => gridInt s t (weighXY x y c u v) l j
  change F m n k = 0
  induction k generalizing m n with
  | zero =>
    have he : F m n 0 = mixed x y t c l m n := by
      unfold F gridInt mixed
      apply Finset.sum_congr rfl
      intro i _
      simp only [weighXY,Nat.choose_zero_right,one_mul,Nat.cast_pow]
      ring
    exact he.trans (hz _ hm _ hn)
  | succ k ih =>
    have hh : ((k:ℤ)+1)*F m n (k+1) = p*F (m+1) n k + r*F m (n+1) k - k*F m n k := by
      unfold F gridInt
      simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      have he : (s i:ℤ) = p*(x i:ℤ)+r*(y i:ℤ) := by simp [s]
      have hr := choose_reweight (s i) k
      rw [he] at hr
      unfold weighXY
      push_cast
      linear_combination -(c i*(x i:ℤ)^m*(y i:ℤ)^n*(t i:ℤ)^l)*hr
    rw [ih (m := m+1) (n := n) (by omega) (by omega),
      ih (m := m) (n := n+1) (by omega) (by omega),
      ih (m := m) (n := n) (by omega) (by omega)] at hh
    exact (mul_eq_zero.mp (by simpa using hh : ((k:ℤ)+1)*F m n (k+1)=0)).resolve_left (by omega)

lemma MeshCoord.weight (h : MeshCoord B x y t α β)
    (hc : ∀ i, (c i).natAbs ≤ B^(40*sizeM B))
    (hm : m < sizeM B) (hn : n < sizeM B) (i : ι) :
    (weighXY x y c m n i).natAbs ≤ B^(128*sizeM B) := by
  simp only [weighXY,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  have hb := le_trans (by decide : 1≤2) h.bmin
  refine (Nat.mul_le_mul (Nat.mul_le_mul (hc i) (Nat.pow_le_pow_left (h.bx i) m))
    (Nat.pow_le_pow_left (h.by' i) n)).trans ?_
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right hb (by omega)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {ι : Type} [Fintype ι] {B l m n : ℕ} {x y t : ι → ℕ} {c : ι → ℤ}
    {α β : ℝ}

lemma MeshCoord.extend (h : MeshCoord B x y t α β)
    (hc : ∀ i, (c i).natAbs ≤ B^(40*sizeM B))
    (hz : ∀ i < 1024, ∀ u < 2*sizeM B, ∀ v < 2*sizeM B, mixed x y t c i u v = 0)
    (hl : l < 65536) (hm : m < sizeM B) (hn : n < sizeM B) :
    mixed x y t c l m n = 0 := by
  obtain ⟨H,hH⟩ := exists_nat_gt (max (65536:ℝ) (mag B^12000))
  obtain ⟨hh,hhu⟩ := max_lt_iff.mp hH
  let q := Real.exp (1/(H:ℝ))
  have hq : Mesh B H q := ⟨h.toGapBase,by exact_mod_cast hh.le,Real.exp_pos _,rfl⟩
  obtain ⟨p,r,hr⟩ := h.round hhu.le
  let s := fun i => p*x i+r*y i
  have hs (i : ι) : (s i:ℝ)/H ≤ 64*(B:ℝ)^3 := by
    have he := (le_abs_self _).trans (hr i)
    have ha : (mag B^9000)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h.one_mag)
    have hb := one_le_pow₀ (by linarith [h.ge] : (1:ℝ) ≤ B) (n := 3)
    unfold s
    linarith [h.tlog i]
  have he : MeshData B H q s t (weighXY x y c m n) :=
    ⟨hq,h.card,h.weight hc hm hn,h.tpos,h.tlog,hs,hr⟩
  have hd := he.transfer hl (fun i hi j hj =>
    mixed_vanish p r (hz i hi) j (by omega) (by omega))
  refine Eq.trans ?_ hd
  unfold mixed
  apply Finset.sum_congr rfl
  intro i _
  unfold weighXY
  ring

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {ι τ : Type} [Fintype ι] [Fintype τ] {B a : ℕ}
    {x y t : ι → ℕ} {α β : ℝ}

lemma GapBase.box16 (h : GapBase B a) (A : ι → τ → ℕ)
    (hj : 16*Fintype.card τ ≤ Fintype.card ι) (ht : 0 < Fintype.card τ)
    (hi : Fintype.card ι ≤ B^(sizeM B)) (hb : ∀ i j, A i j ≤ B^(161*sizeM B)) :
    ∃ c : ι → ℤ, c ≠ 0 ∧ (∀ i, (c i).natAbs ≤ B^(40*sizeM B)) ∧
      ∀ j, ∑ i, c i * (A i j : ℤ) = 0 := by
  have hv : Fintype.card ι * (B^(40*sizeM B) * B^(161*sizeM B)) < B^(204*sizeM B) := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ hi) ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_lt_pow_right h.bmin (by have := h.mpos; omega)
  have hc : (B^(204*sizeM B))^(Fintype.card τ) < (B^(40*sizeM B))^(Fintype.card ι) := by
    rw [← pow_mul,← pow_mul]
    apply Nat.pow_lt_pow_right h.bmin
    have hp := h.mpos
    calc
      _ < 40*sizeM B*(16*Fintype.card τ) := by
        rw [show 40*sizeM B*(16*Fintype.card τ)=640*sizeM B*Fintype.card τ by ring]
        gcongr <;> norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ hj
  exact nat_box A hb hv hc

lemma GapBase.mesh_card (h : GapBase B a) :
    65536*(sizeM B*sizeM B) ≤ B^(sizeM B) := by
  have hp : 65536 ≤ B := by have := h.big; omega
  refine (Nat.mul_le_mul_right _ hp).trans ?_
  have he : B*(sizeM B*sizeM B) = B^9 := by unfold sizeM; ring
  rw [he]
  exact Nat.pow_le_pow_right (by have := h.bmin; omega) (by have := h.mmin; omega)

lemma MeshCoord.entry (h : MeshCoord B x y t α β) (i : ι)
    {l m n : ℕ} (hl : l < 65536) (hm : m < 2*sizeM B) (hn : n < 2*sizeM B) :
    t i ^ l * x i ^ m * y i ^ n ≤ B^(161*sizeM B) := by
  have ht : (t i)^l ≤ B^(sizeM B) := by
    have hh := h.log_small hl (h.tpos i) (h.tlog i)
    unfold mag at hh
    exact_mod_cast hh
  refine (Nat.mul_le_mul (Nat.mul_le_mul ht (Nat.pow_le_pow_left (h.bx i) m))
    (Nat.pow_le_pow_left (h.by' i) n)).trans ?_
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by have := h.bmin; omega) (by omega)

lemma MeshCoord.box (h : MeshCoord B x y t α β)
    (hi : Fintype.card ι = 65536*(sizeM B*sizeM B)) :
    ∃ c : ι → ℤ, c ≠ 0 ∧ (∀ i, (c i).natAbs ≤ B^(40*sizeM B)) ∧
      ∀ l < 65536, ∀ m < sizeM B, ∀ n < sizeM B, mixed x y t c l m n = 0 := by
  let τ := MRow 1024 (2*sizeM B)
  let A := fun (i : ι) (j : τ) => t i ^ j.1.val * x i ^ j.2.1.val * y i ^ j.2.2.val
  have hj : Fintype.card τ = 1024*((2*sizeM B)*(2*sizeM B)) := by
    simp [τ,MRow,MPair]
  have hp := h.mpos
  have hp2 := Nat.mul_pos (by decide : 0<2) hp
  have hτ : 0 < Fintype.card τ := (Nat.mul_pos (by decide : 0<1024) (Nat.mul_pos hp2 hp2)).trans_eq hj.symm
  obtain ⟨c,hc,hb,hz⟩ := h.box16 A (by rw [hi,hj]; exact le_of_eq (by ring))
    hτ h.card (fun i j =>
      h.entry i (j.1.isLt.trans (by decide)) j.2.1.isLt j.2.2.isLt)
  refine ⟨c,hc,hb,fun l hl m hm n hn => h.extend hb ?_ hl hm hn⟩
  intro i hi j hj k hk
  simpa only [mixed,A,Nat.cast_mul,Nat.cast_pow,← mul_assoc] using
    hz (⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def prodBase (u v w : ℕ) (i : TIndex) : ℕ := u^i.1*v^i.2.1*w^i.2.2

def projCoord (a b i k : ℕ) := a*i+b*k

structure BaseTrace (B a b c u v w : ℕ) : Prop extends GapBase B (B^8) where
  apos' : 0 < a
  amax : a ≤ B^30
  bmax : b ≤ B^30
  cmax : c ≤ B^30
  hu : 2 ≤ u ∧ u ≤ 7
  hv : 2 ≤ v ∧ v ≤ 7
  hw : 2 ≤ w ∧ w ≤ 7
  he : |((b:ℝ)*Real.log u+c*Real.log v)/a-Real.log w| ≤ (mag B^11000)⁻¹

variable {B a b c u v w : ℕ}

lemma BaseTrace.pp (h : BaseTrace B a b c u v w) (i : TIndex) :
    0 < prodBase u v w i := by
  have hu := h.hu.1; have hv := h.hv.1; have hw := h.hw.1
  have : 0 < u := by omega
  have : 0 < v := by omega
  have : 0 < w := by omega
  unfold prodBase
  positivity

lemma BaseTrace.log_prod (h : BaseTrace B a b c u v w) (i : TIndex) :
    Real.log (prodBase u v w i) =
      (i.1:ℝ)*Real.log u + i.2.1*Real.log v + i.2.2*Real.log w := by
  have hu : 0 < u := by have := h.hu.1; omega
  have hv : 0 < v := by have := h.hv.1; omega
  have hw : 0 < w := by have := h.hw.1; omega
  simp only [prodBase,Nat.cast_mul,Nat.cast_pow]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]

lemma BaseTrace.log_bound (h : BaseTrace B a b c u v w) {i : TIndex}
    (hi : inside (3*B^3) i) : Real.log (prodBase u v w i) ≤ 32*(B:ℝ)^3 := by
  have ht (p j : ℕ) (hp : 2 ≤ p ∧ p ≤ 7) (hj : j < 3*B^3) :
      (j:ℝ)*Real.log p ≤ 9*(B:ℝ)^3 := by
    have hp' : 0 < p := by omega
    have hl : Real.log p ≤ 3 := by
      have hle : (p:ℝ) ≤ (2:ℝ)^3 := by exact_mod_cast (by omega : p ≤ 2^3)
      refine (Real.log_le_log (by positivity) hle).trans ?_
      rw [Real.log_pow]
      norm_num
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hj' : (j:ℝ) ≤ 3*(B:ℝ)^3 := by exact_mod_cast hj.le
    nlinarith
  rw [h.log_prod]
  linarith [ht _ _ h.hu hi.1,ht _ _ h.hv hi.2.1,ht _ _ h.hw hi.2.2,
    show 0 ≤ (B:ℝ)^3 by positivity]

lemma GapBase.index_bound {d : ℕ} (h : GapBase B d) : 3*B^3 ≤ B^4 := by
  rw [pow_succ' B 3]
  exact Nat.mul_le_mul_right _ (by have := h.big; omega)

lemma BaseTrace.coord (h : BaseTrace B a b c u v w) {i k z : ℕ}
    (hi : i < 3*B^3) (hk : k < 3*B^3) (hz : z ≤ B^30) : projCoord a z i k ≤ B^40 := by
  have hh := Nat.add_le_add (Nat.mul_le_mul h.amax (hi.le.trans h.index_bound))
    (Nat.mul_le_mul hz (hk.le.trans h.index_bound))
  rw [← pow_add,← two_mul] at hh
  apply hh.trans
  refine (Nat.mul_le_mul_right _ h.bmin).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by have := h.bmin; omega) (by decide)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def xProj (a b : ℕ) (i : TIndex) := projCoord a b i.1 i.2.2
def yProj (a c : ℕ) (i : TIndex) := projCoord a c i.2.1 i.2.2

variable {B a b c u v w : ℕ}

lemma BaseTrace.mesh (h : BaseTrace B a b c u v w) {ι : Type} [Fintype ι]
    (f : ι → TIndex) (hj : Fintype.card ι ≤ B^(sizeM B))
    (hf : ∀ i, inside (3*B^3) (f i)) :
    MeshCoord B (xProj a b ∘ f) (yProj a c ∘ f) (prodBase u v w ∘ f)
      (Real.log u/a) (Real.log v/a) := by
  have ha : 0 < (a:ℝ) := by exact_mod_cast h.apos'
  have hl {p : ℕ} (hp : 2 ≤ p) : 0 ≤ Real.log p / (a:ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))) ha.le
  refine ⟨h.toGapBase,hj,hl h.hu.1,hl h.hv.1,
    fun i => h.coord (hf i).1 (hf i).2.2 h.bmax,
    fun i => h.coord (hf i).2.1 (hf i).2.2 h.cmax,
    fun i => h.pp _,fun i => h.log_bound (hf i),?_⟩
  intro i
  simp only [Function.comp_apply,h.log_prod,xProj,yProj,projCoord,Nat.cast_add,Nat.cast_mul]
  have hi : ((f i).2.2:ℝ) ≤ mag B := by
    unfold mag
    exact_mod_cast (hf i).2.2.le.trans (h.index_bound.trans
      (Nat.pow_le_pow_right (by have := h.bmin; omega) (by have := h.mmin; omega)))
  have hp := h.pos_mag
  have hu := mul_le_mul h.he hi (by positivity) (by positivity)
  have hs := hu.trans (by simpa only [pow_one] using h.weak (by decide : 1+10000<11000))
  conv_lhs => arg 1; equals (((b:ℝ)*Real.log u+c*Real.log v)/a-Real.log w)*(f i).2.2 => field_simp; ring
  rw [abs_mul]
  conv_lhs => rhs; rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact hs

lemma prodBase_step (u v w : ℕ) (i : TIndex) :
    prodBase u v w (i+expStep) = prodBase u v w i * prodBase u v w expStep := by
  simp [prodBase,expStep,pow_succ]
  ring

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def cartPt (x y : ℚ) : PlanePt := fun d => if d then x else y

lemma plane_cart {ι : Type} [Fintype ι] {x : ι → ℚ} (hx : Function.Injective x)
    {p : PlaneP} (hd : planeD p < Fintype.card ι)
    (hz : ∀ i j, planeAt (cartPt (x i) (x j)) p = 0) : p = 0 := by
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset p (fun _ => Finset.univ.image x)
  · intro b
    rw [Finset.card_image_of_injective _ hx,Finset.card_univ]
    exact (MvPolynomial.degreeOf_le_totalDegree p b).trans_lt hd
  · intro y hy
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (hy true)
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (hy false)
    have he : y = cartPt (x i) (x j) := by
      funext k
      cases k <;> simp [cartPt,hi,hj]
    rw [he]
    exact hz i j

abbrev LRow (L M : ℕ) := Fin L × Fin M

def raiseRow {L M : ℕ} (g : LRow L M → ℚ) : MRow L M → ℚ :=
  fun z => if z.2.2.val = 0 then g (z.1,z.2.1) else 0

lemma raise_eval {L M : ℕ} (hm : 0 < M) (g : LRow L M → ℚ) (x y t : ℚ) :
    expRows L (packRows (raiseRow g)) (cartPt x y) t =
      ∑ i : LRow L M, g i * (t^i.1.val * x^i.2.val) := by
  rw [pack_eval,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Finset.sum_eq_single (⟨0,hm⟩ : Fin M)]
  · simp [raiseRow,jetEntry,cartPt]
  · intro k _ hk
    have hne : k.val ≠ 0 := fun he => hk (Fin.ext he)
    simp [raiseRow,hne]
  · simp

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {ι : Type} [Fintype ι] {L M : ℕ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {ι : Type} [Fintype ι] {B : ℕ} {x y t : ι → ℕ} {c : ι → ℤ}
    {α β : ℝ}

def affineOn (x y : ι → ℕ) := ∃ d e f : ℤ, d ≠ 0 ∧ ∀ i, d*y i = e*x i + f

lemma mixed_line (h : affineOn x y) (l : ℕ)
    (hz : ∀ m < 4*B, ∑ i, c i * (t i:ℤ)^l * (x i:ℤ)^m = 0)
    (m n : ℕ) (hm : m+n < 4*B) : mixed x y t c l m n = 0 := by
  obtain ⟨d,e,f,hd,he⟩ := h
  induction n generalizing m with
  | zero => simpa [mixed] using hz m hm
  | succ n ih =>
    have hh : d*mixed x y t c l m (n+1) =
        e*mixed x y t c l (m+1) n + f*mixed x y t c l m n := by
      unfold mixed
      rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      linear_combination c i * (t i:ℤ)^l * (x i:ℤ)^m * (y i:ℤ)^n * he i
    rw [ih (m+1) (by omega),ih m (by omega),mul_zero,mul_zero,zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_left hd

lemma MeshCoord.swap (h : MeshCoord B x y t α β) :
    MeshCoord B y x t β α :=
  ⟨h.toGapBase,h.card,h.hb,h.ha,h.by',h.bx,h.tpos,h.tlog,fun i => by
    rw [add_comm]; exact h.near i⟩

lemma MeshCoord.line_box (h : MeshCoord B x y t α β)
    (hi : Fintype.card ι = 65536*sizeM B) (ha : affineOn x y) :
    ∃ c : ι → ℤ, c ≠ 0 ∧ ∀ l < 65536, ∀ m < sizeM B,
      ∑ i, c i * (t i:ℤ)^l * (x i:ℤ)^m = 0 := by
  let τ := LRow 1024 (4*sizeM B)
  let A := fun (i : ι) (j : τ) => t i ^ j.1.val * x i ^ j.2.val
  have hj : Fintype.card τ = 1024*(4*sizeM B) := by simp only [τ,LRow,Fintype.card_prod,Fintype.card_fin]
  have hp := h.mpos
  have hτ : 0 < Fintype.card τ :=
    (Nat.mul_pos (by decide : 0<1024) (Nat.mul_pos (by decide : 0<4) hp)).trans_eq hj.symm
  have hh (i : ι) (j : τ) : A i j ≤ B^(161*sizeM B) := by
    have ht : (t i)^j.1.val ≤ B^(sizeM B) := by
      have hu := h.log_small (j.1.isLt.trans (by decide)) (h.tpos i) (h.tlog i)
      unfold mag at hu
      exact_mod_cast hu
    refine (Nat.mul_le_mul ht (Nat.pow_le_pow_left (h.bx i) j.2.val)).trans ?_
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by have := h.bmin; omega) (by omega)
  obtain ⟨c,hc,hb,hz⟩ := h.box16 A (by rw [hi,hj]; omega) hτ h.card hh
  have hu (i : ℕ) (hi : i < 1024) (j : ℕ) (hj : j < 4*sizeM B) :
      ∑ k, c k * (t k:ℤ)^i * (x k:ℤ)^j = 0 := by
    simpa only [A,Nat.cast_mul,Nat.cast_pow,← mul_assoc] using hz (⟨i,hi⟩,⟨j,hj⟩)
  refine ⟨c,hc,?_⟩
  intro l hl m hm
  have hx := h.extend hb (fun i hi j hj k hk => mixed_line ha i (hu i hi) j k (by omega)) hl hm hp
  simpa [mixed] using hx

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {B a b c u v w : ℕ}

lemma GapBase.log_unique {d : ℕ} (h : GapBase B d) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hy' : (y:ℝ) ≤ mag B)
    (he : |Real.log x - Real.log y| ≤ (mag B^8000)⁻¹) : x = y := by
  have hp := h.pos_mag
  have hh : |Real.log x - Real.log y| ≤ 1 :=
    he.trans (inv_le_one_of_one_le₀ (one_le_pow₀ h.one_mag))
  have hz : (x:ℝ)-y = (Real.exp (Real.log x - Real.log y)-1)*(y:ℝ) := by
    rw [Real.exp_sub,Real.exp_log (by positivity),Real.exp_log (by positivity),sub_mul,
      div_mul_cancel₀ _ (by positivity),one_mul]
  have ht : |(x:ℝ)-y| ≤ 1/3 := by
    rw [hz,abs_mul]
    conv_lhs => rhs; rw [abs_of_nonneg (Nat.cast_nonneg y)]
    refine (mul_le_mul ((Real.abs_exp_sub_one_le hh).trans
      (mul_le_mul_of_nonneg_left he (by norm_num))) hy' (by positivity) (by positivity)).trans ?_
    have hs := h.tiny (by decide : 1 < 8000)
    rw [pow_one] at hs
    linarith
  rw [abs_le] at ht
  have h1 : (x:ℝ) < y+1 := by linarith
  have h2 : (y:ℝ) < x+1 := by linarith
  have h3 : x < y+1 := by exact_mod_cast h1
  have h4 : y < x+1 := by exact_mod_cast h2
  omega

lemma BaseTrace.same (h : BaseTrace B a b c u v w) {i j : TIndex}
    (hi : inside (3*B^3) i) (hj : inside (3*B^3) j)
    (hx : xProj a b i = xProj a b j) (hy : yProj a c i = yProj a c j) :
    prodBase u v w i = prodBase u v w j := by
  let f : Bool → TIndex := fun z => if z then i else j
  have hd : Fintype.card Bool ≤ B^(sizeM B) := by
    rw [Fintype.card_bool]
    exact h.bmin.trans (Nat.le_self_pow h.mpos.ne' _)
  have hm := h.mesh f hd (by intro z; unfold f; split <;> assumption)
  have h0 := hm.near false
  have h1 := hm.near true
  simp only [Function.comp_apply,f,if_true,Bool.false_eq_true,if_false,hx,hy] at h0 h1
  have ht := h.log_small (by decide : 1<65536) (h.pp j) (h.log_bound hj)
  rw [pow_one] at ht
  apply h.log_unique (h.pp i) (h.pp j) ht
  have hw := h.tiny (by decide : 8000 < 10000)
  have hp := h.pos_mag
  have he : 2*(mag B^10000)⁻¹ ≤ (mag B^8000)⁻¹ := by
    rw [← one_div,← one_div (mag B^8000),le_div_iff₀ (by positivity),one_div]
    linarith
  rw [abs_le] at h0 h1 ⊢
  constructor <;> linarith

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def fiberForm (d e f : ℤ) (i : TIndex) := e*i.1+f*i.2.1-d*i.2.2
variable {N B a b c : ℕ} {d e f : ℤ}

lemma unbox_inj : Function.Injective (@unbox N) := by
  intro i j he
  simp [unbox,Prod.mk.injEq] at he
  exact Prod.ext (Fin.ext he.1) (Prod.ext (Fin.ext he.2.1) (Fin.ext he.2.2))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {u v w B a b c : ℕ}
def slid (U V i : TIndex) (l : ℕ) := i + l • U + (65536-l) • V

lemma slide_step (U V i : TIndex) {l : ℕ} (hl : l < 65536) :
    slid U V i (l+1) + V = slid U V i l + U := by
  have he : 65536-l = (65536-(l+1))+1 := by omega
  unfold slid
  rw [he,add_smul,add_smul,one_smul,one_smul]
  simp only [add_comm,add_left_comm,add_assoc]

lemma prodBase_add (u v w : ℕ) (i j : TIndex) :
    prodBase u v w (i+j) = prodBase u v w i * prodBase u v w j := by
  simp only [prodBase,Prod.fst_add,Prod.snd_add,pow_add]
  ring

lemma projX_add (a b : ℕ) (i j : TIndex) :
    xProj a b (i+j) = xProj a b i + xProj a b j := by
  simp [xProj,projCoord]
  ring

lemma projY_add (a c : ℕ) (i j : TIndex) :
    yProj a c (i+j) = yProj a c i + yProj a c j := by
  simp [yProj,projCoord]
  ring

lemma slide_inside (hb : 2^64 ≤ B) {i U V : TIndex} (hi : inside (B^14) i)
    (hu : inside (B^14) U) (hv : inside (B^14) V) {l : ℕ} (hl : l ≤ 65536) :
    inside (3*(B^5)^3) (slid U V i l) := by
  have hm : 65536*B^14 ≤ (B^5)^3 := by
    rw [← pow_mul,show 5*3=15 by decide,pow_succ' B 14]
    exact Nat.mul_le_mul_right _ (by omega)
  have hn (x y z : ℕ) (hx : x < B^14) (hy : y < B^14) (hz : z < B^14) :
      x+l*y+(65536-l)*z < 3*(B^5)^3 := by
    have h1 := Nat.mul_le_mul hl hy.le
    have h2 := Nat.mul_le_mul (show 65536-l ≤ 65536 by omega) hz.le
    omega
  simp only [slid,inside,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  exact ⟨hn _ _ _ hi.1 hu.1 hv.1,hn _ _ _ hi.2.1 hu.2.1 hv.2.1,
    hn _ _ _ hi.2.2 hu.2.2 hv.2.2⟩

lemma slide_affine {X Y : TIndex → ℕ} (ha : ∀ i j, X (i+j) = X i+X j)
    (hb : ∀ i j, Y (i+j) = Y i+Y j) {d e f : ℤ}
    {U V i : TIndex} (hi : d*Y i=e*X i+f) (hu : d*Y U=e*X U+f)
    (hv : d*Y V=e*X V+f) {l : ℕ} (hl : l ≤ 65536) :
    d*Y (slid U V i l)=e*X (slid U V i l)+65537*f := by
  have hh (F : TIndex → ℕ) (hf : ∀ i j, F (i+j) = F i+F j)
      (p : TIndex) (n : ℕ) : F (n • p) = n*F p := by
    induction n with
    | zero =>
      have hx := hf 0 0
      simp at hx
      simp [hx]
    | succ n ih => rw [add_smul,one_smul,hf,ih,add_mul,one_mul]
  unfold slid
  rw [hb,hb,ha,ha,hh X ha,hh X ha,hh Y hb,hh Y hb]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hl]
  push_cast
  linear_combination hi + (l:ℤ)*hu + (65536-l:ℤ)*hv

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {ι : Type} [Fintype ι] {B a b c u v w : ℕ} {X Y : TIndex → ℕ}
  {U V : TIndex} {G : ι → TIndex}

abbrev slideRow (B : ℕ) := LRow 65536 (sizeM (B^5))

lemma slide_card (B : ℕ) : Fintype.card (slideRow B) = 65536*sizeM (B^5) := by
  simp only [slideRow,LRow,Fintype.card_prod,Fintype.card_fin]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {ι : Type} [Fintype ι] {B a b c u v w : ℕ} {X Y : TIndex → ℕ}
    {G : ι → TIndex}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {B a b c u v w : ℕ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {L : ℕ}

lemma top_det_coeff (F : Matrix (Fin L) (Fin L) ℚ[X]) (d : Fin L → ℕ)
    (h : ∀ i j, F i j ≠ 0) (hd : ∀ i j, (F i j).natDegree = d j) :
    F.det.coeff (∑ j, d j) = (Matrix.of (fun i j => (F i j).leadingCoeff)).det := by
  rw [Matrix.det_apply',Matrix.det_apply',finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro σ _
  have he : (∏ i, F (σ i) i).natDegree = ∑ i, d i := by
    rw [Polynomial.natDegree_prod _ _ (fun i _ => h _ _)]
    simp only [hd]
  rw [← he,← map_intCast (C : ℚ →+* ℚ[X]),coeff_C_mul,coeff_natDegree,leadingCoeff_prod]
  rfl

lemma line_det_nonzero (F : Matrix (Fin L) (Fin L) ℚ[X]) (d : Fin L → ℕ)
    (p : Fin L → ℚ) {r : ℚ} (hr : 1 < r) (hp : ∀ i, p i ≠ 0)
    (h : ∀ i j, F i j ≠ 0) (hd : ∀ i j, (F i j).natDegree = d j)
    (hl : ∀ i j, (F i j).leadingCoeff = p j * (r^j.val)^i.val) : F.det ≠ 0 := by
  have hi : Function.Injective (fun j : Fin L => r^j.val) := by
    intro i j he
    exact Fin.ext ((pow_right_strictMono₀ hr).injective he)
  have hv := Matrix.det_vandermonde_ne_zero_iff.mpr hi
  have he : (Matrix.of (fun i j => (F i j).leadingCoeff)) =
      Matrix.of (fun i j => p j * (Matrix.vandermonde (fun j : Fin L => r^j.val)).transpose i j) := by
    ext i j
    simp [hl,Matrix.vandermonde_apply]
  intro hz
  have hh := top_det_coeff F d h hd
  rw [he,Matrix.det_mul_row,Matrix.det_transpose,hz,coeff_zero] at hh
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)) hv hh.symm

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {L d : ℕ}

def shiftMatrix (Q : Fin L → PlaneP) (v : PlanePt) (r : ℚ) :
    Matrix (Fin L) (Fin L) PlaneP :=
  Matrix.of fun i j => MvPolynomial.C ((r^j.val)^i.val) * planeShift (i.val • v) (Q j)

lemma planeSlice_offset (x v : PlanePt) (p : PlaneP) (i : ℕ) :
    planeSlice x v (planeShift (i • v) p) = (planeSlice x v p).comp (X+C (i:ℚ)) := by
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_comp,planeSlice_at,planeAt_shift,planeSlice_at,
    eval_add,eval_X,eval_C,add_smul,Nat.cast_smul_eq_nsmul,add_assoc]

lemma shiftMatrix_nonzero {r : ℚ} (hr : 1 < r) {Q : Fin L → PlaneP}
    (hq : ∀ i, Q i ≠ 0) (v : PlanePt) : (shiftMatrix Q v r).det ≠ 0 := by
  have hx : ∃ x, planeAt x (∏ i, Q i) ≠ 0 := by
    by_contra! hn
    exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hq i))
      (MvPolynomial.funext fun x => by rw [map_zero]; exact hn x)
  obtain ⟨x,hx⟩ := hx
  rw [map_prod] at hx
  let f := planeSlice x v
  let F := f.toRingHom.mapMatrix (shiftMatrix Q v r)
  let g := fun j => f (Q j)
  have hg (j : Fin L) : g j ≠ 0 := by
    intro he
    have hu := planeSlice_at x v (Q j) 0
    change (g j).eval 0 = _ at hu
    rw [he,eval_zero,zero_smul,add_zero] at hu
    exact Finset.prod_ne_zero_iff.mp hx j (Finset.mem_univ _) hu.symm
  have hs (i j : Fin L) :
      F i j = C ((r^j.val)^i.val) * (g j).comp (X+C (i.val:ℚ)) := by
    simp only [F,f,RingHom.mapMatrix_apply,Matrix.map_apply,shiftMatrix,Matrix.of_apply]
    change planeSlice x v (MvPolynomial.C ((r^j.val)^i.val) * planeShift (i.val • v) (Q j)) = _
    rw [map_mul,planeSlice_offset,show ∀ a : ℚ, planeSlice x v (MvPolynomial.C a) = C a from fun a => MvPolynomial.aeval_C _ _]
  have hl (i j : Fin L) : (F i j).leadingCoeff = (g j).leadingCoeff * (r^j.val)^i.val := by
    rw [hs,leadingCoeff_mul,leadingCoeff_comp (by rw [natDegree_X_add_C]; decide),
      leadingCoeff_C,leadingCoeff_X_add_C,one_pow,mul_one,mul_comm]
  have hpos : 0 < r := by linarith
  have hn (i j : Fin L) : F i j ≠ 0 := by
    apply leadingCoeff_ne_zero.mp
    rw [hl]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr (hg _)) (by positivity)
  have hd (i j : Fin L) : (F i j).natDegree = (g j).natDegree := by
    rw [hs,natDegree_C_mul (by positivity),natDegree_comp,natDegree_X_add_C,mul_one]
  have he := line_det_nonzero F _ _ hr (fun j => leadingCoeff_ne_zero.mpr (hg j)) hn hd hl
  intro hz
  apply he
  unfold F
  rw [← RingHom.map_det,hz,map_zero]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {L d : ℕ} {v : PlanePt} {r : ℚ}

lemma shiftMatrix_degree {Q : Fin L → PlaneP} (hd : ∀ j, planeD (Q j) ≤ d) :
    planeD (shiftMatrix Q v r).det ≤ L*d := by
  rw [Matrix.det_apply']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro σ _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [← map_intCast (MvPolynomial.C : ℚ →+* PlaneP),MvPolynomial.totalDegree_C,zero_add]
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  have h1 (j : Fin L) : planeD (shiftMatrix Q v r (σ j) j) ≤ d := by
    simp only [shiftMatrix,Matrix.of_apply]
    apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_C,zero_add]
    exact (planeShift_degree _ _).le.trans (hd j)
  exact (Finset.sum_le_card_nsmul _ _ d (fun i _ => h1 i)).trans (by simp)

lemma det_forces {ι : Type} {s : ι → PlanePt} {t : ι → ℚ}
    (hgrid : ∀ p : PlaneP, planeD p ≤ L*d → (∀ i, planeAt (s i) p = 0) → p = 0)
    (hr : 1 < r) (ht : ∀ i, 0 < t i) {P : ℕ → PlaneP}
    (hd : ∀ i < L, planeD (P i) ≤ d)
    (hz : ∀ i j, j < L → expRows L P (s i + j • v) (t i*r^j) = 0) :
    ∀ i < L, P i = 0 := by
  classical
  intro l hl
  by_contra he
  let Q := fun j : Fin L => if P j.val = 0 then (1:PlaneP) else P j.val
  have hq (j : Fin L) : Q j ≠ 0 := by unfold Q; split <;> simp_all only [ne_eq,not_false_eq_true,one_ne_zero]
  have hq' (j : Fin L) : planeD (Q j) ≤ d := by unfold Q; split; simp [planeD]; exact hd _ j.isLt
  apply shiftMatrix_nonzero hr hq v
  apply hgrid _ (shiftMatrix_degree hq')
  intro i
  let A := (planeAt (s i)).toRingHom.mapMatrix (shiftMatrix Q v r)
  let w := fun j : Fin L => if P j.val = 0 then (0:ℚ) else t i ^ j.val
  have hw : w ≠ 0 := by
    intro hh
    have hu := congrFun hh (⟨l,hl⟩ : Fin L)
    simp [w,he,(ht i).ne'] at hu
  have hv : A.mulVec w = 0 := by
    funext j
    refine Eq.trans ?_ (hz i j.val j.isLt)
    rw [Matrix.mulVec,dotProduct,expRows,← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl ?_
    intro k _
    simp only [A,RingHom.mapMatrix_apply,Matrix.map_apply,shiftMatrix,Matrix.of_apply]
    have hc (z : ℚ) : planeAt (s i) (MvPolynomial.C z) = z := MvPolynomial.aeval_C _ _
    simp only [show ∀ z, (planeAt (s i)).toRingHom z = planeAt (s i) z from fun _ => rfl]
    rw [map_mul,hc,planeAt_shift]
    by_cases hk : P k.val = 0
    · simp [w,hk]
    · simp only [Q,w,if_neg hk,mul_pow,← pow_mul,mul_comm k.val j.val]
      ring
  have hh : A.det = 0 := by_contra fun hn => hw (Matrix.eq_zero_of_mulVec_eq_zero hn hv)
  rw [show A = _ from rfl,← RingHom.map_det] at hh
  exact hh

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma expRows_chain_fast {ι : Type} {s : ι → ℕ → PlanePt} {t : ι → ℕ → ℚ} {D L d : ℕ}
    {v : PlanePt} {r : ℚ}
    (hgrid : ∀ p : PlaneP, planeD p ≤ D → (∀ i, planeAt (s i 0) p = 0) → p=0)
    (ht : ∀ i j, 0 < t i j) (h1 : 1 < r)
    (hs : ∀ i j, j < L → s i (j+1) = s i j + v)
    (he : ∀ i j, j < L → t i (j+1) = t i j * r)
    {P : ℕ → PlaneP} (hb : L*d ≤ D)
    (hd : ∀ l < L, planeD (P l) ≤ d)
    (hz : ∀ i j, j < L → expRows L P (s i j) (t i j) = 0) :
    ∀ l < L, P l = 0 := by
  refine det_forces (s := fun i => s i 0) (v := v) (fun p hp =>
    hgrid p (hp.trans hb)) h1 (fun i => ht i 0) hd ?_
  intro i j hj
  have hh : s i j = s i 0 + j • v ∧ t i j = t i 0*r^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      rw [hs i j (by omega),he i j (by omega),a,b,add_smul,one_smul,pow_succ,
        add_assoc,mul_assoc]
      exact ⟨rfl,rfl⟩
  rw [← hh.1,← hh.2]
  exact hz i j hj

lemma expRows_zero_fast {s : TIndex → PlanePt} {t : TIndex → ℚ} {n D L d : ℕ}
    (hgrid : ∀ p : PlaneP, planeD p ≤ D → (∀ i, inside n i → planeAt (s i) p = 0) → p=0)
    (ht : ∀ i, 0 < t i) (h1 : 1 < t expStep) (hs : ∀ i, s (i+expStep) = s i + s expStep)
    (he : ∀ i, t (i+expStep) = t i * t expStep)
    {P : ℕ → PlaneP} (hb : L*d ≤ D)
    (hd : ∀ l < L, planeD (P l) ≤ d)
    (hz : ∀ i, inside (n+L) i → expRows L P (s i) (t i) = 0) :
    ∀ l < L, P l = 0 := by
  let ι := {i : TIndex // inside n i}
  let F := fun (i : ι) (j : ℕ) => i.val + j • expStep
  have hx (i : ι) (j : ℕ) : F i (j+1) = F i j + expStep := by
    unfold F; rw [add_smul,one_smul,add_assoc]
  refine expRows_chain_fast (s := fun i j => s (F i j)) (v := s expStep)
    (fun p hp hh => hgrid p hp (fun i hi => by simpa [F] using hh ⟨i,hi⟩))
    (fun i j => ht (F i j)) h1 (fun i j _ => by rw [hx,hs])
    (fun i j _ => by rw [hx,he]) hb hd ?_
  intro i j hj
  apply hz
  have hh := i.property
  simp only [inside,F,expStep,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,mul_one,mul_zero] at *
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {a b c N L M : ℕ}

lemma row_basis_fast (ha : 0 < a) (h : noShort a b c (2*N^2))
    (hc : (L*(2*M))*(L*(2*M)) < N^3) (hd : L*(2*M)*N < N^3)
    (t : TIndex → ℚ) (ht : ∀ i, 0 < t i) (h1 : 1 < t expStep)
    (he : ∀ i, t (i+expStep) = t i * t expStep) :
    ∃ f : MRow L M → TIndex, (∀ i, inside (2*N+L) (f i)) ∧
    LinearIndependent ℚ (fun i j => jetEntry (projN a b c (f i)) (t (f i)) (j : MRow L M)) := by
  let V : MRow L M → TBox (2*N+L) → ℚ := fun j i =>
    jetEntry (projN a b c (unbox i)) (t (unbox i)) j
  have hv : LinearIndependent ℚ V := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hh : ∀ i, inside (2*N+L) i →
        expRows L (packRows g) (projN a b c i) (t i) = 0 := by
      intro i hi
      let y : TBox (2*N+L) := (⟨i.1,hi.1⟩,⟨i.2.1,hi.2.1⟩,⟨i.2.2,hi.2.2⟩)
      rw [pack_eval]
      have hk := congrFun hg y
      rw [Finset.sum_apply] at hk
      exact hk
    have hz := expRows_zero_fast (s := projN a b c)
      (fun _ => triple_grid ha h hc hd) ht h1
      (fun i => projN_add a b c i expStep) he (le_refl (L*(2*M)))
      (P := packRows g) (by
        intro l hl
        rw [packRows,dif_pos hl]
        exact monPack_degree _) hh
    rintro ⟨l,m⟩
    have hu := hz _ l.isLt
    rw [packRows,dif_pos l.isLt] at hu
    exact monPack_zero hu m
  obtain ⟨f,hf⟩ := choose_columns V hv
  exact ⟨fun i => unbox (f i),fun i => ⟨(f i).1.isLt,(f i).2.1.isLt,(f i).2.2.isLt⟩,hf⟩

variable {B a b c u v w : ℕ}

lemma BaseTrace.no_rows_fast (h : BaseTrace B a b c u v w)
    (hc : (65536*(2*sizeM B))*(65536*(2*sizeM B)) < (B^3)^3)
    (hd : 65536*(2*sizeM B)*B^3 < (B^3)^3)
    (hn : noShort a b c (2*(B^3)^2)) : False := by
  let t := fun i => (prodBase u v w i : ℚ)
  have h1 : 1 < t expStep := by
    simp [t,prodBase,expStep]
    exact h.hu.1
  have ht (i) : 0 < t i := by unfold t; exact_mod_cast h.pp i
  have he (i) : t (i+expStep) = t i*t expStep := by unfold t; exact_mod_cast prodBase_step u v w i
  obtain ⟨f,hf,hind⟩ := row_basis_fast h.apos' hn hc hd t ht h1 he
  have hi : Fintype.card (MRow 65536 (sizeM B)) = 65536*(sizeM B*sizeM B) := by
    simp only [MRow,MPair,Fintype.card_prod,Fintype.card_fin]
  have hb : 65536 ≤ B^3 := (show 65536 ≤ B by have := h.big; omega).trans
    (Nat.le_self_pow (by decide) _)
  have hh := h.mesh f (hi.le.trans h.mesh_card) (fun i =>
    inside_mono (hf i) (by omega))
  obtain ⟨z,hz,_,hz'⟩ := hh.box hi
  exact hz (rows_integer (x := xProj a b ∘ f) (y := yProj a c ∘ f)
    (t := prodBase u v w ∘ f) hind hz')

variable {ι : Type} [Fintype ι] {L M : ℕ}

lemma line_basis_fast (hm : 0 < M) (hd : L*(2*M) < Fintype.card ι)
    (x t : ι → ℕ → ℕ) {r δ : ℚ} (hr : 1 < r) (ht : ∀ i j, 0 < t i j)
    (hi : Function.Injective (fun i => x i 0))
    (hx : ∀ i j, j < L → (x i (j+1):ℚ) = x i j + δ)
    (he : ∀ i j, j < L → (t i (j+1):ℚ) = t i j * r) :
    ∃ f : LRow L M → ι × Fin L, ∀ c : LRow L M → ℤ,
      (∀ l < L, ∀ m < M, ∑ i, c i * (t (f i).1 (f i).2:ℤ)^l *
        (x (f i).1 (f i).2:ℤ)^m = 0) → c = 0 := by
  let A : LRow L M → ι × Fin L → ℚ := fun j i =>
    (t i.1 i.2:ℚ)^j.1.val * (x i.1 i.2:ℚ)^j.2.val
  let s := fun (i : ι × ι) (j : ℕ) => cartPt (x i.1 j) (x i.2 0)
  let v := cartPt δ 0
  let u := fun (i : ι × ι) (j : ℕ) => (t i.1 j:ℚ)
  have hv (i : ι × ι) (j : ℕ) (hj : j < L) : s i (j+1) = s i j + v := by
    funext b
    cases b <;> simp [s,v,cartPt,hx _ _ hj]
  have hg (p : PlaneP) (hp : planeD p ≤ L*(2*M))
      (hz : ∀ i, planeAt (s i 0) p = 0) : p = 0 :=
    plane_cart (x := fun i => (x i 0:ℚ)) (fun _ _ h => hi (Nat.cast_injective h))
      (hp.trans_lt hd) (fun i j => hz (i,j))
  have ha : LinearIndependent ℚ A := by
    rw [Fintype.linearIndependent_iff]
    intro g h
    have hz (i : ι × ι) (j : ℕ) (hj : j < L) :
        expRows L (packRows (raiseRow g)) (s i j) (u i j) = 0 := by
      unfold s
      rw [raise_eval hm]
      have h0 := congrFun h (i.1,⟨j,hj⟩)
      rw [Finset.sum_apply] at h0
      exact h0
    have hu : ∀ i j, 0 < u i j := fun i j => Nat.cast_pos.mpr (ht i.1 j)
    have hh := expRows_chain_fast hg hu hr hv (fun i => he i.1) (le_refl _) (P := packRows (raiseRow g))
      (by intro l hl; rw [packRows,dif_pos hl]; exact monPack_degree _) hz
    rintro ⟨l,m⟩
    have hd' := hh _ l.isLt
    rw [packRows,dif_pos l.isLt] at hd'
    exact monPack_zero hd' (m,⟨0,hm⟩)
  obtain ⟨f,hf⟩ := choose_columns A ha
  refine ⟨f,?_⟩
  intro c hc
  have he' : ∑ i, (c i:ℚ) • (fun j => A j (f i)) = 0 := by
    funext j
    rw [Finset.sum_apply]
    simp only [A,Pi.smul_apply,smul_eq_mul,← mul_assoc,Pi.zero_apply]
    exact_mod_cast hc _ j.1.isLt _ j.2.isLt
  funext i
  exact Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hf _ he' i)

variable {N B a b c : ℕ} {d e f : ℤ}

lemma line_fiber_fast (hb : 65536*26 < B^2) (hm : 0 < B)
    (hd : |d| ≤ ((2*(B^3)^2 : ℕ):ℤ)) (he : |e| ≤ ((2*(B^3)^2 : ℕ):ℤ))
    (hf : |f| ≤ ((2*(B^3)^2 : ℕ):ℤ)) :
    ∃ (I : Finset (TBox (B^14))) (v : ℤ),
      65536*(2*sizeM (B^5)) < I.card ∧ ∀ i ∈ I, fiberForm d e f (unbox i) = v := by
  let T := Finset.univ (α := TBox (B^14))
  let P := fun i : TBox (B^14) => fiberForm d e f (unbox i)
  let U := Finset.Icc (-(6*(B:ℤ)^20)) (6*(B:ℤ)^20)
  have hu : U.card ≤ 13*B^20 := by
    have h1 : 1 ≤ B^20 := Nat.one_le_pow _ _ hm
    have h2 : (1:ℤ) ≤ (B:ℤ)^20 := by exact_mod_cast h1
    unfold U
    rw [Int.card_Icc]
    rw [Int.toNat_le]; push_cast; linarith
  have hw (x : ℤ) (i : Fin (B^14)) (hx : |x| ≤ ((2*(B^3)^2 : ℕ):ℤ)) :
      |x*(i.val:ℤ)| ≤ 2*(B:ℤ)^20 := by
    have hi : (i.val:ℤ) ≤ (B:ℤ)^14 := by exact_mod_cast i.isLt.le
    push_cast at hx
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact (mul_le_mul hx hi (by positivity) (by positivity)).trans (le_of_eq (by ring))
  have ht (i) (_ : i ∈ T) : P i ∈ U := by
    have hx := hw _ i.1 he
    have hy := hw _ i.2.1 hf
    have hz := hw _ i.2.2 hd
    rw [abs_le] at hx hy hz
    simp only [P,U,fiberForm,unbox,Finset.mem_Icc]
    constructor <;> linarith
  by_contra! h
  let D := 65536*(2*sizeM (B^5))
  have hh := Finset.card_le_mul_card_image_of_maps_to ht D (by
    intro v _
    by_contra! hv
    obtain ⟨i,hi,hne⟩ := h _ v hv
    exact hne (Finset.mem_filter.mp hi).2)
  have hr : T.card = B^42 := by
    simp only [T,Finset.card_univ,TBox,Fintype.card_prod,Fintype.card_fin]
    ring
  have hs : D * U.card < B^42 := by
    refine (Nat.mul_le_mul_left D hu).trans_lt ?_
    calc
      _ = (65536*26)*B^40 := by unfold D sizeM; generalize 65536=k; ring
      _ < B^2*B^40 := Nat.mul_lt_mul_of_pos_right hb (by positivity)
      _ = _ := by ring
  exact hs.not_ge (hr.symm.le.trans hh)

variable {ι : Type} [Fintype ι] {B a b c u v w : ℕ} {X Y : TIndex → ℕ}
  {U V : TIndex} {G : ι → TIndex}

lemma BaseTrace.slide_basis_fast (h : BaseTrace (B^5) a b c u v w)
    (hi : Function.Injective (X ∘ G)) (hx : ∀ i j, X (i+j) = X i+X j)
    (hd : 65536*(2*sizeM (B^5)) < Fintype.card ι)
    (huv : prodBase u v w V < prodBase u v w U) :
    ∃ f : slideRow B → ι × Fin 65536, ∀ z : slideRow B → ℤ,
      (∀ l < 65536, ∀ m < sizeM (B^5),
        ∑ i, z i * (prodBase u v w (slid U V (G (f i).1) (f i).2):ℤ)^l *
          (X (slid U V (G (f i).1) (f i).2):ℤ)^m = 0) → z = 0 := by
  let t := prodBase u v w
  let x := fun i j => X (slid U V (G i) j)
  let g := fun i j => t (slid U V (G i) j)
  have hv : 0 < (t V:ℚ) := by unfold t; exact_mod_cast h.pp V
  have hr : 1 < (t U:ℚ) / t V := (one_lt_div hv).mpr (by unfold t; exact_mod_cast huv)
  have h0 : Function.Injective (fun i => x i 0) := by
    intro i j he
    simp only [x,slid,hx,add_left_inj] at he
    exact hi he
  have he (i : ι) (j : ℕ) (hj : j < 65536) :
      (x i (j+1):ℚ) = x i j + ((X U:ℚ)-X V) := by
    have hh := congrArg X (slide_step U V (G i) hj)
    rw [hx,hx] at hh
    have hg : (x i (j+1):ℚ) + X V = x i j + X U := by unfold x; exact_mod_cast hh
    linarith
  have hf (i : ι) (j : ℕ) (hj : j < 65536) :
      (g i (j+1):ℚ) = g i j * ((t U:ℚ)/t V) := by
    have hh := congrArg (prodBase u v w) (slide_step U V (G i) hj)
    rw [prodBase_add,prodBase_add] at hh
    rw [← mul_div_assoc,eq_div_iff hv.ne']
    unfold g t
    exact_mod_cast hh
  exact line_basis_fast h.mpos hd x g hr (fun i j => h.pp _) h0 he hf

variable {ι : Type} [Fintype ι] {B a b c u v w : ℕ} {X Y : TIndex → ℕ}
    {G : ι → TIndex}

lemma BaseTrace.slide_no_fast (h : BaseTrace (B^5) a b c u v w) (hb : 2^64 ≤ B)
    (ht : Function.Injective (prodBase u v w)) (hi : Function.Injective G)
    (hg : ∀ i, inside (B^14) (G i)) (hd : 65536*(2*sizeM (B^5)) < Fintype.card ι)
    (hx : ∀ i j, X (i+j) = X i+X j) (hy : ∀ i j, Y (i+j) = Y i+Y j)
    (ho : (X = xProj a b ∧ Y = yProj a c) ∨ (X = yProj a c ∧ Y = xProj a b))
    (ha : affineOn (X ∘ G) (Y ∘ G)) : False := by
  obtain ⟨d,e,k,hd',he⟩ := ha
  simp only [Function.comp_apply] at he
  have hle : B^14 ≤ 3*(B^5)^3 := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega : 0 < B) (by decide : 14≤5*3)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  have hin : Function.Injective (X ∘ G) := by
    intro i j hij
    change X (G i) = X (G j) at hij
    have hk : Y (G i) = Y (G j) := by
      have hf := he i
      rw [hij,← he j] at hf
      exact_mod_cast mul_left_cancel₀ hd' hf
    apply hi
    apply ht
    apply h.same (inside_mono (hg i) hle) (inside_mono (hg j) hle)
    · rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
    · rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  have hn : 1 < Fintype.card ι :=
    lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.mul_pos (by positivity)
      (Nat.mul_pos (by decide : 0<2) h.mpos))) hd
  haveI : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hn
  have huv : ∃ i j, prodBase u v w (G j) < prodBase u v w (G i) := by
    obtain ⟨i,j,hij⟩ := exists_pair_ne ι
    rcases lt_or_gt_of_ne ((ht.comp hi).ne hij) with hh|hh
    · exact ⟨j,i,hh⟩
    · exact ⟨i,j,hh⟩
  obtain ⟨i,j,hij⟩ := huv
  obtain ⟨f,hf⟩ := h.slide_basis_fast hin hx hd hij
  let F := fun z => slid (G i) (G j) (G (f z).1) (f z).2
  have hcard : Fintype.card (slideRow B) ≤ (B^5)^(sizeM (B^5)) :=
    (slide_card B).le.trans ((Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h.mpos)).trans h.mesh_card)
  have hm := h.mesh F hcard (fun z =>
    slide_inside hb (hg _) (hg _) (hg _) (f z).2.isLt.le)
  have hline : affineOn (X ∘ F) (Y ∘ F) :=
    ⟨d,e,65537*k,hd',fun z =>
      slide_affine hx hy (he _) (he i) (he j) (f z).2.isLt.le⟩
  rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨z,hz,he⟩ := hm.line_box (slide_card _) hline
    exact hz (hf z he)
  · obtain ⟨z,hz,he⟩ := hm.swap.line_box (slide_card _) hline
    exact hz (hf z he)

variable {B a b c u v w : ℕ}

lemma BaseTrace.short_fast (h : BaseTrace (B^5) a b c u v w) (hb : 2^64 ≤ B)
    (hh : 65536*26 < B^2) (ht : Function.Injective (prodBase u v w)) :
    noShort a b c (2*(B^3)^2) := by
  intro d e f hd he hf h0
  obtain ⟨I,v',hI,hv⟩ := line_fiber_fast hh (by omega) hd he hf
  let G : I → TIndex := fun i => unbox i.val
  have hi : Function.Injective G := unbox_inj.comp Subtype.val_injective
  have hg : ∀ i, inside (B^14) (G i) :=
    fun i => ⟨i.val.1.isLt,i.val.2.1.isLt,i.val.2.2.isLt⟩
  have hc : 65536*(2*sizeM (B^5)) < Fintype.card I := by rwa [Fintype.card_coe]
  have hj (i : I) : e*(xProj a b (G i):ℤ)+f*(yProj a c (G i):ℤ)=a*v' := by
    have hk : e*(G i).1+f*(G i).2.1-d*(G i).2.2 = v' := hv i.val i.property
    unfold xProj yProj projCoord
    push_cast
    linear_combination (a:ℤ)*hk + ((G i).2.2:ℤ)*h0
  by_cases hz : f = 0
  · by_cases hy : e = 0
    · rw [hy,hz,mul_zero,mul_zero,add_zero,add_zero] at h0
      have ha : (a:ℤ) ≠ 0 := by exact_mod_cast h.apos'.ne'
      exact ⟨(mul_eq_zero.mp h0).resolve_left ha,hy,hz⟩
    exfalso
    refine h.slide_no_fast hb ht hi hg hc (projY_add a c) (projX_add a b) (.inr ⟨rfl,rfl⟩)
      ⟨e,-f,a*v',hy,?_⟩
    intro i
    simp only [Function.comp_apply]
    linarith [hj i]
  exfalso
  refine h.slide_no_fast hb ht hi hg hc (projX_add a b) (projY_add a c) (.inl ⟨rfl,rfl⟩)
    ⟨f,-e,a*v',hz,?_⟩
  intro i
  simp only [Function.comp_apply]
  linarith [hj i]

lemma BaseTrace.scales_fast (h : BaseTrace B a b c u v w)
    (g : BaseTrace (B^5) a b c u v w)
    (hb : (65536*2)^2 < B) (hh : 65536*26 < B^2)
    (ht : Function.Injective (prodBase u v w)) : False := by
  have hp := h.bpos
  have hc : (65536*(2*sizeM B))*(65536*(2*sizeM B)) < (B^3)^3 := by
    generalize (65536:ℕ) = L at hb ⊢
    unfold sizeM
    rw [← pow_two (L*(2*B^4)),← mul_assoc,mul_pow,← pow_mul B,← pow_mul B]
    exact (Nat.mul_lt_mul_of_pos_right hb (pow_pos hp (4*2))).trans_eq (pow_succ' B 8).symm
  have hd : 65536*(2*sizeM B)*B^3 < (B^3)^3 := by
    have hl := (Nat.le_self_pow (by decide : (2:ℕ)≠0) _).trans_lt hb
    unfold sizeM
    rw [← mul_assoc, mul_assoc (65536*2),← pow_add,← pow_mul]
    exact (Nat.mul_lt_mul_of_pos_right hl (pow_pos hp (4+3))).trans_le (by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right hp (by decide))
  exact h.no_rows_fast hc hd (g.short_fast h.big hh ht)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

structure GapScale (B d : ℕ) : Prop where
  big : 2^64 ≤ B
  low : B^24 ≤ d
  high : d ≤ B^25

variable {B d k a b c u v w : ℕ}

lemma gap_scale (hd : 2^1536 ≤ d) : ∃ B, GapScale B d := by
  have h1 := Nat.le_log_of_pow_le (by decide : 1 < 2) hd
  let j := Nat.log 2 d / 24
  refine ⟨2^j,Nat.pow_le_pow_right (by decide) (by unfold j; omega),?_,?_⟩
  · rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans
      (Nat.pow_log_le_self _ (by omega))
  · rw [← pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold j; omega))

lemma GapScale.cost (h : GapScale B d) (hd : d ≤ 1000000*k) :
    mag (B^5)^11000 ≤ (2:ℝ)^k := by
  have hp := h.big
  have h1 : 1000000*55000 ≤ B^3 :=
    (show 1000000*55000 ≤ B by omega).trans (Nat.le_self_pow (by decide) _)
  have h2 : 55000*B^21 ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<1000000)
    rw [← mul_assoc]
    refine (Nat.mul_le_mul_right _ h1).trans ?_
    rw [← pow_add]
    exact h.low.trans hd
  rw [GapBase.mag_pow]
  unfold sizeM
  have he : (B^5)^(11000*(B^5)^4) ≤ 2^k := by
    rw [← pow_mul,← pow_mul,show 5*(11000*B^(5*4))=55000*B^20 by ring]
    refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ?_
    rw [← pow_mul,show B*(55000*B^20)=55000*B^21 by ring]
    exact Nat.pow_le_pow_right (by decide) h2
  exact_mod_cast he

lemma GapScale.trace_at (h : GapScale B d) (hd : d ≤ 1000000*k)
    {R : ℕ} (hl : B ≤ R) (hr : R ≤ B^5)
    (ha : 0 < a) (had : a ≤ 2*d) (hbd : b ≤ 2*d) (hcd : c ≤ 2*d)
    (hu : 2 ≤ u ∧ u ≤ 7) (hv : 2 ≤ v ∧ v ≤ 7) (hw : 2 ≤ w ∧ w ≤ 7)
    (he : |(b:ℝ)*Real.log u+c*Real.log v-a*Real.log w| ≤ ((2:ℝ)^k)⁻¹) :
    BaseTrace R a b c u v w := by
  have hb := h.big.trans hl
  have hp : 2 ≤ R := by omega
  have hh : 2*d ≤ R^30 := by
    refine (Nat.mul_le_mul hp (h.high.trans (Nat.pow_le_pow_left hl 25))).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨⟨hb,le_rfl,Nat.pow_le_pow_right (by omega) (by decide)⟩,ha,
    had.trans hh,hbd.trans hh,hcd.trans hh,hu,hv,hw,?_⟩
  have hR : (1:ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have hmax : mag R ≤ mag (B^5) := by
    unfold mag sizeM
    exact (pow_le_pow_right₀ hR (Nat.pow_le_pow_left hr 4)).trans
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr) _)
  have hm : 0 < mag R := by unfold mag; positivity
  have hn := (pow_le_pow_left₀ hm.le hmax 11000).trans (h.cost hd)
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hau : (0:ℝ) < a := by linarith
  rw [div_sub' hau.ne',abs_div,abs_of_pos hau]
  have hh' := he.trans (inv_anti₀ (by positivity) hn)
  exact (div_le_self (abs_nonneg _) ha').trans hh'

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

structure PrimeOrder (u v w : ℕ) : Prop where
  hu : 2 ≤ u ∧ u ≤ 7
  hv : 2 ≤ v ∧ v ≤ 7
  hw : 2 ≤ w ∧ w ≤ 7
  inj : Function.Injective (prodBase u v w)

lemma order257 : PrimeOrder 2 5 7 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro i j h
  obtain ⟨a,b,c⟩ := prime_exponents h
  exact Prod.ext a (Prod.ext b c)

variable {u v w a b c d k : ℕ}

lemma PrimeOrder.roll (h : PrimeOrder u v w) : PrimeOrder v w u := by
  refine ⟨h.hv,h.hw,h.hu,?_⟩
  intro i j he
  have hh : (i.2.2,i.1,i.2.1) = (j.2.2,j.1,j.2.1) := by
    apply h.inj
    simpa only [prodBase,mul_comm,mul_assoc,mul_left_comm] using he
  simp only [Prod.mk.injEq] at hh
  exact Prod.ext hh.2.1 (Prod.ext hh.2.2 hh.1)

lemma PrimeOrder.gap (ho : PrimeOrder u v w) (hl : 2^1536 ≤ d) (hd : d ≤ 1000000*k)
    (ha : 0 < a) (had : a ≤ 2*d) (hbd : b ≤ 2*d) (hcd : c ≤ 2*d) :
    ((2:ℝ)^k)⁻¹ < |(b:ℝ)*Real.log u+c*Real.log v-a*Real.log w| := by
  by_contra! he
  obtain ⟨B,hB⟩ := gap_scale hl
  have h := hB.big
  have hh : B ≤ B^5 := Nat.le_self_pow (by decide) _
  have hw := Nat.le_self_pow (by decide : 2 ≠ 0) B
  have ht := hB.trace_at hd le_rfl hh ha had hbd hcd ho.hu ho.hv ho.hw he
  have ht' := hB.trace_at hd hh le_rfl ha had hbd hcd ho.hu ho.hv ho.hw he
  exact ht.scales_fast ht' (by omega) (by omega) ho.inj

lemma PrimeOrder.signed (ho : PrimeOrder u v w) (hl : 2^1536 ≤ d) (hd : d ≤ 1000000*k)
    {i j l : ℤ} (hi : |i| ≤ (2:ℤ)*d) (hj : |j| ≤ (2:ℤ)*d) (hl' : |l| ≤ (2:ℤ)*d)
    (hn : l < 0) (hs : (0 ≤ i ∧ 0 ≤ j) ∨ (i ≤ 0 ∧ j ≤ 0)) :
    ((2:ℝ)^k)⁻¹ < |(i:ℝ)*Real.log u+j*Real.log v+l*Real.log w| := by
  rw [abs_le] at hi hj hl'
  rcases hs with h|h
  · have hx := ho.gap hl hd (a := (-l).toNat) (b := i.toNat) (c := j.toNat)
      (by omega) (by omega) (by omega) (by omega)
    rw [← Int.cast_natCast,Int.toNat_of_nonneg h.1,← Int.cast_natCast j.toNat,
      Int.toNat_of_nonneg h.2,← Int.cast_natCast (-l).toNat,Int.toNat_of_nonneg (by omega),Int.cast_neg,
      neg_mul,sub_neg_eq_add] at hx
    exact hx
  have hx := ho.gap hl hd (a := (-l).toNat) (b := 0) (c := 0)
      (by omega) (by omega) (by omega) (by omega)
  simp only [Nat.cast_zero,zero_mul,add_zero,zero_sub,abs_neg] at hx
  have hlog {m : ℕ} (hm : 2 ≤ m) : 0 ≤ Real.log m :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hlog ho.hw.1)),← Int.cast_natCast,
    Int.toNat_of_nonneg (by omega),Int.cast_neg] at hx
  have hu := mul_nonpos_of_nonpos_of_nonneg (show (i:ℝ) ≤ 0 by exact_mod_cast h.1) (hlog ho.hu.1)
  have hv := mul_nonpos_of_nonpos_of_nonneg (show (j:ℝ) ≤ 0 by exact_mod_cast h.2) (hlog ho.hv.1)
  exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {u v w d k : ℕ} {i j l : ℤ}

lemma PrimeOrder.abs_gap (ho : PrimeOrder u v w) (hl : 2^1536 ≤ d) (hd : d ≤ 1000000*k)
    (hi : |i| ≤ (2:ℤ)*d) (hj : |j| ≤ (2:ℤ)*d) (hl' : |l| ≤ (2:ℤ)*d)
    (hn : l ≠ 0) (hs : (0 ≤ i ∧ 0 ≤ j) ∨ (i ≤ 0 ∧ j ≤ 0)) :
    ((2:ℝ)^k)⁻¹ < |(i:ℝ)*Real.log u+j*Real.log v+l*Real.log w| := by
  rcases lt_or_gt_of_ne hn with hn|hn
  · exact ho.signed hl hd hi hj hl' hn hs
  have hh := ho.signed hl hd (i := -i) (j := -j) (l := -l) (by rwa [abs_neg])
    (by rwa [abs_neg]) (by rwa [abs_neg]) (by omega) (by omega)
  rw [Int.cast_neg,Int.cast_neg,Int.cast_neg,neg_mul,neg_mul,neg_mul,
    ← neg_add,← neg_add,abs_neg] at hh
  exact hh

def logForm (i j l : ℤ) : ℝ := i*Real.log 2 + j*Real.log 5 + l*Real.log 7

lemma large_three_logs (hl : 2^1536 ≤ d) (hd : d ≤ 1000000*k)
    (hi : |i| ≤ (2:ℤ)*d) (hj : |j| ≤ (2:ℤ)*d) (hl' : |l| ≤ (2:ℤ)*d)
    (hn : ¬(i = 0 ∧ j = 0 ∧ l = 0)) : ((2:ℝ)^k)⁻¹ < |logForm i j l| := by
  have he : (l ≠ 0 ∧ ((0 ≤ i ∧ 0 ≤ j) ∨ (i ≤ 0 ∧ j ≤ 0))) ∨
      (i ≠ 0 ∧ ((0 ≤ j ∧ 0 ≤ l) ∨ (j ≤ 0 ∧ l ≤ 0))) ∨
      (j ≠ 0 ∧ ((0 ≤ l ∧ 0 ≤ i) ∨ (l ≤ 0 ∧ i ≤ 0))) := by omega
  unfold logForm
  rcases he with h|h|h
  · simpa only [Nat.cast_ofNat] using order257.abs_gap hl hd hi hj hl' h.1 h.2
  · simpa only [Nat.cast_ofNat,add_left_comm,add_comm,add_assoc] using
      order257.roll.abs_gap hl hd hj hl' hi h.1 h.2
  · simpa only [Nat.cast_ofNat,add_left_comm,add_comm,add_assoc] using
      order257.roll.roll.abs_gap hl hd hl' hi hj h.1 h.2

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {s t : Multiset ℕ} {u : ℝ} {k : ℕ}

lemma log_comparison {x y : ℝ} (hx : 0 < x) (hy : 1/2 ≤ y)
    (he : x ≤ y + 25*(1/2:ℝ)^(k+6)) : Real.log x - Real.log y ≤ ((2:ℝ)^k)⁻¹ := by
  have hp : 0 < y := by linarith
  rw [← Real.log_div hx.ne' hp.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity : 0 < x/y)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  rw [pow_add,one_div,inv_pow] at he
  have hr := mul_le_mul_of_nonneg_left hy (show 0 ≤ ((2:ℝ)^k)⁻¹ by positivity)
  linarith [show 0 ≤ ((2:ℝ)^k)⁻¹ by positivity]

lemma MatchAt.quartet_log (h : MatchAt s t u) (hs : Quartet s) (ht : Quartet t)
    (hd : 400*(k+7) ≤ s.sum) :
    |Real.log (sigPolyVal s 4) - Real.log (sigPolyVal t 4)| ≤ ((2:ℝ)^k)⁻¹ := by
  have ha := hs.length (k := k+6) (by omega)
  have hb := ht.length (k := k+6) (by rw [← h.hd]; omega)
  have h1 := log_comparison (k := k) (rayRate_pos s h.hu 3)
    (h.flip.four_lower ht (by omega) hb) (h.four_error ht (by omega) hb)
  have h2 := log_comparison (k := k) (rayRate_pos t h.hu 3)
    (h.four_lower hs (by omega) ha) (h.flip.four_error hs (by omega) ha)
  have hv := h.hu
  have h3 (w : Multiset ℕ) : Real.log (rayRate w u 3) =
      Real.log (sigPolyVal w 4) + Real.log (u^5) :=
    Real.log_mul (val_pos w 3).ne' (by positivity)
  rw [h3,h3] at h1 h2
  rw [abs_le]
  constructor <;> linarith

def cnt2 (s : Multiset ℕ) := 2*s.count 1+s.count 2+2*s.count 3
def cnt5 (s : Multiset ℕ) := s.count 2+s.count 3+s.count 4
def cnt7 (s : Multiset ℕ) := s.count 4

lemma Quartet.log4 (hs : Quartet s) : Real.log (sigPolyVal s 4) =
    cnt2 s * Real.log 2 + cnt5 s * Real.log 5 + cnt7 s * Real.log 7 := by
  rw [hs.values]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
  rfl

lemma Quartet.cnt_le (hs : Quartet s) :
    cnt2 s ≤ 2*s.sum ∧ cnt5 s ≤ 2*s.sum ∧ cnt7 s ≤ 2*s.sum := by
  rw [hs.weight]
  unfold cnt2 cnt5 cnt7
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {s t : Multiset ℕ} {u : ℝ} {k : ℕ}

lemma MatchAt.log_triple (h : MatchAt s t u) (hs : Quartet s) (ht : Quartet t)
    (hd : 400*(k+7) ≤ s.sum) :
    ∃ i j l : ℤ, |i| ≤ 2*(s.sum:ℤ) ∧ |j| ≤ 2*(s.sum:ℤ) ∧ |l| ≤ 2*(s.sum:ℤ) ∧
      ¬(i=0 ∧ j=0 ∧ l=0) ∧ |logForm i j l| ≤ ((2:ℝ)^k)⁻¹ := by
  refine ⟨(cnt2 s:ℤ)-cnt2 t,(cnt5 s:ℤ)-cnt5 t,(cnt7 s:ℤ)-cnt7 t,?_⟩
  have he := h.hd
  have hh := hs.cnt_le
  have hk := ht.cnt_le
  refine ⟨by rw [abs_le]; omega,by rw [abs_le]; omega,by rw [abs_le]; omega,?_,?_⟩
  · intro hz
    simp only [sub_eq_zero,Int.natCast_inj] at hz
    apply h.ne
    apply hs.injective ht he
    rw [hs.values,ht.values]
    change 2^cnt2 s*5^cnt5 s*7^cnt7 s = 2^cnt2 t*5^cnt5 t*7^cnt7 t
    rw [hz.1,hz.2.1,hz.2.2]
  have ha := h.quartet_log hs ht hd
  rw [hs.log4,ht.log4] at ha
  unfold logForm
  push_cast
  convert ha using 2
  ring

lemma MatchAt.quartet_limit (h : MatchAt s t u) (hs : Quartet s) (ht : Quartet t) :
    s.sum < 2^1536 := by
  by_contra! hd
  let k := s.sum/400 - 7
  have hh : 400*(k+7) ≤ s.sum := by unfold k; omega
  obtain ⟨i,j,l,hi,hj,hl,hn,he⟩ := h.log_triple hs ht hh
  exact (large_three_logs hd (k := k) (by unfold k; omega) hi hj hl hn).not_ge he

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def triDyad (v U : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (U,U)
  | n+1,p,q =>
    let b := triDyad v U n (p/2) (q/2)
    (b.1*b.1*v^(q%2)/(U*2^(p%2)),b.2*b.2*v^(q%2)/(U*2^(p%2))+1)

def triRQ (v p q : ℕ) : ℝ := (v:ℝ)^q/2^p

lemma triRQ_pos (p q : ℕ) {v : ℕ} (hv : 0 < v) : 0 < triRQ v p q := by unfold triRQ; positivity

lemma triRQ_step (v p q : ℕ) :
    triRQ v p q = triRQ v (p/2) (q/2)*triRQ v (p/2) (q/2)*v^(q%2)/2^(p%2) := by
  unfold triRQ
  conv_lhs =>
    rw [← Nat.div_add_mod p 2,← Nat.div_add_mod q 2,mul_comm 2 (p/2),mul_comm 2 (q/2),pow_add,pow_add,pow_mul,pow_mul]
  field_simp

lemma triDyad_bounds (U n p q : ℕ) {v : ℕ} (hvp : 0 < v) (hu : 0 < U) (hp : p < 2^n) (hq : q < 2^n) :
    ((triDyad v U n p q).1:ℝ) ≤ U * triRQ v p q ∧ U * triRQ v p q ≤ ((triDyad v U n p q).2:ℝ) := by
  induction n generalizing p q with
  | zero =>
    simp only [pow_zero] at hp hq
    simp [show p=0 by omega,show q=0 by omega,triDyad,triRQ]
  | succ n ih =>
    rw [pow_succ] at hp hq
    obtain ⟨hl,hr⟩ := ih (p/2) (q/2) (by omega) (by omega)
    let x := (triDyad v U n (p/2) (q/2)).1
    let y := (triDyad v U n (p/2) (q/2)).2
    let V := U*2^(p%2)
    have hv : 0 < V := by unfold V; positivity
    have hv' : 0 < (V:ℝ) := by exact_mod_cast hv
    have hm : U*triRQ v p q*V = (U*triRQ v (p/2) (q/2))*(U*triRQ v (p/2) (q/2))*v^(q%2) := by
      rw [triRQ_step v p q]
      unfold V
      push_cast
      field_simp
    have hb := triRQ_pos (p/2) (q/2) hvp
    constructor
    · apply le_of_mul_le_mul_right _ hv'
      rw [hm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (mul_le_mul hl hl (by positivity) (by positivity)) (by positivity))
      rw [triDyad]
      exact_mod_cast Nat.div_mul_le_self (x*x*v^(q%2)) V
    · apply le_of_mul_le_mul_right _ hv'
      rw [hm]
      refine le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hr hr (by positivity) (by positivity)) (by positivity)) ?_
      rw [triDyad]
      have := (Nat.lt_mul_div_succ (y*y*v^(q%2)) hv).le
      rw [mul_comm V] at this
      exact_mod_cast this

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def okPower (A n U v p q : ℕ) :=
  p < 2^n ∧ q < 2^n ∧ 16*A*U ≤ 16*A*(triDyad v U n p q).1+U ∧
    16*A*(triDyad v U n p q).2 ≤ 16*A*U + U

instance (A n U v p q : ℕ) : Decidable (okPower A n U v p q) := by
  unfold okPower; infer_instance

structure LatticeRow where
  q : ℕ
  p : ℕ
  r : ℕ

def rowOK (A k n U : ℕ) (a : LatticeRow) :=
  8*a.q ≤ 2^k ∧ okPower A n U 5 a.p a.q ∧ okPower A n U 7 a.r a.q

instance (A k n U : ℕ) (a : LatticeRow) : Decidable (rowOK A k n U a) := by
  unfold rowOK; infer_instance

def rowsOK (A k n U : ℕ) (a b c : LatticeRow) :=
  0 < A ∧ 0 < U ∧ rowOK A k n U a ∧ rowOK A k n U b ∧ rowOK A k n U c ∧
    a.q*b.p*c.r + a.p*b.r*c.q + a.r*b.q*c.p ≠ a.q*b.r*c.p + a.p*b.q*c.r + a.r*b.p*c.q

instance (A k n U : ℕ) (a b c : LatticeRow) : Decidable (rowsOK A k n U a b c) := by
  unfold rowsOK; infer_instance

end
end Granvik

namespace Granvik
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma approxRows1537 : rowsOK (2^1537) 3086 3087 (2^4640)
    ⟨100435710457699451413870798076737554277300329789351969942618790701581814300710872364564605064003073105243025553987382754714360824008156872143879362515390537152209253261990375510713104599719726854245991540475069608796491611110872192754940353805932275792640800545535756432056153908015545036406228792972671314150012934443172101526914874931067273996741592370824235831220947628105449841621344439662935911140150681039800940045595222741230108887238707369891562873877227361094916877911492482263909905295157455095691017306774667830869427546891647084313796673887683667022240521853475168155850971342137186284794015100721789879854933180201572844060772211319550685770007881527219441526898971740594916499082823590243655530632635341443291095709049228618546385457002911962227707932371038432608623184706735671503708185719497582118783168310293491868557954555301483370131152094619886780119656815210320909155589820082959883717347433824930014724076,
     233204497841704822688022406993709520089586520151210959626202555486705234386660944217949895441268022925248946626800311475403694689256527171397733552439696096811011907295062864792204510885463092217033916500245773815190358307827455226739691113648262763181211038478676094777041079075678179921394794353153646706511076171692168868942594114559533642043947208535587440424874226475840661207305794348785391294277091032010055077511124042111888860204848581847621791755730475333459558143577486778949509582216646178652740788217673769557509867468884301324918342917342051120743667114707701411360619282892315659977671673324938739254168970325295114304209407015055207395665787098321744589317059234483251084762379580005516324055339669503717486424057729053600176949564994896167649467700180411953656053802465205681620589926291938273759486891563422340461529730770503346294129616542973333403440452375935644835119208823348758034823108105455371822874752,
     281958686103774937179645884602566497343716657189734732470024194294911942065694780974736784611001285735992699941684099810080886839945882986114667848968740011699844073228981656911263605972073193072061601612248028346950565354742240070490369479177942652846433893193374590847568644578942710124139343250361551584072271284824343477058658889636728124226494817888646614658779735958916502740764824601874437652818380737673263937215388953534914182670681370169482891614122853928525049624701433299044872153094759628969312512595636665683922136396009918377939494514997361458563205017032570568796691061448223256921319491006677703642287725716842626919737665053353184611199602337782743794990459249478582227387269463786177106893141859247974908675960552605065946105486625809945203596147070415679048297721479931992030425038877946419523014485624543411802706373250508405864690024785901905870550804592204651847432340890069638376469945415521788642873605⟩
    ⟨149445551127932205619849565038425056470906258049554226985223875607755653320308557488872517424929850851128470237530485591740309523811047506721903340121937260991773915835364620460512224792920538486312818811861941645935993162548473726926644793079256241814433735310002993805950876223883304072085250331327516708956494226956298341822372084927595513120062382932942826109622539315941589606640841684324583216569753930640425286998867878989776167048657358844221210505124200006718124410374238436358672484203519911064709724816895482117565694516469393008182728691803761375839334043651231092978731822193807438177685256756690583261891865242386576965368542489543492125003151858527581234195136033749265739237402331740289302583769780249408672099254167908840623454816104716544286202234558215277097850546302942245122196467219572168733754369870187734370090471994142767076780211997530112262210592991667142531027721109278136197830685635982219588416998,
     347001823819871531483769175149505075647253195669174932199526821985247108410545624485375701374475587496999595300096091346802697821932641477316660740162216669464898339245401802969103519288424887884811029393071839194589265610738153520810049321425980499337714725641879471539715353310436738174759621727630164526545472905730645382254489801793961493925567077019224054795553044632706423934751616503793361999346303486466294660056362102533954373882564187292194809842998044798544087067160340143296417655948585062686760076433320713976409859147922751365690731128211452999140036137911477643021433406065338702365968109022267978737398168992454579836758792128259496089328893998745671468098761884805246344049420774564378684814014096832435792850329685279193576177768062154728288845578796485438762022334211672379434349626259668163386540241173589046119612474706179195791569255732133439503698704530348672401124658005732447019362168227441627128225615,
     419546703538611806713098462966800376586004415306489738855092491554045312909362458176616047899283529709890639568503675723294698696225795546992494320907308565540767584952810642621381737554645877024572419749733038123700966214342872933690638032564662105014146963082994990895094660297947715643294300969979125111099272137673705380869333865945783233084806206067596612636198893716688259197195527903560277699716958256233401120079739599289197000717880919443872577903627012091747537856310570242440058786972571714073268538713898484162416844026807450651834164253246847571071009473849616746600074698935915409460923665428477146230672982621131329139108199378714015079939965676881761975126042037106716250775561789533140961496096466204472824468524707979611681389299844774098351071184222199236760445697977639873656101604361047079766082363875172882502016800392938534257107753217858616462384670827752448267524373881693553977987373329303718039749490⟩
    ⟨9621232937752992778133232381291702860144040666818418853669972678750317386937924144912509278370774104582523048081914715541586849805698716890895601629697457580893347409746490517930435706579030249885421141531186720029957840883326020690323818616020939461867592178530364947637710289958390837016626012806065116314266164609545886513566394894680879419048343345401748164451926392022362775332550984205685107066175001306013758613158297747164091184064461732614544524410994620804526268477019738468807059876588682495428402868200604863621479636125689605218321596238298752967087397695115713462839310141749825138009192176112436982489143543300792543092258043027019696865147724814246988857593271433112843582257461861358799537101828436542963422076979557993373228905443458570741286312410570129292441616250758054710710572332446169744436095400946770370221680469572236094674902341968484411007648403923004548810094914635213688008421356055525595900058133,
     22339811065624347013178407680399794341777489271213571729804517069696730828447329233312508044514575673928459319506440041349759415726074088111825457482350728348563833007063723687364488674199423631399324544816595060995725766942419900651600561889473529352464847921082354576928496248223363904949625542659333601409796287464190685373120954765689952417942538881681854207532062775559726968817782247934857289230400976700166892800280929917950146275918858024902175462875563665557693070580742949853878660117998059368138212574681857145265156287703058835998120294455911413556979250655553638459117402217148381764700752387129022224291577315399846711246548727182887592854655707182641882032077495533464418798070067376986862213701916250242704639152283702493262017243619131763544628192066194984601986553732167892587004248674545115705015155623994241304273744813736673465415859750644093368022298000554947995646320640833107901203490325081512846379835167,
     27010215644063606431793321385377948665475076003185464663201750746481918130374172809611581108055649456062529572455375544079248797674080673133597101705272566260240814064427437995729212635913539109563985583534831565872393632727377309480773188732429232718486597084533674279387234382909400756699387426516082438543152352862072441267536657963536798504663440148948837660906330596442762279951615689875531355507944869227801335340301727602419115631981288611022141391556393789355680511281215986413952592890377114676562315651619543703722554512161854948108817614352639293032837245060425494678824961402210488811184524022724568956802420420053983544179510166033061393054265551769342464066651449549333013412676573096684752982080298216988089835941481874949083423679729395165210246593480789258781292368427250804548618969417798457190782459772331078783498290470447121071958737291078181963598329736315996912191745484878661325308243462048482176809349911⟩
    := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma approxRows24 : rowsOK (2^24) 60 61 (2^101)
    ⟨20186529764859365,
     46871670599306940,
     56670753694640268⟩
    ⟨19378703342616399,
     44995955733708656,
     54402898211988293⟩
    ⟨125055750842351461,
     290370461308089787,
     351075877658884745⟩
    := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma approxRows16 : rowsOK (2^16) 43 44 (2^76)
    ⟨33664839581,
     78167336833,
     94509153098⟩
    ⟨780831945413,
     1813035631440,
     2192072405255⟩
    ⟨653328935965,
     1516982811620,
     1834126204104⟩
    := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma approxRows14 : rowsOK (2^14) 40 41 (2^71)
    ⟨33664839581,
     78167336833,
     94509153098⟩
    ⟨127503009448,
     296052819820,
     357946201151⟩
    ⟨35166030554,
     81652994329,
     98723528965⟩
    := by decide +kernel

end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {A n U v p q : ℕ}

lemma log_radius {x D : ℝ} (hd : 1 ≤ D) (hl : 16*D ≤ 16*D*x+1)
    (hu : 16*D*x ≤ 16*D+1) : D*|Real.log x| ≤ 1/8 := by
  have hx : 1/2 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  rw [← abs_of_nonneg (by linarith : 0 ≤ D)] -- restore D outside absolute value
  rw [← abs_mul,abs_le]
  constructor
  · have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
    rw [Real.log_inv] at he
    have hh := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ D)
    have hh' := mul_le_mul_of_nonneg_right hh hx0.le
    rw [mul_assoc D (x⁻¹-1),sub_mul,inv_mul_cancel₀ hx0.ne',one_mul] at hh'
    apply le_of_mul_le_mul_right _ hx0
    linarith
  · linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx0)
      (by linarith : 0 ≤ D)]

lemma okPower.log (h : okPower A n U v p q) (ha : 0 < A) (hu : 0 < U) (hv : 0 < v) :
    (A:ℝ)*|q*Real.log v-p*Real.log 2| ≤ 1/8 := by
  obtain ⟨hp,hq,hl,hr⟩ := h
  obtain ⟨h1,h2⟩ := triDyad_bounds U n p q hv hu hp hq
  have hh : (A:ℝ)*|Real.log (triRQ v p q)| ≤ 1/8 := by
    have hU : 0 < (U:ℝ) := by positivity
    apply log_radius (by exact_mod_cast ha)
    · apply le_of_mul_le_mul_right _ hU
      have he : 16*(A:ℝ)*U ≤ 16*A*(triDyad v U n p q).1+U := by exact_mod_cast hl
      linarith [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 16*A by positivity)]
    · apply le_of_mul_le_mul_right _ hU
      have he : 16*(A:ℝ)*(triDyad v U n p q).2 ≤ 16*A*U+U := by exact_mod_cast hr
      linarith [mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 16*A by positivity)]
  rw [triRQ,Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hh
  exact hh

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {A k n U : ℕ} {a b c : LatticeRow} {i j l : ℤ}

def intDot (a : LatticeRow) (i j l : ℤ) := a.q*i + a.p*j + a.r*l

lemma rowOK.force (h : rowOK A k n U a) (ha : 0 < A) (hu : 0 < U)
    (hj : |j| ≤ A) (hl : |l| ≤ A)
    (he : |logForm i j l| ≤ ((2:ℝ)^k)⁻¹) : intDot a i j l = 0 := by
  obtain ⟨hq,h5,h7⟩ := h
  have h1 : |(a.q:ℝ)*logForm i j l| ≤ 1/8 := by
    have hr : 8*(a.q:ℝ) ≤ 2^k := by exact_mod_cast hq
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans ?_
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h2 : |(j:ℝ)*(a.q*Real.log 5-a.p*Real.log 2)| ≤ 1/8 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : |(j:ℝ)| ≤ A)
      (abs_nonneg _)).trans (by simpa using h5.log ha hu (by decide))
  have h3 : |(l:ℝ)*(a.q*Real.log 7-a.r*Real.log 2)| ≤ 1/8 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hl : |(l:ℝ)| ≤ A)
      (abs_nonneg _)).trans (by simpa using h7.log ha hu (by decide))
  have hx : |(intDot a i j l:ℝ)*Real.log 2| ≤ 3/8 := by
    unfold logForm at h1
    unfold intDot
    push_cast
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith
  have hn : 1/2 ≤ Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [Real.log_inv] at hh
    linarith
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ Real.log 2)] at hx
  have ht : |(intDot a i j l:ℝ)| < 1 := by nlinarith [abs_nonneg (intDot a i j l:ℝ)]
  have ht' : |intDot a i j l| < 1 := by exact_mod_cast ht
  rw [abs_lt] at ht'
  omega

lemma rowsOK.force (h : rowsOK A k n U a b c)
    (hj : |j| ≤ A) (hl : |l| ≤ A)
    (he : |logForm i j l| ≤ ((2:ℝ)^k)⁻¹) : i=0 ∧ j=0 ∧ l=0 := by
  obtain ⟨ha,hu,h1,h2,h3,hd⟩ := h
  have he1 := h1.force ha hu hj hl he
  have he2 := h2.force ha hu hj hl he
  have he3 := h3.force ha hu hj hl he
  unfold intDot at *
  let D : ℤ := a.q*(b.p:ℤ)*c.r + a.p*(b.r:ℤ)*c.q + a.r*(b.q:ℤ)*c.p -
    (a.q*(b.r:ℤ)*c.p + a.p*(b.q:ℤ)*c.r + a.r*(b.p:ℤ)*c.q)
  have hd' : D ≠ 0 := by
    unfold D
    exact sub_ne_zero.mpr (by exact_mod_cast hd)
  refine ⟨(mul_eq_zero.mp (show D*i=0 from ?_)).resolve_left hd',
    (mul_eq_zero.mp (show D*j=0 from ?_)).resolve_left hd',
    (mul_eq_zero.mp (show D*l=0 from ?_)).resolve_left hd'⟩ <;> unfold D
  · linear_combination (b.p*(c.r:ℤ)-b.r*(c.p:ℤ))*he1 + (c.p*(a.r:ℤ)-c.r*(a.p:ℤ))*he2 +
      (a.p*(b.r:ℤ)-a.r*(b.p:ℤ))*he3
  · linear_combination (b.r*(c.q:ℤ)-b.q*(c.r:ℤ))*he1 + (c.r*(a.q:ℤ)-c.q*(a.r:ℤ))*he2 +
      (a.r*(b.q:ℤ)-a.q*(b.r:ℤ))*he3
  · linear_combination (b.q*(c.p:ℤ)-b.p*(c.q:ℤ))*he1 + (c.q*(a.p:ℤ)-c.p*(a.q:ℤ))*he2 +
      (a.q*(b.p:ℤ)-a.p*(b.q:ℤ))*he3

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.lattice_cutoff (h : MatchAt s t u) (hs : Quartet s) (ht : Quartet t)
    {A k n U : ℕ} {a b c : LatticeRow} (hc : rowsOK A k n U a b c)
    (hd : 2*s.sum ≤ A) : s.sum < 400*(k+7) := by
  by_contra! hm
  obtain ⟨i,j,l,hi,hj,hl,hn,he⟩ := h.log_triple hs ht hm
  exact hn (hc.force (hj.trans (by exact_mod_cast hd)) (hl.trans (by exact_mod_cast hd)) he)

lemma MatchAt.four_small (h : MatchAt s t u) (hs : Quartet s) (ht : Quartet t) :
    s.sum < 20000 := by
  have h1 := h.quartet_limit hs ht
  have h2 := h.lattice_cutoff hs ht approxRows1537 (by omega)
  have h3 := h.lattice_cutoff hs ht approxRows24 (by omega)
  exact h.lattice_cutoff hs ht approxRows16 (by omega)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def earlyCost (s : Multiset ℕ) :=
  60*s.count 1 + 280*s.count 2 + 540*s.count 3 + 780*s.count 4
def lateCost (s : Multiset ℕ) :=
  312*s.count 1 + 316*s.count 2 + 228*s.count 3 + 103*s.count 4

variable {s t : Multiset ℕ} {u : ℝ} {j k : ℕ}

lemma Quartet.early_cost (hs : Quartet s) (hj : 1 ≤ j) (hj' : j ≤ 3) :
    2^earlyCost s * sigPolyVal s j ^ 4000 ≤ sigPolyVal s 4 ^ (800*(j+1)) := by
  induction s using Multiset.induction_on with
  | empty => simp [earlyCost,sigPolyVal]
  | cons e s ih =>
    obtain ⟨⟨he,hf⟩,hh⟩ := hs.cons
    have hc : earlyCost (e ::ₘ s) = earlyCost {e} + earlyCost s := by
      unfold earlyCost
      simp only [Multiset.count_cons,Multiset.count_singleton]
      split_ifs <;> omega
    have ht : 2^earlyCost {e} * (e+j-1).choose e ^ 4000 ≤
        (e+4-1).choose e ^ (800*(j+1)) := by
      interval_cases e <;> interval_cases j <;> decide +kernel
    rw [value_cons,value_cons,hc,pow_add,mul_pow,mul_pow,mul_mul_mul_comm]
    exact Nat.mul_le_mul ht (ih hh)

lemma Quartet.late_cost (hs : Quartet s) :
    (2:ℝ)^lateCost s * growth s 4 ^ 4000 ≤ (sigPolyVal s 4:ℝ)^800 := by
  induction s using Multiset.induction_on with
  | empty => simp [lateCost,sigPolyVal,growth]
  | cons e s ih =>
    obtain ⟨⟨he,hf⟩,hh⟩ := hs.cons
    have hc : lateCost (e ::ₘ s) = lateCost {e} + lateCost s := by
      unfold lateCost
      simp only [Multiset.count_cons,Multiset.count_singleton]
      split_ifs <;> omega
    have ht : (2:ℝ)^lateCost {e} * (1+(e:ℝ)/4)^4000 ≤ ((e+4-1).choose e:ℝ)^800 := by
      rw [show (1+(e:ℝ)/4)=(4+e)/4 by ring,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
      have hl : 2^lateCost {e} * (4+e)^4000 ≤ (e+4-1).choose e^800 * 4^4000 := by
        interval_cases e <;> decide +kernel
      exact_mod_cast hl
    rw [growth_cons,value_cons,Nat.cast_mul,hc,pow_add,mul_pow,mul_pow,mul_mul_mul_comm]
    exact mul_le_mul ht (ih hh) (by positivity [growth_pos s 4]) (by positivity)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {s t : Multiset ℕ} {u : ℝ} {j k : ℕ}

lemma Quartet.p4min (hs : Quartet s) : 2^s.sum ≤ sigPolyVal s 4 := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    obtain ⟨⟨he,hf⟩,hh⟩ := hs.cons
    rw [Multiset.sum_cons,pow_add,value_cons]
    exact Nat.mul_le_mul (by interval_cases e <;> decide) (ih hh)

lemma MatchAt.quartet_upper (h : MatchAt s t u) (hs : Quartet s) (hd : 20 ≤ s.sum) :
    rayRate s u 3 ≤ 10/9 := by
  have he : 500000 < (sigPolyVal s 4:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 500000 < (2:ℕ)^20)
      ((Nat.pow_le_pow_right (by decide) hd).trans hs.p4min)
  have hv := h.hv
  apply (h.rate_upper 3).1.trans
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  by_contra! hh
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/10) (by linarith : 1/10 ≤ u) 5
  have hu := h.rate_bound 3
  change (sigPolyVal s 4 : ℝ) * u^5 ≤ 5 at hu
  linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (sigPolyVal s 4:ℝ))]

lemma MatchAt.low_cost (h : MatchAt s t u) (hs : Quartet s) (hd : 20 ≤ s.sum)
    (hk : 4000*k ≤ earlyCost s) (hj : j ≤ 2) :
    rayRate s u j ≤ (10/9)*((2:ℝ)^k)⁻¹ := by
  have hu := h.hu
  have hl : (2:ℝ)^earlyCost s * (sigPolyVal s (j+1):ℝ)^4000 ≤
      (sigPolyVal s 4:ℝ)^(800*(j+1+1)) := by
    exact_mod_cast hs.early_cost (j := j+1) (by omega) (by omega)
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  apply le_of_pow_le_pow_left₀ (by decide : (4000:ℕ)≠0) (by positivity)
  have hb : 0 < rayRate s u j := rayRate_pos s hu _
  calc
    _ ≤ (rayRate s u 3)^(800*(j+2)) := by
      rw [mul_pow,← pow_mul,mul_comm k 4000,rayRate,rayRate,mul_pow,mul_pow,← pow_mul,← pow_mul,
        ← mul_assoc,show (j+2)*4000=(3+2)*(800*(j+2)) by ring]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk)
          (pow_nonneg (Nat.cast_nonneg (sigPolyVal s (j+1))) 4000)).trans hl) (pow_nonneg hu.le _)
    _ ≤ _ := (pow_le_pow_left₀ (rayRate_pos _ hu _).le (h.quartet_upper hs hd) _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))

lemma MatchAt.high_cost (h : MatchAt s t u) (hs : Quartet s) (hd : 20 ≤ s.sum)
    (hk : 4000*k ≤ lateCost s) (hj : 3 ≤ j) :
    rayRate s u (j+1) ≤ rayRate s u j * ((10/9)*((2:ℝ)^k)⁻¹) := by
  have hu := h.hu
  rw [rayRate_step]
  apply mul_le_mul_of_nonneg_left _ (rayRate_pos _ hu _).le
  refine (mul_le_mul_of_nonneg_right (growth_antitone s (by decide : 0 < 4) (by omega : 4 ≤ j+1)) hu.le).trans ?_
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  have hg := growth_pos s 4
  apply le_of_pow_le_pow_left₀ (by decide : (4000:ℕ)≠0) (by positivity)
  calc
    _ ≤ (rayRate s u 3)^800 := by
      rw [mul_pow,← pow_mul,mul_comm k 4000,mul_pow,← mul_assoc,rayRate,mul_pow,← pow_mul]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk)
          (by positivity)).trans hs.late_cost) (by positivity)
    _ ≤ _ := (pow_le_pow_left₀ (rayRate_pos _ hu _).le (h.quartet_upper hs hd) _).trans
      (pow_le_pow_right₀ (by norm_num) (by decide))

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {s t : Multiset ℕ} {u : ℝ} {k : ℕ}

lemma local_geom {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1/256) :
    (1-(10/9)*r)⁻¹ ≤ 1+(6/5)*r := by
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

lemma MatchAt.local_error (h : MatchAt s t u) (hs : Quartet s) (hd : 20 ≤ s.sum)
    (hk : 8 ≤ k) (he : 4000*(k+3) ≤ earlyCost s) (hl : 4000*k ≤ lateCost s) :
    (1-u)⁻¹ ≤ rayRate s u 3 + (9/5)*((2:ℝ)^k)⁻¹ := by
  let r := ((2:ℝ)^k)⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  have hb : r ≤ 1/256 := by
    unfold r
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by exact (by norm_num : (256:ℝ) ≤ 2^8).trans (pow_le_pow_right₀ (by norm_num) hk))
  have hu := h.tail_ceiling (m := 3) (by positivity : 0 ≤ (10/9:ℝ)*r)
    (by linarith) (fun j hj => h.high_cost hs hd hl hj)
  norm_num [Finset.sum_range_succ] at hu
  have hg := mul_le_mul_of_nonneg_left (local_geom hr hb) (rayRate_pos s h.hu 3).le
  have hp := mul_le_mul_of_nonneg_right (h.quartet_upper hs hd) hr
  have hh (j : ℕ) (hj : j ≤ 2) : rayRate s u j ≤ (10/9)*r/8 := by
    apply (h.low_cost hs hd he hj).trans
    unfold r
    rw [pow_add,mul_inv_rev]
    norm_num
    linarith
  change _ ≤ _ + (9/5)*r
  linarith [hh 0 (by decide),hh 1 (by decide),hh 2 (by decide)]

lemma MatchAt.local_log (h : MatchAt s t u) (ht : Quartet t) (hd : 20 ≤ t.sum)
    (hk : 8 ≤ k) (he : 4000*(k+3) ≤ earlyCost t) (hl : 4000*k ≤ lateCost t) :
    Real.log (sigPolyVal s 4)-Real.log (sigPolyVal t 4) ≤ 2*((2:ℝ)^k)⁻¹ := by
  have hu := h.hu
  have hv := h.hv
  have ha := h.flip.local_error ht hd hk he hl
  have hb : ((2:ℝ)^k)⁻¹ ≤ 1/256 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((by norm_num : (256:ℝ) ≤ 2^8).trans (pow_le_pow_right₀ (by norm_num) hk))
  have hh : (9/10:ℝ) ≤ rayRate t u 3 := by
    have hh : 1 ≤ (1-u)⁻¹ := by rw [← one_div,le_div_iff₀ (by linarith)]; linarith
    linarith
  have h3 (w : Multiset ℕ) : Real.log (rayRate w u 3) =
      Real.log (sigPolyVal w 4) + Real.log (u^5) :=
    Real.log_mul (val_pos w 3).ne' (by positivity)
  rw [← add_sub_add_right_eq_sub _ _ (Real.log (u^5)),← h3,← h3,
    ← Real.log_div (rayRate_pos _ hu _).ne' (rayRate_pos _ hu _).ne']
  apply (Real.log_le_sub_one_of_pos (div_pos (rayRate_pos _ hu _) (rayRate_pos _ hu _))).trans
  rw [sub_le_iff_le_add,div_le_iff₀ (by linarith)]
  linarith [(h.rate_upper 3).1,mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ ((2:ℝ)^k)⁻¹)]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def orderA : LatticeRow := ⟨103169,239551,289632⟩
def orderB : LatticeRow := ⟨103958,241383,291847⟩
def orderC : LatticeRow := ⟨166093,385656,466282⟩
def orderFine : LatticeRow := ⟨1000000000000089,2321928094887569,2807354922057854⟩

def rowRadius (a : LatticeRow) (b c : ℕ) :=
  0 < b ∧ 0 < c ∧ okPower b 54 (2^100) 5 a.p a.q ∧ okPower c 54 (2^100) 7 a.r a.q

instance (a : LatticeRow) (b c : ℕ) : Decidable (rowRadius a b c) := by
  unfold rowRadius; infer_instance

lemma orderA_rad : rowRadius orderA 230 1900 := by decide +kernel
lemma orderB_rad : rowRadius orderB 100 30 := by decide +kernel
lemma orderC_rad : rowRadius orderC 29 84 := by decide +kernel
lemma orderFine_rad : rowRadius orderFine 1 1 := by decide +kernel

def negCount (i : ℤ) := (-i).toNat

def maxLoss (i j l : ℤ) : ℕ :=
  let X := negCount (i+j+3*l)
  let Y := negCount (i+4*j+4*l)
  let Z := negCount (-i-3*j-5*l)
  let W := negCount l
  min 32 ((62500+287*X+266*Y+153*Z+3*W)/4000)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {a : LatticeRow} {b c k : ℕ} {i j l : ℤ}

def errDot (b c : ℕ) := (3360:ℝ)/(8*b)+1680/(8*c)

lemma rowRadius.bound (h : rowRadius a b c) (hj : |j| ≤ 3360) (hl : |l| ≤ 1680) :
    |(intDot a i j l:ℝ)*Real.log 2-a.q*logForm i j l| ≤ errDot b c := by
  obtain ⟨hb,hc,h5,h7⟩ := h
  have hb' : (0:ℝ) < b := by positivity
  have hc' : (0:ℝ) < c := by positivity
  have h2 : |(j:ℝ)*(a.q*Real.log 5-a.p*Real.log 2)| ≤ 3360/(8*b) := by
    have hu : (b:ℝ)*|a.q*Real.log 5-a.p*Real.log 2| ≤ 1/8 := by
      simpa only [Nat.cast_ofNat] using h5.log hb (by positivity) (by decide)
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : |(j:ℝ)| ≤ 3360)
      (abs_nonneg _)).trans ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h3 : |(l:ℝ)*(a.q*Real.log 7-a.r*Real.log 2)| ≤ 1680/(8*c) := by
    have hu : (c:ℝ)*|a.q*Real.log 7-a.r*Real.log 2| ≤ 1/8 := by
      simpa only [Nat.cast_ofNat] using h7.log hc (by positivity) (by decide)
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hl : |(l:ℝ)| ≤ 1680)
      (abs_nonneg _)).trans ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  unfold errDot intDot logForm
  push_cast
  rw [abs_le] at h2 h3 ⊢
  constructor <;> linarith

lemma log2_half : 1/2 ≤ Real.log 2 := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [Real.log_inv] at hh
  linarith

lemma rowRadius.interval (h : rowRadius a b c) (hj : |j| ≤ 3360) (hl : |l| ≤ 1680)
    (h0 : 0 ≤ logForm i j l) (hk : logForm i j l ≤ 2*((2:ℝ)^k)⁻¹) :
    -(2*errDot b c) ≤ (intDot a i j l:ℝ) ∧
    (intDot a i j l:ℝ) ≤ 2*errDot b c + 4*a.q*((2:ℝ)^k)⁻¹ := by
  have h1 := h.bound (i := i) hj hl
  rw [abs_le] at h1
  have h2 := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) a.q)
  have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) a.q) h0
  have h4 := log2_half
  have h5 : 0 ≤ errDot b c := by unfold errDot; positivity
  have h6 : 0 ≤ 4*(a.q:ℝ)*((2:ℝ)^k)⁻¹ := by positivity
  rcases le_total (intDot a i j l:ℝ) 0 with hl|hl
  · constructor <;> nlinarith [mul_le_mul_of_nonpos_left h4 hl]
  · constructor <;> nlinarith [mul_le_mul_of_nonneg_left h4 hl]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {i j l : ℤ}

lemma dot_limits (hj : |j| ≤ 3360) (hl : |l| ≤ 1680)
    (h0 : 0 ≤ logForm i j l) (hk : logForm i j l ≤ 2*((2:ℝ)^15)⁻¹) :
    -4 ≤ intDot orderA i j l ∧ intDot orderA i j l ≤ 17 ∧
    -23 ≤ intDot orderB i j l ∧ intDot orderB i j l ≤ 36 ∧
    -34 ≤ intDot orderC i j l ∧ intDot orderC i j l ≤ 55 := by
  have ha := orderA_rad.interval hj hl h0 hk
  have hb := orderB_rad.interval hj hl h0 hk
  have hc := orderC_rad.interval hj hl h0 hk
  have ha' : (-4:ℝ) ≤ intDot orderA i j l ∧ (intDot orderA i j l:ℝ) ≤ 17 := by
    refine ⟨le_trans ?_ ha.1,ha.2.trans ?_⟩ <;> norm_num [errDot,orderA]
  have hb' : (-23:ℝ) ≤ intDot orderB i j l ∧ (intDot orderB i j l:ℝ) ≤ 36 := by
    refine ⟨le_trans ?_ hb.1,hb.2.trans ?_⟩ <;> norm_num [errDot,orderB]
  have hc' : (-34:ℝ) ≤ intDot orderC i j l ∧ (intDot orderC i j l:ℝ) ≤ 55 := by
    refine ⟨le_trans ?_ hc.1,hc.2.trans ?_⟩ <;> norm_num [errDot,orderC]
  exact_mod_cast And.intro ha'.1 (And.intro ha'.2 (And.intro hb'.1 (And.intro hb'.2 hc')))

lemma dot_fine (hj : |j| ≤ 3360) (hl : |l| ≤ 1680)
    (h0 : 0 ≤ logForm i j l) (hk : logForm i j l ≤ 2*((2:ℝ)^maxLoss i j l)⁻¹) :
    -1600 ≤ intDot orderFine i j l ∧
      (intDot orderFine i j l-1600)*2^maxLoss i j l ≤ 4*(orderFine.q:ℤ) := by
  have ha := orderFine_rad.interval hj hl h0 hk
  have hb : 2*errDot 1 1 ≤ 1600 := by norm_num [errDot]
  have hh : ((intDot orderFine i j l:ℝ)-1600)*2^maxLoss i j l ≤ 4*(orderFine.q:ℝ) := by
    rw [← le_div_iff₀ (by positivity),div_eq_mul_inv]
    linarith
  exact ⟨by exact_mod_cast le_trans (neg_le_neg hb) ha.1,by exact_mod_cast hh⟩

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {s t : Multiset ℕ} {u : ℝ}

lemma Quartet.cost_limits (h : Quartet t) : 60*t.sum ≤ earlyCost t ∧
    lateCost t = 25*t.sum + 287*t.count 1 + 266*t.count 2 + 153*t.count 3 + 3*t.count 4 := by
  rw [h.weight]
  unfold earlyCost lateCost
  omega

lemma Quartet.short_counts (h : Quartet s) : 2*cnt5 s ≤ s.sum ∧ 4*cnt7 s ≤ s.sum := by
  rw [h.weight]
  unfold cnt5 cnt7
  omega

def d2 (s t : Multiset ℕ) := (cnt2 s:ℤ)-cnt2 t
def d5 (s t : Multiset ℕ) := (cnt5 s:ℤ)-cnt5 t
def d7 (s t : Multiset ℕ) := (cnt7 s:ℤ)-cnt7 t

lemma Quartet.delta (hs : Quartet s) (ht : Quartet t) :
    logForm (d2 s t) (d5 s t) (d7 s t) =
    Real.log (sigPolyVal s 4)-Real.log (sigPolyVal t 4) := by
  rw [hs.log4,ht.log4]
  unfold logForm d2 d5 d7
  push_cast
  ring

lemma MatchAt.delta_ne (h : MatchAt s t u) (hs : Quartet s) (ht : Quartet t) :
    ¬(d2 s t=0 ∧ d5 s t=0 ∧ d7 s t=0) := by
  intro hz
  apply h.ne
  apply hs.injective ht h.hd
  rw [hs.values,ht.values]
  unfold d2 d5 d7 cnt2 cnt5 cnt7 at hz
  simp only [sub_eq_zero,Int.natCast_inj] at hz
  rw [hz.1,hz.2.1,hz.2.2]

lemma maxLoss_bounds (hs : Quartet s) (ht : Quartet t) (hd : s.sum=t.sum)
    (hl : 2500 ≤ t.sum) :
    let k := maxLoss (d2 s t) (d5 s t) (d7 s t)
    15 ≤ k ∧ 4000*(k+3) ≤ earlyCost t ∧ 4000*k ≤ lateCost t := by
  have hc := ht.cost_limits
  have hx : negCount (d2 s t+d5 s t+3*d7 s t) ≤ t.count 1 := by
    unfold negCount d2 d5 d7 cnt2 cnt5 cnt7
    have := hs.weight
    have := ht.weight
    omega
  have hy : negCount (d2 s t+4*d5 s t+4*d7 s t) ≤ t.count 2 := by
    unfold negCount d2 d5 d7 cnt2 cnt5 cnt7
    have := hs.weight
    have := ht.weight
    omega
  have hz : negCount (-d2 s t-3*d5 s t-5*d7 s t) ≤ t.count 3 := by
    unfold negCount d2 d5 d7 cnt2 cnt5 cnt7
    have := hs.weight
    have := ht.weight
    omega
  have hw : negCount (d7 s t) ≤ t.count 4 := by
    unfold negCount d7 cnt7; omega
  simp only [maxLoss]
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.cost_bound (h : MatchAt s t u) (hs : Quartet s) (ht : Quartet t)
    (h0 : 0 ≤ logForm (d2 s t) (d5 s t) (d7 s t)) : t.sum < 6720 := by
  by_contra! hlow
  have hm := h.flip.four_small ht hs
  have hcnt := ht.cost_limits
  have he := h.local_log ht (by omega) (by decide : 8≤41) (by omega) (by omega)
  rw [← hs.delta ht] at he
  have hlog : |logForm (d2 s t) (d5 s t) (d7 s t)| ≤ ((2:ℝ)^40)⁻¹ := by
    rw [abs_of_nonneg h0]
    exact he.trans (by norm_num)
  have hh := h.hd
  have ha := hs.short_counts
  have hb := ht.short_counts
  apply h.delta_ne hs ht
  apply approxRows14.force _ _ hlog
  · rw [abs_le]; unfold d5; omega
  · rw [abs_le]; unfold d7; omega

lemma MatchAt.in_box (h : MatchAt s t u) (hs : Quartet s) (ht : Quartet t)
    (h0 : 0 ≤ logForm (d2 s t) (d5 s t) (d7 s t)) (hl : 2500 ≤ s.sum) :
    |d5 s t| ≤ 3360 ∧ |d7 s t| ≤ 1680 ∧
    logForm (d2 s t) (d5 s t) (d7 s t) ≤ 2*((2:ℝ)^15)⁻¹ ∧
    logForm (d2 s t) (d5 s t) (d7 s t) ≤ 2*((2:ℝ)^maxLoss (d2 s t) (d5 s t) (d7 s t))⁻¹ := by
  have hm := h.cost_bound hs ht h0
  have hd := h.hd
  have ha := hs.short_counts
  have hb := ht.short_counts
  obtain ⟨hk,he,hu⟩ := maxLoss_bounds hs ht hd (by omega)
  have hg := h.local_log ht (by omega) (by omega : 8 ≤ maxLoss (d2 s t) (d5 s t) (d7 s t)) he hu
  rw [← hs.delta ht] at hg
  exact ⟨by rw [abs_le]; unfold d5; omega,by rw [abs_le]; unfold d7; omega,
    hg.trans (mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hk)) (by norm_num)),hg⟩

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def cellLoss (a b c : ℕ) : ℕ :=
  let X := 476*a + 229*b + 7755 - 439*c
  let Y := 254*b + 369*c - (850*a + 14988)
  let Z := 636*a + 75*c + 12179 - 751*b
  let W := 379*b - (171*a + 131*c + 3579)
  min 32 ((62500+287*X+266*Y+153*Z+3*W)/4000)

def cellTop (a c : ℕ) := 8203484813*a+1089801728*c
def cellBot (b : ℕ) := 263123214*b+63815364082

def cellPass (a b c : ℕ) :=
  decide ((a=4 ∧ b=23 ∧ c=34) ∨ cellTop a c + 1600 < cellBot b ∨
    4000000000000356 < (cellTop a c - (cellBot b+1600))*2^cellLoss a b c)

def cellRun (a : ℕ) := (List.range 60).all fun b => (List.range 90).all (cellPass a b)

lemma cell_loss_eq {a b c : ℕ} {i j l : ℤ}
    (ha : intDot orderA i j l = (a:ℤ)-4) (hb : intDot orderB i j l = (b:ℤ)-23)
    (hc : intDot orderC i j l = (c:ℤ)-34) :
    cellLoss a b c = maxLoss i j l := by
  norm_num [orderA,orderB,orderC,intDot] at ha hb hc
  have hx : 476*a + 229*b + 7755 - 439*c = negCount (i+j+3*l) := by unfold negCount; omega
  have hy : 254*b + 369*c - (850*a + 14988) = negCount (i+4*j+4*l) := by clear hx; unfold negCount; omega
  have hz : 636*a + 75*c + 12179 - 751*b = negCount (-i-3*j-5*l) := by clear hx hy; unfold negCount; omega
  have hw : 379*b - (171*a + 131*c + 3579) = negCount l := by clear hx hy hz; unfold negCount; omega
  simp only [cellLoss,maxLoss,hx,hy,hz,hw]

lemma cell_top_eq {a b c : ℕ} {i j l : ℤ}
    (ha : intDot orderA i j l = (a:ℤ)-4) (hb : intDot orderB i j l = (b:ℤ)-23)
    (hc : intDot orderC i j l = (c:ℤ)-34) :
    (cellTop a c:ℤ)-cellBot b = intDot orderFine i j l := by
  norm_num [orderA,orderB,orderC,intDot] at ha hb hc
  norm_num [cellTop,cellBot,intDot,orderFine]
  linear_combination -8203484813*ha + 263123214*hb - 1089801728*hc

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

set_option maxHeartbeats 800000 in
lemma cell0 : cellRun 0 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cell1 : cellRun 1 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cell2 : cellRun 2 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cell3 : cellRun 3 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cell4 : cellRun 4 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cell5 : cellRun 5 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cell6 : cellRun 6 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cell7 : cellRun 7 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cell8 : cellRun 8 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cell9 : cellRun 9 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cell10 : cellRun 10 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cell11 : cellRun 11 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cell12 : cellRun 12 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cell13 : cellRun 13 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cell14 : cellRun 14 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cell15 : cellRun 15 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cell16 : cellRun 16 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cell17 : cellRun 17 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cell18 : cellRun 18 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cell19 : cellRun 19 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cell20 : cellRun 20 = true := by decide +kernel

set_option maxHeartbeats 800000 in
lemma cell21 : cellRun 21 = true := by decide +kernel

lemma all_cells {a b c : ℕ} (ha : a < 22) (hb : b < 60) (hc : c < 90) :
    cellPass a b c = true := by
  have he : cellRun a = true := by
    interval_cases a
    · exact cell0
    · exact cell1
    · exact cell2
    · exact cell3
    · exact cell4
    · exact cell5
    · exact cell6
    · exact cell7
    · exact cell8
    · exact cell9
    · exact cell10
    · exact cell11
    · exact cell12
    · exact cell13
    · exact cell14
    · exact cell15
    · exact cell16
    · exact cell17
    · exact cell18
    · exact cell19
    · exact cell20
    · exact cell21
  unfold cellRun at he
  exact List.all_eq_true.mp (List.all_eq_true.mp he b (List.mem_range.mpr hb)) c
    (List.mem_range.mpr hc)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma log_no_cells {i j l : ℤ} (hj : |j| ≤ 3360) (hl : |l| ≤ 1680)
    (h0 : 0 ≤ logForm i j l) (hk : logForm i j l ≤ 2*((2:ℝ)^15)⁻¹)
    (hm : logForm i j l ≤ 2*((2:ℝ)^maxLoss i j l)⁻¹) : i=0 ∧ j=0 ∧ l=0 := by
  let a := (intDot orderA i j l + 4).toNat
  let b := (intDot orderB i j l + 23).toNat
  let c := (intDot orderC i j l + 34).toNat
  obtain ⟨ha,hA,hb,hB,hc,hC⟩ := dot_limits hj hl h0 hk
  have ha' : intDot orderA i j l = (a:ℤ)-4 := by unfold a; omega
  have hb' : intDot orderB i j l = (b:ℤ)-23 := by unfold b; omega
  have hc' : intDot orderC i j l = (c:ℤ)-34 := by unfold c; omega
  have ht := all_cells (a := a) (b := b) (c := c)
    (by unfold a; omega) (by unfold b; omega) (by unfold c; omega)
  have hh := cell_top_eq ha' hb' hc'
  obtain ⟨h1,h2⟩ := dot_fine hj hl h0 hm
  rw [cellPass,decide_eq_true_eq,cell_loss_eq ha' hb' hc'] at ht
  rcases ht with h|h|h
  · have hu : intDot orderA i j l = 0 := by omega
    have hv : intDot orderB i j l = 0 := by omega
    have hw : intDot orderC i j l = 0 := by omega
    norm_num [intDot,orderA,orderB,orderC] at hu hv hw
    exact ⟨by linear_combination -1374*hu+790*hv+359*hw,
      by linear_combination 385*hu+118*hv-313*hw,
      by linear_combination 171*hu-379*hv+131*hw⟩
  · omega
  · exfalso
    have hs : cellBot b + 1600 ≤ cellTop a c := by
      by_contra! hn
      rw [Nat.sub_eq_zero_of_le hn.le,zero_mul] at h
      omega
    have hq : ((cellTop a c - (cellBot b + 1600):ℕ):ℤ) = intDot orderFine i j l-1600 := by omega
    rw [← hq] at h2
    have hr : 4*(orderFine.q:ℤ) = 4000000000000356 := by decide
    rw [hr] at h2
    exact h.not_ge (by exact_mod_cast h2)

lemma MatchAt.four_tight {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u)
    (hs : Quartet s) (ht : Quartet t) : s.sum < 2500 := by
  by_contra! hl
  have hd := h.hd
  rcases le_total (Real.log (sigPolyVal t 4)) (Real.log (sigPolyVal s 4)) with he|he
  · have h0 : 0 ≤ logForm (d2 s t) (d5 s t) (d7 s t) := by rw [hs.delta ht]; linarith
    obtain ⟨a,b,c,d⟩ := h.in_box hs ht h0 hl
    exact h.delta_ne hs ht (log_no_cells a b h0 c d)
  · have h0 : 0 ≤ logForm (d2 t s) (d5 t s) (d7 t s) := by rw [ht.delta hs]; linarith
    obtain ⟨a,b,c,d⟩ := h.flip.in_box ht hs h0 (by omega)
    exact h.flip.delta_ne ht hs (log_no_cells a b h0 c d)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

variable {s t : Multiset ℕ} {a b M : ℕ} {u : ℝ}

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

def initialTr (x y z : ℕ) : ℕ :=
  2511886432 * 13195079^x * 15848932^y * 18205642^z / 10000000^(x+y+z)

def improveTr (f g : ℕ → ℕ) (L : ℕ) : ℕ :=
  (8*L+(score10 f L 0 + score10 g L 0)/L^11+5)/10

def autoTr (x y z : ℕ) : Bool :=
  let f := polN x (y+47) z
  let g := polN (x+37) y (z+19)
  let F := improveTr f g
  let L := F (F (F (initialTr x y z)))
  splits10 f g L || splits10 g f L

def trialTr (z : ℕ) : Bool :=
  (List.range ((128-9*z)/4)).all fun y =>
    (List.range (125-4*y-9*z)).all fun x => autoTr x y z

lemma trialTr_ok {x y z : ℕ} {u : ℝ}
    (h : MatchAt (twos 19 28 + tr x y z) (threes 19 28 + tr x y z) u)
    (hb : x+4*y+9*z < 125) (hv : trialTr z = true) : False := by
  unfold trialTr at hv
  have hc := List.all_eq_true.mp hv y (List.mem_range.mpr (by omega))
  have ha := List.all_eq_true.mp hc x (List.mem_range.mpr (by omega))
  unfold twos threes at h
  rw [add_comm _ (tr x y z),add_comm _ (tr x y z),tr_sum,tr_sum] at h
  norm_num at h
  unfold autoTr at ha
  dsimp only at ha
  rw [← polN_eq,← polN_eq,Bool.or_eq_true] at ha
  rcases ha with ha|ha
  · exact h.no_split10 (tr_parts _ _ _) ha
  · exact h.flip.no_split10 (tr_parts _ _ _) ha

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 6000 in
theorem trialTr0 : trialTr 0 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 6000 in
theorem trialTr1 : trialTr 1 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 6000 in
theorem trialTr2 : trialTr 2 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 6000 in
theorem trialTr3 : trialTr 3 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 6000 in
theorem trialTr4 : trialTr 4 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 6000 in
theorem trialTr5 : trialTr 5 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 6000 in
theorem trialTr6 : trialTr 6 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 6000 in
theorem trialTr7 : trialTr 7 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 6000 in
theorem trialTr8 : trialTr 8 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 6000 in
theorem trialTr9 : trialTr 9 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 6000 in
theorem trialTr10 : trialTr 10 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 6000 in
theorem trialTr11 : trialTr 11 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 6000 in
theorem trialTr12 : trialTr 12 = true := by decide +kernel

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 6000 in
theorem trialTr13 : trialTr 13 = true := by decide +kernel

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section
open Filter Topology

lemma MatchAt.no_trios {s t : Multiset ℕ} {u : ℝ}
    (h : MatchAt s t u) (hs : Trio s) (ht : Trio t) : False := by
  obtain ⟨w,n,b,hw,hn,hb,hc⟩ := h.trio_split hs ht
  obtain ⟨rfl,rfl,hi⟩ := hc.trio_remains hw hn hb
  unfold trioWeight at hi
  rw [hw.form] at hc
  have hz : w.count 3 ≤ 13 := by omega
  generalize w.count 3 = z at hi hc hz
  interval_cases z
  · exact trialTr_ok hc hi trialTr0
  · exact trialTr_ok hc hi trialTr1
  · exact trialTr_ok hc hi trialTr2
  · exact trialTr_ok hc hi trialTr3
  · exact trialTr_ok hc hi trialTr4
  · exact trialTr_ok hc hi trialTr5
  · exact trialTr_ok hc hi trialTr6
  · exact trialTr_ok hc hi trialTr7
  · exact trialTr_ok hc hi trialTr8
  · exact trialTr_ok hc hi trialTr9
  · exact trialTr_ok hc hi trialTr10
  · exact trialTr_ok hc hi trialTr11
  · exact trialTr_ok hc hi trialTr12
  · exact trialTr_ok hc hi trialTr13

lemma MatchAt.part_four {s t : Multiset ℕ} {u : ℝ} (h : MatchAt s t u) :
    (∃ i ∈ s, 4 ≤ i) ∨ ∃ i ∈ t, 4 ≤ i := by
  by_contra! hh
  exact h.no_trios (fun i hi => ⟨h.hs i hi,Nat.le_of_lt_succ (hh.1 i hi)⟩)
    (fun i hi => ⟨h.ht i hi,Nat.le_of_lt_succ (hh.2 i hi)⟩)

end
end Granvik

theorem OMA.solution : OMA.R_oeis_a275345_R1.H2 := by
  apply Granvik.reduce_to_large
  intro s t u h hs ht hlarge hred htotal
  have hw := h.large_weight
  have hfour := h.part_four
  have hq := fun (ha : Granvik.Quartet s) (hb : Granvik.Quartet t) => h.four_tight ha hb
  have hp := @Granvik.MatchAt.primitive_total
  have hver := h.vertical_total
  have hcost := h.loss_bound
  have hedge := h.edge_or_reduction
  have hcover := h.edge_cover
  have hd := fun a => @Granvik.MatchAt.deep_four a s t u h
  have he := fun b => @Granvik.MatchAt.deep_four b t s u h.flip
  obtain ⟨q, hm, hir, hunit, hlow, hupp, hleft, hright, hroot⟩ := h.proper_factor
