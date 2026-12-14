namespace A264946Proof
open MvPolynomial Finset
noncomputable section

def balancedExponent : (Fin 3 →₀ ℕ) →+ (Fin 2 → ℤ) where
  toFun d := ![(d 0:ℤ)-d 2, (d 1:ℤ)-d 2]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' d e := by ext i; fin_cases i <;> simp; all_goals ring

lemma degree_three (d : Fin 3 →₀ ℕ) : d.degree = d 0+d 1+d 2 := by
  change d.sum (fun _ m => m) = _
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_succ, add_assoc]

lemma balancedExponent_injOn (N : ℕ) :
    Set.InjOn balancedExponent {d | d.degree = N} := by
  intro d hd e he h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  change (d 0:ℤ)-d 2=(e 0:ℤ)-e 2 at h0
  change (d 1:ℤ)-d 2=(e 1:ℤ)-e 2 at h1
  have hd' : d 0+d 1+d 2 = N := by simpa [degree_three] using hd
  have he' : e 0+e 1+e 2 = N := by simpa [degree_three] using he
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

def laurentProjection (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin 3) K →+* AddMonoidAlgebra K (Fin 2 → ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom K balancedExponent

lemma laurentProjection_coeff {K : Type*} [CommSemiring K]
    (p : MvPolynomial (Fin 3) K) (N : ℕ) (hp : p.IsHomogeneous N)
    (d : Fin 3 →₀ ℕ) (hd : d.degree = N) :
    (laurentProjection K p).coeff (balancedExponent d) = coeff d p := by
  apply Finsupp.mapDomain_apply' {d | d.degree = N} (AddMonoidAlgebra.coeff p) _
    (balancedExponent_injOn N) hd
  intro e he
  by_contra h
  exact (MvPolynomial.mem_support_iff.mp he) (hp.coeff_eq_zero h)

lemma balancedExponent_diagonal (n : ℕ) : balancedExponent (diagonal n) = 0 := by
  ext i
  fin_cases i <;> simp [balancedExponent]

lemma laurentProjection_constant {K : Type*} [CommSemiring K]
    (p : MvPolynomial (Fin 3) K) (n : ℕ) (hp : p.IsHomogeneous (3*n)) :
    (laurentProjection K p).coeff 0 = coeff (diagonal n) p := by
  rw [← balancedExponent_diagonal n]
  apply laurentProjection_coeff p (3*n) hp
  simp [degree_three, show n+n+n=3*n by omega]

lemma content_degree {ι : Type*} [Fintype ι] (w : ι → Fin 3) :
    (content w).degree = Fintype.card ι := by
  simp [content, map_sum]

lemma rowPolynomial_homogeneous (n : ℕ) : (rowPolynomial n).IsHomogeneous n := by
  apply IsHomogeneous.sum
  intro w hw
  split_ifs
  · apply isHomogeneous_monomial
    simpa using content_degree w
  · exact (homogeneousSubmodule (Fin 3) ℕ n).zero_mem

lemma count_as_constant (n : ℕ) (hn : 2 ≤ n) :
    (laurentProjection ℕ (rowPolynomial n)^3).coeff 0 = 6*OMA.S_oeis_a264946.a n := by
  rw [← map_pow, laurentProjection_constant _ n (by simpa [mul_comm] using (rowPolynomial_homogeneous n).pow 3)]
  exact (count_as_coefficient hn).symm
end
end A264946Proof
