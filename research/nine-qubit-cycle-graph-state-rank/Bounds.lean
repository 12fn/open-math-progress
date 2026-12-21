import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.RankNullity

open Matrix Module LinearMap

namespace Nine
variable {K : Type} [Field K] {r n m k : ℕ}
theorem dim_image {V W : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (S : Submodule K V) :
    finrank K (S.map f) + finrank K ↥(S ⊓ ker f) = finrank K S := by
  have h := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_subtype] at h
  exact h

/-- R restricts to the deleted coordinates and S inserts the remaining ones. -/
theorem deletion (U : Matrix (Fin n) (Fin r) K) (R : Matrix (Fin k) (Fin r) K)
    (S : Matrix (Fin r) (Fin m) K)
    (exactness : range S.mulVecLin = ker R.mulVecLin) (hr : R.rank = k) :
    (U*S).rank + k = U.rank + finrank K ((ker U.mulVecLin).map R.mulVecLin) := by
  have a := dim_image U.mulVecLin (range S.mulVecLin)
  rw [← range_comp, ← mulVecLin_mul, exactness, inf_comm] at a
  have b := dim_image R.mulVecLin (ker U.mulVecLin)
  have c := R.mulVecLin.finrank_range_add_finrank_ker
  have d := U.mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank at *
  omega

theorem sylvester (A : Matrix (Fin n) (Fin m) K) (B : Matrix (Fin m) (Fin k) K) :
    A.rank + B.rank ≤ (A*B).rank + m := by
  have a := dim_image A.mulVecLin (range B.mulVecLin)
  rw [← range_comp, ← mulVecLin_mul] at a
  have b := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at b
  have t := Submodule.finrank_mono
    (inf_le_right : range B.mulVecLin ⊓ ker A.mulVecLin ≤ ker A.mulVecLin)
  unfold Matrix.rank
  omega

/-- The two losses of (1), given full side ranks, the exact deletion map
and the half-rank condition on the surviving weighted product. -/
theorem slice (U V : Matrix (Fin 16) (Fin r) K) (R : Matrix (Fin k) (Fin r) K)
    (S : Matrix (Fin r) (Fin m) K) (B : Matrix (Fin m) (Fin m) K)
    (exactness : range S.mulVecLin = ker R.mulVecLin) (hr : R.rank = k)
    (hu : U.rank = 16) (hv : V.rank = 16) (hm : m+k = r)
    (hb : IsUnit B.det) (hs : (U*S*(B*(V*S)ᵀ)).rank ≤ 8) :
    24 + finrank K ((ker U.mulVecLin).map R.mulVecLin) +
      finrank K ((ker V.mulVecLin).map R.mulVecLin) ≤ r+k := by
  have a := deletion U R S exactness hr
  have b := deletion V R S exactness hr
  have t := sylvester (U*S) (B*(V*S)ᵀ)
  rw [rank_mul_eq_right_of_isUnit_det _ _ hb, rank_transpose] at t
  omega

/-- Multiplication on the left by a Pauli and on the right by a diagonal
of signs does not change the rank. Both operators square to the identity. -/
theorem interchange (C W : Matrix (Fin n) (Fin k) K)
    (P : Matrix (Fin n) (Fin n) K) (S : Matrix (Fin k) (Fin k) K)
    (p2 : P*P = 1) (s2 : S*S = 1) (h : C = P * W * S) : C.rank = W.rank := by
  have g : W = P * C * S := by
    rw [h, ← Matrix.mul_assoc P, ← Matrix.mul_assoc P P, p2, Matrix.one_mul,
      Matrix.mul_assoc, s2, Matrix.mul_one]
  apply le_antisymm
  · rw [h]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · rw [g]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

#print axioms deletion
#print axioms sylvester
#print axioms slice
#print axioms interchange

/-- A scaled transpose of the full flattening provides a right inverse. -/
theorem relations (U : Matrix (Fin n) (Fin r) K) (L : Matrix (Fin m) (Fin r) K)
    (B : Matrix (Fin m) (Fin n) K) (full : U * Lᵀ * B = 1) :
    U * (1 - Lᵀ * B * U) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, full, Matrix.one_mul, sub_self]

/-- The rank of the indicated principal block cannot exceed the dimension
of the coordinate restriction of the kernel. R selects the coordinates. -/
theorem compress (U : Matrix (Fin n) (Fin r) K) (P : Matrix (Fin r) (Fin r) K)
    (R : Matrix (Fin k) (Fin r) K) (h : U * P = 0) :
    (R * P * Rᵀ).rank ≤ finrank K ((ker U.mulVecLin).map R.mulVecLin) := by
  apply le_trans (rank_mul_le_left _ _)
  unfold Matrix.rank
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  refine ⟨P *ᵥ x, ?_, ?_⟩
  · change P *ᵥ x ∈ ker U.mulVecLin
    rw [mem_ker, mulVecLin_apply, mulVec_mulVec, h, zero_mulVec]
  · rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec]

theorem complement (H : Matrix (Fin k) (Fin k) K) :
    k ≤ H.rank + (1-H).rank := by
  have t : ker H.mulVecLin ≤ range (1-H).mulVecLin := by
    intro x hx
    rw [mem_ker, mulVecLin_apply] at hx
    exact ⟨x, by rw [mulVecLin_apply, sub_mulVec, one_mulVec, hx, sub_zero]⟩
  have h := H.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at h
  exact h.ge.trans (Nat.add_le_add_left (Submodule.finrank_mono t) H.rank)

/-- A factorization through the two correct projections. -/
theorem correct (A B : Matrix (Fin n) (Fin k) K) (T : Matrix (Fin n) (Fin n) K)
    (H : Matrix (Fin k) (Fin k) K) (h : H = Aᵀ * T * B) :
    k ≤ min A.rank B.rank + (1-H).rank := by
  have hA : H.rank ≤ A.rank := by
    rw [h, Matrix.mul_assoc]
    exact (rank_mul_le_left _ _).trans_eq (rank_transpose A)
  have hB : H.rank ≤ B.rank := by rw [h]; exact rank_mul_le_right _ _
  exact (complement H).trans (Nat.add_le_add_right (le_min hA hB) _)

/-- In the rank one case a left null vector detects the support of the
diagonal wherever the generating column is nonzero. -/
theorem detect (H : Matrix (Fin k) (Fin k) K) (x y z : Fin k → K)
    (fac : 1-H = vecMulVec x y) (nul : z ᵥ* H = 0) (nz : z ≠ 0)
    (supp : ∀ i, z i ≠ 0 → x i ≠ 0) (i : Fin k) :
    (1-H) i i ≠ 0 ↔ z i ≠ 0 := by
  have h : (z ⬝ᵥ x) • y = z := by
    rw [← vecMul_vecMulVec, ← fac, vecMul_sub, vecMul_one, nul, sub_zero]
  have s : z ⬝ᵥ x ≠ 0 := by
    intro hh
    rw [hh, zero_smul] at h
    exact nz h.symm
  have hi := congrFun h i
  rw [Pi.smul_apply, smul_eq_mul] at hi
  rw [fac, vecMulVec_apply]
  constructor
  · intro hxy
    rw [← hi]
    exact mul_ne_zero s (right_ne_zero_of_mul hxy)
  · intro hzi
    exact mul_ne_zero (supp i hzi) (right_ne_zero_of_mul (hi ▸ hzi))

theorem swap (x y : Fin k → K) (zero : ∀ i, vecMulVec x y i i = 0) (i j : Fin k) :
    vecMulVec x y i j = 0 ∨ vecMulVec x y j i = 0 := by
  simp only [vecMulVec_apply, mul_eq_zero] at *
  rcases zero i with hi | hi
  · exact .inl (.inl hi)
  · exact .inr (.inr hi)

/-- Deleting all but a subset costs at most the size of its complement.
Here hsub encodes that estimate for the matched columns. -/
theorem misses (a b d t k q m c : ℕ)
    (budget : a+b+q ≤ k) (wrong : d ≤ b) (loss : t ≤ a)
    (correctRank : k ≤ c+t) (hsub : c+m ≤ d+k) :
    m+q ≤ k := by omega

/-- Three incompatible positions in a four-term group, each with at least
two misses. The singleton-support case allows at most four misses. -/
theorem four (a b c w : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (cases : a+b+c ≤ 4 ∨ (a ≤ w ∧ w ≤ 2)) : w = 2 := by omega

/-- If the two nonzero diagonal sets are the same, there is a common
correct term whenever one side has fewer than k wrong terms. -/
theorem common (B P Q : Fin k → Prop) (hP : ∀ i, P i ↔ B i)
    (hQ : ∀ i, Q i ↔ B i) (one : ∃ i, ¬ P i)
    (conflict : ∀ i, ¬ P i → ¬ Q i → False) : False := by
  obtain ⟨i, hi⟩ := one
  exact conflict i hi (fun h => hi ((hP i).mpr ((hQ i).mp h)))

structure Profile where
  x : Fin 9 → Bool → ℕ
  y : Fin 9 → Bool → ℕ
  z : Fin 9 → Bool → ℕ
  X : Fin 9 → Fin 22 → Prop
  Y : Fin 9 → Fin 22 → Bool → Prop
  budget : ∀ i, x i false+x i true+z i false+z i true+y i false+y i true ≤ 22
  hx : ∀ i s, 5 ≤ x i s
  hz : ∀ i s, 4 ≤ z i s
  hy : ∀ i s, 2 ≤ y i s
  existsY : ∀ i s, ∃ j, Y i j s
  propagate : ∀ i j s, Y i j s → y i s = 2 → (∃ t, Y (i+1) j t) ∧ X (i+2) j
  separate : ∀ i j s, X i j → ¬ Y i j s

theorem exclude22 (P : Profile) : False := by
  have small : ∀ i s, P.y i s = 2 := by
    intro i s
    have := P.budget i
    have := P.hx i true
    have := P.hx i false
    have := P.hy i true
    have := P.hy i false
    have := P.hz i true
    have := P.hz i false
    cases s <;> omega
  obtain ⟨j,hj⟩ := P.existsY 0 false
  obtain ⟨⟨s,hs⟩,hX⟩ := P.propagate 0 j false hj (small 0 false)
  obtain ⟨t,ht⟩ := (P.propagate 1 j s hs (small 1 s)).1
  exact P.separate 2 j t hX ht

#print axioms relations
#print axioms compress
#print axioms complement
#print axioms correct
#print axioms detect
#print axioms swap
#print axioms misses
#print axioms four
#print axioms common
#print axioms exclude22
end Nine

namespace Nine

/-- Extract the small Y group when the other two axes require at least 20 slots. -/
theorem yroom (x z y₀ y₁ : ℕ) (hx : 10 ≤ x) (hz : 10 ≤ z)
    (a : 1 ≤ y₀) (b : 1 ≤ y₁) (budget : x+z+y₀+y₁ ≤ 23) :
    (y₀=1 ∨ y₁=1) ∧ y₀≤2 ∧ y₁≤2 := by omega

/-- The two terms forced by singletons to the left and right of a site
prevent that site from being large. The argument accounts for the possibility
that the two terms have the same middle Y sign. -/
theorem large (Y : Fin 23 → Bool → Prop) (L R : Fin 23 → Prop)
    (n : Bool → ℕ) (small : n false=1 ∨ n true=1)
    (two : ∀ s, n s ≤ 2)
    (both : ∀ i s, Y i s → n s = 1 → L i ∧ R i)
    (one : ∀ s, n s ≤ 2 → (∀ i, Y i s → L i) ∨ (∀ i, Y i s → R i))
    (fromLeft : ∃ i s, Y i s ∧ ¬ R i)
    (fromRight : ∃ i s, Y i s ∧ ¬ L i) : False := by
  obtain ⟨i,s,h,miss⟩ := fromLeft
  obtain ⟨j,t,g,fail⟩ := fromRight
  have a : n s ≠ 1 := fun e => miss (both i s h e).2
  have b : n t ≠ 1 := fun e => fail (both j t g e).1
  have same : s = t := by cases s <;> cases t <;> simp_all
  subst t
  rcases one s (two s) with l | r
  · exact fail (l j g)
  · exact miss (r i h)

#print axioms yroom
#print axioms large
end Nine

namespace Nine
variable {K : Type} [Field K] {n k : ℕ}

/-- Idempotence in §14, also on any restriction containing the
support of the diagonal. The trace is computed after restricting. -/
theorem project (D : Matrix (Fin k) (Fin k) K) (v w : Fin k → K)
    (fac : D = vecMulVec v w) (tr : D.trace = 1) : (1-D)*(1-D) = 1-D := by
  subst D
  rw [trace_vecMulVec, dotProduct_comm] at tr
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      vecMulVec_mul_vecMulVec, tr, one_smul, sub_self, sub_zero]

/-- Row space against right kernel, with ordinary bilinear pairing. -/
theorem annihilate (W : Matrix (Fin n) (Fin k) K) (v z : Fin k → K)
    (row : ∃ a, a ᵥ* W = v) (hz : W *ᵥ z = 0) : z ⬝ᵥ v = 0 := by
  obtain ⟨a,rfl⟩ := row
  rw [dotProduct_comm, ← dotProduct_mulVec, hz, dotProduct_zero]

/-- The full columns are independent when the column line of D comes
from the wrong projections (§12). hz is induced by the correct part. -/
theorem tight (H : Matrix (Fin k) (Fin k) K) (v w z : Fin k → K)
    (W : Matrix (Fin n) (Fin k) K)
    (fac : 1-H = vecMulVec v w) (row : ∃ a, a ᵥ* W = v)
    (hz : z ᵥ* H = 0) (hw : W *ᵥ z = 0) : z = 0 := by
  have t := vecMul_vecMulVec z v w
  rw [← fac, vecMul_sub, vecMul_one, hz, sub_zero, annihilate W v z row hw,
      zero_smul] at t
  exact t

/-- A relation on the correct part, transported to the wrong part by
the matched signs, forces the weighted balance in §12. -/
theorem balance (H : Matrix (Fin k) (Fin k) K) (v w z s : Fin k → K)
    (W : Matrix (Fin n) (Fin k) K)
    (fac : 1-H = vecMulVec v w) (row : ∃ a, a ᵥ* W = v)
    (hz : z ᵥ* H = 0) (hn : z ≠ 0)
    (hw : W *ᵥ (fun i => z i * s i) = 0) :
    ∑ i, s i * (1-H) i i = 0 := by
  have t := vecMul_vecMulVec z v w
  rw [← fac, vecMul_sub, vecMul_one, hz, sub_zero] at t
  have nz : z ⬝ᵥ v ≠ 0 := by
    intro h
    rw [h, zero_smul] at t
    exact hn t
  apply (mul_eq_zero.mp (show (z ⬝ᵥ v) * (∑ i, s i * (1-H) i i) = 0 from ?_)).resolve_left nz
  rw [Finset.mul_sum, ← annihilate W v _ row hw]
  unfold dotProduct
  refine Finset.sum_congr rfl ?_
  intro i _
  have h := congrFun t i
  rw [Pi.smul_apply, smul_eq_mul] at h
  change (z ⬝ᵥ v) * (s i * (1-H) i i) = z i * s i * v i
  rw [fac, vecMulVec_apply, h]
  ac_rfl

/-- An idempotent 3 by 3 overlap matrix of rank two is incompatible
with the equal diagonal blocks of the product in reverse order (§14). -/
theorem three (A : Matrix (Fin 4) (Fin 3) K) (B : Matrix (Fin 3) (Fin 4) K)
    (S : Matrix (Fin 4) (Fin 4) K) (ha : A.rank = 3) (hb : B.rank = 3)
    (hr : (B*A).rank = 2) (hi : (B*A)*(B*A) = B*A) (hs : S*S = 1)
    (flip : 1 - A*B = S*(A*B)*S) : False := by
  have h := interchange _ _ S S hs hs flip
  have x := sylvester A B
  have y := sylvester A (B*A)
  have z := sylvester (A*(B*A)) B
  have e : (1-A*B)*(A*(B*A)*B) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc (A*B),
      Matrix.mul_assoc A B (A*(B*A)), ← Matrix.mul_assoc B A (B*A), hi, sub_self]
  have u := sylvester (1-A*B) (A*(B*A)*B)
  rw [e, Matrix.rank_zero] at u
  omega

/-- A rank-one matrix with zero diagonal entry at k cannot have
both a nonzero row and a nonzero column there (§15). -/
theorem corner (H : Matrix (Fin k) (Fin k) K) (v w : Fin k → K)
    (fac : 1-H = vecMulVec v w) (a i j : Fin k) (hi : i ≠ a) (hj : j ≠ a)
    (zero : (1-H) a a = 0) (col : H i a ≠ 0) (row : H a j ≠ 0) : False := by
  have c : (1-H) i a ≠ 0 := by simp [hi, col]
  have r : (1-H) a j ≠ 0 := by simp [Ne.symm hj, row]
  rw [fac, vecMulVec_apply] at c r zero
  exact mul_ne_zero (left_ne_zero_of_mul r) (right_ne_zero_of_mul c) zero

#print axioms project
#print axioms annihilate
#print axioms tight
#print axioms balance
#print axioms three
#print axioms corner
end Nine

namespace Nine
variable {K : Type} [Field K] {m n : ℕ}

theorem zero_rank (A : Matrix (Fin m) (Fin n) K) (h : A.rank = 0) : A = 0 := by
  rw [Matrix.rank, Submodule.finrank_eq_zero, range_eq_bot] at h
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVecLin_apply, h, LinearMap.zero_apply, zero_mulVec]

/-- Rank of a principal H whose complementary rank-one block has trace one. -/
theorem project_rank (D : Matrix (Fin n) (Fin n) K) (v w : Fin n → K)
    (fac : D = vecMulVec v w) (tr : D.trace = 1) : (1-D).rank + 1 = n := by
  have e := project D v w fac tr
  have r : D.rank = 1 := by
    have nz : D.rank ≠ 0 := by
      intro z
      rw [zero_rank D z, trace_zero] at tr
      exact zero_ne_one tr
    have a := rank_vecMulVec_le v w
    rw [← fac] at a
    omega
  have left := complement D
  have right := sylvester D (1-D)
  rw [Matrix.sub_mul, Matrix.one_mul] at e
  have f : D * (1-D) = 0 := sub_eq_self.mp e
  rw [f, Matrix.rank_zero] at right
  omega

/-- If H = B J C is an idempotent of rank two, CB is the inverse of J,
and C annihilates any right null vector of H. Here A stands for BJ. -/
theorem frame (A : Matrix (Fin 3) (Fin 2) K) (C : Matrix (Fin 2) (Fin 3) K)
    (z : Fin 3 → K) (h : A*C*(A*C) = A*C) (r : (A*C).rank = 2)
    (hz : (A*C) *ᵥ z = 0) : C*A = 1 ∧ C *ᵥ z = 0 := by
  have u := rank_mul_le_left A C
  have v := rank_mul_le_right A C
  have f := sylvester A (C*A-1)
  have g := sylvester (A*(C*A-1)) C
  have t : A*(C*A-1)*C = 0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Matrix.mul_assoc A C,
        Matrix.mul_assoc (A*C), h, sub_self]
  rw [t, Matrix.rank_zero] at g
  have id : C*A = 1 := sub_eq_zero.mp (zero_rank _ (by omega))
  refine ⟨id, ?_⟩
  have hv := congrArg (fun x => C *ᵥ x) hz
  change C *ᵥ ((A*C) *ᵥ z) = C *ᵥ 0 at hv
  rw [mulVec_mulVec, ← Matrix.mul_assoc, id, Matrix.one_mul, mulVec_zero] at hv
  exact hv

/-- For the two equal diagonal blocks in §14, a change of sign
on the second block takes N to its complement. -/
theorem blocks (A : Matrix (Fin 4) (Fin 3) K) (B : Matrix (Fin 3) (Fin 4) K)
    (b : Fin 4 → Bool) (ha : A.rank = 3) (hb : B.rank = 3)
    (hr : (B*A).rank = 2) (hi : (B*A)*(B*A) = B*A)
    (half : ∀ i j, b i = b j → (A*B) i j + (A*B) i j =
      (1 : Matrix (Fin 4) (Fin 4) K) i j) : False := by
  let d : Fin 4 → K := fun i => if b i then -1 else 1
  apply three A B (diagonal d) ha hb hr hi
  · rw [diagonal_mul_diagonal]
    have e : (fun i => d i * d i) = fun _ => (1 : K) := by
      funext i
      cases t : b i <;> simp [d, t]
    rw [e, diagonal_one]
  · ext i j
    rw [Matrix.sub_apply, mul_diagonal, diagonal_mul]
    by_cases h : b i = b j
    · rw [← half i j h]
      cases t : b j <;> simp [d, h, t]
    · have ne : i ≠ j := fun e => h (congrArg b e)
      rw [Matrix.one_apply_ne ne]
      cases p : b i <;> cases q : b j <;> simp_all [d]

#print axioms project_rank
#print axioms frame
#print axioms blocks
end Nine
