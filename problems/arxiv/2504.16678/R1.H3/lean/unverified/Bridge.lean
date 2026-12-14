import Scratch.Low1
import Scratch.Low2

open OMA.S_arxiv_2504_16678 OMA.R_arxiv_2504_16678_R1
noncomputable section
namespace Wannerer

def AllDimensions : Prop := ∀ (n : ℕ), 0 < n → ∀ (E : Lines n), spanningLines E →
    ∀ (k : ℕ), k ≤ n / 2 → ∀ (C₀ : Polytope n), coneRepresentative E C₀ →
    ∀ (C : Fin (n-2*k) → Polytope n), (∀ i, coneRepresentative E (C i)) →
    (∀ x : Combination n k, allowedCombination E x →
      vanishesAfter x (List.ofFn C) → vanishesAfter x []) ∧
    (∀ x : Combination n k, allowedCombination E x →
      vanishesAfter x (C₀ :: List.ofFn C) →
      0 ≤ hodgeValue x (List.ofFn C) ∧
        (hodgeValue x (List.ofFn C) = 0 ↔ vanishesAfter x []))

/-- The implication uses only the two established low-dimensional cases. -/
theorem h3_iff_all : H3 ↔ AllDimensions := by
  constructor
  · intro h n hn E hE
    by_cases hdim : 3 ≤ n
    · exact h n hdim E hE
    have hc := dim_le_card_of_spanningLines hE
    by_cases hmin : E.card = n
    · exact OMA.lowDim1 n hn (by omega) E hE hmin
    have hne : n ≠ 1 := by
      rintro rfl
      exact hmin (card_eq_one_of_spanningLines_dim_one hE)
    obtain rfl : n = 2 := by omega
    exact OMA.lowDim2 E hE (by omega)
  · intro h n hn
    exact h n (by omega)

variable {n k : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Vector-valued interpolation of a dilation polynomial. -/
lemma extract {d : ℕ} (hd : d ≤ n) (p : Fin (n+1) → A) :
    (∑ t : Fin (n+1), projectionWeight n d (t.val + 1) •
       ∑ j : Fin (n+1), (((t.val+1 : ℕ) : ℝ)^j.val) • p j) = p ⟨d, by omega⟩ := by
  classical
  have h (j : Fin (n+1)) :
      (∑ t : Fin (n+1), projectionWeight n d (t.val+1) *
        ((t.val+1 : ℕ) : ℝ)^j.val) = if d = j.val then 1 else 0 := by
    simpa only [Polynomial.eval_X_pow, Polynomial.coeff_X_pow] using
      OMA.H1_arxiv_2504_16678_R1.sum_projectionWeight_eval hd
        ((Polynomial.X : Polynomial ℝ)^j.val) (by rw [Polynomial.natDegree_X_pow]; omega)
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, h]
  rw [Finset.sum_eq_single (⟨d, by omega⟩ : Fin (n+1))]
  · simp
  · intro j _ hj
    have hne : d ≠ j.val := fun e => hj (Fin.ext e.symm)
    simp [hne]
  · simp

def Good (s : Set (Space n)) : Prop := ∃ P : Polytope n, P.val = s

lemma good_poly (P : Polytope n) : Good P.val := ⟨P,rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/914cb9192c3220063f33e4a0e52f381fafdd0c37/proofs/arxiv-2504.16678.R1.H2.lean (PlanarArea.reflection)
open scoped Pointwise in
lemma good_neg (P : Polytope n) : Good ((fun x : Space n => -x) '' P.val) := by
  obtain ⟨s, hs⟩ := P.property
  rw [Set.image_neg_eq_neg]
  refine ⟨⟨-P.val, (s.finite_toSet.neg).toFinset, ?_⟩, rfl⟩
  rw [Set.Finite.coe_toFinset, convexHull_neg, hs]

def dil (s : ℕ) (B : Set (Space n)) :=
  (fun x : Space n => (s : ℝ) • x) '' B

/-- Input identities for the ambient algebra. The Lefschetz and sign
assertions are absent from these assumptions. -/
structure Data (n : ℕ) (A : Type*) [CommRing A] [Algebra ℝ A] where
  cls : Set (Space n) → A
  part : Factor n → A
  χ : A →ₗ[ℝ] ℝ
  σ : A →ₐ[ℝ] A
  grade : ℕ → Submodule ℝ A
  one_mem : 1 ∈ grade 0
  mul_mem : ∀ {a b : A} {i j : ℕ}, a ∈ grade i → b ∈ grade j → a*b ∈ grade (i+j)
  generator_mem : ∀ P : Polytope n, part (n-1,P.val) ∈ grade 1
  truncate : ∀ r, n < r → grade r = ⊥
  spanning : ∀ (r : ℕ), r ≤ n →
    grade (n-r) ≤ Submodule.span ℝ (Set.range fun Q : Polytope n => part (r,Q.val))
  top : ∀ y ∈ grade n, χ y = 0 → y = 0
  duality : ∀ (r : ℕ), r ≤ n → ∀ y ∈ grade r, y ≠ 0 →
    ∃ z ∈ grade (n-r), y * z ≠ 0
  reflection : ∀ P : Polytope n,
    σ (part (n-1,P.val)) = -part (n-1,(fun x : Space n => -x) '' P.val)
  dilation : ∀ B, Good B → ∀ t : Fin (n+1),
    cls (dil (t.val+1) B) = ∑ j : Fin (n+1), (((t.val+1 : ℕ) : ℝ)^j.val) • part (j.val,B)
  euler : ∀ (m : ℕ), 0 < m → ∀ (B : Fin m → Set (Space n)), (∀ i, Good (B i)) →
    ∀ t : Fin m → Fin (n+1),
    relativeTranslationVolume (List.ofFn fun i => dil ((t i).val+1) (B i)) =
      χ (∏ i, cls (dil ((t i).val+1) (B i)))

namespace Data
variable (D : Data n A)

lemma separate (r : ℕ) (hr : r ≤ n) (y : A) (hy : y ∈ D.grade r)
    (h : ∀ Q : Polytope n, D.χ (y * D.part (r,Q.val)) = 0) : y = 0 := by
  by_contra hne
  obtain ⟨z,hz,hnz⟩ := D.duality r hr y hy hne
  have hm := D.mul_mem hy hz
  rw [Nat.add_sub_of_le hr] at hm
  apply hnz
  apply D.top _ hm
  have hs := D.spanning r hr hz
  clear hz hm hnz
  induction hs using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨Q,rfl⟩ := hv
    exact h Q
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add, map_add, ha, hb, zero_add]
  | smul c a _ ha => rw [Algebra.mul_smul_comm, map_smul, ha, smul_zero]

lemma recover (f : Factor n) (hd : f.1 ≤ n) (hg : Good f.2) :
    D.part f = ∑ t : Fin (n+1), projectionWeight n f.1 (t.val+1) •
      D.cls (dil (t.val+1) f.2) := by
  simp_rw [D.dilation f.2 hg]
  exact (extract hd (fun j => D.part (j.val,f.2))).symm

def Valid (fs : List (Factor n)) : Prop := ∀ f ∈ fs, f.1 ≤ n ∧ Good f.2

lemma scalar_eq (fs : List (Factor n)) (hne : fs ≠ []) (hv : Valid fs) :
    scalarProduct fs = D.χ (fs.map D.part).prod := by
  classical
  have h (i : Fin fs.length) := hv _ (List.get_mem fs i)
  have he : (fs.map D.part).prod = ∏ i : Fin fs.length, D.part (fs.get i) := by
    conv => lhs; rw [← List.ofFn_get fs, List.map_ofFn, List.prod_ofFn]
    rfl
  rw [he]
  simp_rw [fun i => D.recover (fs.get i) (h i).1 (h i).2]
  rw [Fintype.prod_sum, map_sum]
  unfold scalarProduct
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.prod_smul, map_smul, smul_eq_mul]
  exact congrArg (_ * ·) (D.euler fs.length (List.length_pos_iff.mpr hne)
    (fun i => (fs.get i).2) (fun i => (h i).2) t)

lemma valid_append {f g : List (Factor n)} (h : Valid f) (j : Valid g) : Valid (f ++ g) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (h t) (j t)

lemma valid_gen (ps : List (Polytope n)) : Valid (generatorFactors ps) := by
  intro t ht
  obtain ⟨P,_,rfl⟩ := List.mem_map.mp ht
  exact ⟨Nat.sub_le ..,good_poly P⟩

lemma valid_ref (ps : List (Polytope n)) : Valid (reflectedFactors ps) := by
  intro t ht
  obtain ⟨P,_,rfl⟩ := List.mem_map.mp ht
  exact ⟨Nat.sub_le ..,good_neg P⟩

def word (ps : List (Polytope n)) := ((generatorFactors ps).map D.part).prod

def element (x : Combination n k) :=
  (x.map fun a => a.1 • D.word (List.ofFn a.2)).sum

lemma word_append (ps qs : List (Polytope n)) :
    D.word (ps ++ qs) = D.word ps * D.word qs := by
  simp [word,generatorFactors]

lemma word_mem (ps : List (Polytope n)) : D.word ps ∈ D.grade ps.length := by
  induction ps with
  | nil => exact D.one_mem
  | cons P ps ih =>
    rw [List.length_cons, Nat.add_comm]
    exact D.mul_mem (D.generator_mem P) ih

lemma element_mem (x : Combination n k) : D.element x ∈ D.grade k := by
  induction x with
  | nil => exact Submodule.zero_mem _
  | cons a x ih =>
    have h := D.word_mem (List.ofFn a.2)
    rw [List.length_ofFn] at h
    exact Submodule.add_mem _ (Submodule.smul_mem _ a.1 h) ih

lemma scalar_test (ps : List (Polytope n)) (r : ℕ) (hr : r ≤ n) (Q : Polytope n) :
    scalarProduct (generatorFactors ps ++ [(r,Q.val)]) =
      D.χ (D.word ps * D.part (r,Q.val)) := by
  have h : Valid [(r,Q.val)] := by
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨hr, good_poly Q⟩
  rw [D.scalar_eq _ (by simp) (valid_append (valid_gen ps) h)]
  simp [word]

lemma test_sum (x : Combination n k) (tail : List (Polytope n))
    (r : ℕ) (hr : r ≤ n) (Q : Polytope n) :
    (x.map (fun a => a.1 * scalarProduct
      (generatorFactors (List.ofFn a.2 ++ tail) ++ [(r,Q.val)]))).sum =
      D.χ (D.element x * D.word tail * D.part (r,Q.val)) := by
  induction x with
  | nil => simp [element]
  | cons a x ih =>
    rw [List.map_cons, List.sum_cons, ih, D.scalar_test _ r hr, D.word_append]
    change _ = D.χ ((a.1 • D.word (List.ofFn a.2) + D.element x) * _ * _)
    rw [add_mul, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, map_add, map_smul]
    rfl

lemma vanish_iff (x : Combination n k) (tail : List (Polytope n)) :
    vanishesAfter x tail ↔ D.element x * D.word tail = 0 := by
  have hm := D.mul_mem (D.element_mem x) (D.word_mem tail)
  unfold vanishesAfter
  dsimp only
  split
  next hr =>
    simp_rw [D.test_sum x tail _ hr]
    exact ⟨D.separate _ hr _ hm, fun h Q => by rw [h,zero_mul,map_zero]⟩
  next hr =>
    rw [D.truncate _ (by omega), Submodule.mem_bot] at hm
    exact iff_of_true trivial hm

lemma vanish_nil (x : Combination n k) : vanishesAfter x [] ↔ D.element x = 0 := by
  rw [D.vanish_iff, show D.word [] = 1 from rfl, mul_one]

lemma reflect_word (ps : List (Polytope n)) :
    D.σ (D.word ps) = (-1 : ℝ)^ps.length • ((reflectedFactors ps).map D.part).prod := by
  induction ps with
  | nil => simp [word, generatorFactors, reflectedFactors]
  | cons P ps ih =>
    change D.σ (D.part (n-1,P.val) * D.word ps) = _
    rw [map_mul, D.reflection, ih]
    simp only [List.length_cons, pow_succ, mul_smul, neg_one_smul,
      reflectedFactors, List.map_cons, List.prod_cons, neg_mul,
      Algebra.mul_smul_comm, smul_neg]

lemma pair (a b : ℝ × (Fin k → Polytope n)) (tail : List (Polytope n))
    (h : 0 < k + tail.length) :
    (-1 : ℝ)^k * a.1 * b.1 * scalarProduct
      (reflectedFactors (List.ofFn a.2) ++ generatorFactors (List.ofFn b.2 ++ tail)) =
    D.χ (D.σ (a.1 • D.word (List.ofFn a.2)) *
      (b.1 • D.word (List.ofFn b.2)) * D.word tail) := by
  have hne : reflectedFactors (List.ofFn a.2) ++
      generatorFactors (List.ofFn b.2 ++ tail) ≠ [] := by
    apply List.ne_nil_of_length_pos
    simp only [reflectedFactors,generatorFactors,List.length_append,List.length_map,
      List.length_ofFn]
    omega
  rw [D.scalar_eq _ hne (valid_append (valid_ref _) (valid_gen _)), List.map_append,
    List.prod_append, map_smul, D.reflect_word, List.length_ofFn]
  change _ * D.χ (_ * D.word (_ ++ tail)) = _
  rw [D.word_append, ← mul_assoc (G := A)]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_smul, smul_eq_mul]
  ring

lemma hodge_eq (x : Combination n k) (tail : List (Polytope n))
    (h : 0 < k + tail.length) :
    hodgeValue x tail = D.χ (D.σ (D.element x) * D.element x * D.word tail) := by
  unfold hodgeValue
  simp_rw [fun a b => D.pair a b tail h]
  let v := fun a : ℝ × (Fin k → Polytope n) => a.1 • D.word (List.ofFn a.2)
  have row (u : A) : (x.map fun b => D.χ (u * v b * D.word tail)).sum =
      D.χ (u * D.element x * D.word tail) := by
    unfold element
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_right, map_list_sum, List.map_map]
    rfl
  change (x.map fun a => (x.map fun b => D.χ (D.σ (v a) * v b * D.word tail)).sum).sum = _
  simp_rw [show ∀ a, (x.map fun b =>
    D.χ (D.σ (v a) * v b * D.word tail)).sum =
        D.χ (D.σ (v a) * D.element x * D.word tail) from fun a => row (D.σ (v a))]
  have eq : D.σ (D.element x) = (x.map (fun a => D.σ (v a))).sum := by
    unfold element
    rw [map_list_sum, List.map_map]
    rfl
  rw [eq, ← List.sum_map_mul_right, ← List.sum_map_mul_right, map_list_sum, List.map_map]
  rfl

/-- The span of products of supported generators in degree k. -/
def piece (E : Lines n) (k : ℕ) : Submodule ℝ A :=
  Submodule.span ℝ {z | ∃ p : Fin k → Polytope n, (∀ i, supportedBy E (p i)) ∧
    D.word (List.ofFn p) = z}

lemma represent {E : Lines n} {y : A} (hy : y ∈ D.piece E k) :
    ∃ x : Combination n k, allowedCombination E x ∧ D.element x = y := by
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨p,hp,rfl⟩ := h
    refine ⟨[(1,p)], ?_, by simp [element]⟩
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact hp
  | zero => exact ⟨[], by simp [allowedCombination], rfl⟩
  | add y z _ _ ih jh =>
    obtain ⟨x,hx,rfl⟩ := ih
    obtain ⟨w,hw,rfl⟩ := jh
    refine ⟨x ++ w, ?_, by simp [element]⟩
    intro a ha
    exact (List.mem_append.mp ha).elim (hx a) (hw a)
  | smul c y hym ih =>
    obtain ⟨x,hx,rfl⟩ := ih
    refine ⟨x.map (fun a => (c*a.1,a.2)), ?_, ?_⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact hx b hb
    · clear hx hym
      induction x with
      | nil => simp [element]
      | cons a x ih =>
        simp only [element, List.map_cons, List.sum_cons, smul_add, mul_smul] at ih ⊢
        rw [ih]

/-- The algebraic content of Conjecture 1.8, conditional on H3 and
the ambient identities listed in Data. -/
theorem conjecture_of_h3 (h : H3) (hn : 0 < n)
    (E : Lines n) (hE : spanningLines E) (k : ℕ) (hk : k ≤ n / 2)
    (C₀ : Polytope n) (h₀ : coneRepresentative E C₀)
    (C : Fin (n - 2*k) → Polytope n) (hC : ∀ i, coneRepresentative E (C i)) :
    Set.InjOn (fun x => x * D.word (List.ofFn C)) (D.piece E k : Set A) ∧
    (∀ x ∈ D.piece E k, x * D.part (n-1,C₀.val) * D.word (List.ofFn C) = 0 →
      0 ≤ D.χ (D.σ x * x * D.word (List.ofFn C)) ∧
        (D.χ (D.σ x * x * D.word (List.ofFn C)) = 0 ↔ x = 0)) := by
  obtain ⟨hl,hr⟩ := h3_iff_all.mp h n hn E hE k hk C₀ h₀ C hC
  constructor
  · intro u hu v hv he
    obtain ⟨x,hx,hxu⟩ := D.represent ((D.piece E k).sub_mem hu hv)
    have hmul : vanishesAfter x (List.ofFn C) := by
      rw [D.vanish_iff, hxu, sub_mul, sub_eq_zero]
      exact he
    have hz := (D.vanish_nil x).mp (hl x hx hmul)
    exact sub_eq_zero.mp (hxu.symm.trans hz)
  · intro u hu he
    obtain ⟨x,hx,rfl⟩ := D.represent hu
    have hp : vanishesAfter x (C₀ :: List.ofFn C) := by
      rw [D.vanish_iff]
      change D.element x * (D.part (n-1,C₀.val) * D.word (List.ofFn C)) = 0
      rwa [← mul_assoc]
    have hpos : 0 < k + (List.ofFn C).length := by
      rw [List.length_ofFn]
      omega
    have H := hr x hx hp
    rwa [D.hodge_eq x _ hpos, D.vanish_nil] at H

end Data
end Wannerer
end

#print axioms Wannerer.h3_iff_all
#print axioms Wannerer.Data.conjecture_of_h3
