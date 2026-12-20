import Mathlib

/- A grid support bound. We use the degree of each row coefficient
   to bound the number of roots in occupied rows. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
namespace Nine
variable {K : Type} [Field K] [Fintype K]
variable {V : Type} [AddCommGroup V] [Module K V]
abbrev Forms (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  Fin 29 → V →ₗ[K] K
def powerSum (g : Forms K V) (x : V) := ∑ j, (g j x)^8
def flag (a : K) : ℕ := if a = 0 then 0 else 1
lemma flag_le (a : K) : flag a ≤ 1 := by unfold flag; split <;> simp
@[simp] lemma flag_zero : flag (0 : K) = 0 := by simp [flag]
lemma flag_one {a : K} (h : a ≠ 0) : flag a = 1 := if_neg h
lemma flag_eq {a : K} : flag a = 0 ↔ a = 0 := by simp [flag]

variable (q : Fintype.card K = 9)
include q
lemma eight (a : K) : a^8 = if a = 0 then 0 else 1 := by
  split
  · subst a; simp
  · simpa [q] using FiniteField.pow_card_sub_one_eq_one a (by assumption)

omit q in
lemma row_poly (g : Forms K V) (a b c : V) :
    ∃ p : K → K[X], (∀ y, (p y).natDegree ≤ 8) ∧
      (∀ y x, eval x (p y) = powerSum g (a + y • b + x • c)) ∧
      ∀ j, ∃ r : K[X], r.natDegree ≤ 8-j ∧ ∀ y, r.eval y = (p y).coeff j := by
  let r (k : Fin 29) (j : ℕ) := C ((g k c)^j * (8 : ℕ).choose j) *
    (C (g k a) + X * C (g k b))^(8-j)
  let R (j : ℕ) := ∑ k, r k j
  let p (y : K) := ∑ j ∈ range 9, C ((R j).eval y) * X^j
  refine ⟨p, ?_, ?_, ?_⟩
  · intro y
    apply natDegree_sum_le_of_forall_le
    intro j hj
    apply (natDegree_C_mul_le _ _).trans
    simpa using (show j ≤ 8 from Nat.le_of_lt_succ (mem_range.mp hj))
  · intro y x
    simp only [p,R,r,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_add,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro k _
    simp only [map_add,map_smul,smul_eq_mul]
    rw [add_comm (_ + _ : K), add_pow]
    apply sum_congr rfl
    intro j _
    rw [mul_pow]
    ring
  intro j
  by_cases hj : j < 9
  · refine ⟨R j, ?_, ?_⟩
    · apply natDegree_sum_le_of_forall_le
      intro k _
      apply (natDegree_C_mul_le _ _).trans
      apply natDegree_pow_le.trans
      refine (Nat.mul_le_mul_left _ (show _ ≤ 1 from ?_)).trans (by simp)
      apply natDegree_add_le_of_degree_le (by simp)
      exact (natDegree_mul_le).trans (by simp)
    · intro y
      simp [p,hj]
  · exact ⟨0,by simp,fun y => by
        simp [p,hj]⟩

omit q in
lemma zeros_plus (f : K → K) :
    (univ.filter fun x => f x = 0).card + ∑ x, flag (f x) = Fintype.card K := by
  rw [← Finset.sum_boole (R := ℕ) (fun x => f x = 0) univ |>.trans (Nat.cast_id _),
      ← sum_add_distrib]
  have e (x : K) : (if f x = 0 then 1 else 0) + flag (f x) = 1 := by
    simp [flag]; split <;> decide
  simp_rw [e]
  simp

lemma grid (g : Forms K V) (a b c : V)
    (low : (∑ y : K, ∑ x : K, flag (powerSum g (a+y • b+x • c))) ≤ 15)
    (empty : ∃ y : K, ∀ x : K, powerSum g (a+y • b+x • c) = 0) :
    ∃ y₀ : K, ∀ y : K, y ≠ y₀ → ∀ x : K, powerSum g (a+y • b+x • c) = 0 := by
  let F (y x : K) := powerSum g (a+y • b+x • c)
  let s := univ.filter (fun y => ∃ x, F y x ≠ 0)
  have mem (y : K) : y ∈ s ↔ ∃ x, F y x ≠ 0 := by simp [s]
  have lt : s.card < 9 := by
    obtain ⟨u,hu⟩ := empty
    rw [← q, ← card_univ]
    apply card_lt_card
    refine ⟨subset_univ _,fun h => ?_⟩
    obtain ⟨x,hx⟩ := (mem u).mp (h (mem_univ u))
    exact hx (hu x)
  obtain ⟨p,degp,ep,R⟩ := row_poly g a b c
  have lb (y : K) (hy : y ∈ s) : 10-s.card ≤ ∑ x, flag (F y x) := by
    have hp : p y ≠ 0 := by
      obtain ⟨x,hx⟩ := (mem _).mp hy
      intro e
      exact hx (by change powerSum g _ = _; rw [← ep,e,Polynomial.eval_zero])
    have deg : (p y).natDegree ≤ s.card-1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      obtain ⟨r,dr,er⟩ := R j
      have eq : r = 0 := by
        apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' r (univ \ s)
        · intro u hu
          have n := (mem_sdiff.mp hu).2
          rw [mem] at n
          push Not at n
          have z : p u = 0 := by
            apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ univ
            · intro x _
              rw [ep]
              exact n x
            · rw [card_univ,q]; have := degp u; omega
          rw [er,z,coeff_zero]
        · rw [card_sdiff_of_subset (subset_univ _),card_univ,q]
          omega
      rw [← er,eq,Polynomial.eval_zero]
    have h := zeros_plus (F y)
    rw [q] at h
    have : (univ.filter fun x => F y x = 0).card ≤ (p y).natDegree := by
      by_contra! hn
      apply hp
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ _ _ hn
      intro x hx
      rw [ep]
      exact (mem_filter.mp hx).2
    have := card_pos.mpr (show s.Nonempty from ⟨y,hy⟩)
    omega
  have bnd : s.card * (10-s.card) ≤ 15 := by
    calc
      _ = ∑ _ ∈ s, (10-s.card) := by simp
      _ ≤ ∑ y ∈ s, ∑ x, flag (F y x) := sum_le_sum lb
      _ ≤ ∑ y, ∑ x, flag (F y x) := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ ≤ 15 := low
  have small : s.card ≤ 1 := by interval_cases s.card <;> first | decide | contradiction
  by_cases h : s.Nonempty
  · obtain ⟨u,hu⟩ := h
    refine ⟨u,fun y ny x => by_contradiction fun hx => ny ?_⟩
    exact card_le_one.mp small y ((mem y).mpr ⟨x,hx⟩) u hu
  · exact ⟨0,fun y _ x => by_contradiction fun hx => h ⟨y,(mem y).mpr ⟨x,hx⟩⟩⟩
end Nine
