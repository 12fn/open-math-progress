import OMAStatements.S_oeis_a264946

/- Cubing the row generating polynomial and extracting the balanced coefficient
gives a hypergeometric identity. Its differential equation yields the recurrence;
coefficient transfer and an exponential majorant yield the asymptotic. -/


open OMA.S_oeis_a264946
namespace A264946Proof
instance goodDecidable (n : ℕ) (v : Fin 3 → Fin n → Fin 3) : Decidable (Good n v) := by
  unfold Good Before
  infer_instance

set_option maxRecDepth 5000 in
theorem a_zero : a 0 = 1 := by
  have h : ∀ v : Fin 3 → Fin 0 → Fin 3, Good 0 v := by
    intro v
    simp [Good]
  simp [a, h]

set_option maxRecDepth 5000 in
theorem a_one : a 1 = 1 := by
  unfold a
  trans (Finset.univ.filter (fun v : Fin 3 → Fin 1 → Fin 3 => Good 1 v)).card
  · congr 1
    ext v
    simp
  · decide +kernel

set_option maxRecDepth 5000 in
theorem good_first {n : ℕ} (hn : 0 < n) {v : Fin 3 → Fin n → Fin 3}
    (hv : Good n v) : v 0 ⟨0, hn⟩ = 0 := by
  by_contra h
  have hc : (0 : Fin 3) < v 0 ⟨0, hn⟩ := Fin.pos_iff_ne_zero.mpr h
  obtain ⟨k, l, hkl, _⟩ := hv.2.2 0 ⟨0, hn⟩ 0 hc
  change k.val < 0 ∨ (k = 0 ∧ l.val < 0) at hkl
  omega

set_option maxRecDepth 5000 in
theorem good_second {n : ℕ} (hn : 2 ≤ n) {v : Fin 3 → Fin n → Fin 3}
    (hv : Good n v) : v 0 ⟨1, by omega⟩ = 1 := by
  have h0 := good_first (by omega : 0 < n) hv
  have hne := hv.2.1 0 ⟨0, by omega⟩ ⟨1, by omega⟩ (by rfl)
  rw [h0] at hne
  by_contra h1
  have hc : (1 : Fin 3) < v 0 ⟨1, by omega⟩ := by
    have := (v 0 ⟨1, by omega⟩).isLt
    have hne' : (v 0 ⟨1, by omega⟩).val ≠ 0 := by simpa using Ne.symm hne
    have h1' : (v 0 ⟨1, by omega⟩).val ≠ 1 := by intro he; exact h1 (Fin.ext he)
    exact_mod_cast (by omega : 1 < (v 0 ⟨1, by omega⟩).val)
  obtain ⟨k,l,hkl,heq⟩ := hv.2.2 0 ⟨1, by omega⟩ 1 hc
  have hk : k = 0 := by rcases hkl with hkl | hkl <;> simp_all [Before]
  have hl : l = ⟨0, by omega⟩ := by
    subst k
    have : l.val < 1 := by simpa only [Before, Fin.lt_def, Fin.val_zero, not_lt_zero', false_or, true_and] using hkl
    apply Fin.ext
    simp only [Fin.val_mk]
    omega
  subst k
  rw [hl, h0] at heq
  exact (by decide : (0 : Fin 3) ≠ 1) heq

set_option maxRecDepth 5000 in
theorem sequential_of_first_two {n : ℕ} (hn : 2 ≤ n) {v : Fin 3 → Fin n → Fin 3}
    (h0 : v 0 ⟨0, by omega⟩ = 0) (h1 : v 0 ⟨1, by omega⟩ = 1) :
    ∀ (i : Fin 3) (j : Fin n) (c : Fin 3), c < v i j →
      ∃ k l, Before k l i j ∧ v k l = c := by
  intro i j c hc
  by_cases hi : i = 0
  · subst i
    by_cases hj : j.val = 0
    · have hj' : j = ⟨0, by omega⟩ := Fin.ext hj
      rw [hj', h0] at hc
      exact False.elim ((not_lt_of_ge (Fin.zero_le _)) hc)
    by_cases hj1 : j.val = 1
    · have hj' : j = ⟨1, by omega⟩ := Fin.ext hj1
      rw [hj', h1] at hc
      have hc' : c = 0 := by apply Fin.ext; have := c.isLt; simp only [Fin.lt_def] at hc; simp; omega
      subst c
      exact ⟨0, ⟨0, by omega⟩, Or.inr ⟨rfl, by rw [hj']; exact Nat.zero_lt_one⟩, h0⟩
    · have hc' : c = 0 ∨ c = 1 := by
        have := (v 0 j).isLt
        simp only [Fin.lt_def] at hc
        have : c.val = 0 ∨ c.val = 1 := by omega
        rcases this with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hc' with rfl | rfl
      · exact ⟨0, ⟨0, by omega⟩, Or.inr ⟨rfl, by show 0 < j.val; omega⟩, h0⟩
      · exact ⟨0, ⟨1, by omega⟩, Or.inr ⟨rfl, by show 1 < j.val; omega⟩, h1⟩
  · have hc' : c = 0 ∨ c = 1 := by
      have := (v i j).isLt
      simp only [Fin.lt_def] at hc
      have : c.val = 0 ∨ c.val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have hi' : (0 : Fin 3) < i := Fin.pos_iff_ne_zero.mpr hi
    rcases hc' with rfl | rfl
    · exact ⟨0, ⟨0, by omega⟩, Or.inl hi', h0⟩
    · exact ⟨0, ⟨1, by omega⟩, Or.inl hi', h1⟩

set_option maxRecDepth 5000 in
theorem good_iff_first_two {n : ℕ} (hn : 2 ≤ n) (v : Fin 3 → Fin n → Fin 3) :
    Good n v ↔
    (∀ c : Fin 3, (Finset.univ.filter (fun p : Fin 3 × Fin n => v p.1 p.2 = c)).card = n) ∧
    (∀ (i : Fin 3) (j l : Fin n), (l : ℕ) = j + 1 → v i j ≠ v i l) ∧
    v 0 ⟨0, by omega⟩ = 0 ∧ v 0 ⟨1, by omega⟩ = 1 := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, good_first (by omega) h, good_second hn h⟩
  · rintro ⟨hb,hp,h0,h1⟩
    exact ⟨hb,hp,sequential_of_first_two hn h0 h1⟩
end A264946Proof

namespace A264946Proof
open OMA.S_oeis_a264946

set_option maxRecDepth 5000 in
def BalancedProper (n : ℕ) (v : Fin 3 → Fin n → Fin 3) : Prop :=
  (∀ c : Fin 3, (Finset.univ.filter (fun p : Fin 3 × Fin n => v p.1 p.2 = c)).card = n) ∧
  (∀ (i : Fin 3) (j l : Fin n), (l : ℕ) = j + 1 → v i j ≠ v i l)

instance balancedProperDecidable (n : ℕ) (v : Fin 3 → Fin n → Fin 3) :
    Decidable (BalancedProper n v) := by
  unfold BalancedProper
  infer_instance

set_option maxRecDepth 5000 in
def relabel {n : ℕ} (e : Equiv.Perm (Fin 3)) (v : Fin 3 → Fin n → Fin 3) :=
  fun i j => e (v i j)

set_option maxRecDepth 5000 in
theorem balancedProper_relabel {n : ℕ} (e : Equiv.Perm (Fin 3))
    {v : Fin 3 → Fin n → Fin 3} (h : BalancedProper n v) :
    BalancedProper n (relabel e v) := by
  constructor
  · intro c
    have he : (Finset.univ.filter (fun p : Fin 3 × Fin n => relabel e v p.1 p.2 = c)) =
        Finset.univ.filter (fun p : Fin 3 × Fin n => v p.1 p.2 = e.symm c) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact e.eq_symm_apply.symm
    rw [he]
    exact h.1 (e.symm c)
  · intro i j l hlj heq
    exact h.2 i j l hlj (e.injective heq)

set_option maxRecDepth 5000 in
theorem exists_perm_first_two (x y : Fin 3) (h : x ≠ y) :
    ∃ e : Equiv.Perm (Fin 3), e 0 = x ∧ e 1 = y := by
  revert x y
  decide +kernel

set_option maxRecDepth 5000 in
theorem perm_ext_first_two (e f : Equiv.Perm (Fin 3))
    (h0 : e 0 = f 0) (h1 : e 1 = f 1) : e = f := by
  have hh : ∀ e f : Equiv.Perm (Fin 3), e 0 = f 0 → e 1 = f 1 → e = f := by
    decide +kernel
  exact hh e f h0 h1

set_option maxRecDepth 5000 in
def relabelGood {n : ℕ} (p : Equiv.Perm (Fin 3) × {v // Good n v}) :
    {v // BalancedProper n v} :=
  ⟨relabel p.1 p.2.1, balancedProper_relabel p.1 ⟨p.2.2.1, p.2.2.2.1⟩⟩

set_option maxRecDepth 5000 in
theorem relabelGood_bijective {n : ℕ} (hn : 2 ≤ n) :
    Function.Bijective (@relabelGood n) := by
  constructor
  · rintro ⟨e,v⟩ ⟨f,w⟩ h
    have heq : relabel e v.1 = relabel f w.1 := congrArg Subtype.val h
    have h0 : e 0 = f 0 := by
      have := congrFun (congrFun heq 0) (⟨0, by omega⟩ : Fin n)
      simpa only [relabel, good_first (by omega : 0 < n) v.2,
        good_first (by omega : 0 < n) w.2] using this
    have h1 : e 1 = f 1 := by
      have := congrFun (congrFun heq 0) (⟨1, by omega⟩ : Fin n)
      simpa only [relabel, good_second hn v.2, good_second hn w.2] using this
    have hef := perm_ext_first_two e f h0 h1
    subst f
    have hvw : v = w := by
      apply Subtype.ext
      funext i j
      exact e.injective (congrFun (congrFun heq i) j)
    subst w
    rfl
  · intro v
    have hne : v.1 0 ⟨0, by omega⟩ ≠ v.1 0 ⟨1, by omega⟩ :=
      v.2.2 0 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
    obtain ⟨e,he0,he1⟩ := exists_perm_first_two _ _ hne
    have hg : Good n (relabel e.symm v.1) := by
      apply (good_iff_first_two hn _).mpr
      have hb := balancedProper_relabel e.symm v.2
      refine ⟨hb.1,hb.2,?_,?_⟩
      · simp only [relabel, ← he0, Equiv.symm_apply_apply]
      · simp only [relabel, ← he1, Equiv.symm_apply_apply]
    refine ⟨⟨e,⟨relabel e.symm v.1,hg⟩⟩,?_⟩
    apply Subtype.ext
    funext i j
    exact e.apply_symm_apply _

set_option maxRecDepth 5000 in
theorem balanced_count {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter (BalancedProper n)).card = 6 * a n := by
  classical
  have h := Fintype.card_congr (Equiv.ofBijective (@relabelGood n) (relabelGood_bijective hn))
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_subtype] at h
  norm_num at h
  unfold a
  convert h.symm using 1
  congr 2
  ext v
  simp
end A264946Proof

namespace A264946Proof
open scoped BigOperators

variable {K : Type*} [CommSemiring K]

set_option maxRecDepth 5000 in
def rowState (x y z : K) : ℕ → Fin 3 → K
  | 0 => ![x,y,z]
  | n+1 => ![x*(rowState x y z n 1 + rowState x y z n 2),
      y*(rowState x y z n 0 + rowState x y z n 2),
      z*(rowState x y z n 0 + rowState x y z n 1)]

set_option maxRecDepth 5000 in
def rowTotal (x y z : K) (n : ℕ) : K := ∑ c, rowState x y z n c

set_option maxRecDepth 5000 in
theorem rowState_three (x y z : K) (n : ℕ) (c : Fin 3) :
    rowState x y z (n+3) c =
      (x*y+y*z+z*x)*rowState x y z (n+1) c + 2*(x*y*z)*rowState x y z n c := by
  fin_cases c <;> simp [rowState] <;> ring

set_option maxRecDepth 5000 in
theorem rowTotal_three (x y z : K) (n : ℕ) :
    rowTotal x y z (n+3) =
      (x*y+y*z+z*x)*rowTotal x y z (n+1) + 2*(x*y*z)*rowTotal x y z n := by
  simp only [rowTotal, rowState_three, Finset.sum_add_distrib, Finset.mul_sum]

set_option maxRecDepth 5000 in
theorem rowTotal_zero (x y z : K) : rowTotal x y z 0 = x+y+z := by
  simp [rowTotal, rowState, Fin.sum_univ_succ]
  ring

set_option maxRecDepth 5000 in
theorem rowTotal_one (x y z : K) : rowTotal x y z 1 = 2*(x*y+y*z+z*x) := by
  simp [rowTotal, rowState, Fin.sum_univ_succ]
  ring

set_option maxRecDepth 5000 in
theorem rowTotal_two (x y z : K) :
    rowTotal x y z 2 = (x+y+z)*(x*y+y*z+z*x) + 3*(x*y*z) := by
  simp [rowTotal, rowState, Fin.sum_univ_succ]
  ring
end A264946Proof

noncomputable section
namespace A264946Proof
open scoped BigOperators
open MvPolynomial Finset

set_option maxRecDepth 5000 in
def content {ι : Type*} [Fintype ι] (w : ι → Fin 3) : Fin 3 →₀ ℕ :=
  ∑ i, Finsupp.single (w i) 1

set_option maxRecDepth 5000 in
theorem content_apply {ι : Type*} [Fintype ι] (w : ι → Fin 3) (c : Fin 3) :
    content w c = (univ.filter (fun i => w i = c)).card := by
  classical
  simp [content, Finsupp.finsetSum_apply, Finsupp.single_apply, eq_comm]

set_option maxRecDepth 5000 in
def ProperRow {n : ℕ} (w : Fin n → Fin 3) : Prop :=
  ∀ j l : Fin n, (l : ℕ) = j + 1 → w j ≠ w l

instance properRowDecidable {n : ℕ} (w : Fin n → Fin 3) : Decidable (ProperRow w) := by
  unfold ProperRow
  infer_instance

set_option maxRecDepth 5000 in
def rowPolynomial (n : ℕ) : MvPolynomial (Fin 3) ℕ :=
  ∑ w : Fin n → Fin 3, if ProperRow w then monomial (content w) 1 else 0

set_option maxRecDepth 5000 in
def diagonal (n : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.onFinset univ (fun _ => n) (by simp)

set_option maxRecDepth 5000 in
@[simp] theorem diagonal_apply (n : ℕ) (c : Fin 3) : diagonal n c = n := rfl

set_option maxRecDepth 5000 in
theorem sum_content {n : ℕ} (v : Fin 3 → Fin n → Fin 3) :
    ∑ i, content (v i) = content (fun p : Fin 3 × Fin n => v p.1 p.2) := by
  simp only [content, Fintype.sum_prod_type]

set_option maxRecDepth 5000 in
theorem sum_content_diagonal_iff {n : ℕ} (v : Fin 3 → Fin n → Fin 3) :
    (∑ i, content (v i)) = diagonal n ↔
      ∀ c : Fin 3, (univ.filter (fun p : Fin 3 × Fin n => v p.1 p.2 = c)).card = n := by
  rw [sum_content, Finsupp.ext_iff]
  simp only [content_apply, diagonal_apply]

set_option maxRecDepth 5000 in
theorem cube_rowPolynomial (n : ℕ) :
    rowPolynomial n ^ 3 =
      ∑ v : Fin 3 → Fin n → Fin 3,
        if ∀ i, ProperRow (v i) then monomial (∑ i, content (v i)) 1 else 0 := by
  unfold rowPolynomial
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro v _
  rw [Fintype.prod_ite_zero, monomial_sum_one]
  congr 1

set_option maxRecDepth 5000 in
theorem coeff_cube_rowPolynomial (n : ℕ) :
    coeff (diagonal n) (rowPolynomial n ^ 3) =
      (univ.filter (BalancedProper n)).card := by
  classical
  rw [cube_rowPolynomial, coeff_sum]
  simp only [apply_ite (coeff (diagonal n)), coeff_monomial, coeff_zero,
    sum_content_diagonal_iff]
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro v _
  simp only [← ite_and]
  congr 1
  exact propext and_comm

set_option maxRecDepth 5000 in
theorem count_as_coefficient {n : ℕ} (hn : 2 ≤ n) :
    6 * OMA.S_oeis_a264946.a n = coeff (diagonal n) (rowPolynomial n ^ 3) := by
  rw [coeff_cube_rowPolynomial, balanced_count hn]
end A264946Proof

namespace A264946Proof
open scoped BigOperators
open MvPolynomial Finset

set_option maxRecDepth 5000 in
lemma sum_cons {α M : Type*} [Fintype α] [AddCommMonoid M] (n : ℕ)
    (f : (Fin (n+1) → α) → M) :
    ∑ w, f w = ∑ c, ∑ w, f (Fin.cons c w) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).sum_comp f]
  rw [Fintype.sum_prod_type]
  rfl

set_option maxRecDepth 5000 in
lemma properRow_cons_cons {n : ℕ} (c d : Fin 3) (w : Fin n → Fin 3) :
    ProperRow (Fin.cons c (Fin.cons d w)) ↔ c ≠ d ∧ ProperRow (Fin.cons d w) := by
  constructor
  · intro h
    constructor
    · exact h 0 1 rfl
    · intro j l hlj
      exact h j.succ l.succ (by simpa using congrArg Nat.succ hlj)
  · rintro ⟨hcd,hw⟩ j
    refine Fin.cases ?_ (fun j => ?_) j
    · intro l hlj heq
      have hl : l = 1 := by apply Fin.ext; simpa using hlj
      rw [hl] at heq
      exact hcd heq
    · intro l hlj heq
      have hl : 0 < l.val := by omega
      let k : Fin (n+1) := ⟨l.val-1, by have := l.isLt; omega⟩
      have hk : l = k.succ := by apply Fin.ext; simp only [Fin.val_succ]; dsimp [k]; omega
      rw [hk] at hlj heq
      exact hw j k (by simpa using hlj) heq

set_option maxRecDepth 5000 in
lemma content_cons {n : ℕ} (c : Fin 3) (w : Fin n → Fin 3) :
    content (Fin.cons c w) = Finsupp.single c 1 + content w := by
  simp [content, Fin.sum_univ_succ]

set_option maxRecDepth 5000 in
lemma monomial_content_cons {n : ℕ} (c : Fin 3) (w : Fin n → Fin 3) :
    (monomial (content (Fin.cons c w)) 1 : MvPolynomial (Fin 3) ℕ) =
      X c * monomial (content w) 1 := by
  rw [content_cons, X, monomial_mul, one_mul]

set_option maxRecDepth 5000 in
noncomputable def headPolynomial (n : ℕ) (c : Fin 3) : MvPolynomial (Fin 3) ℕ :=
  ∑ w : Fin n → Fin 3,
    if ProperRow (Fin.cons c w) then monomial (content (Fin.cons c w)) 1 else 0

set_option maxRecDepth 5000 in
lemma rowPolynomial_sum_head (n : ℕ) :
    rowPolynomial (n+1) = ∑ c, headPolynomial n c := by
  unfold rowPolynomial headPolynomial
  exact sum_cons n _

set_option maxRecDepth 5000 in
lemma headPolynomial_zero (c : Fin 3) : headPolynomial 0 c = X c := by
  unfold headPolynomial
  have hp : ∀ w : Fin 0 → Fin 3, ProperRow (Fin.cons c w) := by
    intro w j l hlj
    have hj := j.isLt
    have hl := l.isLt
    omega
  simp [hp, content, X]

set_option maxRecDepth 5000 in
lemma headPolynomial_succ (n : ℕ) (c : Fin 3) :
    headPolynomial (n+1) c = X c * ∑ d : Fin 3, if c ≠ d then headPolynomial n d else 0 := by
  classical
  unfold headPolynomial
  rw [sum_cons]
  simp only [properRow_cons_cons, monomial_content_cons, ite_and]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hcd : c = d
  · simp [hcd]
  · simp only [if_pos hcd]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;> simp

set_option maxRecDepth 5000 in
lemma headPolynomial_eq_state (n : ℕ) (c : Fin 3) :
    headPolynomial n c = rowState (X 0) (X 1) (X 2) n c := by
  induction n generalizing c with
  | zero =>
    rw [headPolynomial_zero]
    fin_cases c <;> rfl
  | succ n ih =>
    rw [headPolynomial_succ]
    simp_rw [ih]
    fin_cases c <;> simp [rowState, Fin.sum_univ_succ]

set_option maxRecDepth 5000 in
lemma rowPolynomial_eq_total (n : ℕ) :
    rowPolynomial (n+1) = rowTotal (X 0) (X 1) (X 2) n := by
  rw [rowPolynomial_sum_head]
  simp only [headPolynomial_eq_state, rowTotal]

set_option maxRecDepth 5000 in
lemma rowPolynomial_recurrence (n : ℕ) :
    rowPolynomial (n+4) =
      (X 0*X 1+X 1*X 2+X 2*X 0)*rowPolynomial (n+2) +
      2*(X 0*X 1*X 2)*rowPolynomial (n+1) := by
  have h := rowTotal_three (X 0 : MvPolynomial (Fin 3) ℕ) (X 1) (X 2) n
  simpa only [← rowPolynomial_eq_total, Nat.add_assoc, Nat.reduceAdd] using h
end A264946Proof

namespace A264946Proof
open MvPolynomial Finset
noncomputable section

set_option maxRecDepth 5000 in
def balancedExponent : (Fin 3 →₀ ℕ) →+ (Fin 2 → ℤ) where
  toFun d := ![(d 0:ℤ)-d 2, (d 1:ℤ)-d 2]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' d e := by ext i; fin_cases i <;> simp; all_goals ring

set_option maxRecDepth 5000 in
lemma degree_three (d : Fin 3 →₀ ℕ) : d.degree = d 0+d 1+d 2 := by
  change d.sum (fun _ m => m) = _
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_succ, add_assoc]

set_option maxRecDepth 5000 in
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

set_option maxRecDepth 5000 in
def laurentProjection (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin 3) K →+* AddMonoidAlgebra K (Fin 2 → ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom K balancedExponent

set_option maxRecDepth 5000 in
lemma laurentProjection_coeff {K : Type*} [CommSemiring K]
    (p : MvPolynomial (Fin 3) K) (N : ℕ) (hp : p.IsHomogeneous N)
    (d : Fin 3 →₀ ℕ) (hd : d.degree = N) :
    (laurentProjection K p).coeff (balancedExponent d) = coeff d p := by
  apply Finsupp.mapDomain_apply' {d | d.degree = N} (AddMonoidAlgebra.coeff p) _
    (balancedExponent_injOn N) hd
  intro e he
  by_contra h
  exact (MvPolynomial.mem_support_iff.mp he) (hp.coeff_eq_zero h)

set_option maxRecDepth 5000 in
lemma balancedExponent_diagonal (n : ℕ) : balancedExponent (diagonal n) = 0 := by
  ext i
  fin_cases i <;> simp [balancedExponent]

set_option maxRecDepth 5000 in
lemma laurentProjection_constant {K : Type*} [CommSemiring K]
    (p : MvPolynomial (Fin 3) K) (n : ℕ) (hp : p.IsHomogeneous (3*n)) :
    (laurentProjection K p).coeff 0 = coeff (diagonal n) p := by
  rw [← balancedExponent_diagonal n]
  apply laurentProjection_coeff p (3*n) hp
  simp [degree_three, show n+n+n=3*n by omega]

set_option maxRecDepth 5000 in
lemma content_degree {ι : Type*} [Fintype ι] (w : ι → Fin 3) :
    (content w).degree = Fintype.card ι := by
  simp [content, map_sum]

set_option maxRecDepth 5000 in
lemma rowPolynomial_homogeneous (n : ℕ) : (rowPolynomial n).IsHomogeneous n := by
  apply IsHomogeneous.sum
  intro w hw
  split_ifs
  · apply isHomogeneous_monomial
    simpa using content_degree w
  · exact (homogeneousSubmodule (Fin 3) ℕ n).zero_mem

set_option maxRecDepth 5000 in
lemma count_as_constant (n : ℕ) (hn : 2 ≤ n) :
    (laurentProjection ℕ (rowPolynomial n)^3).coeff 0 = 6*OMA.S_oeis_a264946.a n := by
  rw [← map_pow, laurentProjection_constant _ n (by simpa [mul_comm] using (rowPolynomial_homogeneous n).pow 3)]
  exact (count_as_coefficient hn).symm
end
end A264946Proof

namespace A264946Proof
variable {K : Type*} [CommRing K]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem cube_recurrence (v r : K) (p : ℕ → K)
    (hp : ∀ n, p (n+3) = v*p (n+1)+2*r*p n) (n : ℕ) :
    (1) * p (n + 10) ^ 3 +
      (-2 * r) * p (n + 9) ^ 3 +
      (-2 * v^3) * p (n + 8) ^ 3 +
      (-24 * r^3) * p (n + 7) ^ 3 +
      (48 * r^4 - 8 * r^2 * v^3 + v^6) * p (n + 6) ^ 3 +
      (-40 * r^3 * v^3 + 2 * r * v^6) * p (n + 5) ^ 3 +
      (192 * r^6 + 32 * r^4 * v^3 - 4 * r^2 * v^6) * p (n + 4) ^ 3 +
      (-384 * r^7 + 160 * r^5 * v^3 - 8 * r^3 * v^6) * p (n + 3) ^ 3 +
      (64 * r^6 * v^3) * p (n + 2) ^ 3 +
      (-512 * r^9 + 128 * r^7 * v^3) * p (n + 1) ^ 3 +
      (1024 * r^10) * p (n + 0) ^ 3 = 0 := by
  have h3 := hp (n+0)
  have h4 := hp (n+1)
  have h5 := hp (n+2)
  have h6 := hp (n+3)
  have h7 := hp (n+4)
  have h8 := hp (n+5)
  have h9 := hp (n+6)
  have h10 := hp (n+7)
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at h3 h4 h5 h6 h7 h8 h9 h10
  rw [h10, h9, h8, h7, h6, h5, h4, h3]
  ring
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section
variable {K : Type*} [CommRing K]

set_option maxRecDepth 5000 in
def doubledRow (u v : K) : ℕ → K
  | 0 => 3
  | 1 => 2*u
  | 2 => 4*v
  | n+3 => v*doubledRow u v (n+1)+2*doubledRow u v n

set_option maxRecDepth 5000 in
def cubeDenominator (v : K) : PowerSeries K :=
  C (1)*X^0 +
    C (-2)*X^1 +
    C (-2*v^3)*X^2 +
    C (-24)*X^3 +
    C (v^6 - 8*v^3 + 48)*X^4 +
    C (2*v^6 - 40*v^3)*X^5 +
    C (-4*v^6 + 32*v^3 + 192)*X^6 +
    C (-8*v^6 + 160*v^3 - 384)*X^7 +
    C (64*v^3)*X^8 +
    C (128*v^3 - 512)*X^9 +
    C (1024)*X^10

set_option maxRecDepth 5000 in
def cubeNumerator (u v : K) : PowerSeries K :=
  C (27)*X^0 +
    C (8*u^3 - 54)*X^1 +
    C (-16*u^3 + 10*v^3)*X^2 +
    C (-8*u^3*v^3 + 72*u^2*v^2 + 216*u*v - 128*v^3 - 432)*X^3 +
    C (-16*u^3*v^3 - 128*u^3 + 48*u^2*v^2 + 192*u*v^4 - 432*u*v - 37*v^6 - 216*v^3 + 864)*X^4 +
    C (-64*u^3*v^3 + 256*u^3 + 24*u^2*v^5 - 384*u^2*v^2 + 360*u*v^4 - 74*v^6 - 304*v^3)*X^5 +
    C (-128*u^3*v^3 + 48*u^2*v^5 + 576*u^2*v^2 - 48*u*v^4 - 1728*u*v - 44*v^6 + 176*v^3 + 1728)*X^6 +
    C (512*u^3 - 1536*u^2*v^2 + 672*u*v^4 + 3456*u*v - 88*v^6 - 864*v^3 - 3456)*X^7 +
    C (-1024*u^3 + 768*u^2*v^2 - 192*u*v^4 + 64*v^3)*X^8 +
    C (-128*v^3)*X^9

set_option maxRecDepth 5000 in
lemma cubeDenominator_factor (v : K) : cubeDenominator v =
    (1-2*X)*((1-2*X)^3-C (v^3)*X^2)*
      ((1+2*X+4*X^2)^3-C (v^3)*X^2*(1+2*X)^2) := by
  simp only [cubeDenominator, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma cube_generating_identity (u v : K) :
    cubeDenominator v * mk (fun n => doubledRow u v n ^ 3) = cubeNumerator u v := by
  ext n
  by_cases hn : n < 10
  · interval_cases n <;>
      simp only [cubeDenominator, cubeNumerator, add_mul, mul_assoc, map_add, coeff_C_mul,
        coeff_X_pow_mul', coeff_mk, coeff_X_pow] <;> norm_num [doubledRow] <;> ring
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+10 := ⟨n-10, by omega⟩
    have h := cube_recurrence v (1:K) (doubledRow u v) (fun _ => by simp only [doubledRow, mul_one]) m
    simp only [pow_one, one_pow, mul_one, Nat.add_zero, one_mul] at h
    simp only [cubeDenominator, cubeNumerator, add_mul, mul_assoc, map_add, coeff_C_mul,
      coeff_X_pow_mul', coeff_mk, coeff_X_pow]
    simp only [show 0 ≤ m+10 by omega, show 1 ≤ m+10 by omega, show 2 ≤ m+10 by omega, show 3 ≤ m+10 by omega, show 4 ≤ m+10 by omega, show 5 ≤ m+10 by omega, show 6 ≤ m+10 by omega, show 7 ≤ m+10 by omega, show 8 ≤ m+10 by omega, show 9 ≤ m+10 by omega, show 10 ≤ m+10 by omega, if_true, show ¬m+10=0 by omega, show ¬m+10=1 by omega, show ¬m+10=2 by omega, show ¬m+10=3 by omega, show ¬m+10=4 by omega, show ¬m+10=5 by omega, show ¬m+10=6 by omega, show ¬m+10=7 by omega, show ¬m+10=8 by omega, show ¬m+10=9 by omega, if_false, mul_zero, add_zero, show m+10-0=m+10 by omega, show m+10-1=m+9 by omega, show m+10-2=m+8 by omega, show m+10-3=m+7 by omega, show m+10-4=m+6 by omega, show m+10-5=m+5 by omega, show m+10-6=m+4 by omega, show m+10-7=m+3 by omega, show m+10-8=m+2 by omega, show m+10-9=m+1 by omega, show m+10-10=m+0 by omega]
    convert h using 1 <;> ring
end
end A264946Proof

namespace A264946Proof
open MvPolynomial
noncomputable section
set_option maxRecDepth 5000 in
abbrev LaurentRing := AddMonoidAlgebra ℝ (Fin 2 → ℤ)
set_option maxRecDepth 5000 in
def laurentU : LaurentRing := laurentProjection ℝ (X 0+X 1+X 2)
set_option maxRecDepth 5000 in
def laurentV : LaurentRing := laurentProjection ℝ (X 0*X 1+X 1*X 2+X 2*X 0)

set_option maxRecDepth 5000 in
def constantTerm : LaurentRing →ₗ[ℝ] ℝ where
  toFun p := p.coeff 0
  map_add' p q := by simp
  map_smul' c p := by simp

set_option maxRecDepth 5000 in
lemma laurentProjection_xyz :
    laurentProjection ℝ (X 0*X 1*X 2) = (1:LaurentRing) := by
  simp only [X, monomial_mul, one_mul]
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ _) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  have h : balancedExponent ((Finsupp.single 0 1+Finsupp.single 1 1)+Finsupp.single 2 1)=0 := by
    ext i
    fin_cases i <;> norm_num [balancedExponent, Finsupp.single_apply]
  rw [h]
  rfl

set_option maxRecDepth 5000 in
lemma laurentProjection_xyz_product :
    laurentProjection ℝ (X 0)*laurentProjection ℝ (X 1)*laurentProjection ℝ (X 2) = (1:LaurentRing) := by
  rw [← map_mul, ← map_mul, laurentProjection_xyz]

set_option maxRecDepth 5000 in
def rowLaurent (n : ℕ) : LaurentRing :=
  laurentProjection ℝ (MvPolynomial.map (Nat.castRingHom ℝ) (rowPolynomial n))

set_option maxRecDepth 5000 in
lemma rowLaurent_one : rowLaurent 1 = laurentU := by
  simp [rowLaurent, rowPolynomial_eq_total 0, rowTotal_zero, laurentU]
set_option maxRecDepth 5000 in
lemma rowLaurent_two : rowLaurent 2 = 2*laurentV := by
  simp only [rowLaurent, rowPolynomial_eq_total 1, rowTotal_one, map_add, map_mul, map_ofNat, map_X, laurentV]
set_option maxRecDepth 5000 in
lemma rowLaurent_three : rowLaurent 3 = laurentU*laurentV+3 := by
  simp only [rowLaurent, rowPolynomial_eq_total 2, rowTotal_two, map_add, map_mul,
    map_ofNat, map_X, laurentProjection_xyz_product, mul_one, laurentU, laurentV]

set_option maxRecDepth 5000 in
lemma rowLaurent_recurrence (n : ℕ) :
    rowLaurent (n+4) = laurentV*rowLaurent (n+2)+2*rowLaurent (n+1) := by
  simp only [rowLaurent, rowPolynomial_recurrence, map_add, map_mul, map_ofNat, map_X,
    laurentProjection_xyz_product, mul_one, laurentV]

set_option maxRecDepth 5000 in
lemma doubledRow_eq_rowLaurent (n : ℕ) (hn : 1 ≤ n) :
    doubledRow laurentU laurentV n = 2*rowLaurent n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 4
    · interval_cases n
      · simp [doubledRow, rowLaurent_one]
      · simp [doubledRow, rowLaurent_two]; ring
      · simp [doubledRow, rowLaurent_three]; ring
    · obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4, by omega⟩
      rw [show m+4=(m+1)+3 by omega, doubledRow]
      rw [show m+1+1=m+2 by omega, ih (m+2) (by omega) (by omega),
        ih (m+1) (by omega) (by omega)]
      rw [show m+1+3=m+4 by omega, rowLaurent_recurrence]
      ring

set_option maxRecDepth 5000 in
lemma rowLaurent_count (n : ℕ) (hn : 2 ≤ n) :
    constantTerm (rowLaurent n^3) = (6*OMA.S_oeis_a264946.a n:ℕ) := by
  change (laurentProjection ℝ (MvPolynomial.map (Nat.castRingHom ℝ) (rowPolynomial n))^3).coeff 0 = _
  rw [← map_pow, ← map_pow]
  rw [laurentProjection_constant _ n (by
    simpa [mul_comm] using ((rowPolynomial_homogeneous n).pow 3).map (Nat.castRingHom ℝ))]
  rw [coeff_map, ← count_as_coefficient hn]
  rfl

set_option maxRecDepth 5000 in
lemma doubledRow_count (n : ℕ) (hn : 2 ≤ n) :
    constantTerm (doubledRow laurentU laurentV n^3) = 48*(OMA.S_oeis_a264946.a n:ℝ) := by
  rw [doubledRow_eq_rowLaurent n (by omega), mul_pow]
  have he : (2:LaurentRing)^3 = algebraMap ℝ LaurentRing 8 := by simp only [map_ofNat]; norm_num
  rw [he, ← Algebra.smul_def, map_smul, smul_eq_mul, rowLaurent_count n hn]
  push_cast
  ring
end
end A264946Proof

namespace A264946Proof
open MvPolynomial Finset
noncomputable section

set_option maxRecDepth 5000 in
def exponent3 (a b c : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a,b,c]
set_option maxRecDepth 5000 in
@[simp] lemma exponent3_apply0 (a b c : ℕ) : exponent3 a b c 0 = a := rfl
set_option maxRecDepth 5000 in
@[simp] lemma exponent3_apply1 (a b c : ℕ) : exponent3 a b c 1 = b := rfl
set_option maxRecDepth 5000 in
@[simp] lemma exponent3_apply2 (a b c : ℕ) : exponent3 a b c 2 = c := rfl

set_option maxRecDepth 5000 in
def complementExponent : (Fin 3 →₀ ℕ) →+ (Fin 3 →₀ ℕ) where
  toFun d := exponent3 (d 1+d 2) (d 0+d 2) (d 0+d 1)
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' d e := by ext i; fin_cases i <;> simp; all_goals omega

set_option maxRecDepth 5000 in
lemma complementExponent_injective : Function.Injective complementExponent := by
  intro d e h
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  have h2 := DFunLike.congr_fun h 2
  change d 1+d 2=e 1+e 2 at h0
  change d 0+d 2=e 0+e 2 at h1
  change d 0+d 1=e 0+e 1 at h2
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

set_option maxRecDepth 5000 in
def complementPolynomial (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 3) K :=
  AddMonoidAlgebra.mapDomainRingHom K complementExponent

set_option maxRecDepth 5000 in
lemma complementPolynomial_coeff {K : Type*} [CommSemiring K]
    (p : MvPolynomial (Fin 3) K) (d : Fin 3 →₀ ℕ) :
    coeff (complementExponent d) (complementPolynomial K p) = coeff d p := by
  exact Finsupp.mapDomain_apply complementExponent_injective (AddMonoidAlgebra.coeff p) d

set_option maxRecDepth 5000 in
lemma complementPolynomial_X {K : Type*} [CommSemiring K] (i : Fin 3) :
    complementPolynomial K (X i) =
      ![X 1*X 2, X 0*X 2, X 0*X 1] i := by
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ _) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, X, monomial_mul, mul_one]
  all_goals congr 1; ext j; fin_cases j <;> simp [complementExponent, exponent3]

set_option maxRecDepth 5000 in
lemma complementPolynomial_sumX {K : Type*} [CommSemiring K] :
    complementPolynomial K (X 0+X 1+X 2) = X 0*X 1+X 1*X 2+X 2*X 0 := by
  simp only [map_add, complementPolynomial_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  simp only [Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  ring

set_option maxRecDepth 5000 in
lemma coeff_pair_power {K : Type*} [CommSemiring K] (a b c n : ℕ) :
    coeff (exponent3 (b+c) (a+c) (a+b))
      ((X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) K)^n) =
      if a+b+c=n then ((a+b+c).factorial / (a.factorial*b.factorial*c.factorial) : ℕ) else 0 := by
  have h := complementPolynomial_coeff ((X 0+X 1+X 2 : MvPolynomial (Fin 3) K)^n)
    (exponent3 a b c)
  rw [map_pow, complementPolynomial_sumX] at h
  change coeff (exponent3 (b+c) (a+c) (a+b)) _ = _ at h
  rw [h]
  have hs : (X 0+X 1+X 2 : MvPolynomial (Fin 3) K) = ∑ i : Fin 3, X i := by simp [Fin.sum_univ_succ, add_assoc]
  rw [hs, coeff_sum_X_pow_of_fintype]
  have hd : (exponent3 a b c).sum (fun _ m => m) = a+b+c := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Fin.sum_univ_succ, add_assoc]
  have hm : (exponent3 a b c).multinomial = (a+b+c).factorial/(a.factorial*b.factorial*c.factorial) := by
    rw [← Finsupp.multinomial_of_support_subset (s := univ) (subset_univ _)]
    exact Nat.multinomial_univ_three a b c
  rw [hd,hm]

set_option maxRecDepth 5000 in
lemma coeff_balanced_pair_power {K : Type*} [CommSemiring K] (m : ℕ) :
    coeff (exponent3 (2*m) (2*m) (2*m))
      ((X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) K)^(3*m)) =
      ((3*m).factorial / m.factorial^3 : ℕ) := by
  convert coeff_pair_power (K := K) m m m (3*m) using 1 <;> ring_nf
  simp
end
end A264946Proof

namespace A264946Proof
open MvPolynomial Finset
noncomputable section

set_option maxRecDepth 5000 in
def triCoeff (a b c : ℕ) : ℝ := (a+b+c).factorial /
  ((a.factorial:ℝ)*b.factorial*c.factorial)

set_option maxRecDepth 5000 in
lemma multinomial_three_real (a b c : ℕ) :
    (((a+b+c).factorial/(a.factorial*b.factorial*c.factorial) : ℕ):ℝ) = triCoeff a b c := by
  have h := Nat.multinomial_spec univ ![a,b,c]
  rw [Nat.multinomial_univ_three] at h
  simp [Fin.prod_univ_succ, Fin.sum_univ_succ, add_assoc, mul_assoc] at h
  unfold triCoeff
  apply (eq_div_iff (by positivity)).mpr
  have hh : ((a.factorial:ℝ)*b.factorial*c.factorial)*
      (((a+b+c).factorial/(a.factorial*b.factorial*c.factorial):ℕ):ℝ) = (a+b+c).factorial := by
    norm_cast
    simpa only [add_assoc, mul_assoc] using h
  nlinarith [hh]

set_option maxRecDepth 5000 in
lemma coeff_pair_power_real (a b c : ℕ) :
    coeff (exponent3 (b+c) (a+c) (a+b))
      ((X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(a+b+c)) = triCoeff a b c := by
  rw [coeff_pair_power, if_pos rfl, multinomial_three_real]

set_option maxRecDepth 5000 in
lemma coeff_mixed_monomial (a b c m : ℕ) :
    coeff (exponent3 (2*m+a+b+c) (2*m+a+b+c) (2*m+a+b+c))
      (monomial (exponent3 a b c) (1:ℝ)*
      (X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+a+b+c)) =
      triCoeff (m+a) (m+b) (m+c) := by
  have he : exponent3 (2*m+a+b+c) (2*m+a+b+c) (2*m+a+b+c) =
      exponent3 a b c + exponent3 ((m+b)+(m+c)) ((m+a)+(m+c)) ((m+a)+(m+b)) := by
    ext i
    fin_cases i <;> simp <;> omega
  rw [he, coeff_monomial_mul, one_mul]
  convert coeff_pair_power_real (m+a) (m+b) (m+c) using 1 <;> congr 2 <;> omega

set_option maxRecDepth 5000 in
lemma monomial_exponent3 (a b c : ℕ) :
    (monomial (exponent3 a b c) 1 : MvPolynomial (Fin 3) ℝ) = X 0^a*X 1^b*X 2^c := by
  simp only [X_pow_eq_monomial, monomial_mul, one_mul]
  apply congrArg (fun d => (monomial d (1:ℝ) : MvPolynomial (Fin 3) ℝ))
  ext i
  fin_cases i <;> simp [exponent3]

set_option maxRecDepth 5000 in
lemma coeff_mixed_X (a b c m : ℕ) :
    coeff (exponent3 (2*m+a+b+c) (2*m+a+b+c) (2*m+a+b+c))
      (X 0^a*X 1^b*X 2^c*
      (X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+a+b+c)) =
      triCoeff (m+a) (m+b) (m+c) := by
  rw [← monomial_exponent3]
  exact coeff_mixed_monomial a b c m

set_option maxRecDepth 5000 in
lemma triCoeff_perm01 (a b c : ℕ) : triCoeff a b c = triCoeff b a c := by
  unfold triCoeff
  rw [Nat.add_comm a b, mul_comm (a.factorial:ℝ) (b.factorial:ℝ)]

set_option maxRecDepth 5000 in
lemma triCoeff_perm12 (a b c : ℕ) : triCoeff a b c = triCoeff a c b := by
  unfold triCoeff
  congr 1
  · congr 2; omega
  · ring
end
end A264946Proof

namespace A264946Proof
open MvPolynomial
noncomputable section

set_option maxRecDepth 5000 in
lemma mixed_power_1 (m : ℕ) :
  coeff (exponent3 (2*m+1) (2*m+1) (2*m+1))
    ((X 0+X 1+X 2)^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+1)) =
    1*triCoeff (m+0) (m+0) (m+1)+1*triCoeff (m+0) (m+1) (m+0)+1*triCoeff (m+1) (m+0) (m+0) := by
  have h0 := coeff_mixed_X 0 0 1 m
  rw [show 2*m+0+0+1=2*m+1 by omega, show 3*m+0+0+1=3*m+1 by omega] at h0
  have h1 := coeff_mixed_X 0 1 0 m
  rw [show 2*m+0+1+0=2*m+1 by omega, show 3*m+0+1+0=3*m+1 by omega] at h1
  have h2 := coeff_mixed_X 1 0 0 m
  rw [show 2*m+1+0+0=2*m+1 by omega, show 3*m+1+0+0=3*m+1 by omega] at h2
  have hp : ((X 0+X 1+X 2)^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+1)) =
    C (1:ℝ)*(X 0^0*X 1^0*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+1))+C (1:ℝ)*(X 0^0*X 1^1*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+1))+C (1:ℝ)*(X 0^1*X 1^0*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+1)) := by norm_num only [map_ofNat, map_one]; ring
  rw [hp]
  simp only [coeff_add, coeff_C_mul, h0, h1, h2]

set_option maxRecDepth 5000 in
lemma mixed_power_2 (m : ℕ) :
  coeff (exponent3 (2*m+2) (2*m+2) (2*m+2))
    ((X 0+X 1+X 2)^2*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2)) =
    1*triCoeff (m+0) (m+0) (m+2)+2*triCoeff (m+0) (m+1) (m+1)+1*triCoeff (m+0) (m+2) (m+0)+2*triCoeff (m+1) (m+0) (m+1)+2*triCoeff (m+1) (m+1) (m+0)+1*triCoeff (m+2) (m+0) (m+0) := by
  have h0 := coeff_mixed_X 0 0 2 m
  rw [show 2*m+0+0+2=2*m+2 by omega, show 3*m+0+0+2=3*m+2 by omega] at h0
  have h1 := coeff_mixed_X 0 1 1 m
  rw [show 2*m+0+1+1=2*m+2 by omega, show 3*m+0+1+1=3*m+2 by omega] at h1
  have h2 := coeff_mixed_X 0 2 0 m
  rw [show 2*m+0+2+0=2*m+2 by omega, show 3*m+0+2+0=3*m+2 by omega] at h2
  have h3 := coeff_mixed_X 1 0 1 m
  rw [show 2*m+1+0+1=2*m+2 by omega, show 3*m+1+0+1=3*m+2 by omega] at h3
  have h4 := coeff_mixed_X 1 1 0 m
  rw [show 2*m+1+1+0=2*m+2 by omega, show 3*m+1+1+0=3*m+2 by omega] at h4
  have h5 := coeff_mixed_X 2 0 0 m
  rw [show 2*m+2+0+0=2*m+2 by omega, show 3*m+2+0+0=3*m+2 by omega] at h5
  have hp : ((X 0+X 1+X 2)^2*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2)) =
    C (1:ℝ)*(X 0^0*X 1^0*X 2^2*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2))+C (2:ℝ)*(X 0^0*X 1^1*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2))+C (1:ℝ)*(X 0^0*X 1^2*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2))+C (2:ℝ)*(X 0^1*X 1^0*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2))+C (2:ℝ)*(X 0^1*X 1^1*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2))+C (1:ℝ)*(X 0^2*X 1^0*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2)) := by norm_num only [map_ofNat, map_one]; ring
  rw [hp]
  simp only [coeff_add, coeff_C_mul, h0, h1, h2, h3, h4, h5]

set_option maxRecDepth 5000 in
lemma mixed_power_3 (m : ℕ) :
  coeff (exponent3 (2*m+3) (2*m+3) (2*m+3))
    ((X 0+X 1+X 2)^3*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3)) =
    1*triCoeff (m+0) (m+0) (m+3)+3*triCoeff (m+0) (m+1) (m+2)+3*triCoeff (m+0) (m+2) (m+1)+1*triCoeff (m+0) (m+3) (m+0)+3*triCoeff (m+1) (m+0) (m+2)+6*triCoeff (m+1) (m+1) (m+1)+3*triCoeff (m+1) (m+2) (m+0)+3*triCoeff (m+2) (m+0) (m+1)+3*triCoeff (m+2) (m+1) (m+0)+1*triCoeff (m+3) (m+0) (m+0) := by
  have h0 := coeff_mixed_X 0 0 3 m
  rw [show 2*m+0+0+3=2*m+3 by omega, show 3*m+0+0+3=3*m+3 by omega] at h0
  have h1 := coeff_mixed_X 0 1 2 m
  rw [show 2*m+0+1+2=2*m+3 by omega, show 3*m+0+1+2=3*m+3 by omega] at h1
  have h2 := coeff_mixed_X 0 2 1 m
  rw [show 2*m+0+2+1=2*m+3 by omega, show 3*m+0+2+1=3*m+3 by omega] at h2
  have h3 := coeff_mixed_X 0 3 0 m
  rw [show 2*m+0+3+0=2*m+3 by omega, show 3*m+0+3+0=3*m+3 by omega] at h3
  have h4 := coeff_mixed_X 1 0 2 m
  rw [show 2*m+1+0+2=2*m+3 by omega, show 3*m+1+0+2=3*m+3 by omega] at h4
  have h5 := coeff_mixed_X 1 1 1 m
  rw [show 2*m+1+1+1=2*m+3 by omega, show 3*m+1+1+1=3*m+3 by omega] at h5
  have h6 := coeff_mixed_X 1 2 0 m
  rw [show 2*m+1+2+0=2*m+3 by omega, show 3*m+1+2+0=3*m+3 by omega] at h6
  have h7 := coeff_mixed_X 2 0 1 m
  rw [show 2*m+2+0+1=2*m+3 by omega, show 3*m+2+0+1=3*m+3 by omega] at h7
  have h8 := coeff_mixed_X 2 1 0 m
  rw [show 2*m+2+1+0=2*m+3 by omega, show 3*m+2+1+0=3*m+3 by omega] at h8
  have h9 := coeff_mixed_X 3 0 0 m
  rw [show 2*m+3+0+0=2*m+3 by omega, show 3*m+3+0+0=3*m+3 by omega] at h9
  have hp : ((X 0+X 1+X 2)^3*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3)) =
    C (1:ℝ)*(X 0^0*X 1^0*X 2^3*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^0*X 1^1*X 2^2*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^0*X 1^2*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (1:ℝ)*(X 0^0*X 1^3*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^1*X 1^0*X 2^2*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (6:ℝ)*(X 0^1*X 1^1*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^1*X 1^2*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^2*X 1^0*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^2*X 1^1*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (1:ℝ)*(X 0^3*X 1^0*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3)) := by norm_num only [map_ofNat, map_one]; ring
  rw [hp]
  simp only [coeff_add, coeff_C_mul, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
end
end A264946Proof

namespace A264946Proof
open Filter
open scoped Topology

set_option maxRecDepth 5000 in
noncomputable def hyperCoeff (n : ℕ) : ℝ := ((3*n).factorial : ℝ) / (n.factorial : ℝ)^3

set_option maxRecDepth 5000 in
lemma hyperCoeff_stirling (n : ℕ) (hn : 0 < n) :
    hyperCoeff n * n / 27^n =
      Real.sqrt 3 / 2 * (Stirling.stirlingSeq (3*n) / Stirling.stirlingSeq n ^ 3) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hexp : Real.exp 1 ≠ 0 := (Real.exp_pos _).ne'
  have hs : Real.sqrt (2*(n:ℝ)) ≠ 0 := by positivity
  have hs3 : Real.sqrt (2*(3*(n:ℝ))) = Real.sqrt 3 * Real.sqrt (2*(n:ℝ)) := by
    rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ 3)]
    congr 1
    ring
  have hp : ((3*(n:ℝ))/Real.exp 1)^(3*n) =
      27^n * ((n:ℝ)/Real.exp 1)^(3*n) := by
    rw [show 3*(n:ℝ)/Real.exp 1 = 3*((n:ℝ)/Real.exp 1) by ring, mul_pow]
    rw [pow_mul]
    norm_num
  have hs_sq : Real.sqrt (2*(n:ℝ))^2 = 2*(n:ℝ) := Real.sq_sqrt (by positivity)
  have hs3_sq : Real.sqrt (3:ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  unfold hyperCoeff Stirling.stirlingSeq
  push_cast
  rw [hs3, hp]
  rw [pow_mul]
  field_simp
  simp only [← div_pow, ← pow_mul]
  rw [Real.sq_sqrt (by positivity)]
  congr 1 <;> ring

set_option maxRecDepth 5000 in
lemma hyperCoeff_limit :
    Tendsto (fun n : ℕ => hyperCoeff n * n / 27^n) atTop
      (𝓝 (Real.sqrt 3 / (2*Real.pi))) := by
  have ht : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 3*n) tendsto_id
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp ht).div
    (Stirling.tendsto_stirlingSeq_sqrt_pi.pow 3) (pow_ne_zero _ hpi)
  have hh := h.const_mul (Real.sqrt 3 / 2)
  have he : Real.sqrt 3 / 2 * (Real.sqrt Real.pi / Real.sqrt Real.pi^3) =
      Real.sqrt 3 / (2*Real.pi) := by
    have hs := Real.sq_sqrt Real.pi_pos.le
    field_simp
    nlinarith
  rw [he] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (hyperCoeff_stirling n hn).symm

set_option maxRecDepth 5000 in
lemma hyperCoeff_recurrence (n : ℕ) :
    ((n:ℝ)+1)^2 * hyperCoeff (n+1) = 3*(3*n+1)*(3*n+2)*hyperCoeff n := by
  unfold hyperCoeff
  rw [show 3*(n+1) = (3*n+2)+1 by omega]
  simp only [Nat.factorial_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

set_option maxRecDepth 5000 in
lemma hyperCoeff_difference (n : ℕ) :
    ((n:ℝ)+1)*hyperCoeff (n+1) - 27*n*hyperCoeff n = 6*hyperCoeff n/(n+1) := by
  have h := hyperCoeff_recurrence n
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  apply (eq_div_iff hn).mpr
  nlinarith

set_option maxRecDepth 5000 in
lemma hyperCoeff_scaled_limit_zero :
    Tendsto (fun n : ℕ => hyperCoeff n / 27^n) atTop (𝓝 0) := by
  have h := hyperCoeff_limit.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp

set_option maxRecDepth 5000 in
noncomputable def lowerCoeff : ℕ → ℝ
  | 0 => 0
  | n+1 => 6*hyperCoeff n/(n+1)

set_option maxRecDepth 5000 in
lemma lowerCoeff_limit :
    Tendsto (fun n : ℕ => lowerCoeff n * n / 27^n) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := hyperCoeff_scaled_limit_zero.const_mul (2/9)
  simp only [mul_zero] at h
  apply h.congr
  intro n
  simp only [lowerCoeff, Nat.cast_add, Nat.cast_one, pow_succ]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

set_option maxRecDepth 5000 in
noncomputable def hyperSeries : PowerSeries ℝ := PowerSeries.mk hyperCoeff
set_option maxRecDepth 5000 in
noncomputable def hyperTheta : PowerSeries ℝ := PowerSeries.mk (fun n => (n:ℝ)*hyperCoeff n)

set_option maxRecDepth 5000 in
lemma hyperTheta_identity :
    (1 - PowerSeries.C 27 * PowerSeries.X) * hyperTheta = PowerSeries.mk lowerCoeff := by
  rw [sub_mul, one_mul, mul_assoc]
  ext n
  cases n with
  | zero => simp [hyperTheta, lowerCoeff]
  | succ n =>
    simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      hyperTheta, PowerSeries.coeff_mk, lowerCoeff, Nat.cast_succ]
    simpa only [mul_assoc] using hyperCoeff_difference n

end A264946Proof

namespace A264946Proof
open MvPolynomial
noncomputable section
set_option maxRecDepth 5000 in
lemma sum_three_add (m a b c : ℕ) : m+a+(m+b)+(m+c)=3*m+(a+b+c) := by omega

set_option maxRecDepth 5000 in
lemma triCoeff_shift (m a b c : ℕ) : triCoeff (m+a) (m+b) (m+c) =
    ((3*m+(a+b+c)).factorial : ℝ) / ((m+a).factorial*(m+b).factorial*(m+c).factorial) := by
  unfold triCoeff
  rw [sum_three_add]

set_option maxRecDepth 5000 in
lemma moment_one_compact (m : ℕ) :
    coeff (exponent3 (2*m+1) (2*m+1) (2*m+1))
      ((X 0+X 1+X 2)*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+1)) =
    (9+27*(m:ℝ))*hyperCoeff m - ((m:ℝ)+1)*hyperCoeff (m+1) := by
  rw [← pow_one (X 0+X 1+X 2), mixed_power_1]
  simp only [triCoeff_shift]
  simp only [hyperCoeff, Nat.mul_add, Nat.mul_one,
    Nat.add_zero, Nat.reduceAdd, Nat.reduceMul]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (m.factorial:ℝ) ≠ 0 := by positivity
  have hm : (m:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

set_option maxRecDepth 5000 in
lemma moment_two_compact (m : ℕ) :
    coeff (exponent3 (2*m+2) (2*m+2) (2*m+2))
      ((X 0+X 1+X 2)^2*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2)) =
    (3+9/2*((m:ℝ)+1))*hyperCoeff (m+1) - ((m:ℝ)+2)/6*hyperCoeff (m+2) := by
  rw [mixed_power_2]
  simp only [triCoeff_shift]
  simp only [hyperCoeff, Nat.mul_add, Nat.mul_one,
    Nat.add_zero, Nat.reduceAdd, Nat.reduceMul]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (m.factorial:ℝ) ≠ 0 := by positivity
  have hm1 : (m:ℝ)+1 ≠ 0 := by positivity
  have hm2 : (m:ℝ)+1+1 ≠ 0 := by positivity
  field_simp
  ring

set_option maxRecDepth 5000 in
lemma moment_three_succ_compact (m : ℕ) :
    coeff (exponent3 (2*m+3) (2*m+3) (2*m+3))
      ((X 0+X 1+X 2)^3*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3)) =
    (108/5+729/10*((m:ℝ)+1))*hyperCoeff (m+1) +
    (1/5-9/5*((m:ℝ)+2))*hyperCoeff (m+2) - ((m:ℝ)+3)/30*hyperCoeff (m+3) := by
  rw [mixed_power_3]
  simp only [triCoeff_shift]
  simp only [hyperCoeff, Nat.mul_add, Nat.mul_one,
    Nat.add_zero, Nat.reduceAdd, Nat.reduceMul]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (m.factorial:ℝ) ≠ 0 := by positivity
  have hm1 : (m:ℝ)+1 ≠ 0 := by positivity
  have hm2 : (m:ℝ)+1+1 ≠ 0 := by positivity
  have hm3 : (m:ℝ)+1+1+1 ≠ 0 := by positivity
  field_simp
  ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section
variable {K : Type*} [CommRing K]

set_option maxRecDepth 5000 in
def momentSeries (u v : K) (i : ℕ) : PowerSeries K :=
  mk (fun m => u^i*v^(3*m+i%3))

set_option maxRecDepth 5000 in
lemma momentSeries_relation (u v : K) (i : ℕ) :
    (1-C (v^3)*X)*momentSeries u v i = C (u^i*v^(i%3)) := by
  ext n
  cases n with
  | zero => simp [momentSeries]
  | succ n =>
    simp only [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul,
      momentSeries, coeff_mk, coeff_C, Nat.succ_ne_zero, if_false]
    rw [show 3*(n+1)+i%3=(3*n+i%3)+3 by omega, pow_add]
    ring

set_option maxRecDepth 5000 in
lemma momentSeries_subst_relation (u v : K) (i : ℕ) (q : PowerSeries K)
    (hq : constantCoeff q = 0) :
    (1-C (v^3)*q)*(momentSeries u v i).subst q = C (u^i*v^(i%3)) := by
  have h := congrArg (fun p : PowerSeries K => p.subst q) (momentSeries_relation u v i)
  have hh := HasSubst.of_constantCoeff_zero hq
  have hone : (1:PowerSeries K).subst q=1 := by rw [← coe_substAlgHom hh, map_one]
  rw [subst_mul hh, subst_sub hh, hone, subst_mul hh, subst_C, subst_X hh, subst_C] at h
  exact h

set_option maxRecDepth 5000 in
lemma momentSeries_cleared (u v : K) (i : ℕ) (q d b : PowerSeries K)
    (hq : constantCoeff q = 0) (he : q*d=b) :
    (d-C (v^3)*b)*(momentSeries u v i).subst q = d*C (u^i*v^(i%3)) := by
  have h := momentSeries_subst_relation u v i q hq
  linear_combination d*h + C (v^3)*((momentSeries u v i).subst q)*he
end
end A264946Proof

namespace A264946Proof
open MvPolynomial
noncomputable section

set_option maxRecDepth 5000 in
def momentScalar (i m : ℕ) : ℝ := constantTerm (laurentU^i*laurentV^(3*m+i%3))

set_option maxRecDepth 5000 in
lemma uv_homogeneous (i k : ℕ) :
    ((X 0+X 1+X 2)^i*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^k).IsHomogeneous (i+2*k) := by
  have hx (j : Fin 3) := isHomogeneous_X (R := ℝ) j
  have hu := ((hx 0).add (hx 1)).add (hx 2)
  have hv := (((hx 0).mul (hx 1)).add ((hx 1).mul (hx 2))).add ((hx 2).mul (hx 0))
  simpa using (hu.pow i).mul (hv.pow k)

set_option maxRecDepth 5000 in
lemma momentScalar_as_coeff (i m n : ℕ) (hdeg : i+2*(3*m+i%3)=3*n) :
    momentScalar i m = coeff (exponent3 n n n)
      ((X 0+X 1+X 2)^i*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+i%3)) := by
  unfold momentScalar laurentU laurentV
  rw [← map_pow, ← map_pow, ← map_mul]
  change (laurentProjection ℝ _).coeff 0 = _
  rw [laurentProjection_constant _ n (by simpa only [hdeg] using uv_homogeneous i (3*m+i%3))]
  congr 1
  ext j
  fin_cases j <;> rfl

set_option maxRecDepth 5000 in
lemma momentScalar_zero (m : ℕ) : momentScalar 0 m = hyperCoeff m := by
  rw [momentScalar_as_coeff 0 m (2*m) (by omega)]
  simp only [pow_zero, one_mul, Nat.zero_mod, Nat.add_zero]
  convert coeff_pair_power_real m m m using 1 <;>
    simp only [triCoeff, hyperCoeff, show m+m+m=3*m by omega, show m+m=2*m by omega] <;> ring

set_option maxRecDepth 5000 in
lemma momentScalar_one (m : ℕ) : momentScalar 1 m =
    (9+27*(m:ℝ))*hyperCoeff m-((m:ℝ)+1)*hyperCoeff (m+1) := by
  rw [momentScalar_as_coeff 1 m (2*m+1) (by omega)]
  simpa using moment_one_compact m

set_option maxRecDepth 5000 in
lemma momentScalar_two (m : ℕ) : momentScalar 2 m =
    (3+9/2*((m:ℝ)+1))*hyperCoeff (m+1)-((m:ℝ)+2)/6*hyperCoeff (m+2) := by
  rw [momentScalar_as_coeff 2 m (2*m+2) (by omega)]
  simpa using moment_two_compact m

set_option maxRecDepth 5000 in
lemma momentScalar_three (m : ℕ) : momentScalar 3 m =
    (108/5+729/10*(m:ℝ))*hyperCoeff m+
    (1/5-9/5*((m:ℝ)+1))*hyperCoeff (m+1)-((m:ℝ)+2)/30*hyperCoeff (m+2) := by
  cases m with
  | zero =>
    rw [momentScalar_as_coeff 3 0 1 (by norm_num)]
    have hs : (X 0+X 1+X 2 : MvPolynomial (Fin 3) ℝ) = ∑ j : Fin 3, X j := by simp [Fin.sum_univ_succ, add_assoc]
    have hd : (exponent3 1 1 1).sum (fun _ m => m)=3 := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      norm_num [Fin.sum_univ_succ]
    have hm : (exponent3 1 1 1).multinomial=6 := by
      rw [← Finsupp.multinomial_of_support_subset (s := Finset.univ) (Finset.subset_univ _)]
      change Nat.multinomial Finset.univ ![1,1,1]=6
      rw [Nat.multinomial_univ_three]
      norm_num
    norm_num [hs, coeff_sum_X_pow_of_fintype, hd, hm, hyperCoeff]
  | succ m =>
    rw [momentScalar_as_coeff 3 (m+1) (2*m+3) (by omega)]
    convert moment_three_succ_compact m using 1 <;> push_cast <;> congr 2 <;> first | omega | ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries Finset
noncomputable section
variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

set_option maxRecDepth 5000 in
def seriesLinear (f : K →ₗ[R] R) (p : PowerSeries K) : PowerSeries R :=
  mk (fun n => f (coeff n p))

set_option maxRecDepth 5000 in
@[simp] lemma coeff_seriesLinear (f : K →ₗ[R] R) (p : PowerSeries K) (n : ℕ) :
    coeff n (seriesLinear f p) = f (coeff n p) := coeff_mk _ _

set_option maxRecDepth 5000 in
lemma seriesLinear_add (f : K →ₗ[R] R) (p q : PowerSeries K) :
    seriesLinear f (p+q) = seriesLinear f p + seriesLinear f q := by ext; simp
set_option maxRecDepth 5000 in
lemma seriesLinear_sub (f : K →ₗ[R] R) (p q : PowerSeries K) :
    seriesLinear f (p-q) = seriesLinear f p - seriesLinear f q := by ext; simp

set_option maxRecDepth 5000 in
lemma seriesLinear_scalar_mul (f : K →ₗ[R] R) (p : PowerSeries R) (q : PowerSeries K) :
    seriesLinear f (p.map (algebraMap R K)*q) = p*seriesLinear f q := by
  ext n
  simp only [coeff_seriesLinear, coeff_mul, map_sum, coeff_map]
  apply sum_congr rfl
  intro i hi
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

set_option maxRecDepth 5000 in
lemma coeff_subst_range_general (p q : PowerSeries K) (hq : constantCoeff q = 0) (n : ℕ) :
    coeff n (p.subst q) = ∑ m ∈ range (n+1), coeff m p * coeff n (q^m) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hq)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro m hm
  by_contra hn
  have hmn : n < m := by simpa using hn
  have he : coeff n (q^m) = 0 := coeff_of_lt_order _
    ((show (n:ℕ∞) < m by exact_mod_cast hmn).trans_le (le_order_pow_of_constantCoeff_eq_zero m hq))
  exact hm (by simp [he])

set_option maxRecDepth 5000 in
lemma seriesLinear_subst (f : K →ₗ[R] R) (p : PowerSeries K) (q : PowerSeries R)
    (hq : constantCoeff q = 0) :
    seriesLinear f (p.subst (q.map (algebraMap R K))) = (seriesLinear f p).subst q := by
  have hq' : constantCoeff (q.map (algebraMap R K)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hq, map_zero]
  ext n
  simp only [coeff_seriesLinear, coeff_subst_range_general _ _ hq',
    coeff_subst_range_general _ _ hq, map_sum, ← map_pow, coeff_map]
  apply sum_congr rfl
  intro m hm
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
end
end A264946Proof

namespace A264946Proof
noncomputable section
variable {K : Type*} [CommRing K]
set_option maxRecDepth 5000 in
def cubeNumeratorValue (u v t : K) : K := -128*t^9*v^3 - 1024*t^8*u^3 + 768*t^8*u^2*v^2 - 192*t^8*u*v^4 + 64*t^8*v^3 + 512*t^7*u^3 - 1536*t^7*u^2*v^2 + 672*t^7*u*v^4 + 3456*t^7*u*v - 88*t^7*v^6 - 864*t^7*v^3 - 3456*t^7 - 128*t^6*u^3*v^3 + 48*t^6*u^2*v^5 + 576*t^6*u^2*v^2 - 48*t^6*u*v^4 - 1728*t^6*u*v - 44*t^6*v^6 + 176*t^6*v^3 + 1728*t^6 - 64*t^5*u^3*v^3 + 256*t^5*u^3 + 24*t^5*u^2*v^5 - 384*t^5*u^2*v^2 + 360*t^5*u*v^4 - 74*t^5*v^6 - 304*t^5*v^3 - 16*t^4*u^3*v^3 - 128*t^4*u^3 + 48*t^4*u^2*v^2 + 192*t^4*u*v^4 - 432*t^4*u*v - 37*t^4*v^6 - 216*t^4*v^3 + 864*t^4 - 8*t^3*u^3*v^3 + 72*t^3*u^2*v^2 + 216*t^3*u*v - 128*t^3*v^3 - 432*t^3 - 16*t^2*u^3 + 10*t^2*v^3 + 8*t*u^3 - 54*t + 27
set_option maxRecDepth 5000 in
def partialE (t : K) : K := (1 - 2*t)^3*(t + 1)^2*(2*t + 1)*(4*t^2 + 2*t + 1)^3
set_option maxRecDepth 5000 in
def partialQ (t : K) : K := (1 - 2*t)^2*(t + 1)^2*(-44*t^2 - 37)*(4*t^2 + 2*t + 1)^3
set_option maxRecDepth 5000 in
def partialA0 (t : K) : K := -2*(1 - 2*t)^2*(t - 2)^3*(2*t + 1)*(4*t^2 + 2*t + 1)^3
set_option maxRecDepth 5000 in
def partialA1 (t : K) : K := 6*t*(1 - 2*t)*(t - 2)^2*(2*t + 1)*(4*t^2 + 2*t + 1)^3
set_option maxRecDepth 5000 in
def partialA2 (t : K) : K := -6*t^2*(t - 2)*(2*t + 1)*(4*t^2 + 2*t + 1)^3
set_option maxRecDepth 5000 in
def partialA3 (t : K) : K := 2*t*(1 - 2*t)^2*(2*t + 1)*(4*t^2 + 2*t + 1)^3
set_option maxRecDepth 5000 in
def partialB0 (t : K) : K := 6*(1 - 2*t)^2*(2*t^2 + t + 2)^2*(4*t^2 + 2*t + 1)^2*(8*t^2 + 7*t + 2)
set_option maxRecDepth 5000 in
def partialB1 (t : K) : K := 6*t*(1 - 2*t)^2*(2*t + 1)*(2*t^2 + t + 2)*(4*t^2 + 2*t + 1)*(4*t^3 - 12*t^2 - 9*t - 2)
set_option maxRecDepth 5000 in
def partialB2 (t : K) : K := -6*t^2*(1 - 2*t)^2*(2*t + 1)^2*(8*t^3 + 3*t + 2)
set_option maxRecDepth 5000 in
def partialB3 (t : K) : K := 6*t*(1 - 2*t)^2*(2*t + 1)^2*(4*t^2 + 2*t + 1)^2

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
lemma partial_numerator_identity (u v t : K) :
  partialE t*cubeNumeratorValue u v t =
    (1-2*t)*((1-2*t)^3-v^3*t^2)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*partialQ t +
    (1-2*t)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*(1-2*t)^3*
      (partialA0 t+partialA1 t*u*v+partialA2 t*u^2*v^2+partialA3 t*u^3) +
    (1-2*t)*((1-2*t)^3-v^3*t^2)*(1+2*t+4*t^2)^3*
      (partialB0 t+partialB1 t*u*v+partialB2 t*u^2*v^2+partialB3 t*u^3) := by
  dsimp [partialE, cubeNumeratorValue, partialQ, partialA0,partialA1,partialA2,partialA3,
    partialB0,partialB1,partialB2,partialB3]
  ring

set_option maxRecDepth 5000 in
lemma cubeNumerator_eq_value (u v : K) : cubeNumerator u v =
    cubeNumeratorValue (PowerSeries.C u) (PowerSeries.C v) PowerSeries.X := by
  simp only [cubeNumerator, cubeNumeratorValue, map_add, map_sub, map_mul, map_pow,
    map_ofNat, map_one, map_neg]
  ring
end
end A264946Proof

namespace A264946Proof
noncomputable section
variable {K : Type*} [CommRing K]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
lemma partial_decomposition (u v t s f0 f1 f2 f3 g0 g1 g2 g3 : K)
    (hd : IsUnit ((1-2*t)*((1-2*t)^3-v^3*t^2)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)))
    (hs : (1-2*t)*((1-2*t)^3-v^3*t^2)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*s = cubeNumeratorValue u v t)
    (hf0 : ((1-2*t)^3-v^3*t^2)*f0=(1-2*t)^3)
    (hf1 : ((1-2*t)^3-v^3*t^2)*f1=(1-2*t)^3*u*v)
    (hf2 : ((1-2*t)^3-v^3*t^2)*f2=(1-2*t)^3*u^2*v^2)
    (hf3 : ((1-2*t)^3-v^3*t^2)*f3=(1-2*t)^3*u^3)
    (hg0 : ((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*g0=(1+2*t+4*t^2)^3)
    (hg1 : ((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*g1=(1+2*t+4*t^2)^3*u*v)
    (hg2 : ((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*g2=(1+2*t+4*t^2)^3*u^2*v^2)
    (hg3 : ((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*g3=(1+2*t+4*t^2)^3*u^3) :
    partialE t*s = partialQ t + partialA0 t*f0 + partialA1 t*f1 + partialA2 t*f2 + partialA3 t*f3 +
      partialB0 t*g0 + partialB1 t*g1 + partialB2 t*g2 + partialB3 t*g3 := by
  apply hd.mul_left_cancel
  calc
    _ = partialE t*((1-2*t)*((1-2*t)^3-v^3*t^2)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*s) := by ring
    _ = partialE t*cubeNumeratorValue u v t := by rw [hs]
    _ = _ := by
      rw [partial_numerator_identity]
      linear_combination
        -((1-2*t)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2))*partialA0 t*hf0 +
        -((1-2*t)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2))*partialA1 t*hf1 +
        -((1-2*t)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2))*partialA2 t*hf2 +
        -((1-2*t)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2))*partialA3 t*hf3 +
        -((1-2*t)*((1-2*t)^3-v^3*t^2))*partialB0 t*hg0 +
        -((1-2*t)*((1-2*t)^3-v^3*t^2))*partialB1 t*hg1 +
        -((1-2*t)*((1-2*t)^3-v^3*t^2))*partialB2 t*hg2 +
        -((1-2*t)*((1-2*t)^3-v^3*t^2))*partialB3 t*hg3
end
end A264946Proof

namespace A264946Proof
open Filter Finset
open scoped Topology

set_option maxRecDepth 5000 in
theorem positive_triangular_limit (w : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (c : ℝ)
    (hw : ∀ n m, 0 ≤ w n m)
    (hcol : ∀ m, Tendsto (fun n => w n m) atTop (𝓝 0))
    (hrow : Tendsto (fun n => ∑ m ∈ range (n+1), w n m) atTop (𝓝 1))
    (hf : Tendsto f atTop (𝓝 c)) :
    Tendsto (fun n => ∑ m ∈ range (n+1), w n m * f m) atTop (𝓝 c) := by
  have herr : Tendsto (fun n => ∑ m ∈ range (n+1), w n m * (f m-c)) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp hf (ε/4) (by positivity)
    have hprefix : Tendsto (fun n => ∑ m ∈ range M, w n m * |f m-c|) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (range M) (fun m _ => (hcol m).mul_const |f m-c|)
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hprefix (ε/2) (by positivity)
    obtain ⟨L,hL⟩ := eventually_atTop.mp (hrow.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)))
    refine ⟨max M (max N L),fun n hn => ?_⟩
    have hnM : M ≤ n := le_trans (le_max_left _ _) hn
    have hnN : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hnL : L ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have he : n+1 = M+(n+1-M) := by omega
    have hsmall : ∑ m ∈ range M, w n m * |f m-c| < ε/2 := by
      have hh := hN n hnN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sum_nonneg (fun m _ => mul_nonneg (hw n m) (abs_nonneg _)))] at hh
      exact hh
    have htail : ∑ k ∈ range (n+1-M), w n (M+k)*|f (M+k)-c| ≤
        ε/4 * ∑ k ∈ range (n+1-M), w n (M+k) := by
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      have hk' := hM (M+k) (by omega)
      rw [Real.dist_eq] at hk'
      nlinarith [hw n (M+k)]
    have hmass : ∑ k ∈ range (n+1-M), w n (M+k) < 2 := by
      have htotal := hL n hnL
      rw [he, sum_range_add] at htotal
      have hpos : 0 ≤ ∑ k ∈ range M, w n k := sum_nonneg (fun k _ => hw n k)
      linarith
    rw [Real.dist_eq, sub_zero]
    calc
      |∑ m ∈ range (n+1), w n m*(f m-c)|
          ≤ ∑ m ∈ range (n+1), |w n m*(f m-c)| := abs_sum_le_sum_abs _ _
      _ = ∑ m ∈ range (n+1), w n m*|f m-c| := by
        apply sum_congr rfl
        intro m _
        rw [abs_mul, abs_of_nonneg (hw n m)]
      _ = (∑ m ∈ range M, w n m*|f m-c|) +
          ∑ k ∈ range (n+1-M), w n (M+k)*|f (M+k)-c| := by nth_rw 1 [he]; rw [sum_range_add]
      _ < ε := by nlinarith
  have h := herr.add (hrow.mul_const c)
  simp only [zero_add, one_mul] at h
  apply h.congr
  intro n
  rw [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  ring
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section

private abbrev PS := PowerSeries ℝ
set_option maxRecDepth 5000 in
noncomputable def negLogSeries : PS := mk (fun n => (n:ℝ)⁻¹)

set_option maxRecDepth 5000 in
lemma negLogSeries_constant : constantCoeff negLogSeries = 0 := by
  simp [negLogSeries, ← coeff_zero_eq_constantCoeff_apply]

set_option maxRecDepth 5000 in
lemma negLogSeries_derivative : (1-X) * derivative ℝ negLogSeries = 1 := by
  rw [sub_mul, one_mul]
  ext n
  cases n with
  | zero =>
    simp only [map_sub, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul, map_one, sub_zero]
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [coeff_derivative, negLogSeries]
  | succ n =>
    simp only [map_sub, coeff_succ_X_mul, coeff_derivative, negLogSeries, coeff_mk,
      coeff_one, Nat.succ_ne_zero, if_false]
    have hn1 : (n:ℝ)+1 ≠ 0 := by positivity
    have hn2 : (n:ℝ)+1+1 ≠ 0 := by positivity
    simp [hn1, hn2]

set_option maxRecDepth 5000 in
lemma negLog_subst_derivative (q : PS) (hq : constantCoeff q = 0) :
    (1-q) * derivative ℝ (negLogSeries.subst q) = derivative ℝ q := by
  have hq' : HasSubst q := HasSubst.of_constantCoeff_zero hq
  have hh := congrArg (substAlgHom hq') negLogSeries_derivative
  simp only [map_mul, map_sub, map_one, substAlgHom_X, coe_substAlgHom] at hh
  rw [derivative_subst hq', ← mul_assoc, hh, one_mul]

set_option maxRecDepth 5000 in
lemma linear_negLog_derivative (a : ℝ) :
    (1-C a*X) * derivative ℝ (negLogSeries.subst (C a*X)) = C a := by
  have h := negLog_subst_derivative (C a*X) (by simp)
  simpa using h

set_option maxRecDepth 5000 in
lemma series_ne_zero_of_constant_one {f : PS} (h : constantCoeff f = 1) : f ≠ 0 := by
  intro he
  rw [he, map_zero] at h
  norm_num at h

set_option maxRecDepth 5000 in
lemma negLog_alpha (q : PS) (hq0 : constantCoeff q = 0)
    (hq : q*(1-2*X)^3 = 27*X^2) :
    negLogSeries.subst q = negLogSeries.subst (8*X) +
      2*negLogSeries.subst (-X) - 3*negLogSeries.subst (2*X) := by
  have hd := negLog_subst_derivative q hq0
  have he := congrArg (derivative ℝ) hq
  have hd2 : derivative ℝ (2:PS) = 0 := (derivative ℝ).map_natCast 2
  have hd3 : derivative ℝ (3:PS) = 0 := (derivative ℝ).map_natCast 3
  have hd27 : derivative ℝ (27:PS) = 0 := (derivative ℝ).map_natCast 27
  simp [derivative_pow, Derivation.leibniz, hd2, hd27] at he
  have hf : (1-q)*(1-2*X)^3 = (1-8*X)*(1+X)^2 := by
    linear_combination -hq
  have hn1 : (1+X : PS) ≠ 0 := series_ne_zero_of_constant_one (by simp)
  have hnT : ((1-8*X)*(1+X)*(1-2*X) : PS) ≠ 0 :=
    series_ne_zero_of_constant_one (by simp)
  have hder : derivative ℝ (negLogSeries.subst q) * ((1-8*X)*(1+X)*(1-2*X)) = 54*X := by
    apply mul_right_cancel₀ hn1
    linear_combination (1-2*X)^4*hd + (1-2*X)*he + 6*hq -
      derivative ℝ (negLogSeries.subst q)*(1-2*X)*hf
  have h8 := linear_negLog_derivative 8
  have hm := linear_negLog_derivative (-1)
  have h2 := linear_negLog_derivative 2
  have hc8 : C (8:ℝ) = (8:PS) := map_natCast _ 8
  have hc2 : C (2:ℝ) = (2:PS) := map_natCast _ 2
  rw [hc8] at h8
  rw [hc2] at h2
  norm_num at hm
  have hright : derivative ℝ (negLogSeries.subst (8*X) +
      2*negLogSeries.subst (-X) - 3*negLogSeries.subst (2*X)) *
      ((1-8*X)*(1+X)*(1-2*X)) = 54*X := by
    simp [Derivation.leibniz, hd2, hd3]
    linear_combination (1+X)*(1-2*X)*h8 + 2*(1-8*X)*(1-2*X)*hm -
      3*(1-8*X)*(1+X)*h2
  apply derivative.ext (mul_right_cancel₀ hnT (hder.trans hright.symm))
  have hc : ∀ q : PS, constantCoeff q = 0 → constantCoeff (negLogSeries.subst q) = 0 := by
    intro q hq
    exact constantCoeff_subst_eq_zero hq negLogSeries negLogSeries_constant
  simp [hc q hq0, hc (8*X) (by simp), hc (-X) (by simp), hc (2*X) (by simp)]
end
end A264946Proof

namespace A264946Proof
open PowerSeries Finset Filter
open scoped Topology
noncomputable section

set_option maxRecDepth 5000 in
abbrev PSReal := PowerSeries ℝ

set_option maxRecDepth 5000 in
def geomTwo : PSReal := rescale 2 (invOneSubPow ℝ 1).val
set_option maxRecDepth 5000 in
def alphaNorm : PSReal := 27*X^2*geomTwo^3

set_option maxRecDepth 5000 in
lemma geomTwo_pow (m : ℕ) : geomTwo^m = rescale 2 (invOneSubPow ℝ m).val := by
  induction m with
  | zero => simp [invOneSubPow_zero]
  | succ m ih =>
    rw [pow_succ, ih]
    unfold geomTwo
    rw [← map_mul, ← Units.val_mul, ← invOneSubPow_add]

set_option maxRecDepth 5000 in
lemma geomTwo_inverse : geomTwo*(1-2*X) = 1 := by
  have h := congrArg (rescale (2:ℝ)) (invOneSubPow ℝ 1).val_inv
  have hc : C (2:ℝ) = (2:PSReal) := map_natCast _ 2
  rw [map_mul, map_one] at h
  simp only [invOneSubPow_inv_eq_one_sub_pow, map_pow, pow_one, map_sub, map_one, rescale_X, hc] at h
  exact h

set_option maxRecDepth 5000 in
lemma alphaNorm_constant : constantCoeff alphaNorm = 0 := by simp [alphaNorm]

set_option maxRecDepth 5000 in
lemma alphaNorm_relation : alphaNorm*(1-2*X)^3 = 27*X^2 := by
  calc
    _ = 27*X^2*(geomTwo*(1-2*X))^3 := by unfold alphaNorm; ring
    _ = _ := by rw [geomTwo_inverse]; ring

set_option maxRecDepth 5000 in
lemma alphaNorm_pow_shift (m n : ℕ) (hm : 0 < m) :
    coeff (n+2*m) (alphaNorm^m) =
      (27:ℝ)^m * 2^n * ((3*m-1+n).choose (3*m-1) : ℝ) := by
  have hh : 0 < 3*m := by omega
  unfold alphaNorm
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  rw [geomTwo_pow, invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℝ (3*m) hh]
  have hc : (27:PSReal)^m = C ((27:ℝ)^m) := by rw [map_pow]; congr 1
  rw [hc]
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul, coeff_rescale, coeff_mk]
  ring

set_option maxRecDepth 5000 in
lemma alphaNorm_coeff_nonneg (n m : ℕ) : 0 ≤ coeff n (alphaNorm^m) := by
  by_cases hm : m = 0
  · subst m
    simp only [pow_zero, coeff_one]
    split_ifs <;> norm_num
  by_cases hn : 2*m ≤ n
  · obtain ⟨k,rfl⟩ : ∃ k, n=k+2*m := ⟨n-2*m, by omega⟩
    rw [alphaNorm_pow_shift m k (by omega)]
    positivity
  · have hp : alphaNorm^m = (27:PSReal)^m * (X^(2*m)*geomTwo^(3*m)) := by
      unfold alphaNorm
      simp only [mul_pow, ← pow_mul]
      ring
    rw [hp]
    have hc : (27:PSReal)^m = C ((27:ℝ)^m) := by rw [map_pow]; congr 1
    rw [hc, coeff_C_mul, coeff_X_pow_mul', if_neg hn, mul_zero]

set_option maxRecDepth 5000 in
lemma coeff_subst_range (f q : PSReal) (hq : constantCoeff q = 0) (n : ℕ) :
    coeff n (f.subst q) = ∑ m ∈ range (n+1), coeff m f * coeff n (q^m) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hq)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro m hm
  by_contra hn
  have hmn : n < m := by simpa using hn
  have he : coeff n (q^m) = 0 := coeff_of_lt_order _
    ((show (n:ℕ∞) < m by exact_mod_cast hmn).trans_le (le_order_pow_of_constantCoeff_eq_zero m hq))
  exact hm (by simp [he])

set_option maxRecDepth 5000 in
lemma coeff_linear_negLog (a : ℝ) (n : ℕ) :
    coeff n (negLogSeries.subst (C a*X)) = a^n/(n:ℝ) := by
  have h := rescale_eq_subst a negLogSeries
  rw [smul_eq_C_mul] at h
  rw [← h, coeff_rescale]
  simp [negLogSeries, div_eq_mul_inv]

set_option maxRecDepth 5000 in
lemma coeff_negLog_alphaNorm (n : ℕ) :
    coeff n (negLogSeries.subst alphaNorm) =
      ((8:ℝ)^n+2*(-1)^n-3*2^n)/(n:ℝ) := by
  rw [negLog_alpha alphaNorm alphaNorm_constant alphaNorm_relation]
  have hc8 : C (8:ℝ) = (8:PSReal) := map_natCast _ 8
  have hc2 : C (2:ℝ) = (2:PSReal) := map_natCast _ 2
  have hcm : C (-1:ℝ)*X = (-X:PSReal) := by simp
  have hc3 : C (3:ℝ) = (3:PSReal) := map_natCast _ 3
  rw [← hc8, ← hc2, ← hc3, ← hcm]
  simp only [map_sub, map_add, coeff_C_mul, coeff_linear_negLog]
  ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries Filter Finset
open scoped Topology
noncomputable section

set_option maxRecDepth 5000 in
lemma alphaNorm_column_limit (m : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)*coeff n (alphaNorm^m)/(8:ℝ)^n) atTop (𝓝 0) := by
  by_cases hm : m = 0
  · subst m
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [coeff_one, hn.ne']
  have hm' : 0 < m := by omega
  apply (tendsto_add_atTop_iff_nat (2*m)).mp
  let C : ℝ := 27^m*2^(3*m-1)/8^(2*m)
  have ht : Tendsto (fun n : ℕ => C*((n:ℝ)+2*m)*(1/2:ℝ)^n) atTop (𝓝 0) := by
    have h1 := tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)).const_mul (2*(m:ℝ))
    have h := (h1.add h2).const_mul C
    convert h using 1 <;> try simp
    ext n
    ring
  apply squeeze_zero' (Eventually.of_forall (fun n => by
    have := alphaNorm_coeff_nonneg (n+2*m) m
    positivity)) _ ht
  filter_upwards [] with n
  rw [alphaNorm_pow_shift m n hm']
  have hchoose : (((3*m-1+n).choose (3*m-1) : ℕ):ℝ) ≤ (2:ℝ)^(3*m-1+n) := by
    exact_mod_cast Nat.choose_le_two_pow (3*m-1+n) (3*m-1)
  calc
    _ ≤ ((n:ℝ)+2*m)*(27^m*2^n*2^(3*m-1+n))/(8:ℝ)^(n+2*m) := by
      push_cast
      gcongr
    _ = C*((n:ℝ)+2*m)*(1/2:ℝ)^n := by
      have hp : (2:ℝ)^n*2^n/8^n = (1/2:ℝ)^n := by rw [← mul_pow, ← div_pow]; norm_num
      rw [pow_add, pow_add]
      calc
        _ = C*((n:ℝ)+2*m)*((2:ℝ)^n*2^n/8^n) := by dsimp [C]; ring
        _ = _ := by rw [hp]

set_option maxRecDepth 5000 in
def alphaWeight (n m : ℕ) : ℝ := (n:ℝ)*coeff n (alphaNorm^m)/8^n/(m:ℝ)

set_option maxRecDepth 5000 in
lemma alphaWeight_nonneg (n m : ℕ) : 0 ≤ alphaWeight n m := by
  unfold alphaWeight
  have h := alphaNorm_coeff_nonneg n m
  positivity

set_option maxRecDepth 5000 in
lemma alphaWeight_column (m : ℕ) : Tendsto (fun n => alphaWeight n m) atTop (𝓝 0) := by
  simpa [alphaWeight] using (alphaNorm_column_limit m).div_const (m:ℝ)

set_option maxRecDepth 5000 in
lemma alphaWeight_row (n : ℕ) (hn : 0 < n) :
    (∑ m ∈ range (n+1), alphaWeight n m) =
      1 + 2*(-(1/8:ℝ))^n-3*(1/4:ℝ)^n := by
  have h := coeff_subst_range negLogSeries alphaNorm alphaNorm_constant n
  simp only [negLogSeries, coeff_mk] at h
  have hh := coeff_negLog_alphaNorm n
  unfold negLogSeries at hh
  rw [h] at hh
  have hn' : (n:ℝ) ≠ 0 := by positivity
  calc
    _ = (n:ℝ)/8^n * (∑ m ∈ range (n+1), (m:ℝ)⁻¹*coeff n (alphaNorm^m)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro m _
      simp [alphaWeight, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [hh]
      rw [show (-(1/8:ℝ)) = (-1:ℝ)/8 by ring, div_pow,
        show (1/4:ℝ) = 2/8 by norm_num, div_pow]
      field_simp

set_option maxRecDepth 5000 in
lemma alphaWeight_row_limit :
    Tendsto (fun n => ∑ m ∈ range (n+1), alphaWeight n m) atTop (𝓝 1) := by
  have h1 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |-(1/8:ℝ)|<1)).const_mul 2
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ)<1)).const_mul 3
  have h := (h1.const_add 1).sub h2
  simp only [mul_zero, add_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (alphaWeight_row n hn).symm

set_option maxRecDepth 5000 in
lemma alpha_coefficient_transfer (p : PSReal) (c : ℝ)
    (hp : Tendsto (fun m => coeff m p*(m:ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)*coeff n (p.subst alphaNorm)/8^n) atTop (𝓝 c) := by
  have h := positive_triangular_limit alphaWeight (fun m => coeff m p*(m:ℝ)) c
    alphaWeight_nonneg alphaWeight_column alphaWeight_row_limit hp
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [coeff_subst_range p alphaNorm alphaNorm_constant, Finset.mul_sum, Finset.sum_div]
  apply sum_congr rfl
  intro m _
  by_cases hm : m = 0
  · subst m
    simp [alphaWeight, coeff_one, hn.ne']
  · unfold alphaWeight
    have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm
    field_simp
end
end A264946Proof

namespace A264946Proof
open PowerSeries Filter
open scoped Topology
noncomputable section

set_option maxRecDepth 5000 in
def normalizedHyperSeries : PowerSeries ℝ := mk (fun m => hyperCoeff m / 27^m)
set_option maxRecDepth 5000 in
def normalizedLowerSeries : PowerSeries ℝ := mk (fun m => lowerCoeff m / 27^m)

set_option maxRecDepth 5000 in
lemma dominant_hyper_limit :
    Tendsto (fun n : ℕ => (n:ℝ)*coeff n (normalizedHyperSeries.subst alphaNorm)/8^n)
      atTop (𝓝 (Real.sqrt 3/(2*Real.pi))) := by
  apply alpha_coefficient_transfer
  convert hyperCoeff_limit using 1
  ext m
  simp only [normalizedHyperSeries, coeff_mk]
  ring

set_option maxRecDepth 5000 in
lemma lower_hyper_limit :
    Tendsto (fun n : ℕ => (n:ℝ)*coeff n (normalizedLowerSeries.subst alphaNorm)/8^n)
      atTop (𝓝 0) := by
  apply alpha_coefficient_transfer
  convert lowerCoeff_limit using 1
  ext m
  simp only [normalizedLowerSeries, coeff_mk]
  ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries Filter Finset
open scoped Topology
noncomputable section

set_option maxRecDepth 5000 in
lemma geometric_convolution_limit (b : ℕ → ℝ) (c r : ℝ)
    (hb : Tendsto b atTop (𝓝 c)) (hr : |r| < 1) :
    Tendsto (fun n : ℕ => ∑ k ∈ range (n+1),
      r^k * ((n:ℝ)+1)/((n-k:ℕ)+1) * b (n-k)) atTop (𝓝 (c/(1-r))) := by
  obtain ⟨M,hMpos,hM⟩ := (Metric.isBounded_range_of_tendsto b hb).exists_pos_norm_le
  let F : ℕ → ℕ → ℝ := fun n k =>
    if k ≤ n then r^k * ((n:ℝ)+1)/((n-k:ℕ)+1) * b (n-k) else 0
  have hpoint : ∀ k, Tendsto (fun n => F n k) atTop (𝓝 (r^k*c)) := by
    intro k
    have ht : Tendsto (fun n : ℕ => ((n-k:ℕ):ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => by dsimp; linarith)
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_sub_atTop_nat k))
    have hratio := (tendsto_const_nhds.div_atTop ht :
      Tendsto (fun n : ℕ => (k:ℝ)/(((n-k:ℕ):ℝ)+1)) atTop (𝓝 0))
    have h := ((hratio.const_add 1).const_mul (r^k)).mul (hb.comp (tendsto_sub_atTop_nat k))
    simp only [add_zero, mul_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    dsimp [F]
    rw [if_pos hn]
    have hnk : ((n-k:ℕ):ℝ) = (n:ℝ)-k := Nat.cast_sub hn
    rw [hnk]
    have hpos : (n:ℝ)-(k:ℝ)+1 ≠ 0 := by
      have : (k:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    field_simp <;> ring
  have hsum : Summable (fun k : ℕ => M*((k:ℝ)+1)*|r|^k) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖|r|‖ < 1 by simpa using hr)
    have h2 := summable_geometric_of_abs_lt_one (show abs (abs r) < 1 by simpa using hr)
    apply ((h1.add h2).mul_left M).congr
    intro k
    ring
  have hbound : ∀ n k, ‖F n k‖ ≤ M*((k:ℝ)+1)*|r|^k := by
    intro n k
    by_cases hk : k ≤ n
    · have hd : (0:ℝ) < ((n-k:ℕ):ℝ)+1 := by positivity
      have hnke : (n:ℝ)+1 = ((n-k:ℕ):ℝ)+1+(k:ℝ) := by rw [Nat.cast_sub hk]; ring
      have hbnd := hM (b (n-k)) ⟨n-k,rfl⟩
      have hrat : ((n:ℝ)+1)/(((n-k:ℕ):ℝ)+1) ≤ (k:ℝ)+1 := by
        rw [div_le_iff₀ hd, hnke]
        nlinarith [Nat.cast_nonneg (α := ℝ) (n-k)]
      simp only [F, if_pos hk, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ)+1 by positivity), abs_of_pos hd]
      rw [Real.norm_eq_abs] at hbnd
      calc
        _ = |r|^k * (((n:ℝ)+1)/(((n-k:ℕ):ℝ)+1)) * |b (n-k)| := by ring
        _ ≤ |r|^k * ((k:ℝ)+1) * M := by gcongr
        _ = _ := by ring
    · simp only [F, if_neg hk, norm_zero]
      positivity
  have ht := tendsto_tsum_of_dominated_convergence hsum hpoint (Eventually.of_forall hbound)
  have hs : (∑' k : ℕ, r^k*c) = c/(1-r) := by
    rw [tsum_mul_right, tsum_geometric_of_abs_lt_one hr]
    ring
  rw [hs] at ht
  apply ht.congr
  intro n
  rw [tsum_eq_sum (s := range (n+1)) (fun k hk => by simp [F, show ¬ k ≤ n by simpa using hk])]
  apply sum_congr rfl
  intro k hk
  simp [F, show k ≤ n by simpa using hk]

set_option maxRecDepth 5000 in
lemma normalization_succ {f : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n : ℕ => (n:ℝ)*f n/8^n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*f n/8^n) atTop (𝓝 c) := by
  have hz := h.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := h.add hz
  simp only [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp <;> ring

set_option maxRecDepth 5000 in
lemma normalization_of_succ {f : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n : ℕ => ((n:ℝ)+1)*f n/8^n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)*f n/8^n) atTop (𝓝 c) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hz := h.div_atTop ht
  have hh := h.sub hz
  simp only [sub_zero] at hh
  apply hh.congr
  intro n
  have hn' : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp <;> ring

set_option maxRecDepth 5000 in
lemma coeff_geometric_mul_limit (p : PowerSeries ℝ) (r c : ℝ) (hr : |r| < 8)
    (hp : Tendsto (fun n : ℕ => (n:ℝ)*coeff n p/8^n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)*coeff n ((mk (fun k => r^k))*p)/8^n)
      atTop (𝓝 (c/(1-r/8))) := by
  have hr' : |r/8| < 1 := by rw [abs_div]; norm_num; linarith
  have h := geometric_convolution_limit (fun n : ℕ => ((n:ℝ)+1)*coeff n p/8^n) c (r/8)
    (normalization_succ hp) hr'
  apply normalization_of_succ
  apply h.congr
  intro n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk]
  rw [Finset.mul_sum, Finset.sum_div]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa using hk
  have hden : ((n-k:ℕ):ℝ)+1 ≠ 0 := by positivity
  have hpow : (8:ℝ)^n = 8^k*8^(n-k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [div_pow, hpow]
  field_simp <;> ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries Filter
open scoped Topology
noncomputable section

set_option maxRecDepth 5000 in
def CoeffLimit (p : PowerSeries ℝ) (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n:ℝ)*coeff n p/8^n) atTop (𝓝 c)

set_option maxRecDepth 5000 in
lemma CoeffLimit.add {p q : PowerSeries ℝ} {a b : ℝ}
    (hp : CoeffLimit p a) (hq : CoeffLimit q b) : CoeffLimit (p+q) (a+b) := by
  unfold CoeffLimit at *
  convert Filter.Tendsto.add hp hq using 1
  ext n
  simp only [map_add]
  ring

set_option maxRecDepth 5000 in
lemma CoeffLimit.sub {p q : PowerSeries ℝ} {a b : ℝ}
    (hp : CoeffLimit p a) (hq : CoeffLimit q b) : CoeffLimit (p-q) (a-b) := by
  unfold CoeffLimit at *
  convert Filter.Tendsto.sub hp hq using 1
  ext n
  simp only [map_sub]
  ring

set_option maxRecDepth 5000 in
lemma CoeffLimit.C_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a) (c : ℝ) :
    CoeffLimit (C c*p) (c*a) := by
  unfold CoeffLimit at *
  convert hp.const_mul c using 1
  ext n
  simp only [coeff_C_mul]
  ring

set_option maxRecDepth 5000 in
lemma CoeffLimit.X_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a) :
    CoeffLimit (X*p) (a/8) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := (normalization_succ hp).div_const 8
  apply h.congr
  intro n
  simp only [Nat.cast_add, Nat.cast_one, coeff_succ_X_mul, pow_add, pow_one]
  ring

set_option maxRecDepth 5000 in
lemma CoeffLimit.of_X_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit (X*p) a) :
    CoeffLimit p (8*a) := by
  have h := ((tendsto_add_atTop_iff_nat 1).mpr hp).const_mul 8
  apply normalization_of_succ
  apply h.congr
  intro n
  simp only [Nat.cast_add, Nat.cast_one, coeff_succ_X_mul, pow_add, pow_one]
  field_simp

set_option maxRecDepth 5000 in
lemma CoeffLimit.geom_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a)
    (r : ℝ) (hr : |r| < 8) : CoeffLimit (mk (fun k => r^k)*p) (a/(1-r/8)) :=
  coeff_geometric_mul_limit p r a hr hp

set_option maxRecDepth 5000 in
lemma CoeffLimit.invOneSubTwo_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a) :
    CoeffLimit (geomTwo*p) (a/(1-2/8)) := by
  have he : geomTwo = mk (fun k => (2:ℝ)^k) := by
    ext k
    simp [geomTwo, coeff_rescale, invOneSubPow_val_succ_eq_mk_add_choose ℝ 0]
  rw [he]
  exact hp.geom_mul 2 (by norm_num)

set_option maxRecDepth 5000 in
lemma CoeffLimit.X_pow_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a) (k : ℕ) :
    CoeffLimit (X^k*p) (a/8^k) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    simpa only [pow_succ, mul_assoc, mul_left_comm, div_div] using ih.X_mul

set_option maxRecDepth 5000 in
lemma CoeffLimit.polynomial_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a)
    (P : Polynomial ℝ) :
    CoeffLimit (P.eval₂ C X * p) (P.eval (1/8) * a) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simpa only [Polynomial.eval₂_add, Polynomial.eval_add, add_mul] using hP.add hQ
  | monomial k c =>
    convert (hp.X_pow_mul k).C_mul c using 1
    · simp [Polynomial.eval₂_monomial, mul_assoc]
    · simp only [Polynomial.eval_monomial, one_div_pow]
      ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries Filter
open scoped Topology
noncomputable section

set_option maxRecDepth 5000 in
def dominantPolynomial : Polynomial ℝ :=
  6*Polynomial.X^2*(10*Polynomial.X^3-114*Polynomial.X^2+120*Polynomial.X+1)
set_option maxRecDepth 5000 in
def lowerPolynomial : Polynomial ℝ :=
  (46*Polynomial.X^4-374*Polynomial.X^3+330*Polynomial.X^2+22*Polynomial.X+1)*
    (1-2*Polynomial.X)
set_option maxRecDepth 5000 in
def dominantShift : PowerSeries ℝ :=
  dominantPolynomial.eval₂ C X *
    (geomTwo*(geomTwo*normalizedHyperSeries.subst alphaNorm)) -
  lowerPolynomial.eval₂ C X *
    (mk (fun k => (-1:ℝ)^k)*(mk (fun k => (-1:ℝ)^k)*normalizedLowerSeries.subst alphaNorm))

set_option maxRecDepth 5000 in
lemma dominantShift_limit :
    CoeffLimit dominantShift (1215/512*(Real.sqrt 3/(2*Real.pi))) := by
  have hf : CoeffLimit (normalizedHyperSeries.subst alphaNorm) (Real.sqrt 3/(2*Real.pi)) :=
    dominant_hyper_limit
  have hg : CoeffLimit (normalizedLowerSeries.subst alphaNorm) 0 := lower_hyper_limit
  have h1 := (hf.invOneSubTwo_mul.invOneSubTwo_mul).polynomial_mul dominantPolynomial
  have h2 := ((hg.geom_mul (-1) (by norm_num)).geom_mul (-1) (by norm_num)).polynomial_mul lowerPolynomial
  convert h1.sub h2 using 1
  · rfl
  · norm_num [dominantPolynomial, lowerPolynomial, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow]
    ring

set_option maxRecDepth 5000 in
lemma CoeffLimit.constant (c : ℝ) : CoeffLimit (C c) 0 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [coeff_C, hn.ne']

set_option maxRecDepth 5000 in
lemma CoeffLimit.tail {p : PowerSeries ℝ} {c : ℝ} (hp : CoeffLimit p c) :
    CoeffLimit (mk (fun n => coeff (n+1) p)) (8*c) := by
  have hh := hp.sub (CoeffLimit.constant (coeff 0 p))
  simp only [sub_zero] at hh
  have he : p-C (coeff 0 p) = X*mk (fun n => coeff (n+1) p) := by
    ext n
    cases n <;> simp [coeff_succ_X_mul, coeff_C]
  rw [he] at hh
  exact hh.of_X_mul

set_option maxRecDepth 5000 in
lemma CoeffLimit.shift {p : PowerSeries ℝ} {c : ℝ} (hp : CoeffLimit p c) (k : ℕ) :
    CoeffLimit (mk (fun n => coeff (n+k) p)) (8^k*c) := by
  induction k with
  | zero => simpa only [CoeffLimit, Nat.add_zero, coeff_mk, pow_zero, one_mul] using hp
  | succ k ih =>
    convert ih.tail using 1
    · ext n; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · ring

set_option maxRecDepth 5000 in
def dominantSequence (n : ℕ) : ℝ := coeff (n+3) dominantShift

set_option maxRecDepth 5000 in
lemma dominantSequence_limit :
    Tendsto (fun n : ℕ => (n:ℝ)*dominantSequence n/8^n) atTop
      (𝓝 (1215*(Real.sqrt 3/(2*Real.pi)))) := by
  have h := dominantShift_limit.shift 3
  simpa only [CoeffLimit, coeff_mk, dominantSequence,
    show (8:ℝ)^3*(1215/512*(Real.sqrt 3/(2*Real.pi)))=1215*(Real.sqrt 3/(2*Real.pi)) by ring] using h
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section

set_option maxRecDepth 5000 in
def alphaPull : PowerSeries ℝ := X^2*geomTwo^3
set_option maxRecDepth 5000 in
def baseA : PowerSeries ℝ := 1+2*X+4*X^2
set_option maxRecDepth 5000 in
def betaPull : PowerSeries ℝ := X^2*(1+2*X)^2*(baseA⁻¹)^3

set_option maxRecDepth 5000 in
lemma alphaPull_constant : constantCoeff alphaPull = 0 := by simp [alphaPull]
set_option maxRecDepth 5000 in
lemma betaPull_constant : constantCoeff betaPull = 0 := by simp [betaPull]
set_option maxRecDepth 5000 in
lemma alphaPull_relation : alphaPull*(1-2*X)^3=X^2 := by
  unfold alphaPull
  calc
    _ = X^2*(geomTwo*(1-2*X))^3 := by ring
    _ = _ := by rw [geomTwo_inverse]; ring
set_option maxRecDepth 5000 in
lemma betaPull_relation : betaPull*baseA^3=X^2*(1+2*X)^2 := by
  unfold betaPull
  calc
    _ = X^2*(1+2*X)^2*(baseA⁻¹*baseA)^3 := by ring
    _ = _ := by rw [PowerSeries.inv_mul_cancel _ (by simp [baseA])]; ring

variable {K : Type*} [CommRing K] [Algebra ℝ K]

set_option maxRecDepth 5000 in
lemma map_constant_zero (q : PowerSeries ℝ) (hq : constantCoeff q=0) :
    constantCoeff (q.map (algebraMap ℝ K))=0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hq, map_zero]

set_option maxRecDepth 5000 in
lemma alphaMoment_relation (u v : K) (i : ℕ) :
    ((1-2*X)^3-C (v^3)*X^2)*
      (momentSeries u v i).subst (alphaPull.map (algebraMap ℝ K)) =
      (1-2*X)^3*C (u^i*v^(i%3)) := by
  apply momentSeries_cleared
  · exact map_constant_zero _ alphaPull_constant
  · have h := congrArg (PowerSeries.map (algebraMap ℝ K)) alphaPull_relation
    simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat, map_X] using h

set_option maxRecDepth 5000 in
lemma betaMoment_relation (u v : K) (i : ℕ) :
    ((1+2*X+4*X^2)^3-C (v^3)*X^2*(1+2*X)^2)*
      (momentSeries u v i).subst (betaPull.map (algebraMap ℝ K)) =
      (1+2*X+4*X^2)^3*C (u^i*v^(i%3)) := by
  have h := momentSeries_cleared u v i (betaPull.map (algebraMap ℝ K))
    ((1+2*X+4*X^2)^3) (X^2*(1+2*X)^2) (map_constant_zero _ betaPull_constant) (by
      have h := congrArg (PowerSeries.map (algebraMap ℝ K)) betaPull_relation
      simpa only [baseA, map_mul, map_pow, map_add, map_one, map_ofNat, map_X] using h)
  simpa only [mul_assoc] using h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
lemma cube_partial_decomposition (u v : K) :
    partialE X * mk (fun n => doubledRow u v n^3) =
      partialQ X +
      partialA0 X*(momentSeries u v 0).subst (alphaPull.map (algebraMap ℝ K)) +
      partialA1 X*(momentSeries u v 1).subst (alphaPull.map (algebraMap ℝ K)) +
      partialA2 X*(momentSeries u v 2).subst (alphaPull.map (algebraMap ℝ K)) +
      partialA3 X*(momentSeries u v 3).subst (alphaPull.map (algebraMap ℝ K)) +
      partialB0 X*(momentSeries u v 0).subst (betaPull.map (algebraMap ℝ K)) +
      partialB1 X*(momentSeries u v 1).subst (betaPull.map (algebraMap ℝ K)) +
      partialB2 X*(momentSeries u v 2).subst (betaPull.map (algebraMap ℝ K)) +
      partialB3 X*(momentSeries u v 3).subst (betaPull.map (algebraMap ℝ K)) := by
  apply partial_decomposition (C u) (C v) X
  · apply isUnit_iff_constantCoeff.mpr
    simp
  · have h := cube_generating_identity u v
    rw [cubeDenominator_factor, cubeNumerator_eq_value] at h
    simpa only [map_pow] using h
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using alphaMoment_relation u v 0
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using alphaMoment_relation u v 1
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using alphaMoment_relation u v 2
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using alphaMoment_relation u v 3
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using betaMoment_relation u v 0
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using betaMoment_relation u v 1
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using betaMoment_relation u v 2
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using betaMoment_relation u v 3
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section

set_option maxRecDepth 5000 in
lemma constantTerm_algebraMap (r : ℝ) :
    constantTerm (algebraMap ℝ LaurentRing r) = r := by
  change (AddMonoidAlgebra.single 0 r : LaurentRing).coeff 0=r
  simp

set_option maxRecDepth 5000 in
lemma seriesLinear_scalar (p : PowerSeries ℝ) :
    seriesLinear constantTerm (p.map (algebraMap ℝ LaurentRing)) = p := by
  ext n
  simp only [coeff_seriesLinear, coeff_map, constantTerm_algebraMap]

set_option maxRecDepth 5000 in
lemma seriesLinear_moment (i : ℕ) :
    seriesLinear constantTerm (momentSeries laurentU laurentV i) = mk (momentScalar i) := by
  ext n
  simp [seriesLinear, momentSeries, momentScalar]

set_option maxRecDepth 5000 in
def arraySeries : PowerSeries ℝ :=
  seriesLinear constantTerm (mk (fun n => doubledRow laurentU laurentV n^3))

set_option maxRecDepth 5000 in
lemma arraySeries_coeff (n : ℕ) (hn : 2 ≤ n) :
    coeff n arraySeries = 48*(OMA.S_oeis_a264946.a n:ℝ) := by
  simp only [arraySeries, coeff_seriesLinear, coeff_mk]
  exact doubledRow_count n hn

set_option maxRecDepth 5000 in
lemma arraySeries_partial : partialE X*arraySeries = partialQ X +
    partialA0 X*(mk (momentScalar 0)).subst alphaPull +
    partialA1 X*(mk (momentScalar 1)).subst alphaPull +
    partialA2 X*(mk (momentScalar 2)).subst alphaPull +
    partialA3 X*(mk (momentScalar 3)).subst alphaPull +
    partialB0 X*(mk (momentScalar 0)).subst betaPull +
    partialB1 X*(mk (momentScalar 1)).subst betaPull +
    partialB2 X*(mk (momentScalar 2)).subst betaPull +
    partialB3 X*(mk (momentScalar 3)).subst betaPull := by
  have h := congrArg (seriesLinear constantTerm) (cube_partial_decomposition laurentU laurentV)
  have h_partialE : (partialE (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialE X := by
    simp only [partialE, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialQ : (partialQ (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialQ X := by
    simp only [partialQ, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialA0 : (partialA0 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialA0 X := by
    simp only [partialA0, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialA1 : (partialA1 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialA1 X := by
    simp only [partialA1, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialA2 : (partialA2 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialA2 X := by
    simp only [partialA2, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialA3 : (partialA3 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialA3 X := by
    simp only [partialA3, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialB0 : (partialB0 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialB0 X := by
    simp only [partialB0, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialB1 : (partialB1 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialB1 X := by
    simp only [partialB1, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialB2 : (partialB2 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialB2 X := by
    simp only [partialB2, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialB3 : (partialB3 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialB3 X := by
    simp only [partialB3, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  rw [←h_partialE, ←h_partialQ, ←h_partialA0, ←h_partialA1, ←h_partialA2, ←h_partialA3, ←h_partialB0, ←h_partialB1, ←h_partialB2, ←h_partialB3] at h
  simpa only [seriesLinear_add, seriesLinear_scalar_mul, seriesLinear_scalar,
    seriesLinear_subst _ _ _ alphaPull_constant, seriesLinear_subst _ _ _ betaPull_constant,
    seriesLinear_moment, arraySeries] using h
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section
set_option maxRecDepth 5000 in
lemma coeff_nat_mul (k n : ℕ) (p : PowerSeries ℝ) :
    coeff n ((k:PowerSeries ℝ)*p) = (k:ℝ)*coeff n p := by
  rw [← map_natCast C k, coeff_C_mul]

set_option maxRecDepth 5000 in
lemma momentSeries_zero : mk (momentScalar 0) = hyperSeries := by
  ext n
  simp [momentScalar_zero, hyperSeries]

set_option maxRecDepth 5000 in
lemma moment_identity_one :
    X*mk (momentScalar 1) = C 9*X*hyperSeries+(C 27*X-1)*hyperTheta := by
  ext n
  cases n with
  | zero => simp [hyperSeries, hyperTheta]
  | succ n =>
    simp only [sub_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul,
      coeff_succ_X_mul, coeff_mk, hyperSeries, hyperTheta, momentScalar_one,
      Nat.cast_add, Nat.cast_one]
    ring

set_option maxRecDepth 5000 in
lemma moment_identity_two :
    C 6*X^2*mk (momentScalar 2) = C 18*X*hyperSeries+(C 27*X-1)*hyperTheta-C 12*X := by
  ext n
  rcases n with _ | _ | n
  · simp [hyperSeries, hyperTheta]
  · norm_num [sub_mul, add_mul, mul_add, mul_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_succ_X_mul, hyperSeries, hyperTheta, hyperCoeff]
  · simp only [sub_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul,
      coeff_X_pow_mul', coeff_succ_X_mul, coeff_mk, hyperSeries, hyperTheta,
      coeff_X, show n+2≠1 by omega, if_false, mul_zero, sub_zero,
      show 2≤n+2 by omega, if_true, Nat.add_sub_cancel, Nat.add_sub_cancel_left, show n+1+1-2=n by omega, momentScalar_two,
      Nat.cast_add, Nat.cast_one]
    ring

set_option maxRecDepth 5000 in
lemma moment_identity_three :
    C 30*X^2*mk (momentScalar 3) =
      C 6*X*(C 108*X+1)*hyperSeries+(C 27*X-1)*(C 81*X+1)*hyperTheta := by
  ext n
  rcases n with _ | _ | n
  · simp [hyperSeries, hyperTheta]
  · norm_num [sub_mul, add_mul, mul_add, mul_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_succ_X_mul, hyperSeries, hyperTheta, hyperCoeff]
  · have he : C 6*X*(C 108*X+1)*hyperSeries+(C 27*X-1)*(C 81*X+1)*hyperTheta =
        C 648*X^2*hyperSeries+C 6*X*hyperSeries+C 2187*X^2*hyperTheta-C 54*X*hyperTheta-hyperTheta := by norm_num only [map_ofNat]; ring
    rw [he]
    simp only [mul_assoc, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul',
      coeff_succ_X_mul, coeff_mk, hyperSeries, hyperTheta, show 2≤n+2 by omega,
      if_true, Nat.add_sub_cancel, Nat.add_sub_cancel_left, show n+1+1-2=n by omega, momentScalar_three, Nat.cast_add, Nat.cast_one]
    ring

set_option maxRecDepth 5000 in
lemma moment_subst_identities (q : PowerSeries ℝ) (hq : constantCoeff q=0) :
    q*(mk (momentScalar 1)).subst q = 9*q*hyperSeries.subst q+(27*q-1)*hyperTheta.subst q ∧
    6*q^2*(mk (momentScalar 2)).subst q = 18*q*hyperSeries.subst q+(27*q-1)*hyperTheta.subst q-12*q ∧
    30*q^2*(mk (momentScalar 3)).subst q =
      6*q*(108*q+1)*hyperSeries.subst q+(27*q-1)*(81*q+1)*hyperTheta.subst q := by
  have hq' := HasSubst.of_constantCoeff_zero hq
  have h1 := congrArg (substAlgHom hq') moment_identity_one
  have h2 := congrArg (substAlgHom hq') moment_identity_two
  have h3 := congrArg (substAlgHom hq') moment_identity_three
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, substAlgHom_X,
    coe_substAlgHom] at h1 h2 h3
  exact ⟨h1,h2,h3⟩
end
end A264946Proof

namespace A264946Proof
noncomputable section
variable {K : Type*} [CommRing K]
set_option maxRecDepth 5000 in
def finalMultiplier (t : K) : K := 15*t^3*(1-2*t)^2*(1+2*t)^3*(1+2*t+4*t^2)^2
set_option maxRecDepth 5000 in
def finalR (t : K) : K := -15*t^3*(1-2*t)*(1+2*t)^2*(1+2*t+4*t^2)^2*(44*t^2-48*t+37)
set_option maxRecDepth 5000 in
def finalFA (t : K) : K := 6*t^2*(1+2*t)^3*(1+2*t+4*t^2)^2*(10*t^3-114*t^2+120*t+1)
set_option maxRecDepth 5000 in
def finalTA (t : K) : K := (8*t-1)*(1+2*t)^3*(1+2*t+4*t^2)^2*(46*t^4-374*t^3+330*t^2+22*t+1)
set_option maxRecDepth 5000 in
def finalFB (t : K) : K := 18*t^2*(1-2*t)^3*(1+2*t)^2*(4*t+1)^2*(10*t^3-6*t^2+12*t+1)
set_option maxRecDepth 5000 in
def betaPolynomial (t : K) : K := 96*t^8-1088*t^7-704*t^6-984*t^5-1090*t^4-406*t^3-54*t^2-2*t+1
set_option maxRecDepth 5000 in
def finalTB (t : K) : K := -3*(1-2*t)^3*(4*t+1)^2*betaPolynomial t

section Field
variable {F : Type*} [Field F]
set_option maxRecDepth 5000 in
def compactH1 (q f h : F) : F := 9*f+27*h-q*h
set_option maxRecDepth 5000 in
def compactH2 (q f h : F) : F := q*(3*f+9/2*h-2)-q^2*h/6
set_option maxRecDepth 5000 in
def compactH3 (q f h : F) : F := (108/5+q/5)*f+(729/10-9*q/5-q^2/30)*h

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
set_option maxRecDepth 5000 in
lemma final_algebra (t f h g k : F) (ht : t ≠ 0) (hd : 1-2*t ≠ 0)
    (he : 1+2*t ≠ 0) (hA : 1+2*t+4*t^2 ≠ 0) (hp : 1+t ≠ 0)
    [CharZero F] :
  let a := (1-2*t)^3/t^2
  let b := (1+2*t+4*t^2)^3/(t^2*(1+2*t)^2)
  finalMultiplier t *
    ((partialQ t+partialA0 t*f+partialA1 t*compactH1 a f h+
      partialA2 t*compactH2 a f h+partialA3 t*compactH3 a f h+
      partialB0 t*g+partialB1 t*compactH1 b g k+
      partialB2 t*compactH2 b g k+partialB3 t*compactH3 b g k)/partialE t) =
    finalR t+finalFA t*f+finalTA t*h+finalFB t*g+finalTB t*k := by
  dsimp [compactH1,compactH2,compactH3,partialQ,partialE,partialA0,partialA1,partialA2,partialA3,
    partialB0,partialB1,partialB2,partialB3,finalMultiplier,finalR,finalFA,finalTA,finalFB,finalTB,betaPolynomial]
  have hp' : t+1 ≠ 0 := by simpa [add_comm] using hp
  have he' : 2*t+1 ≠ 0 := by simpa [add_comm] using he
  have hA' : 4*t^2+2*t+1 ≠ 0 := by convert hA using 1 <;> ring
  have hdn : 1-t*2 ≠ 0 := by convert hd using 1 <;> ring
  have hen : 1+t*2 ≠ 0 := by convert he using 1 <;> ring
  have hen' : t*2+1 ≠ 0 := by convert he using 1 <;> ring
  have hAn : t*(t*4+2)+1 ≠ 0 := by convert hA using 1 <;> ring
  field_simp [ht,hd,he,hA,hp,hp',he',hA',hdn,hen,hen',hAn]
  ring
end Field
end
end A264946Proof

namespace A264946Proof
variable {K L : Type*} [CommRing K] [CommRing L]
set_option maxRecDepth 5000 in
@[simp] lemma map_partialE (f : K →+* L) (x : K) : f (partialE x)=partialE (f x) := by
  simp only [partialE, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
set_option maxRecDepth 5000 in
@[simp] lemma map_partialQ (f : K →+* L) (x : K) : f (partialQ x)=partialQ (f x) := by
  simp only [partialQ, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
set_option maxRecDepth 5000 in
@[simp] lemma map_partialA0 (f : K →+* L) (x : K) : f (partialA0 x)=partialA0 (f x) := by
  simp only [partialA0, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
set_option maxRecDepth 5000 in
@[simp] lemma map_partialA1 (f : K →+* L) (x : K) : f (partialA1 x)=partialA1 (f x) := by
  simp only [partialA1, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
set_option maxRecDepth 5000 in
@[simp] lemma map_partialA2 (f : K →+* L) (x : K) : f (partialA2 x)=partialA2 (f x) := by
  simp only [partialA2, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
set_option maxRecDepth 5000 in
@[simp] lemma map_partialA3 (f : K →+* L) (x : K) : f (partialA3 x)=partialA3 (f x) := by
  simp only [partialA3, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
set_option maxRecDepth 5000 in
@[simp] lemma map_partialB0 (f : K →+* L) (x : K) : f (partialB0 x)=partialB0 (f x) := by
  simp only [partialB0, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
set_option maxRecDepth 5000 in
@[simp] lemma map_partialB1 (f : K →+* L) (x : K) : f (partialB1 x)=partialB1 (f x) := by
  simp only [partialB1, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
set_option maxRecDepth 5000 in
@[simp] lemma map_partialB2 (f : K →+* L) (x : K) : f (partialB2 x)=partialB2 (f x) := by
  simp only [partialB2, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
set_option maxRecDepth 5000 in
@[simp] lemma map_partialB3 (f : K →+* L) (x : K) : f (partialB3 x)=partialB3 (f x) := by
  simp only [partialB3, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
set_option maxRecDepth 5000 in
@[simp] lemma map_finalMultiplier (f : K →+* L) (x : K) : f (finalMultiplier x)=finalMultiplier (f x) := by
  simp only [finalMultiplier, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
set_option maxRecDepth 5000 in
@[simp] lemma map_finalR (f : K →+* L) (x : K) : f (finalR x)=finalR (f x) := by
  simp only [finalR, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
set_option maxRecDepth 5000 in
@[simp] lemma map_finalFA (f : K →+* L) (x : K) : f (finalFA x)=finalFA (f x) := by
  simp only [finalFA, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
set_option maxRecDepth 5000 in
@[simp] lemma map_finalTA (f : K →+* L) (x : K) : f (finalTA x)=finalTA (f x) := by
  simp only [finalTA, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
set_option maxRecDepth 5000 in
@[simp] lemma map_finalFB (f : K →+* L) (x : K) : f (finalFB x)=finalFB (f x) := by
  simp only [finalFB, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
set_option maxRecDepth 5000 in
@[simp] lemma map_betaPolynomial (f : K →+* L) (x : K) : f (betaPolynomial x)=betaPolynomial (f x) := by
  simp only [betaPolynomial, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
set_option maxRecDepth 5000 in
@[simp] lemma map_finalTB (f : K →+* L) (x : K) : f (finalTB x)=finalTB (f x) := by
  simp only [finalTB, betaPolynomial, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
end A264946Proof

namespace A264946Proof
noncomputable section
variable {F : Type*} [Field F] [CharZero F]
set_option maxRecDepth 5000 in
lemma compact_from_relations (a f h u v w : F) (ha : a≠0)
    (h1 : a*u=9*a*f+(27*a-1)*h)
    (h2 : 6*a^2*v=18*a*f+(27*a-1)*h-12*a)
    (h3 : 30*a^2*w=6*a*(108*a+1)*f+(27*a-1)*(81*a+1)*h) :
    u=compactH1 a⁻¹ f h ∧ v=compactH2 a⁻¹ f h ∧ w=compactH3 a⁻¹ f h := by
  constructor
  · apply mul_left_cancel₀ ha
    rw [h1]
    dsimp [compactH1]
    field_simp
    ring
  constructor
  · apply mul_left_cancel₀ (show 6*a^2≠0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha))
    rw [h2]
    dsimp [compactH2]
    field_simp
    ring
  · apply mul_left_cancel₀ (show 30*a^2≠0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha))
    rw [h3]
    dsimp [compactH3]
    field_simp
    ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section

set_option maxRecDepth 5000 in
abbrev SeriesField := FractionRing (PowerSeries ℝ)
set_option maxRecDepth 5000 in
def seriesEmbedding : PowerSeries ℝ →+* SeriesField := algebraMap _ _
set_option maxRecDepth 5000 in
lemma seriesEmbedding_injective : Function.Injective seriesEmbedding := IsFractionRing.injective _ _

set_option maxRecDepth 5000 in
lemma seriesEmbedding_ne_zero (p : PowerSeries ℝ) (hp : p≠0) : seriesEmbedding p≠0 := by
  intro h
  apply hp
  apply seriesEmbedding_injective
  simpa using h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
lemma arraySeries_hypergeometric :
    finalMultiplier X*arraySeries = finalR X+
      finalFA X*hyperSeries.subst alphaPull+finalTA X*hyperTheta.subst alphaPull+
      finalFB X*hyperSeries.subst betaPull+finalTB X*hyperTheta.subst betaPull := by
  letI : CharZero (PowerSeries ℝ) := charZero_of_injective_ringHom PowerSeries.C_injective
  letI : CharZero SeriesField := charZero_of_injective_ringHom seriesEmbedding_injective
  let j := seriesEmbedding
  let t := j X
  have ht : t≠0 := seriesEmbedding_ne_zero _ X_ne_zero
  have hd : 1-2*t≠0 := by
    have h := seriesEmbedding_ne_zero (1-2*X) (series_ne_zero_of_constant_one (by simp))
    simpa only [map_sub, map_one, map_mul, map_ofNat] using h
  have he : 1+2*t≠0 := by
    have h := seriesEmbedding_ne_zero (1+2*X) (series_ne_zero_of_constant_one (by simp))
    simpa only [map_add, map_one, map_mul, map_ofNat] using h
  have hA : 1+2*t+4*t^2≠0 := by
    have h := seriesEmbedding_ne_zero (1+2*X+4*X^2) (series_ne_zero_of_constant_one (by simp))
    simpa only [map_add, map_one, map_mul, map_pow, map_ofNat] using h
  have hp : 1+t≠0 := by
    have h := seriesEmbedding_ne_zero (1+X) (series_ne_zero_of_constant_one (by simp))
    simpa only [map_add, map_one] using h
  have hE : partialE t≠0 := by
    unfold partialE
    apply mul_ne_zero
    · apply mul_ne_zero
      · exact mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ (by simpa [add_comm] using hp))
      · simpa [add_comm] using he
    · apply pow_ne_zero
      convert hA using 1 <;> ring
  have ha : j alphaPull=t^2/(1-2*t)^3 := by
    apply (eq_div_iff (pow_ne_zero _ hd)).mpr
    have h := congrArg j alphaPull_relation
    simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat] using h
  have hb : j betaPull=t^2*(1+2*t)^2/(1+2*t+4*t^2)^3 := by
    apply (eq_div_iff (pow_ne_zero _ hA)).mpr
    have h := congrArg j betaPull_relation
    simpa only [baseA, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat] using h
  have ha0 : j alphaPull≠0 := by rw [ha]; exact div_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ hd)
  have hb0 : j betaPull≠0 := by rw [hb]; exact div_ne_zero (mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ he)) (pow_ne_zero _ hA)
  have has := moment_subst_identities alphaPull alphaPull_constant
  have hbs := moment_subst_identities betaPull betaPull_constant
  have h1a := congrArg j has.1
  have h2a := congrArg j has.2.1
  have h3a := congrArg j has.2.2
  have h1b := congrArg j hbs.1
  have h2b := congrArg j hbs.2.1
  have h3b := congrArg j hbs.2.2
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one] at h1a h2a h3a h1b h2b h3b
  obtain ⟨h1a,h2a,h3a⟩ := compact_from_relations _ _ _ _ _ _ ha0 h1a h2a h3a
  obtain ⟨h1b,h2b,h3b⟩ := compact_from_relations _ _ _ _ _ _ hb0 h1b h2b h3b
  have hcount := congrArg j arraySeries_partial
  simp only [map_mul, map_add, map_partialE, map_partialQ, map_partialA0,map_partialA1,
    map_partialA2,map_partialA3,map_partialB0,map_partialB1,map_partialB2,map_partialB3,
    momentSeries_zero] at hcount
  rw [h1a,h2a,h3a,h1b,h2b,h3b,ha,hb,inv_div,inv_div] at hcount
  rw [mul_comm (partialE t)] at hcount
  have hsolve := (eq_div_iff hE).mpr hcount
  apply seriesEmbedding_injective
  simp only [map_mul, map_add, map_finalMultiplier,map_finalR,map_finalFA,map_finalTA,map_finalFB,map_finalTB]
  rw [hsolve]
  exact final_algebra t _ _ _ _ ht hd he hA hp
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section

set_option maxRecDepth 5000 in
def thetaPS (p : PowerSeries ℝ) : PowerSeries ℝ := X*derivative ℝ p

set_option maxRecDepth 5000 in
@[simp] lemma coeff_thetaPS (p : PowerSeries ℝ) (n : ℕ) :
    coeff n (thetaPS p) = (n:ℝ)*coeff n p := by
  cases n with
  | zero => simp [thetaPS]
  | succ n => simp [thetaPS, coeff_succ_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]; ring

set_option maxRecDepth 5000 in
lemma hyperTheta_eq : hyperTheta=thetaPS hyperSeries := by
  ext n
  simp [hyperTheta, hyperSeries]

set_option maxRecDepth 5000 in
lemma hyperTheta_derivative :
    (1-C 27*X)*derivative ℝ hyperTheta = C 27*hyperTheta+C 6*hyperSeries := by
  ext n
  cases n with
  | zero =>
    simp only [sub_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul, coeff_zero_X_mul,
      coeff_derivative, hyperTheta, hyperSeries, coeff_mk]
    norm_num [hyperCoeff]
  | succ n =>
    simp only [sub_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul,
      coeff_succ_X_mul, coeff_derivative, hyperTheta, hyperSeries, coeff_mk,
      Nat.cast_add, Nat.cast_one]
    have h := hyperCoeff_recurrence (n+1)
    push_cast at h
    nlinarith [h]

set_option maxRecDepth 5000 in
lemma subst_thetaPS (p q : PowerSeries ℝ) (hq : constantCoeff q=0) :
    q*thetaPS (p.subst q)=thetaPS q*(thetaPS p).subst q := by
  have hh := HasSubst.of_constantCoeff_zero hq
  unfold thetaPS
  rw [derivative_subst hh, subst_mul hh, subst_X hh]
  ring

set_option maxRecDepth 5000 in
lemma subst_hyper_derivative (q : PowerSeries ℝ) (hq : constantCoeff q=0) :
    (1-C 27*q)*thetaPS (hyperTheta.subst q) =
      thetaPS q*(C 27*hyperTheta.subst q+C 6*hyperSeries.subst q) := by
  have hh := HasSubst.of_constantCoeff_zero hq
  have h := congrArg (fun p : PowerSeries ℝ => p.subst q) hyperTheta_derivative
  have hone : (1:PowerSeries ℝ).subst q=1 := by rw [←coe_substAlgHom hh,map_one]
  rw [subst_mul hh, subst_sub hh, hone, subst_mul hh, subst_C, subst_X hh,
    subst_add hh, subst_mul hh, subst_C, subst_mul hh, subst_C] at h
  change (1-C 27*q)*(derivative ℝ hyperTheta).subst q =
    C 27*hyperTheta.subst q+C 6*hyperSeries.subst q at h
  unfold thetaPS
  rw [derivative_subst hh]
  change (1-C 27*q)*(X*((derivative ℝ hyperTheta).subst q*derivative ℝ q)) = _
  linear_combination X*derivative ℝ q*h
end
end A264946Proof

namespace A264946Proof
open Finset HahnSeries
noncomputable section
set_option maxRecDepth 5000 in
abbrev LSeries := LaurentSeries ℝ
instance : CharZero LSeries := charZero_of_injective_ringHom HahnSeries.C_injective

set_option maxRecDepth 5000 in
def laurentThetaLinear : LSeries →ₗ[ℝ] LSeries where
  toFun f := ⟨fun n => (n:ℝ)*f.coeff n, f.isPWO_support.mono (by
    intro n hn
    exact fun he => hn (by simp [he]))⟩
  map_add' f g := by ext n; simp [mul_add]
  map_smul' r f := by ext n; simp; ring

set_option maxRecDepth 5000 in
@[simp] lemma laurentTheta_coeff (f : LSeries) (n : ℤ) :
    (laurentThetaLinear f).coeff n=(n:ℝ)*f.coeff n := rfl

set_option maxRecDepth 5000 in
lemma laurentTheta_support (f : LSeries) : (laurentThetaLinear f).support ⊆ f.support := by
  intro n hn
  exact fun he => hn (by simp [he])

set_option maxRecDepth 5000 in
lemma laurentTheta_mul (f g : LSeries) :
    laurentThetaLinear (f*g)=f*laurentThetaLinear g+g*laurentThetaLinear f := by
  rw [mul_comm g (laurentThetaLinear f)]
  ext n
  rw [laurentTheta_coeff, coeff_add, coeff_mul,
    coeff_mul_right' g.isPWO_support (laurentTheta_support g),
    coeff_mul_left' f.isPWO_support (laurentTheta_support f)]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij hij
  have hij' := (Finset.mem_antidiagonal.mp hij).2.2
  simp only [laurentTheta_coeff]
  rw [← hij', Int.cast_add]
  ring

set_option maxRecDepth 5000 in
def laurentTheta : Derivation ℝ LSeries LSeries where
  toFun := fun f => laurentThetaLinear f
  map_add' f g := by ext n; simp [mul_add]
  map_smul' c f := by
    change laurentThetaLinear (algebraMap ℝ LSeries c*f)=c • laurentThetaLinear f
    ext n
    simp [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_mul]
  map_one_eq_zero' := by ext n; simp [laurentTheta_coeff, HahnSeries.coeff_one]
  leibniz' f g := by
    change laurentThetaLinear (f*g)=f*laurentThetaLinear g+g*laurentThetaLinear f
    exact laurentTheta_mul f g

set_option maxRecDepth 5000 in
lemma laurentTheta_single (n : ℤ) (r : ℝ) :
    laurentTheta (single n r) = single n ((n:ℝ)*r) := by
  ext m
  change (m:ℝ)*(single n r : LSeries).coeff m = _
  simp only [coeff_single]
  split_ifs with h <;> simp_all

set_option maxRecDepth 5000 in
lemma laurentTheta_X : laurentTheta (HahnSeries.ofPowerSeries ℤ ℝ PowerSeries.X) =
    HahnSeries.ofPowerSeries ℤ ℝ PowerSeries.X := by
  rw [HahnSeries.ofPowerSeries_X, laurentTheta_single]
  norm_num
end
end A264946Proof

namespace A264946Proof
open PowerSeries HahnSeries
noncomputable section

set_option maxRecDepth 5000 in
def laurentEmbed : PowerSeries ℝ →+* LSeries := HahnSeries.ofPowerSeries ℤ ℝ
set_option maxRecDepth 5000 in
lemma laurentEmbed_injective : Function.Injective laurentEmbed := HahnSeries.ofPowerSeries_injective

set_option maxRecDepth 5000 in
lemma laurentTheta_embed (p : PowerSeries ℝ) :
    laurentTheta (laurentEmbed p)=laurentEmbed (thetaPS p) := by
  ext n
  change (n:ℝ)*(laurentEmbed p).coeff n=(laurentEmbed (thetaPS p)).coeff n
  change (n:ℝ)*(p : LSeries).coeff n=((thetaPS p) : LSeries).coeff n
  cases n <;> simp [PowerSeries.coeff_coe, coeff_thetaPS]

set_option maxRecDepth 5000 in
lemma laurentEmbed_nonzero (p : PowerSeries ℝ) (hp : p≠0) : laurentEmbed p≠0 := by
  intro h
  apply hp
  apply laurentEmbed_injective
  simpa using h

set_option maxRecDepth 5000 in
lemma laurent_hyper_system (q : PowerSeries ℝ) (hq : PowerSeries.constantCoeff q=0) (hqn : q≠0) :
    laurentTheta (laurentEmbed (hyperSeries.subst q)) =
      (laurentTheta (laurentEmbed q)/laurentEmbed q)*laurentEmbed (hyperTheta.subst q) ∧
    laurentTheta (laurentEmbed (hyperTheta.subst q)) =
      (laurentTheta (laurentEmbed q)/laurentEmbed q)*
        (27*laurentEmbed q/(1-27*laurentEmbed q))*
        (laurentEmbed (hyperTheta.subst q)+2/9*laurentEmbed (hyperSeries.subst q)) := by
  have hq0 := laurentEmbed_nonzero q hqn
  have hz : 1-27*laurentEmbed q≠0 := by
    have h := laurentEmbed_nonzero (1-27*q) (series_ne_zero_of_constant_one (by simp [hq]))
    simpa only [map_sub,map_mul,map_one,map_ofNat] using h
  constructor
  · have h := subst_thetaPS hyperSeries q hq
    rw [←hyperTheta_eq] at h
    have hh := congrArg laurentEmbed h
    simp only [map_mul,←laurentTheta_embed] at hh
    apply mul_left_cancel₀ hq0
    rw [hh]
    field_simp
  · have h := congrArg laurentEmbed (subst_hyper_derivative q hq)
    simp only [map_mul,map_add,map_sub,map_one,map_ofNat,←laurentTheta_embed] at h
    have hs : laurentTheta (laurentEmbed (hyperTheta.subst q)) =
        (laurentTheta (laurentEmbed q)*(27*laurentEmbed (hyperTheta.subst q)+6*laurentEmbed (hyperSeries.subst q)))/(1-27*laurentEmbed q) := by
      apply (eq_div_iff hz).mpr
      simpa only [mul_comm] using h
    rw [hs]
    field_simp
    ring
end
end A264946Proof

namespace A264946Proof
variable {K : Type*} [Field K] [Algebra ℝ K]
set_option maxRecDepth 5000 in
lemma derivation_ofNat (D : Derivation ℝ K K) (n : ℕ) [n.AtLeastTwo] :
    D (OfNat.ofNat n : K)=0 := D.map_natCast n
end A264946Proof

namespace A264946Proof
noncomputable section
variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K] [Module ℝ K]
set_option maxRecDepth 5000 in
def pullJ0 (t : K) : K := -2*(t + 1)/(2*t - 1)
set_option maxRecDepth 5000 in
def pullJ1 (t : K) : K := -2*(t + 1)*(2*t - 1)*(4*t + 1)/((2*t + 1)*(4*t^2 + 2*t + 1))
set_option maxRecDepth 5000 in
def pullK0 (t : K) : K := -27*t^2/((t + 1)^2*(8*t - 1))
set_option maxRecDepth 5000 in
def pullK1 (t : K) : K := 27*t^2*(2*t + 1)^2/((t + 1)^2*(2*t - 1)^2*(4*t + 1)^2)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def certValue0 (t f h g k : K) : K :=
  ((t*(44*t - 48) + 37)/((2*t - 1)*(2*t + 1))) +
    ((t*(t*(20*t - 228) + 240) + 2)/(5*t*(2*t - 1)^2))*f +
    ((t*(t*(t*(t*(368*t - 3038) + 3014) - 154) - 14) - 1)/(15*t^3*(2*t - 1)^2))*h +
    ((t*(t*(t*(t*(t*(1152 - 1920*t) - 1944) - 348) + 396) + 108) + 6)/(5*t*(2*t + 1)*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(3072*t - 34816) - 23104) - 25056) - 29568) - 6384) + 5796) + 3462) + 762) + 66) - 4) - 1)/(5*t^3*(2*t + 1)^3*(4*t^2 + 2*t + 1)^2))*k
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def certValue1 (t f h g k : K) : K :=
  ((t*(t*(192*t - 384) + 48))/((2*t - 1)^2*(2*t + 1)^2)) +
    ((t*(t*(300*t - 756) - 90) - 6)/(5*t*(t + 1)*(2*t - 1)^2))*f +
    ((t*(t*(t*(t*(t*(1482 - 20*t) - 3042) - 154) + 24) + 9) + 1)/(5*t^3*(t + 1)*(2*t - 1)^2))*h +
    ((t*(t*(t*(t*(t*(t*(11520 - 9216*t) + 14976) + 4176) + 1620) + 396) - 54) - 18)/(5*t*(t + 1)*(2*t + 1)^2*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(6144*t + 55296) - 73344) + 54720) + 374304) + 372672) + 186696) + 62460) + 12006) - 606) - 666) - 12) + 27) + 3)/(5*t^3*(t + 1)*(2*t + 1)^4*(4*t^2 + 2*t + 1)^2))*k
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def certValue2 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(3072 - 768*t) - 1152) + 768) - 48))/((2*t - 1)^3*(2*t + 1)^3)) +
    ((t*(t*(t*(t*(18828 - 2520*t) - 4392) + 450) - 72) - 18)/(5*t*(t + 1)^2*(2*t - 1)^2*(8*t - 1)))*f +
    ((t*(t*(t*(t*(t*(t*(78630 - 14796*t) - 21756) + 2424) - 666) - 183) - 6) + 3)/(5*t^3*(t + 1)^2*(2*t - 1)^2*(8*t - 1)))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(32256*t - 203904) - 131328) - 14400) - 122256) - 97848) - 13572) + 3024) + 270) - 288) - 54)/(5*t*(t + 1)^2*(2*t - 1)*(2*t + 1)^3*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(24576*t + 122880) + 1445376) - 1427712) - 5542656) - 5162688) - 4206336) - 3741552) - 2073456) - 548292) - 55662) - 11436) - 7872) - 1374) + 243) + 102) + 9)/(5*t^3*(t + 1)^2*(2*t - 1)*(2*t + 1)^5*(4*t^2 + 2*t + 1)^2))*k
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def certValue3 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(t*(t*(3072*t - 24576) + 17664) - 24576) + 4416) - 1536) + 48))/((2*t - 1)^4*(2*t + 1)^4)) +
    ((t*(t*(t*(t*(t*(t*(20160*t - 390024) + 433764) - 84348) + 18810) + 2682) + 306) - 54)/(5*t*(t + 1)^3*(2*t - 1)^2*(8*t - 1)^2))*f +
    ((t*(t*(t*(t*(t*(t*(t*(t*(138528*t - 1760316) + 1803810) - 470718) + 88584) + 14010) + 3447) - 249) - 105) + 9)/(5*t^3*(t + 1)^3*(2*t - 1)^2*(8*t - 1)^2))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(1939968 - 147456*t) - 847872) - 254592) + 5330880) + 4732128) + 1315008) + 372600) + 264492) + 83988) + 14166) - 1098) - 1170) - 162)/(5*t*(t + 1)^3*(2*t - 1)^2*(2*t + 1)^4*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(98304*t + 589824) - 4515840) + 38261760) + 57134592) + 35249664) + 89933568) + 151410816) + 118802496) + 55633728) + 21891960) + 8645220) + 2602230) + 402246) - 28068) - 25374) - 1863) + 1353) + 357) + 27)/(5*t^3*(t + 1)^3*(2*t - 1)^2*(2*t + 1)^6*(4*t^2 + 2*t + 1)^2))*k
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def certValue4 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(t*(t*(t*(t*(196608 - 12288*t) - 233472) + 540672) - 176640) + 135168) - 14592) + 3072) - 48))/((2*t - 1)^5*(2*t + 1)^5)) +
    ((t*(t*(t*(t*(t*(t*(t*(t*(7212672 - 161280*t) - 20859048) + 10782108) - 3450168) - 51858) - 105660) - 1296) + 2340) - 162)/(5*t*(t + 1)^4*(2*t - 1)^2*(8*t - 1)^3))*f +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(35612160 - 1269504*t) - 87399900) + 50673582) - 15272244) + 592038) - 565038) - 54459) + 14058) + 2232) - 552) + 27)/(5*t^3*(t + 1)^4*(2*t - 1)^2*(8*t - 1)^3))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(516096*t - 18266112) + 36421632) - 21067776) - 149370624) - 114983424) - 60486336) - 69721344) - 51378192) - 17374536) - 3747348) - 810720) + 25434) + 28476) - 8136) - 4284) - 486)/(5*t*(t + 1)^4*(2*t - 1)^3*(2*t + 1)^5*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(393216*t + 2752512) + 36102144) - 456265728) - 135118848) + 34274304) - 2373505536) - 4537963008) - 4211718144) - 3238986624) - 2443573344) - 1437585552) - 573786816) - 160532292) - 33640614) - 4646244) - 518814) - 272418) - 90705) - 810) + 5640) + 1200) + 81)/(5*t^3*(t + 1)^4*(2*t - 1)^3*(2*t + 1)^7*(4*t^2 + 2*t + 1)^2))*k
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def certValue5 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(49152*t - 1572864) + 2912256) - 10223616) + 5167104) - 6488064) + 1291776) - 638976) + 45504) - 6144) + 48))/((2*t - 1)^6*(2*t + 1)^6)) +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(1290240*t - 125277696) + 763712064) - 879171624) + 437631444) - 66818844) + 23560470) + 1650402) - 60912) - 62568) + 10998) - 486)/(5*t*(t + 1)^5*(2*t - 1)^2*(8*t - 1)^4))*f +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(11446272*t - 676481280) + 3345185760) - 3873881436) + 1932075738) - 394020630) + 103816638) + 7161372) + 1037259) - 469881) - 17628) + 20454) - 2319) + 81)/(5*t^3*(t + 1)^5*(2*t - 1)^2*(8*t - 1)^4))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(154607616 - 2359296*t) - 753352704) + 1056983040) + 3039833088) + 1687182336) + 2562181632) + 4874429952) + 4057151616) + 2032328160) + 995749632) + 450958968) + 112402188) + 12737268) + 3435066) + 1052838) + 122544) - 38160) - 14886) - 1458)/(5*t*(t + 1)^5*(2*t - 1)^4*(2*t + 1)^6*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(1572864*t + 12582912) - 87982080) + 5038424064) - 8001380352) - 1330200576) + 61649319936) + 104637324288) + 117104736768) + 150180711936) + 165496798848) + 127276659648) + 72981786336) + 35188714752) + 14207779752) + 4268153700) + 913984806) + 171343590) + 32692518) + 2773944) - 1064991) - 338907) + 9936) + 21246) + 3939) + 243)/(5*t^3*(t + 1)^5*(2*t - 1)^4*(2*t + 1)^8*(4*t^2 + 2*t + 1)^2))*k
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def certValue6 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(12582912 - 196608*t) - 35487744) + 179306496) - 129552384) + 237502464) - 72339456) + 59375616) - 8097024) + 2801664) - 138624) + 12288) - 48))/((2*t - 1)^7*(2*t + 1)^7)) +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(2100215808 - 10321920*t) - 24132040704) + 53787508992) - 44141384808) + 15539869548) - 4691626056) + 117010602) - 113487480) + 4846086) + 840744) - 442890) + 44352) - 1458)/(5*t*(t + 1)^6*(2*t - 1)^2*(8*t - 1)^5))*f +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(12350828544 - 101892096*t) - 111832564224) + 235226380608) - 192888242076) + 75123565638) - 21299329620) + 1448078940) - 605684214) + 819927) + 10564854) - 1046991) - 523134) + 115251) - 8850) + 243)/(5*t^3*(t + 1)^6*(2*t - 1)^2*(8*t - 1)^5))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(33030144*t - 5199888384) + 47509438464) - 117600878592) - 207184822272) - 70977613824) - 431874459648) - 1009490899968) - 1070965960704) - 871262171136) - 704000361600) - 469655832960) - 219831693696) - 77002883568) - 24476687352) - 6779941092) - 1226082168) - 117632250) + 4333176) + 3708666) - 284904) - 356598) - 67680) - 4374)/(5*t*(t + 1)^6*(2*t - 1)^5*(2*t + 1)^7*(4*t + 1)*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(25165824*t + 232783872) + 3298295808) - 190254022656) + 884375224320) - 470618996736) - 5925057183744) - 8870418186240) - 13679089225728) - 27291375894528) - 39486720211968) - 40572551605248) - 34036111937280) - 24826905569280) - 15086729603904) - 7295717673984) - 2841849412656) - 932214508896) - 257200840620) - 54948417630) - 8042953716) - 673869084) - 42362574) - 26692635) - 10360338) - 985917) + 371082) + 127113) + 15654) + 729)/(5*t^3*(t + 1)^6*(2*t - 1)^5*(2*t + 1)^9*(4*t + 1)*(4*t^2 + 2*t + 1)^2))*k
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def certValue7 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(786432*t - 100663296) + 428408832) - 3019898880) + 2981412864) - 7493124096) + 3191476224) - 3800039424) + 797869056) - 468320256) + 46584576) - 11796480) + 418368) - 24576) + 48))/((2*t - 1)^8*(2*t + 1)^8)) +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(82575360*t - 34503819264) + 697289564160) - 2735102462976) + 3685559396544) - 2220382835496) + 859906149732) - 141828254748) + 39155113314) + 163449378) + 215928234) + 15230682) + 12840246) - 2313954) + 165978) - 4374)/(5*t*(t + 1)^7*(2*t - 1)^2*(8*t - 1)^6))*f +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(897712128*t - 219822931968) + 3430897717248) - 12197163926016) + 16047053880864) - 10073736870876) + 3922020522450) - 783479140206) + 183066176412) - 2427864750) + 1615629513) - 143784207) + 68260653) + 7418085) - 4074111) + 542889) - 32037) + 729)/(5*t^3*(t + 1)^7*(2*t - 1)^2*(8*t - 1)^6))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(169435201536 - 603979776*t) - 2767463645184) + 11374794768384) + 9208983453696) - 3256268783616) + 64418991095808) + 162507870904320) + 207650791784448) + 246570566215680) + 282687158928384) + 254455510491648) + 174889785835008) + 99861232371840) + 49829381446464) + 20695877669088) + 6715834584768) + 1727963762040) + 374199775884) + 64069422948) + 7699879134) + 979115454) + 196090038) + 15619734) - 6226038) - 2133774) - 270954) - 13122)/(5*t*(t + 1)^7*(2*t - 1)^6*(2*t + 1)^8*(4*t + 1)^2*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(402653184*t + 4227858432) - 22900899840) + 7161237209088) - 67821592117248) + 113354410819584) + 502836571275264) + 565870938685440) + 1459218879479808) + 4232939100045312) + 7420160616136704) + 9681800401108992) + 10982964289769472) + 10851483803510784) + 8909798945166336) + 6037816699883520) + 3458283117362688) + 1699323941177856) + 707659008418176) + 244442980537920) + 69629688201624) + 16501767050004) + 3240257486406) + 515260020102) + 67754386656) + 7610214282) + 232120287) - 229522185) - 52497765) + 2235939) + 3091647) + 626583) + 58281) + 2187)/(5*t^3*(t + 1)^7*(2*t - 1)^6*(2*t + 1)^10*(4*t + 1)^2*(4*t^2 + 2*t + 1)^2))*k
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def certValue8 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(805306368 - 3145728*t) - 5152702464) + 49727668224) - 65197572096) + 216073764864) - 122156875776) + 196532502528) - 57446572032) + 49133125632) - 7634804736) + 3376152576) - 254678016) + 48562176) - 1257984) + 49152) - 48))/((2*t - 1)^9*(2*t + 1)^9)) +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(560337518592 - 660602880*t) - 19019200167936) + 122852336173056) - 263421161316864) + 248691726322560) - 135508640469480) + 41307528369852) - 11019643181496) + 878905108854) - 264751827660) - 4735588176) - 3094200324) - 270920052) + 85320468) - 10533420) + 594396) - 13122)/(5*t*(t + 1)^8*(2*t - 1)^2*(8*t - 1)^7))*f +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(3847286685696 - 7842299904*t) - 99364358602752) + 566029420634112) - 1156284095283456) + 1101434620110720) - 609241499036700) + 200585323814046) - 51989393895108) + 5749947376890) - 1308801319698) + 1577463807) - 11317886130) - 2554295748) + 89446938) + 103510488) - 23689722) + 2323722) - 112188) + 2187)/(5*t^3*(t + 1)^8*(2*t - 1)^2*(8*t - 1)^7))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(8455716864*t - 5513731375104) + 151873130594304) - 999313794662400) + 204771269541888) + 881045787377664) - 9152853812969472) - 22034768809623552) - 33065613436649472) - 55067253240545280) - 82435355431354368) - 94280976505294848) - 86918298510200832) - 69356935513967616) - 48028527115158528) - 27934177507087104) - 13510626878564352) - 5538682240243776) - 1947873522794688) - 573588065325744) - 136742740414776) - 26719568446932) - 4479788589192) - 611085560094) - 51376055220) + 351933120) + 588608964) - 51960492) - 51405300) - 10585836) - 1014300) - 39366)/(5*t*(t + 1)^8*(2*t - 1)^7*(2*t + 1)^9*(4*t + 1)^3*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(6442450944*t + 75698798592) + 1148366880768) - 254194351079424) + 4482732285493248) - 15431360732725248) - 34091800294588416) - 17124871136870400) - 160025122982068224) - 597534030543323136) - 1191052491781570560) - 1923510057486385152) - 2818925151901777920) - 3545120177663754240) - 3706593587530506240) - 3278576725877465088) - 2507194275468244992) - 1662311324393462784) - 947789941565558784) - 462961716073915392) - 194456755492068480) - 70391457749389920) - 21796691399054352) - 5699423250469488) - 1251250761467244) - 231208317839430) - 35370081838428) - 4144164746922) - 317216902002) - 19241817147) - 6100645734) - 1833563220) - 159898866) + 51796992) + 18875586) + 2778606) + 208416) + 6561)/(5*t^3*(t + 1)^8*(2*t - 1)^7*(2*t + 1)^11*(4*t + 1)^3*(4*t^2 + 2*t + 1)^2))*k
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def certValue9 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(12582912*t - 6442450944) + 61885906944) - 808527593472) + 1381241978880) - 5881957711872) + 4267960958976) - 8881925259264) + 3411802226688) - 3930650050560) + 852950556672) - 555120328704) + 66686889984) - 22976397312) + 1348869120) - 197394432) + 3777216) - 98304) + 48))/((2*t - 1)^10*(2*t + 1)^10)) +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(5284823040*t - 9040199417856) + 499149325467648) - 5061913544982528) + 16655515579994112) - 23629304456759808) + 18266215576571712) - 8385047491231656) + 2779559379276660) - 511403596143804) + 114875553571038) - 3108994735014) + 2056121311392) + 148724339904) + 10308925908) - 2194197084) + 476660988) - 44255124) + 2067966) - 39366)/(5*t*(t + 1)^9*(2*t - 1)^2*(8*t - 1)^8))*f +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(68023222272*t - 66567854358528) + 2764883995262976) - 24248529997479936) + 74437577438091264) - 104069259147421440) + 81078320773816416) - 38681403067680732) + 12996738346287690) - 2688892012191798) + 554113810936050) - 31239185672100) + 9617386512609) + 567371824173) + 116717645376) - 9346353480) - 1493523288) + 781011792) - 119400138) + 9365088) - 384027) + 6561)/(5*t^3*(t + 1)^9*(2*t - 1)^2*(8*t - 1)^8))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(177507240247296 - 154618822656*t) - 8020817602412544) + 81574912799539200) - 117350108944662528) - 58866438733037568) + 1239211142144851968) + 2569498685744873472) + 4625344791017422848) + 10665715608135401472) + 19625365063039057920) + 27381647141001953280) + 32200855780447420416) + 33350896479359139840) + 29851990049424162816) + 22728332896711630848) + 14834062566249154560) + 8408008427107322880) + 4139742062850969600) + 1751978042794679040) + 633176289521208576) + 196273878836585184) + 52338168998930304) + 11812789135363320) + 2194594989346188) + 332441751655188) + 41703461692722) + 4349776327758) + 400632079392) + 42230963088) + 2883622860) - 845914500) - 313925436) - 47258100) - 3642606) - 118098)/(5*t*(t + 1)^9*(2*t - 1)^8*(2*t + 1)^10*(4*t + 1)^4*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(103079215104*t + 1340029796352) - 5315022028800) + 9028730999537664) - 270847513794183168) + 1654050636951453696) + 1254155683255812096) - 1803181206376808448) + 19784781572257873920) + 78521426161856151552) + 170170458922346348544) + 339053276524153405440) + 622215989296174596096) + 954957176228102406144) + 1224188154261792423936) + 1352682839110192496640) + 1306890087283833126912) + 1101424206818421080064) + 807550306277795794944) + 516616327740892022784) + 289581673280671060992) + 142269781804855280640) + 61048776459316717440) + 22802375233591108416) + 7405161201028587168) + 2087648273676271104) + 507381059832366024) + 104986457640369348) + 18289606204298310) + 2674985838103638) + 329586305207946) + 34161940546800) + 2820411464259) + 80840320071) - 40189158816) - 8785442040) + 161118288) + 433596696) + 98822406) + 11518956) + 725199) + 19683)/(5*t^3*(t + 1)^9*(2*t - 1)^8*(2*t + 1)^12*(4*t + 1)^4*(4*t^2 + 2*t + 1)^2))*k
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def certValue10 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(51539607552 - 50331648*t) - 742869958656) + 13052405612544) - 28676899995648) + 154103426580480) - 140221536534528) + 366569016262656) - 178308372627456) + 263809105133568) - 75059648987136) + 65952276283392) - 11144273289216) + 5727640879104) - 547740377088) + 150491627520) - 7001196288) + 796655616) - 11335296) + 196608) - 48))/((2*t - 1)^11*(2*t + 1)^11)) +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(145310286348288 - 42278584320*t) - 12758617933479936) + 196076183677304832) - 957688595352649728) + 1981209828969529344) - 2150556405561824256) + 1388990744786815488) - 607155601634954856) + 173220382234839564) - 42129634750283592) + 4723703171134866) - 1149607320409080) - 33082201150290) - 18032978274480) - 712493539740) - 4340864088) - 16864830504) + 2331069048) - 176352822) + 7049016) - 118098)/(5*t*(t + 1)^10*(2*t - 1)^2*(8*t - 1)^9))*f +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(1142476618334208 - 586464362496*t) - 74772828880109568) + 979359577451790336) - 4387861692796993536) + 8776784402883809280) - 9488703590417488896) + 6248703935043131328) - 2786172378402981276) + 840914843766439158) - 203323385618324196) + 27754183038164256) - 5463583197801282) + 8259286026189) - 89666972320950) - 5351425123689) + 76937168592) - 21217989312) - 18854469216) + 4713206406) - 551353842) + 36204957) - 1292934) + 19683)/(5*t^3*(t + 1)^10*(2*t - 1)^2*(8*t - 1)^9))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(2164663517184*t - 5710691595976704) + 411993971217137664) - 6301647944508506112) + 19105672034173059072) - 7362541468734455808) - 155755550186661740544) - 250356011041208401920) - 601766096171603853312) - 1892972400018434555904) - 4063729766050479734784) - 6735798750750238310400) - 9794682361366436118528) - 12586537782554283343872) - 13926625878452608106496) - 13260296370659713155072) - 11013921255601416830976) - 8039339950934009290752) - 5147243411731152629760) - 2881425777361741264896) - 1411250070693167253504) - 606166503601690238976) - 228060818367592397184) - 74700682485855648768) - 21170420903128108032) - 5182049245512531312) - 1093433782216932216) - 196444130346461700) - 29446366492143288) - 3655466900859906) - 378360350283816) - 30433318394310) - 1209902482512) + 61408412172) - 5820780744) - 7229824128) - 1654819704) - 197077338) - 12717720) - 354294)/(5*t*(t + 1)^10*(2*t - 1)^9*(2*t + 1)^11*(4*t + 1)^5*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(1649267441664*t + 23502061043712) + 382114650390528) - 312635419709669376) + 15498597026878193664) - 154465695887265890304) + 108338409269241053184) + 356588408316283060224) - 2736586066990448246784) - 9551922827804333309952) - 22135392281359017836544) - 55397634710513557438464) - 123820191894379365924864) - 224683403206361446612992) - 344278728042129063149568) - 461315279587295830867968) - 543088496610673905500160) - 559868944784403953614848) - 506567772935206891388928) - 404495407303221465612288) - 286032432047980804300800) - 179187883565815597031424) - 99386707655401227141120) - 48806675762568454789632) - 21224690431729921836288) - 8164270120271485201920) - 2769367434184644306624) - 825185804613013521984) - 215259329806499168496) - 48981907347462927168) - 9658972530766713516) - 1633252264359420366) - 234092630215759236) - 28143321432226848) - 2776202354142762) - 211824763114857) - 12694230071910) - 1450344761787) - 321378441072) - 31105745232) + 6396926496) + 2763444882) + 470457222) + 45563943) + 2473914) + 59049)/(5*t^3*(t + 1)^10*(2*t - 1)^9*(2*t + 1)^13*(4*t + 1)^5*(4*t^2 + 2*t + 1)^2))*k
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def certValue11 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(201326592*t - 412316860416) + 8915496468480) - 209869281951744) + 587652529127424) - 3933425538957312) + 4413710322892800) - 14195863345692672) + 8522424462606336) - 15684330433019904) + 5620633399590912) - 6331418523205632) + 1405158349897728) - 980270652063744) + 133162882228224) - 55452591194112) + 4310263987200) - 960308969472) + 35867463936) - 3202351104) + 34009920) - 393216) + 48))/((2*t - 1)^12*(2*t + 1)^12)) +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(338228674560*t - 2330850968469504) + 320181360830447616) - 7259578751766233088) + 51167591379003506688) - 150454640386108882944) + 226035490019349823488) - 199146501095052791808) + 115180581311261143488) - 45315134683429420584) + 13590309668106939012) - 2643219943278512508) + 550281992827935690) - 27601819468754742) + 12423363381895410) + 792232837806330) + 129925248908004) + 6220575698364) + 630527132808) - 93206306088) + 10611203634) - 676722366) + 23663970) - 354294)/(5*t*(t + 1)^11*(2*t - 1)^2*(8*t - 1)^10))*f +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(5029943574528*t - 19489981433118720) + 1980693909658927104) - 37843846654435786752) + 241379603765569781760) - 675634138915950133248) + 998358482606206402560) - 885058841164368291840) + 519883373013448291488) - 211386166218138189276) + 64551116674648964418) - 13622728406306716590) + 2684826103346941344) - 214891118688935046) + 57257340265486083) + 2761775440894419) + 722407875995115) + 28511011841301) + 3680907895872) + 267559890240) - 144793006986) + 25101179220) - 2397540597) + 135742443) - 4298289) + 59049)/(5*t^3*(t + 1)^11*(2*t - 1)^2*(8*t - 1)^10))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(183089714184585216 - 39582418599936*t) - 20759000053211725824) + 466706841456579969024) - 2394963635452426321920) + 3106013390077899571200) + 17476986542514581274624) + 17811103479747506601984) + 78062027821912726437888) + 317583577202124033884160) + 758836769068897888370688) + 1473412781267615137923072) + 2595135574654835276906496) + 4008646727298103459184640) + 5318005102279311675359232) + 6135381722027002736148480) + 6241321030046269931126784) + 5616397022982901132492800) + 4466111617263267744546816) + 3141117097047174797180928) + 1959219497099263138136064) + 1085484021087004468236288) + 533820844728124914567168) + 232587897702560880634368) + 89661147565696312642560) + 30552928692169876110720) + 9181233490785627519936) + 2420585940800907281376) + 556510577351399468352) + 111110043279541856760) + 19184506812428688972) + 2831080909603990788) + 349416588935730294) + 35474852360038230) + 3002203060640478) + 222177834722430) + 15191206972956) + 778678892820) - 100101349656) - 45674412768) - 7924813938) - 783509634) - 43504434) - 1062882)/(5*t*(t + 1)^11*(2*t - 1)^10*(2*t + 1)^12*(4*t + 1)^6*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(26388279066624*t + 409018325532672) - 1055531162664960) + 10813606699223482368) - 853990947856469458944) + 13195250325138802999296) - 32544063083768683954176) - 24254410073431691231232) + 386494229414889583017984) + 1040980896549767498170368) + 2669462837739518750097408) + 8678761306146871317626880) + 22873641681653344015220736) + 47882674055879078593953792) + 86224866554023277487980544) + 137124839499741555515719680) + 191685508396969163663867904) + 235318674497291143166558208) + 255304824656141351912079360) + 246267862118502559090606080) + 211789432098827307625611264) + 162565313184182392986992640) + 111504684257054615589912576) + 68437079625073690624425984) + 37614955983428286736017408) + 18509923799139310241430528) + 8147383757238108152001024) + 3204030216388796764629504) + 1124214761355530475982080) + 351212688070126350407040) + 97372573570527523409472) + 23857603299460287800640) + 5143045328774896797624) + 970733559726762916788) + 159273868663686972486) + 22466010811676917590) + 2689770121462877556) + 271378608774268122) + 23106808066427445) + 1621532081565765) + 70191538233897) - 4980515368257) - 1489946612136) - 22712377032) + 58349790246) + 15269150856) + 2097348957) + 174089373) + 8313621) + 177147)/(5*t^3*(t + 1)^11*(2*t - 1)^10*(2*t + 1)^14*(4*t + 1)^6*(4*t^2 + 2*t + 1)^2))*k
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def certValue12 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(3298534883328 - 805306368*t) - 106990588133376) + 3366979482157056) - 11940276008386560) + 98599598574010368) - 134749287094419456) + 525069286763397120) - 381840356143005696) + 854507030851878912) - 375144236521095168) + 523488715176148992) - 146136468389363712) + 130872178794037248) - 23446514782568448) + 13351672357060608) - 1491563891183616) + 512762975354880) - 32897775169536) + 6018041905152) - 182194152960) + 12844007424) - 102034176) + 786432) - 48))/((2*t - 1)^13*(2*t + 1)^13)) +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(37345103563456512 - 2705829396480*t) - 7931815598021935104) + 259891031802806009856) - 2582030963527391379456) + 10552223577652992147456) - 21605245600337892016128) + 25487337114355199311872) - 19323549733560685088256) + 10017326596460365155456) - 3814090500170550255336) + 1040049054451587860316) - 241189443171783772920) + 31568097863618595774) - 6984058958346166524) - 77489914257294336) - 140411521821478572) - 10643879109467646) - 1140079599750816) - 47980684298484) + 2116463123664) - 499835692638) + 45626809860) - 2524062312) + 78505812) - 1062882)/(5*t*(t + 1)^12*(2*t - 1)^2*(8*t - 1)^11))*f +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(330932779254546432 - 42945377992704*t) - 51671580275562774528) + 1413886736152362221568) - 12573509985916938092544) + 48290967515223048585216) - 96104326594870042656768) + 112821164297850201096192) - 86255847140914470261504) + 45654224629268453469696) - 17750335228995316584732) + 5057927551514960109390) - 1176510143485083517236) + 177351030865731683310) - 33390676555289827302) + 735435747425906289) - 648648859104506814) - 46689691679358576) - 6234952973771448) - 362782421551281) - 4041326122464) + 3190271119542) - 912960275478) + 123090317175) - 9974656494) + 497057100) - 14147184) + 177147)/(5*t^3*(t + 1)^12*(2*t - 1)^2*(8*t - 1)^11))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(554153860399104*t - 5868449799207911424) + 1031587899490858696704) - 33467095865886014177280) + 264507108941149274898432) - 639235084169413184716800) - 1620708491269858066956288) - 274151906261533817044992) - 10942778861323049584558080) - 51005524297760366395392000) - 130473587451803039302680576) - 296361856441106569195683840) - 622596316885249831282409472) - 1127931826426372326451838976) - 1755152133625369810251546624) - 2398339372902262211576070144) - 2908369967451518339432054784) - 3131894897029402815164055552) - 2997428674031036727948214272) - 2557877261851539426877636608) - 1952316861858327985331503104) - 1334720944138246622433607680) - 817579709929423879419691008) - 448771025321699968186785792) - 220779131589010345167931392) - 97325615597215249186412544) - 38399366923858443215158272) - 13532537259309418153857792) - 4250308573226955573884160) - 1187026993503213800898240) - 293856050951369722522944) - 64159422330278573198640) - 12276755172065102739768) - 2046928717281602496564) - 295753073668447377096) - 36652394460773218086) - 3822864060669750756) - 328916053247578488) - 23046506469017748) - 1231683713892522) - 34698331736640) - 1241786329236) - 993070323216) - 255001632858) - 35536690980) - 3006487296) - 146530260) - 3188646)/(5*t*(t + 1)^12*(2*t - 1)^11*(2*t + 1)^13*(4*t + 1)^7*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(422212465065984*t + 7072058789855232) + 123022157008601088) - 369712218602842619904) + 45851015509721430884352) - 1059629035731163426062336) + 5018307786771490167324672) - 2332885070443847482343424) - 50968659949695864271798272) - 93623633824265104011558912) - 308109704864403876728537088) - 1337819960798657680345399296) - 3990471111858588391594524672) - 9470152605286588804447076352) - 19830448438266404083888816128) - 36807250493513212886016589824) - 59907401821714609133536149504) - 85870829472556176351864815616) - 109378857303113917247234506752) - 124475577383147529927467728896) - 126867479610745033696423968768) - 116040060518806240687912255488) - 95465369729930150270994481152) - 70779958624421866836521779200) - 47350197182165727003373240320) - 28597505800246372995502940160) - 15596712738703089680679972864) - 7681387838766947014158446592) - 3415015905211495844420994048) - 1369326122219759640153048576) - 494500095484560825016831488) - 160541462933400301677204480) - 46756254745083980977964544) - 12182834797446767966653344) - 2829701105520283544536272) - 583220460832929307501776) - 106119382485434094214956) - 16950432728672816960214) - 2359537370478799503948) - 283150443610309339854) - 28863311316033432726) - 2458879626860518149) - 172158304958171586) - 9885610049217696) - 582228429263892) - 63420617067459) - 6270253516608) + 673347964266) + 394979845410) + 76967107533) + 8907765726) + 647611476) + 27610356) + 531441)/(5*t^3*(t + 1)^12*(2*t - 1)^11*(2*t + 1)^15*(4*t + 1)^7*(4*t^2 + 2*t + 1)^2))*k
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def certValue13 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(3221225472*t - 26388279066624) + 1283907190259712) - 53950836551712768) + 241266303694798848) - 2440463914383704064) + 4023725834819862528) - 18774209147908915200) + 16306489275942174720) - 43631528395816304640) + 22997632461359284224) - 38799570822085214208) + 13226259904063340544) - 14657684024932171776) + 3306564976015835136) - 2424973176380325888) + 359338007208738816) - 170435657796157440) + 15924305933537280) - 4583547155251200) + 245588735035392) - 37238524084224) + 920357908992) - 51451527168) + 306107328) - 1572864) + 48))/((2*t - 1)^14*(2*t + 1)^14)) +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(21646635171840*t - 597968737341014016) + 194701873008787587072) - 9070926470050499002368) + 124590419379141243568128) - 693989812896804064198656) + 1907056247353683781091328) - 2970127647248518130761728) + 2920048803641594029142016) - 1949809310496559076875776) + 940470963521937884131392) - 333996100119005125748904) + 93929259549343206977172) - 18734797896040190915676) + 3776648795742779389926) - 272624427837572219982) + 93493993061661987168) + 5855572566006665400) + 1665780311127810618) + 128236695497628462) + 8695804101759396) + 181354885304580) + 22536021710682) - 2372835962322) + 188480014632) - 9207242784) + 257985414) - 3188646)/(5*t*(t + 1)^13*(2*t - 1)^2*(8*t - 1)^12))*f +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(365209659113472*t - 5597799587487154176) + 1332647723938112077824) - 51468241661691527430144) + 627141797764937451307008) - 3248317747272907952750592) + 8584538619961772706889728) - 13173633819596776707293184) + 12960800848292598138636288) - 8761363847325695875122432) + 4300608664665773470890720) - 1571605012548792470154204) + 450388666463559539591610) - 95655235819918855061718) + 18592235001183906956358) - 1837181072639858927508) + 428952255414234448383) + 15172157513639427579) + 7847930491975194444) + 638446620281946390) + 56370893893032141) + 1524769804720125) + 2187724888422) + 26417711957904) - 5110048096767) + 568671120333) - 40105418616) + 1786148586) - 46186215) + 531441)/(5*t^3*(t + 1)^13*(2*t - 1)^2*(8*t - 1)^12))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(187898374412593790976 - 10133099161583616*t) - 50760673475068044509184) + 2340903925674053216501760) - 27025199307428906416472064) + 103723685900491886677721088) + 92834213840022213255757824) - 186166383845316201271001088) + 1730337094908859869743284224) + 7816725169804932150114385920) + 20905786692260826386534498304) + 56236517171097813799730675712) + 138861437739035383021342556160) + 289083860872321927513185976320) + 519268499492839799577441730560) + 826252036215588622940724264960) + 1170547017836735622277433917440) + 1476071056524641569386748968960) + 1661932692293803512305308139520) + 1678142544154443669564673228800) + 1524289431099951801344671875072) + 1247470744955394188281844072448) + 920946627783817917153203847168) + 614014677516815480834774138880) + 370035983151698688029418651648) + 201641043141623286984021663744) + 99334958718524612126619451392) + 44215903327203048229171255296) + 17769323976228865692022182912) + 6440190974933537113820974080) + 2101538986492239468386237952) + 615999666288186651410620416) + 161744282571207647717170560) + 37928420559633636227651040) + 7913720652662841358878720) + 1461677573605222244204280) + 237429583075868022019980) + 33689580259427946098100) + 4147840499862053679210) + 438506073400016159190) + 39043680375115887264) + 2864841839092611936) + 174308577453067446) + 9296376136645050) + 409931270141436) - 4955948493372) - 6464059474986) - 1288767788118) - 151681971816) - 11224936440) - 487567926) - 9565938)/(5*t*(t + 1)^13*(2*t - 1)^12*(2*t + 1)^14*(4*t + 1)^8*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(6755399441055744*t + 121597189939003392) - 149885425098424320) + 12612133794336120766464) - 2415687250537204735279104) + 81378357531242361255886848) - 626577375802445332777795584) + 1088924931200992969507209216) + 5838987904710513905847238656) + 5164596448857569476088954880) + 36616915234156852634084966400) + 205886872884035695691899600896) + 662843007255118951334157484032) + 1768894059287007091887748153344) + 4281721648397407441632903561216) + 9144027348633764226968768741376) + 17062015484498694214060798377984) + 28133077591429773232193308459008) + 41398771689687576820458171924480) + 54596284085382240792506322124800) + 64690823490890012927986218565632) + 69072014683187958330822519422976) + 66650777041450037163573722480640) + 58253506804150467503564532744192) + 46188207291757625983073909342208) + 33261521102422151495070520049664) + 21774972756453746206370275688448) + 12967468031941852497079008411648) + 7026769359745159958770877718528) + 3464348280729029314884728340480) + 1553384423503118693383449446400) + 633043350417770510838904931328) + 234237302800903729058299823616) + 78586562346506431451790623232) + 23862719387596529721661726848) + 6543331198606876221666817728) + 1615996797498776186969066592) + 358323454168872006297709824) + 71055145340973556449571560) + 12539684081964784238458020) + 1958345798284641993004134) + 268935844077021568558662) + 32224328891928399319470) + 3332313638566701702264) + 293133741269992505181) + 21641801619452415393) + 1328394968328166776) + 63850269689105406) + 1187957064666351) - 211690568587905) - 12011984016810) + 7441010166396) + 2304997467987) + 363398639079) + 36441983676) + 2358390666) + 90827259) + 1594323)/(5*t^3*(t + 1)^13*(2*t - 1)^12*(2*t + 1)^16*(4*t + 1)^8*(4*t^2 + 2*t + 1)^2))*k

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
set_option maxRecDepth 5000 in
lemma certStep0 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue0 t f h g k)=certValue1 t f h g k := by

  dsimp [certValue0,certValue1]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,(show D (2:K)=0 from D.map_natCast 2), (show D (3:K)=0 from D.map_natCast 3), (show D (4:K)=0 from D.map_natCast 4), (show D (5:K)=0 from D.map_natCast 5), (show D (6:K)=0 from D.map_natCast 6), (show D (7:K)=0 from D.map_natCast 7), (show D (8:K)=0 from D.map_natCast 8), (show D (9:K)=0 from D.map_natCast 9), (show D (14:K)=0 from D.map_natCast 14), (show D (15:K)=0 from D.map_natCast 15), (show D (20:K)=0 from D.map_natCast 20), (show D (37:K)=0 from D.map_natCast 37), (show D (44:K)=0 from D.map_natCast 44), (show D (48:K)=0 from D.map_natCast 48), (show D (66:K)=0 from D.map_natCast 66), (show D (108:K)=0 from D.map_natCast 108), (show D (154:K)=0 from D.map_natCast 154), (show D (228:K)=0 from D.map_natCast 228), (show D (240:K)=0 from D.map_natCast 240), (show D (348:K)=0 from D.map_natCast 348), (show D (368:K)=0 from D.map_natCast 368), (show D (396:K)=0 from D.map_natCast 396), (show D (762:K)=0 from D.map_natCast 762), (show D (1152:K)=0 from D.map_natCast 1152), (show D (1920:K)=0 from D.map_natCast 1920), (show D (1944:K)=0 from D.map_natCast 1944), (show D (3014:K)=0 from D.map_natCast 3014), (show D (3038:K)=0 from D.map_natCast 3038), (show D (3072:K)=0 from D.map_natCast 3072), (show D (3462:K)=0 from D.map_natCast 3462), (show D (5796:K)=0 from D.map_natCast 5796), (show D (6384:K)=0 from D.map_natCast 6384), (show D (23104:K)=0 from D.map_natCast 23104), (show D (25056:K)=0 from D.map_natCast 25056), (show D (29568:K)=0 from D.map_natCast 29568), (show D (34816:K)=0 from D.map_natCast 34816)]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
set_option maxRecDepth 5000 in
lemma certStep1 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue1 t f h g k)=certValue2 t f h g k := by

  dsimp [certValue1,certValue2]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,(show D (2:K)=0 from D.map_natCast 2), (show D (3:K)=0 from D.map_natCast 3), (show D (4:K)=0 from D.map_natCast 4), (show D (5:K)=0 from D.map_natCast 5), (show D (6:K)=0 from D.map_natCast 6), (show D (7:K)=0 from D.map_natCast 7), (show D (8:K)=0 from D.map_natCast 8), (show D (9:K)=0 from D.map_natCast 9), (show D (12:K)=0 from D.map_natCast 12), (show D (18:K)=0 from D.map_natCast 18), (show D (20:K)=0 from D.map_natCast 20), (show D (24:K)=0 from D.map_natCast 24), (show D (27:K)=0 from D.map_natCast 27), (show D (48:K)=0 from D.map_natCast 48), (show D (54:K)=0 from D.map_natCast 54), (show D (90:K)=0 from D.map_natCast 90), (show D (154:K)=0 from D.map_natCast 154), (show D (192:K)=0 from D.map_natCast 192), (show D (300:K)=0 from D.map_natCast 300), (show D (384:K)=0 from D.map_natCast 384), (show D (396:K)=0 from D.map_natCast 396), (show D (606:K)=0 from D.map_natCast 606), (show D (666:K)=0 from D.map_natCast 666), (show D (756:K)=0 from D.map_natCast 756), (show D (1482:K)=0 from D.map_natCast 1482), (show D (1620:K)=0 from D.map_natCast 1620), (show D (3042:K)=0 from D.map_natCast 3042), (show D (4176:K)=0 from D.map_natCast 4176), (show D (6144:K)=0 from D.map_natCast 6144), (show D (9216:K)=0 from D.map_natCast 9216), (show D (11520:K)=0 from D.map_natCast 11520), (show D (12006:K)=0 from D.map_natCast 12006), (show D (14976:K)=0 from D.map_natCast 14976), (show D (54720:K)=0 from D.map_natCast 54720), (show D (55296:K)=0 from D.map_natCast 55296), (show D (62460:K)=0 from D.map_natCast 62460), (show D (73344:K)=0 from D.map_natCast 73344), (show D (186696:K)=0 from D.map_natCast 186696), (show D (372672:K)=0 from D.map_natCast 372672), (show D (374304:K)=0 from D.map_natCast 374304)]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
set_option maxRecDepth 5000 in
lemma certStep2 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue2 t f h g k)=certValue3 t f h g k := by

  dsimp [certValue2,certValue3]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,(show D (2:K)=0 from D.map_natCast 2), (show D (3:K)=0 from D.map_natCast 3), (show D (4:K)=0 from D.map_natCast 4), (show D (5:K)=0 from D.map_natCast 5), (show D (6:K)=0 from D.map_natCast 6), (show D (7:K)=0 from D.map_natCast 7), (show D (8:K)=0 from D.map_natCast 8), (show D (9:K)=0 from D.map_natCast 9), (show D (18:K)=0 from D.map_natCast 18), (show D (48:K)=0 from D.map_natCast 48), (show D (54:K)=0 from D.map_natCast 54), (show D (72:K)=0 from D.map_natCast 72), (show D (102:K)=0 from D.map_natCast 102), (show D (183:K)=0 from D.map_natCast 183), (show D (243:K)=0 from D.map_natCast 243), (show D (270:K)=0 from D.map_natCast 270), (show D (288:K)=0 from D.map_natCast 288), (show D (450:K)=0 from D.map_natCast 450), (show D (666:K)=0 from D.map_natCast 666), (show D (768:K)=0 from D.map_natCast 768), (show D (1152:K)=0 from D.map_natCast 1152), (show D (1374:K)=0 from D.map_natCast 1374), (show D (2424:K)=0 from D.map_natCast 2424), (show D (2520:K)=0 from D.map_natCast 2520), (show D (3024:K)=0 from D.map_natCast 3024), (show D (3072:K)=0 from D.map_natCast 3072), (show D (4392:K)=0 from D.map_natCast 4392), (show D (7872:K)=0 from D.map_natCast 7872), (show D (11436:K)=0 from D.map_natCast 11436), (show D (13572:K)=0 from D.map_natCast 13572), (show D (14400:K)=0 from D.map_natCast 14400), (show D (14796:K)=0 from D.map_natCast 14796), (show D (18828:K)=0 from D.map_natCast 18828), (show D (21756:K)=0 from D.map_natCast 21756), (show D (24576:K)=0 from D.map_natCast 24576), (show D (32256:K)=0 from D.map_natCast 32256), (show D (55662:K)=0 from D.map_natCast 55662), (show D (78630:K)=0 from D.map_natCast 78630), (show D (97848:K)=0 from D.map_natCast 97848), (show D (122256:K)=0 from D.map_natCast 122256), (show D (122880:K)=0 from D.map_natCast 122880), (show D (131328:K)=0 from D.map_natCast 131328), (show D (203904:K)=0 from D.map_natCast 203904), (show D (548292:K)=0 from D.map_natCast 548292), (show D (1427712:K)=0 from D.map_natCast 1427712), (show D (1445376:K)=0 from D.map_natCast 1445376), (show D (2073456:K)=0 from D.map_natCast 2073456), (show D (3741552:K)=0 from D.map_natCast 3741552), (show D (4206336:K)=0 from D.map_natCast 4206336), (show D (5162688:K)=0 from D.map_natCast 5162688), (show D (5542656:K)=0 from D.map_natCast 5542656)]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
set_option maxRecDepth 5000 in
lemma certStep3 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue3 t f h g k)=certValue4 t f h g k := by

  dsimp [certValue3,certValue4]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,(show D (2:K)=0 from D.map_natCast 2), (show D (3:K)=0 from D.map_natCast 3), (show D (4:K)=0 from D.map_natCast 4), (show D (5:K)=0 from D.map_natCast 5), (show D (6:K)=0 from D.map_natCast 6), (show D (7:K)=0 from D.map_natCast 7), (show D (8:K)=0 from D.map_natCast 8), (show D (9:K)=0 from D.map_natCast 9), (show D (27:K)=0 from D.map_natCast 27), (show D (48:K)=0 from D.map_natCast 48), (show D (54:K)=0 from D.map_natCast 54), (show D (105:K)=0 from D.map_natCast 105), (show D (162:K)=0 from D.map_natCast 162), (show D (249:K)=0 from D.map_natCast 249), (show D (306:K)=0 from D.map_natCast 306), (show D (357:K)=0 from D.map_natCast 357), (show D (1098:K)=0 from D.map_natCast 1098), (show D (1170:K)=0 from D.map_natCast 1170), (show D (1353:K)=0 from D.map_natCast 1353), (show D (1536:K)=0 from D.map_natCast 1536), (show D (1863:K)=0 from D.map_natCast 1863), (show D (2682:K)=0 from D.map_natCast 2682), (show D (3072:K)=0 from D.map_natCast 3072), (show D (3447:K)=0 from D.map_natCast 3447), (show D (4416:K)=0 from D.map_natCast 4416), (show D (14010:K)=0 from D.map_natCast 14010), (show D (14166:K)=0 from D.map_natCast 14166), (show D (17664:K)=0 from D.map_natCast 17664), (show D (18810:K)=0 from D.map_natCast 18810), (show D (20160:K)=0 from D.map_natCast 20160), (show D (24576:K)=0 from D.map_natCast 24576), (show D (25374:K)=0 from D.map_natCast 25374), (show D (28068:K)=0 from D.map_natCast 28068), (show D (83988:K)=0 from D.map_natCast 83988), (show D (84348:K)=0 from D.map_natCast 84348), (show D (88584:K)=0 from D.map_natCast 88584), (show D (98304:K)=0 from D.map_natCast 98304), (show D (138528:K)=0 from D.map_natCast 138528), (show D (147456:K)=0 from D.map_natCast 147456), (show D (254592:K)=0 from D.map_natCast 254592), (show D (264492:K)=0 from D.map_natCast 264492), (show D (372600:K)=0 from D.map_natCast 372600), (show D (390024:K)=0 from D.map_natCast 390024), (show D (402246:K)=0 from D.map_natCast 402246), (show D (433764:K)=0 from D.map_natCast 433764), (show D (470718:K)=0 from D.map_natCast 470718), (show D (589824:K)=0 from D.map_natCast 589824), (show D (847872:K)=0 from D.map_natCast 847872), (show D (1315008:K)=0 from D.map_natCast 1315008), (show D (1760316:K)=0 from D.map_natCast 1760316), (show D (1803810:K)=0 from D.map_natCast 1803810), (show D (1939968:K)=0 from D.map_natCast 1939968), (show D (2602230:K)=0 from D.map_natCast 2602230), (show D (4515840:K)=0 from D.map_natCast 4515840), (show D (4732128:K)=0 from D.map_natCast 4732128), (show D (5330880:K)=0 from D.map_natCast 5330880), (show D (8645220:K)=0 from D.map_natCast 8645220), (show D (21891960:K)=0 from D.map_natCast 21891960), (show D (35249664:K)=0 from D.map_natCast 35249664), (show D (38261760:K)=0 from D.map_natCast 38261760), (show D (55633728:K)=0 from D.map_natCast 55633728), (show D (57134592:K)=0 from D.map_natCast 57134592), (show D (89933568:K)=0 from D.map_natCast 89933568), (show D (118802496:K)=0 from D.map_natCast 118802496), (show D (151410816:K)=0 from D.map_natCast 151410816)]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
set_option maxRecDepth 5000 in
lemma certStep4 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue4 t f h g k)=certValue5 t f h g k := by

  dsimp [certValue4,certValue5]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,(show D (2:K)=0 from D.map_natCast 2), (show D (3:K)=0 from D.map_natCast 3), (show D (4:K)=0 from D.map_natCast 4), (show D (5:K)=0 from D.map_natCast 5), (show D (6:K)=0 from D.map_natCast 6), (show D (7:K)=0 from D.map_natCast 7), (show D (8:K)=0 from D.map_natCast 8), (show D (9:K)=0 from D.map_natCast 9), (show D (27:K)=0 from D.map_natCast 27), (show D (48:K)=0 from D.map_natCast 48), (show D (81:K)=0 from D.map_natCast 81), (show D (162:K)=0 from D.map_natCast 162), (show D (486:K)=0 from D.map_natCast 486), (show D (552:K)=0 from D.map_natCast 552), (show D (810:K)=0 from D.map_natCast 810), (show D (1200:K)=0 from D.map_natCast 1200), (show D (1296:K)=0 from D.map_natCast 1296), (show D (2232:K)=0 from D.map_natCast 2232), (show D (2340:K)=0 from D.map_natCast 2340), (show D (3072:K)=0 from D.map_natCast 3072), (show D (4284:K)=0 from D.map_natCast 4284), (show D (5640:K)=0 from D.map_natCast 5640), (show D (8136:K)=0 from D.map_natCast 8136), (show D (12288:K)=0 from D.map_natCast 12288), (show D (14058:K)=0 from D.map_natCast 14058), (show D (14592:K)=0 from D.map_natCast 14592), (show D (25434:K)=0 from D.map_natCast 25434), (show D (28476:K)=0 from D.map_natCast 28476), (show D (51858:K)=0 from D.map_natCast 51858), (show D (54459:K)=0 from D.map_natCast 54459), (show D (90705:K)=0 from D.map_natCast 90705), (show D (105660:K)=0 from D.map_natCast 105660), (show D (135168:K)=0 from D.map_natCast 135168), (show D (161280:K)=0 from D.map_natCast 161280), (show D (176640:K)=0 from D.map_natCast 176640), (show D (196608:K)=0 from D.map_natCast 196608), (show D (233472:K)=0 from D.map_natCast 233472), (show D (272418:K)=0 from D.map_natCast 272418), (show D (393216:K)=0 from D.map_natCast 393216), (show D (516096:K)=0 from D.map_natCast 516096), (show D (518814:K)=0 from D.map_natCast 518814), (show D (540672:K)=0 from D.map_natCast 540672), (show D (565038:K)=0 from D.map_natCast 565038), (show D (592038:K)=0 from D.map_natCast 592038), (show D (810720:K)=0 from D.map_natCast 810720), (show D (1269504:K)=0 from D.map_natCast 1269504), (show D (2752512:K)=0 from D.map_natCast 2752512), (show D (3450168:K)=0 from D.map_natCast 3450168), (show D (3747348:K)=0 from D.map_natCast 3747348), (show D (4646244:K)=0 from D.map_natCast 4646244), (show D (7212672:K)=0 from D.map_natCast 7212672), (show D (10782108:K)=0 from D.map_natCast 10782108), (show D (15272244:K)=0 from D.map_natCast 15272244), (show D (17374536:K)=0 from D.map_natCast 17374536), (show D (18266112:K)=0 from D.map_natCast 18266112), (show D (20859048:K)=0 from D.map_natCast 20859048), (show D (21067776:K)=0 from D.map_natCast 21067776), (show D (33640614:K)=0 from D.map_natCast 33640614), (show D (34274304:K)=0 from D.map_natCast 34274304), (show D (35612160:K)=0 from D.map_natCast 35612160), (show D (36102144:K)=0 from D.map_natCast 36102144), (show D (36421632:K)=0 from D.map_natCast 36421632), (show D (50673582:K)=0 from D.map_natCast 50673582), (show D (51378192:K)=0 from D.map_natCast 51378192), (show D (60486336:K)=0 from D.map_natCast 60486336), (show D (69721344:K)=0 from D.map_natCast 69721344), (show D (87399900:K)=0 from D.map_natCast 87399900), (show D (114983424:K)=0 from D.map_natCast 114983424), (show D (135118848:K)=0 from D.map_natCast 135118848), (show D (149370624:K)=0 from D.map_natCast 149370624), (show D (160532292:K)=0 from D.map_natCast 160532292), (show D (456265728:K)=0 from D.map_natCast 456265728), (show D (573786816:K)=0 from D.map_natCast 573786816), (show D (1437585552:K)=0 from D.map_natCast 1437585552), (show D (2373505536:K)=0 from D.map_natCast 2373505536), (show D (2443573344:K)=0 from D.map_natCast 2443573344), (show D (3238986624:K)=0 from D.map_natCast 3238986624), (show D (4211718144:K)=0 from D.map_natCast 4211718144), (show D (4537963008:K)=0 from D.map_natCast 4537963008)]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
set_option maxRecDepth 5000 in
lemma certStep5 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue5 t f h g k)=certValue6 t f h g k := by

  dsimp [certValue5,certValue6]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,(show D (2:K)=0 from D.map_natCast 2), (show D (3:K)=0 from D.map_natCast 3), (show D (4:K)=0 from D.map_natCast 4), (show D (5:K)=0 from D.map_natCast 5), (show D (6:K)=0 from D.map_natCast 6), (show D (7:K)=0 from D.map_natCast 7), (show D (8:K)=0 from D.map_natCast 8), (show D (9:K)=0 from D.map_natCast 9), (show D (48:K)=0 from D.map_natCast 48), (show D (81:K)=0 from D.map_natCast 81), (show D (243:K)=0 from D.map_natCast 243), (show D (486:K)=0 from D.map_natCast 486), (show D (1458:K)=0 from D.map_natCast 1458), (show D (2319:K)=0 from D.map_natCast 2319), (show D (3939:K)=0 from D.map_natCast 3939), (show D (6144:K)=0 from D.map_natCast 6144), (show D (9936:K)=0 from D.map_natCast 9936), (show D (10998:K)=0 from D.map_natCast 10998), (show D (14886:K)=0 from D.map_natCast 14886), (show D (17628:K)=0 from D.map_natCast 17628), (show D (20454:K)=0 from D.map_natCast 20454), (show D (21246:K)=0 from D.map_natCast 21246), (show D (38160:K)=0 from D.map_natCast 38160), (show D (45504:K)=0 from D.map_natCast 45504), (show D (49152:K)=0 from D.map_natCast 49152), (show D (60912:K)=0 from D.map_natCast 60912), (show D (62568:K)=0 from D.map_natCast 62568), (show D (122544:K)=0 from D.map_natCast 122544), (show D (338907:K)=0 from D.map_natCast 338907), (show D (469881:K)=0 from D.map_natCast 469881), (show D (638976:K)=0 from D.map_natCast 638976), (show D (1037259:K)=0 from D.map_natCast 1037259), (show D (1052838:K)=0 from D.map_natCast 1052838), (show D (1064991:K)=0 from D.map_natCast 1064991), (show D (1290240:K)=0 from D.map_natCast 1290240), (show D (1291776:K)=0 from D.map_natCast 1291776), (show D (1572864:K)=0 from D.map_natCast 1572864), (show D (1650402:K)=0 from D.map_natCast 1650402), (show D (2359296:K)=0 from D.map_natCast 2359296), (show D (2773944:K)=0 from D.map_natCast 2773944), (show D (2912256:K)=0 from D.map_natCast 2912256), (show D (3435066:K)=0 from D.map_natCast 3435066), (show D (5167104:K)=0 from D.map_natCast 5167104), (show D (6488064:K)=0 from D.map_natCast 6488064), (show D (7161372:K)=0 from D.map_natCast 7161372), (show D (10223616:K)=0 from D.map_natCast 10223616), (show D (11446272:K)=0 from D.map_natCast 11446272), (show D (12582912:K)=0 from D.map_natCast 12582912), (show D (12737268:K)=0 from D.map_natCast 12737268), (show D (23560470:K)=0 from D.map_natCast 23560470), (show D (32692518:K)=0 from D.map_natCast 32692518), (show D (66818844:K)=0 from D.map_natCast 66818844), (show D (87982080:K)=0 from D.map_natCast 87982080), (show D (103816638:K)=0 from D.map_natCast 103816638), (show D (112402188:K)=0 from D.map_natCast 112402188), (show D (125277696:K)=0 from D.map_natCast 125277696), (show D (154607616:K)=0 from D.map_natCast 154607616), (show D (171343590:K)=0 from D.map_natCast 171343590), (show D (394020630:K)=0 from D.map_natCast 394020630), (show D (437631444:K)=0 from D.map_natCast 437631444), (show D (450958968:K)=0 from D.map_natCast 450958968), (show D (676481280:K)=0 from D.map_natCast 676481280), (show D (753352704:K)=0 from D.map_natCast 753352704), (show D (763712064:K)=0 from D.map_natCast 763712064), (show D (879171624:K)=0 from D.map_natCast 879171624), (show D (913984806:K)=0 from D.map_natCast 913984806), (show D (995749632:K)=0 from D.map_natCast 995749632), (show D (1056983040:K)=0 from D.map_natCast 1056983040), (show D (1330200576:K)=0 from D.map_natCast 1330200576), (show D (1687182336:K)=0 from D.map_natCast 1687182336), (show D (1932075738:K)=0 from D.map_natCast 1932075738), (show D (2032328160:K)=0 from D.map_natCast 2032328160), (show D (2562181632:K)=0 from D.map_natCast 2562181632), (show D (3039833088:K)=0 from D.map_natCast 3039833088), (show D (3345185760:K)=0 from D.map_natCast 3345185760), (show D (3873881436:K)=0 from D.map_natCast 3873881436), (show D (4057151616:K)=0 from D.map_natCast 4057151616), (show D (4268153700:K)=0 from D.map_natCast 4268153700), (show D (4874429952:K)=0 from D.map_natCast 4874429952), (show D (5038424064:K)=0 from D.map_natCast 5038424064), (show D (8001380352:K)=0 from D.map_natCast 8001380352), (show D (14207779752:K)=0 from D.map_natCast 14207779752), (show D (35188714752:K)=0 from D.map_natCast 35188714752), (show D (61649319936:K)=0 from D.map_natCast 61649319936), (show D (72981786336:K)=0 from D.map_natCast 72981786336), (show D (104637324288:K)=0 from D.map_natCast 104637324288), (show D (117104736768:K)=0 from D.map_natCast 117104736768), (show D (127276659648:K)=0 from D.map_natCast 127276659648), (show D (150180711936:K)=0 from D.map_natCast 150180711936), (show D (165496798848:K)=0 from D.map_natCast 165496798848)]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
set_option maxRecDepth 5000 in
lemma certStep6 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue6 t f h g k)=certValue7 t f h g k := by

  dsimp [certValue6,certValue7]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,(show D (2:K)=0 from D.map_natCast 2), (show D (3:K)=0 from D.map_natCast 3), (show D (4:K)=0 from D.map_natCast 4), (show D (5:K)=0 from D.map_natCast 5), (show D (6:K)=0 from D.map_natCast 6), (show D (7:K)=0 from D.map_natCast 7), (show D (8:K)=0 from D.map_natCast 8), (show D (9:K)=0 from D.map_natCast 9), (show D (48:K)=0 from D.map_natCast 48), (show D (243:K)=0 from D.map_natCast 243), (show D (729:K)=0 from D.map_natCast 729), (show D (1458:K)=0 from D.map_natCast 1458), (show D (4374:K)=0 from D.map_natCast 4374), (show D (8850:K)=0 from D.map_natCast 8850), (show D (12288:K)=0 from D.map_natCast 12288), (show D (15654:K)=0 from D.map_natCast 15654), (show D (44352:K)=0 from D.map_natCast 44352), (show D (67680:K)=0 from D.map_natCast 67680), (show D (115251:K)=0 from D.map_natCast 115251), (show D (127113:K)=0 from D.map_natCast 127113), (show D (138624:K)=0 from D.map_natCast 138624), (show D (196608:K)=0 from D.map_natCast 196608), (show D (284904:K)=0 from D.map_natCast 284904), (show D (356598:K)=0 from D.map_natCast 356598), (show D (371082:K)=0 from D.map_natCast 371082), (show D (442890:K)=0 from D.map_natCast 442890), (show D (523134:K)=0 from D.map_natCast 523134), (show D (819927:K)=0 from D.map_natCast 819927), (show D (840744:K)=0 from D.map_natCast 840744), (show D (985917:K)=0 from D.map_natCast 985917), (show D (1046991:K)=0 from D.map_natCast 1046991), (show D (2801664:K)=0 from D.map_natCast 2801664), (show D (3708666:K)=0 from D.map_natCast 3708666), (show D (4333176:K)=0 from D.map_natCast 4333176), (show D (4846086:K)=0 from D.map_natCast 4846086), (show D (8097024:K)=0 from D.map_natCast 8097024), (show D (10321920:K)=0 from D.map_natCast 10321920), (show D (10360338:K)=0 from D.map_natCast 10360338), (show D (10564854:K)=0 from D.map_natCast 10564854), (show D (12582912:K)=0 from D.map_natCast 12582912), (show D (25165824:K)=0 from D.map_natCast 25165824), (show D (26692635:K)=0 from D.map_natCast 26692635), (show D (33030144:K)=0 from D.map_natCast 33030144), (show D (35487744:K)=0 from D.map_natCast 35487744), (show D (42362574:K)=0 from D.map_natCast 42362574), (show D (59375616:K)=0 from D.map_natCast 59375616), (show D (72339456:K)=0 from D.map_natCast 72339456), (show D (101892096:K)=0 from D.map_natCast 101892096), (show D (113487480:K)=0 from D.map_natCast 113487480), (show D (117010602:K)=0 from D.map_natCast 117010602), (show D (117632250:K)=0 from D.map_natCast 117632250), (show D (129552384:K)=0 from D.map_natCast 129552384), (show D (179306496:K)=0 from D.map_natCast 179306496), (show D (232783872:K)=0 from D.map_natCast 232783872), (show D (237502464:K)=0 from D.map_natCast 237502464), (show D (605684214:K)=0 from D.map_natCast 605684214), (show D (673869084:K)=0 from D.map_natCast 673869084), (show D (1226082168:K)=0 from D.map_natCast 1226082168), (show D (1448078940:K)=0 from D.map_natCast 1448078940), (show D (2100215808:K)=0 from D.map_natCast 2100215808), (show D (3298295808:K)=0 from D.map_natCast 3298295808), (show D (4691626056:K)=0 from D.map_natCast 4691626056), (show D (5199888384:K)=0 from D.map_natCast 5199888384), (show D (6779941092:K)=0 from D.map_natCast 6779941092), (show D (8042953716:K)=0 from D.map_natCast 8042953716), (show D (12350828544:K)=0 from D.map_natCast 12350828544), (show D (15539869548:K)=0 from D.map_natCast 15539869548), (show D (21299329620:K)=0 from D.map_natCast 21299329620), (show D (24132040704:K)=0 from D.map_natCast 24132040704), (show D (24476687352:K)=0 from D.map_natCast 24476687352), (show D (44141384808:K)=0 from D.map_natCast 44141384808), (show D (47509438464:K)=0 from D.map_natCast 47509438464), (show D (53787508992:K)=0 from D.map_natCast 53787508992), (show D (54948417630:K)=0 from D.map_natCast 54948417630), (show D (70977613824:K)=0 from D.map_natCast 70977613824), (show D (75123565638:K)=0 from D.map_natCast 75123565638), (show D (77002883568:K)=0 from D.map_natCast 77002883568), (show D (111832564224:K)=0 from D.map_natCast 111832564224), (show D (117600878592:K)=0 from D.map_natCast 117600878592), (show D (190254022656:K)=0 from D.map_natCast 190254022656), (show D (192888242076:K)=0 from D.map_natCast 192888242076), (show D (207184822272:K)=0 from D.map_natCast 207184822272), (show D (219831693696:K)=0 from D.map_natCast 219831693696), (show D (235226380608:K)=0 from D.map_natCast 235226380608), (show D (257200840620:K)=0 from D.map_natCast 257200840620), (show D (431874459648:K)=0 from D.map_natCast 431874459648), (show D (469655832960:K)=0 from D.map_natCast 469655832960), (show D (470618996736:K)=0 from D.map_natCast 470618996736), (show D (704000361600:K)=0 from D.map_natCast 704000361600), (show D (871262171136:K)=0 from D.map_natCast 871262171136), (show D (884375224320:K)=0 from D.map_natCast 884375224320), (show D (932214508896:K)=0 from D.map_natCast 932214508896), (show D (1009490899968:K)=0 from D.map_natCast 1009490899968), (show D (1070965960704:K)=0 from D.map_natCast 1070965960704), (show D (2841849412656:K)=0 from D.map_natCast 2841849412656), (show D (5925057183744:K)=0 from D.map_natCast 5925057183744), (show D (7295717673984:K)=0 from D.map_natCast 7295717673984), (show D (8870418186240:K)=0 from D.map_natCast 8870418186240), (show D (13679089225728:K)=0 from D.map_natCast 13679089225728), (show D (15086729603904:K)=0 from D.map_natCast 15086729603904), (show D (24826905569280:K)=0 from D.map_natCast 24826905569280), (show D (27291375894528:K)=0 from D.map_natCast 27291375894528), (show D (34036111937280:K)=0 from D.map_natCast 34036111937280), (show D (39486720211968:K)=0 from D.map_natCast 39486720211968), (show D (40572551605248:K)=0 from D.map_natCast 40572551605248)]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
set_option maxRecDepth 5000 in
lemma certStep7 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue7 t f h g k)=certValue8 t f h g k := by

  dsimp [certValue7,certValue8]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,(show D (2:K)=0 from D.map_natCast 2), (show D (3:K)=0 from D.map_natCast 3), (show D (4:K)=0 from D.map_natCast 4), (show D (5:K)=0 from D.map_natCast 5), (show D (6:K)=0 from D.map_natCast 6), (show D (7:K)=0 from D.map_natCast 7), (show D (8:K)=0 from D.map_natCast 8), (show D (9:K)=0 from D.map_natCast 9), (show D (10:K)=0 from D.map_natCast 10), (show D (48:K)=0 from D.map_natCast 48), (show D (729:K)=0 from D.map_natCast 729), (show D (2187:K)=0 from D.map_natCast 2187), (show D (4374:K)=0 from D.map_natCast 4374), (show D (13122:K)=0 from D.map_natCast 13122), (show D (24576:K)=0 from D.map_natCast 24576), (show D (32037:K)=0 from D.map_natCast 32037), (show D (58281:K)=0 from D.map_natCast 58281), (show D (165978:K)=0 from D.map_natCast 165978), (show D (270954:K)=0 from D.map_natCast 270954), (show D (418368:K)=0 from D.map_natCast 418368), (show D (542889:K)=0 from D.map_natCast 542889), (show D (626583:K)=0 from D.map_natCast 626583), (show D (786432:K)=0 from D.map_natCast 786432), (show D (2133774:K)=0 from D.map_natCast 2133774), (show D (2235939:K)=0 from D.map_natCast 2235939), (show D (2313954:K)=0 from D.map_natCast 2313954), (show D (3091647:K)=0 from D.map_natCast 3091647), (show D (4074111:K)=0 from D.map_natCast 4074111), (show D (6226038:K)=0 from D.map_natCast 6226038), (show D (7418085:K)=0 from D.map_natCast 7418085), (show D (11796480:K)=0 from D.map_natCast 11796480), (show D (12840246:K)=0 from D.map_natCast 12840246), (show D (15230682:K)=0 from D.map_natCast 15230682), (show D (15619734:K)=0 from D.map_natCast 15619734), (show D (46584576:K)=0 from D.map_natCast 46584576), (show D (52497765:K)=0 from D.map_natCast 52497765), (show D (68260653:K)=0 from D.map_natCast 68260653), (show D (82575360:K)=0 from D.map_natCast 82575360), (show D (100663296:K)=0 from D.map_natCast 100663296), (show D (143784207:K)=0 from D.map_natCast 143784207), (show D (163449378:K)=0 from D.map_natCast 163449378), (show D (196090038:K)=0 from D.map_natCast 196090038), (show D (215928234:K)=0 from D.map_natCast 215928234), (show D (229522185:K)=0 from D.map_natCast 229522185), (show D (232120287:K)=0 from D.map_natCast 232120287), (show D (402653184:K)=0 from D.map_natCast 402653184), (show D (428408832:K)=0 from D.map_natCast 428408832), (show D (468320256:K)=0 from D.map_natCast 468320256), (show D (603979776:K)=0 from D.map_natCast 603979776), (show D (797869056:K)=0 from D.map_natCast 797869056), (show D (897712128:K)=0 from D.map_natCast 897712128), (show D (979115454:K)=0 from D.map_natCast 979115454), (show D (1615629513:K)=0 from D.map_natCast 1615629513), (show D (2427864750:K)=0 from D.map_natCast 2427864750), (show D (2981412864:K)=0 from D.map_natCast 2981412864), (show D (3019898880:K)=0 from D.map_natCast 3019898880), (show D (3191476224:K)=0 from D.map_natCast 3191476224), (show D (3800039424:K)=0 from D.map_natCast 3800039424), (show D (4227858432:K)=0 from D.map_natCast 4227858432), (show D (7493124096:K)=0 from D.map_natCast 7493124096), (show D (7610214282:K)=0 from D.map_natCast 7610214282), (show D (7699879134:K)=0 from D.map_natCast 7699879134), (show D (22900899840:K)=0 from D.map_natCast 22900899840), (show D (34503819264:K)=0 from D.map_natCast 34503819264), (show D (39155113314:K)=0 from D.map_natCast 39155113314), (show D (64069422948:K)=0 from D.map_natCast 64069422948), (show D (67754386656:K)=0 from D.map_natCast 67754386656), (show D (141828254748:K)=0 from D.map_natCast 141828254748), (show D (169435201536:K)=0 from D.map_natCast 169435201536), (show D (183066176412:K)=0 from D.map_natCast 183066176412), (show D (219822931968:K)=0 from D.map_natCast 219822931968), (show D (374199775884:K)=0 from D.map_natCast 374199775884), (show D (515260020102:K)=0 from D.map_natCast 515260020102), (show D (697289564160:K)=0 from D.map_natCast 697289564160), (show D (783479140206:K)=0 from D.map_natCast 783479140206), (show D (859906149732:K)=0 from D.map_natCast 859906149732), (show D (1727963762040:K)=0 from D.map_natCast 1727963762040), (show D (2220382835496:K)=0 from D.map_natCast 2220382835496), (show D (2735102462976:K)=0 from D.map_natCast 2735102462976), (show D (2767463645184:K)=0 from D.map_natCast 2767463645184), (show D (3240257486406:K)=0 from D.map_natCast 3240257486406), (show D (3256268783616:K)=0 from D.map_natCast 3256268783616), (show D (3430897717248:K)=0 from D.map_natCast 3430897717248), (show D (3685559396544:K)=0 from D.map_natCast 3685559396544), (show D (3922020522450:K)=0 from D.map_natCast 3922020522450), (show D (6715834584768:K)=0 from D.map_natCast 6715834584768), (show D (7161237209088:K)=0 from D.map_natCast 7161237209088), (show D (9208983453696:K)=0 from D.map_natCast 9208983453696), (show D (10073736870876:K)=0 from D.map_natCast 10073736870876), (show D (11374794768384:K)=0 from D.map_natCast 11374794768384), (show D (12197163926016:K)=0 from D.map_natCast 12197163926016), (show D (16047053880864:K)=0 from D.map_natCast 16047053880864), (show D (16501767050004:K)=0 from D.map_natCast 16501767050004), (show D (20695877669088:K)=0 from D.map_natCast 20695877669088), (show D (49829381446464:K)=0 from D.map_natCast 49829381446464), (show D (64418991095808:K)=0 from D.map_natCast 64418991095808), (show D (67821592117248:K)=0 from D.map_natCast 67821592117248), (show D (69629688201624:K)=0 from D.map_natCast 69629688201624), (show D (99861232371840:K)=0 from D.map_natCast 99861232371840), (show D (113354410819584:K)=0 from D.map_natCast 113354410819584), (show D (162507870904320:K)=0 from D.map_natCast 162507870904320), (show D (174889785835008:K)=0 from D.map_natCast 174889785835008), (show D (207650791784448:K)=0 from D.map_natCast 207650791784448), (show D (244442980537920:K)=0 from D.map_natCast 244442980537920), (show D (246570566215680:K)=0 from D.map_natCast 246570566215680), (show D (254455510491648:K)=0 from D.map_natCast 254455510491648), (show D (282687158928384:K)=0 from D.map_natCast 282687158928384), (show D (502836571275264:K)=0 from D.map_natCast 502836571275264), (show D (565870938685440:K)=0 from D.map_natCast 565870938685440), (show D (707659008418176:K)=0 from D.map_natCast 707659008418176), (show D (1459218879479808:K)=0 from D.map_natCast 1459218879479808), (show D (1699323941177856:K)=0 from D.map_natCast 1699323941177856), (show D (3458283117362688:K)=0 from D.map_natCast 3458283117362688), (show D (4232939100045312:K)=0 from D.map_natCast 4232939100045312), (show D (6037816699883520:K)=0 from D.map_natCast 6037816699883520), (show D (7420160616136704:K)=0 from D.map_natCast 7420160616136704), (show D (8909798945166336:K)=0 from D.map_natCast 8909798945166336), (show D (9681800401108992:K)=0 from D.map_natCast 9681800401108992), (show D (10851483803510784:K)=0 from D.map_natCast 10851483803510784), (show D (10982964289769472:K)=0 from D.map_natCast 10982964289769472)]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
set_option maxRecDepth 5000 in
lemma certStep8 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue8 t f h g k)=certValue9 t f h g k := by

  dsimp [certValue8,certValue9]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,(show D (2:K)=0 from D.map_natCast 2), (show D (3:K)=0 from D.map_natCast 3), (show D (4:K)=0 from D.map_natCast 4), (show D (5:K)=0 from D.map_natCast 5), (show D (6:K)=0 from D.map_natCast 6), (show D (7:K)=0 from D.map_natCast 7), (show D (8:K)=0 from D.map_natCast 8), (show D (9:K)=0 from D.map_natCast 9), (show D (11:K)=0 from D.map_natCast 11), (show D (48:K)=0 from D.map_natCast 48), (show D (2187:K)=0 from D.map_natCast 2187), (show D (6561:K)=0 from D.map_natCast 6561), (show D (13122:K)=0 from D.map_natCast 13122), (show D (39366:K)=0 from D.map_natCast 39366), (show D (49152:K)=0 from D.map_natCast 49152), (show D (112188:K)=0 from D.map_natCast 112188), (show D (208416:K)=0 from D.map_natCast 208416), (show D (594396:K)=0 from D.map_natCast 594396), (show D (1014300:K)=0 from D.map_natCast 1014300), (show D (1257984:K)=0 from D.map_natCast 1257984), (show D (2323722:K)=0 from D.map_natCast 2323722), (show D (2778606:K)=0 from D.map_natCast 2778606), (show D (3145728:K)=0 from D.map_natCast 3145728), (show D (10533420:K)=0 from D.map_natCast 10533420), (show D (10585836:K)=0 from D.map_natCast 10585836), (show D (18875586:K)=0 from D.map_natCast 18875586), (show D (23689722:K)=0 from D.map_natCast 23689722), (show D (48562176:K)=0 from D.map_natCast 48562176), (show D (51405300:K)=0 from D.map_natCast 51405300), (show D (51796992:K)=0 from D.map_natCast 51796992), (show D (51960492:K)=0 from D.map_natCast 51960492), (show D (85320468:K)=0 from D.map_natCast 85320468), (show D (89446938:K)=0 from D.map_natCast 89446938), (show D (103510488:K)=0 from D.map_natCast 103510488), (show D (159898866:K)=0 from D.map_natCast 159898866), (show D (254678016:K)=0 from D.map_natCast 254678016), (show D (270920052:K)=0 from D.map_natCast 270920052), (show D (351933120:K)=0 from D.map_natCast 351933120), (show D (588608964:K)=0 from D.map_natCast 588608964), (show D (660602880:K)=0 from D.map_natCast 660602880), (show D (805306368:K)=0 from D.map_natCast 805306368), (show D (1577463807:K)=0 from D.map_natCast 1577463807), (show D (1833563220:K)=0 from D.map_natCast 1833563220), (show D (2554295748:K)=0 from D.map_natCast 2554295748), (show D (3094200324:K)=0 from D.map_natCast 3094200324), (show D (3376152576:K)=0 from D.map_natCast 3376152576), (show D (4735588176:K)=0 from D.map_natCast 4735588176), (show D (5152702464:K)=0 from D.map_natCast 5152702464), (show D (6100645734:K)=0 from D.map_natCast 6100645734), (show D (6442450944:K)=0 from D.map_natCast 6442450944), (show D (7634804736:K)=0 from D.map_natCast 7634804736), (show D (7842299904:K)=0 from D.map_natCast 7842299904), (show D (8455716864:K)=0 from D.map_natCast 8455716864), (show D (11317886130:K)=0 from D.map_natCast 11317886130), (show D (19241817147:K)=0 from D.map_natCast 19241817147), (show D (49133125632:K)=0 from D.map_natCast 49133125632), (show D (49727668224:K)=0 from D.map_natCast 49727668224), (show D (51376055220:K)=0 from D.map_natCast 51376055220), (show D (57446572032:K)=0 from D.map_natCast 57446572032), (show D (65197572096:K)=0 from D.map_natCast 65197572096), (show D (75698798592:K)=0 from D.map_natCast 75698798592), (show D (122156875776:K)=0 from D.map_natCast 122156875776), (show D (196532502528:K)=0 from D.map_natCast 196532502528), (show D (216073764864:K)=0 from D.map_natCast 216073764864), (show D (264751827660:K)=0 from D.map_natCast 264751827660), (show D (317216902002:K)=0 from D.map_natCast 317216902002), (show D (560337518592:K)=0 from D.map_natCast 560337518592), (show D (611085560094:K)=0 from D.map_natCast 611085560094), (show D (878905108854:K)=0 from D.map_natCast 878905108854), (show D (1148366880768:K)=0 from D.map_natCast 1148366880768), (show D (1308801319698:K)=0 from D.map_natCast 1308801319698), (show D (3847286685696:K)=0 from D.map_natCast 3847286685696), (show D (4144164746922:K)=0 from D.map_natCast 4144164746922), (show D (4479788589192:K)=0 from D.map_natCast 4479788589192), (show D (5513731375104:K)=0 from D.map_natCast 5513731375104), (show D (5749947376890:K)=0 from D.map_natCast 5749947376890), (show D (11019643181496:K)=0 from D.map_natCast 11019643181496), (show D (19019200167936:K)=0 from D.map_natCast 19019200167936), (show D (26719568446932:K)=0 from D.map_natCast 26719568446932), (show D (35370081838428:K)=0 from D.map_natCast 35370081838428), (show D (41307528369852:K)=0 from D.map_natCast 41307528369852), (show D (51989393895108:K)=0 from D.map_natCast 51989393895108), (show D (99364358602752:K)=0 from D.map_natCast 99364358602752), (show D (122852336173056:K)=0 from D.map_natCast 122852336173056), (show D (135508640469480:K)=0 from D.map_natCast 135508640469480), (show D (136742740414776:K)=0 from D.map_natCast 136742740414776), (show D (151873130594304:K)=0 from D.map_natCast 151873130594304), (show D (200585323814046:K)=0 from D.map_natCast 200585323814046), (show D (204771269541888:K)=0 from D.map_natCast 204771269541888), (show D (231208317839430:K)=0 from D.map_natCast 231208317839430), (show D (248691726322560:K)=0 from D.map_natCast 248691726322560), (show D (254194351079424:K)=0 from D.map_natCast 254194351079424), (show D (263421161316864:K)=0 from D.map_natCast 263421161316864), (show D (566029420634112:K)=0 from D.map_natCast 566029420634112), (show D (573588065325744:K)=0 from D.map_natCast 573588065325744), (show D (609241499036700:K)=0 from D.map_natCast 609241499036700), (show D (881045787377664:K)=0 from D.map_natCast 881045787377664), (show D (999313794662400:K)=0 from D.map_natCast 999313794662400), (show D (1101434620110720:K)=0 from D.map_natCast 1101434620110720), (show D (1156284095283456:K)=0 from D.map_natCast 1156284095283456), (show D (1251250761467244:K)=0 from D.map_natCast 1251250761467244), (show D (1947873522794688:K)=0 from D.map_natCast 1947873522794688), (show D (4482732285493248:K)=0 from D.map_natCast 4482732285493248), (show D (5538682240243776:K)=0 from D.map_natCast 5538682240243776), (show D (5699423250469488:K)=0 from D.map_natCast 5699423250469488), (show D (9152853812969472:K)=0 from D.map_natCast 9152853812969472), (show D (13510626878564352:K)=0 from D.map_natCast 13510626878564352), (show D (15431360732725248:K)=0 from D.map_natCast 15431360732725248), (show D (17124871136870400:K)=0 from D.map_natCast 17124871136870400), (show D (21796691399054352:K)=0 from D.map_natCast 21796691399054352), (show D (22034768809623552:K)=0 from D.map_natCast 22034768809623552), (show D (27934177507087104:K)=0 from D.map_natCast 27934177507087104), (show D (33065613436649472:K)=0 from D.map_natCast 33065613436649472), (show D (34091800294588416:K)=0 from D.map_natCast 34091800294588416), (show D (48028527115158528:K)=0 from D.map_natCast 48028527115158528), (show D (55067253240545280:K)=0 from D.map_natCast 55067253240545280), (show D (69356935513967616:K)=0 from D.map_natCast 69356935513967616), (show D (70391457749389920:K)=0 from D.map_natCast 70391457749389920), (show D (82435355431354368:K)=0 from D.map_natCast 82435355431354368), (show D (86918298510200832:K)=0 from D.map_natCast 86918298510200832), (show D (94280976505294848:K)=0 from D.map_natCast 94280976505294848), (show D (160025122982068224:K)=0 from D.map_natCast 160025122982068224), (show D (194456755492068480:K)=0 from D.map_natCast 194456755492068480), (show D (462961716073915392:K)=0 from D.map_natCast 462961716073915392), (show D (597534030543323136:K)=0 from D.map_natCast 597534030543323136), (show D (947789941565558784:K)=0 from D.map_natCast 947789941565558784), (show D (1191052491781570560:K)=0 from D.map_natCast 1191052491781570560), (show D (1662311324393462784:K)=0 from D.map_natCast 1662311324393462784), (show D (1923510057486385152:K)=0 from D.map_natCast 1923510057486385152), (show D (2507194275468244992:K)=0 from D.map_natCast 2507194275468244992), (show D (2818925151901777920:K)=0 from D.map_natCast 2818925151901777920), (show D (3278576725877465088:K)=0 from D.map_natCast 3278576725877465088), (show D (3545120177663754240:K)=0 from D.map_natCast 3545120177663754240), (show D (3706593587530506240:K)=0 from D.map_natCast 3706593587530506240)]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
set_option maxRecDepth 5000 in
lemma certStep9 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue9 t f h g k)=certValue10 t f h g k := by

  dsimp [certValue9,certValue10]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,(show D (2:K)=0 from D.map_natCast 2), (show D (3:K)=0 from D.map_natCast 3), (show D (4:K)=0 from D.map_natCast 4), (show D (5:K)=0 from D.map_natCast 5), (show D (6:K)=0 from D.map_natCast 6), (show D (7:K)=0 from D.map_natCast 7), (show D (8:K)=0 from D.map_natCast 8), (show D (9:K)=0 from D.map_natCast 9), (show D (10:K)=0 from D.map_natCast 10), (show D (12:K)=0 from D.map_natCast 12), (show D (48:K)=0 from D.map_natCast 48), (show D (6561:K)=0 from D.map_natCast 6561), (show D (19683:K)=0 from D.map_natCast 19683), (show D (39366:K)=0 from D.map_natCast 39366), (show D (98304:K)=0 from D.map_natCast 98304), (show D (118098:K)=0 from D.map_natCast 118098), (show D (384027:K)=0 from D.map_natCast 384027), (show D (725199:K)=0 from D.map_natCast 725199), (show D (2067966:K)=0 from D.map_natCast 2067966), (show D (3642606:K)=0 from D.map_natCast 3642606), (show D (3777216:K)=0 from D.map_natCast 3777216), (show D (9365088:K)=0 from D.map_natCast 9365088), (show D (11518956:K)=0 from D.map_natCast 11518956), (show D (12582912:K)=0 from D.map_natCast 12582912), (show D (44255124:K)=0 from D.map_natCast 44255124), (show D (47258100:K)=0 from D.map_natCast 47258100), (show D (98822406:K)=0 from D.map_natCast 98822406), (show D (119400138:K)=0 from D.map_natCast 119400138), (show D (161118288:K)=0 from D.map_natCast 161118288), (show D (197394432:K)=0 from D.map_natCast 197394432), (show D (313925436:K)=0 from D.map_natCast 313925436), (show D (433596696:K)=0 from D.map_natCast 433596696), (show D (476660988:K)=0 from D.map_natCast 476660988), (show D (781011792:K)=0 from D.map_natCast 781011792), (show D (845914500:K)=0 from D.map_natCast 845914500), (show D (1348869120:K)=0 from D.map_natCast 1348869120), (show D (1493523288:K)=0 from D.map_natCast 1493523288), (show D (2194197084:K)=0 from D.map_natCast 2194197084), (show D (2883622860:K)=0 from D.map_natCast 2883622860), (show D (5284823040:K)=0 from D.map_natCast 5284823040), (show D (6442450944:K)=0 from D.map_natCast 6442450944), (show D (8785442040:K)=0 from D.map_natCast 8785442040), (show D (9346353480:K)=0 from D.map_natCast 9346353480), (show D (10308925908:K)=0 from D.map_natCast 10308925908), (show D (22976397312:K)=0 from D.map_natCast 22976397312), (show D (40189158816:K)=0 from D.map_natCast 40189158816), (show D (42230963088:K)=0 from D.map_natCast 42230963088), (show D (61885906944:K)=0 from D.map_natCast 61885906944), (show D (66686889984:K)=0 from D.map_natCast 66686889984), (show D (68023222272:K)=0 from D.map_natCast 68023222272), (show D (80840320071:K)=0 from D.map_natCast 80840320071), (show D (103079215104:K)=0 from D.map_natCast 103079215104), (show D (116717645376:K)=0 from D.map_natCast 116717645376), (show D (148724339904:K)=0 from D.map_natCast 148724339904), (show D (154618822656:K)=0 from D.map_natCast 154618822656), (show D (400632079392:K)=0 from D.map_natCast 400632079392), (show D (555120328704:K)=0 from D.map_natCast 555120328704), (show D (567371824173:K)=0 from D.map_natCast 567371824173), (show D (808527593472:K)=0 from D.map_natCast 808527593472), (show D (852950556672:K)=0 from D.map_natCast 852950556672), (show D (1340029796352:K)=0 from D.map_natCast 1340029796352), (show D (1381241978880:K)=0 from D.map_natCast 1381241978880), (show D (2056121311392:K)=0 from D.map_natCast 2056121311392), (show D (2820411464259:K)=0 from D.map_natCast 2820411464259), (show D (3108994735014:K)=0 from D.map_natCast 3108994735014), (show D (3411802226688:K)=0 from D.map_natCast 3411802226688), (show D (3930650050560:K)=0 from D.map_natCast 3930650050560), (show D (4267960958976:K)=0 from D.map_natCast 4267960958976), (show D (4349776327758:K)=0 from D.map_natCast 4349776327758), (show D (5315022028800:K)=0 from D.map_natCast 5315022028800), (show D (5881957711872:K)=0 from D.map_natCast 5881957711872), (show D (8881925259264:K)=0 from D.map_natCast 8881925259264), (show D (9040199417856:K)=0 from D.map_natCast 9040199417856), (show D (9617386512609:K)=0 from D.map_natCast 9617386512609), (show D (31239185672100:K)=0 from D.map_natCast 31239185672100), (show D (34161940546800:K)=0 from D.map_natCast 34161940546800), (show D (41703461692722:K)=0 from D.map_natCast 41703461692722), (show D (66567854358528:K)=0 from D.map_natCast 66567854358528), (show D (114875553571038:K)=0 from D.map_natCast 114875553571038), (show D (177507240247296:K)=0 from D.map_natCast 177507240247296), (show D (329586305207946:K)=0 from D.map_natCast 329586305207946), (show D (332441751655188:K)=0 from D.map_natCast 332441751655188), (show D (499149325467648:K)=0 from D.map_natCast 499149325467648), (show D (511403596143804:K)=0 from D.map_natCast 511403596143804), (show D (554113810936050:K)=0 from D.map_natCast 554113810936050), (show D (2194594989346188:K)=0 from D.map_natCast 2194594989346188), (show D (2674985838103638:K)=0 from D.map_natCast 2674985838103638), (show D (2688892012191798:K)=0 from D.map_natCast 2688892012191798), (show D (2764883995262976:K)=0 from D.map_natCast 2764883995262976), (show D (2779559379276660:K)=0 from D.map_natCast 2779559379276660), (show D (5061913544982528:K)=0 from D.map_natCast 5061913544982528), (show D (8020817602412544:K)=0 from D.map_natCast 8020817602412544), (show D (8385047491231656:K)=0 from D.map_natCast 8385047491231656), (show D (9028730999537664:K)=0 from D.map_natCast 9028730999537664), (show D (11812789135363320:K)=0 from D.map_natCast 11812789135363320), (show D (12996738346287690:K)=0 from D.map_natCast 12996738346287690), (show D (16655515579994112:K)=0 from D.map_natCast 16655515579994112), (show D (18266215576571712:K)=0 from D.map_natCast 18266215576571712), (show D (18289606204298310:K)=0 from D.map_natCast 18289606204298310), (show D (23629304456759808:K)=0 from D.map_natCast 23629304456759808), (show D (24248529997479936:K)=0 from D.map_natCast 24248529997479936), (show D (38681403067680732:K)=0 from D.map_natCast 38681403067680732), (show D (52338168998930304:K)=0 from D.map_natCast 52338168998930304), (show D (58866438733037568:K)=0 from D.map_natCast 58866438733037568), (show D (74437577438091264:K)=0 from D.map_natCast 74437577438091264), (show D (81078320773816416:K)=0 from D.map_natCast 81078320773816416), (show D (81574912799539200:K)=0 from D.map_natCast 81574912799539200), (show D (104069259147421440:K)=0 from D.map_natCast 104069259147421440), (show D (104986457640369348:K)=0 from D.map_natCast 104986457640369348), (show D (117350108944662528:K)=0 from D.map_natCast 117350108944662528), (show D (196273878836585184:K)=0 from D.map_natCast 196273878836585184), (show D (270847513794183168:K)=0 from D.map_natCast 270847513794183168), (show D (507381059832366024:K)=0 from D.map_natCast 507381059832366024), (show D (633176289521208576:K)=0 from D.map_natCast 633176289521208576), (show D (1239211142144851968:K)=0 from D.map_natCast 1239211142144851968), (show D (1254155683255812096:K)=0 from D.map_natCast 1254155683255812096), (show D (1654050636951453696:K)=0 from D.map_natCast 1654050636951453696), (show D (1751978042794679040:K)=0 from D.map_natCast 1751978042794679040), (show D (1803181206376808448:K)=0 from D.map_natCast 1803181206376808448), (show D (2087648273676271104:K)=0 from D.map_natCast 2087648273676271104), (show D (2569498685744873472:K)=0 from D.map_natCast 2569498685744873472), (show D (4139742062850969600:K)=0 from D.map_natCast 4139742062850969600), (show D (4625344791017422848:K)=0 from D.map_natCast 4625344791017422848), (show D (7405161201028587168:K)=0 from D.map_natCast 7405161201028587168), (show D (8408008427107322880:K)=0 from D.map_natCast 8408008427107322880), (show D (10665715608135401472:K)=0 from D.map_natCast 10665715608135401472), (show D (14834062566249154560:K)=0 from D.map_natCast 14834062566249154560), (show D (19625365063039057920:K)=0 from D.map_natCast 19625365063039057920), (show D (19784781572257873920:K)=0 from D.map_natCast 19784781572257873920), (show D (22728332896711630848:K)=0 from D.map_natCast 22728332896711630848), (show D (22802375233591108416:K)=0 from D.map_natCast 22802375233591108416), (show D (27381647141001953280:K)=0 from D.map_natCast 27381647141001953280), (show D (29851990049424162816:K)=0 from D.map_natCast 29851990049424162816), (show D (32200855780447420416:K)=0 from D.map_natCast 32200855780447420416), (show D (33350896479359139840:K)=0 from D.map_natCast 33350896479359139840), (show D (61048776459316717440:K)=0 from D.map_natCast 61048776459316717440), (show D (78521426161856151552:K)=0 from D.map_natCast 78521426161856151552), (show D (142269781804855280640:K)=0 from D.map_natCast 142269781804855280640), (show D (170170458922346348544:K)=0 from D.map_natCast 170170458922346348544), (show D (289581673280671060992:K)=0 from D.map_natCast 289581673280671060992), (show D (339053276524153405440:K)=0 from D.map_natCast 339053276524153405440), (show D (516616327740892022784:K)=0 from D.map_natCast 516616327740892022784), (show D (622215989296174596096:K)=0 from D.map_natCast 622215989296174596096), (show D (807550306277795794944:K)=0 from D.map_natCast 807550306277795794944), (show D (954957176228102406144:K)=0 from D.map_natCast 954957176228102406144), (show D (1101424206818421080064:K)=0 from D.map_natCast 1101424206818421080064), (show D (1224188154261792423936:K)=0 from D.map_natCast 1224188154261792423936), (show D (1306890087283833126912:K)=0 from D.map_natCast 1306890087283833126912), (show D (1352682839110192496640:K)=0 from D.map_natCast 1352682839110192496640)]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
set_option maxRecDepth 5000 in
lemma certStep10 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue10 t f h g k)=certValue11 t f h g k := by

  dsimp [certValue10,certValue11]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,(show D (2:K)=0 from D.map_natCast 2), (show D (3:K)=0 from D.map_natCast 3), (show D (4:K)=0 from D.map_natCast 4), (show D (5:K)=0 from D.map_natCast 5), (show D (6:K)=0 from D.map_natCast 6), (show D (7:K)=0 from D.map_natCast 7), (show D (8:K)=0 from D.map_natCast 8), (show D (9:K)=0 from D.map_natCast 9), (show D (10:K)=0 from D.map_natCast 10), (show D (11:K)=0 from D.map_natCast 11), (show D (13:K)=0 from D.map_natCast 13), (show D (48:K)=0 from D.map_natCast 48), (show D (19683:K)=0 from D.map_natCast 19683), (show D (59049:K)=0 from D.map_natCast 59049), (show D (118098:K)=0 from D.map_natCast 118098), (show D (196608:K)=0 from D.map_natCast 196608), (show D (354294:K)=0 from D.map_natCast 354294), (show D (1292934:K)=0 from D.map_natCast 1292934), (show D (2473914:K)=0 from D.map_natCast 2473914), (show D (7049016:K)=0 from D.map_natCast 7049016), (show D (11335296:K)=0 from D.map_natCast 11335296), (show D (12717720:K)=0 from D.map_natCast 12717720), (show D (36204957:K)=0 from D.map_natCast 36204957), (show D (45563943:K)=0 from D.map_natCast 45563943), (show D (50331648:K)=0 from D.map_natCast 50331648), (show D (176352822:K)=0 from D.map_natCast 176352822), (show D (197077338:K)=0 from D.map_natCast 197077338), (show D (470457222:K)=0 from D.map_natCast 470457222), (show D (551353842:K)=0 from D.map_natCast 551353842), (show D (796655616:K)=0 from D.map_natCast 796655616), (show D (1654819704:K)=0 from D.map_natCast 1654819704), (show D (2331069048:K)=0 from D.map_natCast 2331069048), (show D (2763444882:K)=0 from D.map_natCast 2763444882), (show D (4340864088:K)=0 from D.map_natCast 4340864088), (show D (4713206406:K)=0 from D.map_natCast 4713206406), (show D (5820780744:K)=0 from D.map_natCast 5820780744), (show D (6396926496:K)=0 from D.map_natCast 6396926496), (show D (7001196288:K)=0 from D.map_natCast 7001196288), (show D (7229824128:K)=0 from D.map_natCast 7229824128), (show D (16864830504:K)=0 from D.map_natCast 16864830504), (show D (18854469216:K)=0 from D.map_natCast 18854469216), (show D (21217989312:K)=0 from D.map_natCast 21217989312), (show D (31105745232:K)=0 from D.map_natCast 31105745232), (show D (42278584320:K)=0 from D.map_natCast 42278584320), (show D (51539607552:K)=0 from D.map_natCast 51539607552), (show D (61408412172:K)=0 from D.map_natCast 61408412172), (show D (76937168592:K)=0 from D.map_natCast 76937168592), (show D (150491627520:K)=0 from D.map_natCast 150491627520), (show D (321378441072:K)=0 from D.map_natCast 321378441072), (show D (547740377088:K)=0 from D.map_natCast 547740377088), (show D (586464362496:K)=0 from D.map_natCast 586464362496), (show D (712493539740:K)=0 from D.map_natCast 712493539740), (show D (742869958656:K)=0 from D.map_natCast 742869958656), (show D (1209902482512:K)=0 from D.map_natCast 1209902482512), (show D (1450344761787:K)=0 from D.map_natCast 1450344761787), (show D (1649267441664:K)=0 from D.map_natCast 1649267441664), (show D (2164663517184:K)=0 from D.map_natCast 2164663517184), (show D (5351425123689:K)=0 from D.map_natCast 5351425123689), (show D (5727640879104:K)=0 from D.map_natCast 5727640879104), (show D (8259286026189:K)=0 from D.map_natCast 8259286026189), (show D (11144273289216:K)=0 from D.map_natCast 11144273289216), (show D (12694230071910:K)=0 from D.map_natCast 12694230071910), (show D (13052405612544:K)=0 from D.map_natCast 13052405612544), (show D (18032978274480:K)=0 from D.map_natCast 18032978274480), (show D (23502061043712:K)=0 from D.map_natCast 23502061043712), (show D (28676899995648:K)=0 from D.map_natCast 28676899995648), (show D (30433318394310:K)=0 from D.map_natCast 30433318394310), (show D (33082201150290:K)=0 from D.map_natCast 33082201150290), (show D (65952276283392:K)=0 from D.map_natCast 65952276283392), (show D (75059648987136:K)=0 from D.map_natCast 75059648987136), (show D (89666972320950:K)=0 from D.map_natCast 89666972320950), (show D (140221536534528:K)=0 from D.map_natCast 140221536534528), (show D (145310286348288:K)=0 from D.map_natCast 145310286348288), (show D (154103426580480:K)=0 from D.map_natCast 154103426580480), (show D (178308372627456:K)=0 from D.map_natCast 178308372627456), (show D (211824763114857:K)=0 from D.map_natCast 211824763114857), (show D (263809105133568:K)=0 from D.map_natCast 263809105133568), (show D (366569016262656:K)=0 from D.map_natCast 366569016262656), (show D (378360350283816:K)=0 from D.map_natCast 378360350283816), (show D (382114650390528:K)=0 from D.map_natCast 382114650390528), (show D (1142476618334208:K)=0 from D.map_natCast 1142476618334208), (show D (1149607320409080:K)=0 from D.map_natCast 1149607320409080), (show D (2776202354142762:K)=0 from D.map_natCast 2776202354142762), (show D (3655466900859906:K)=0 from D.map_natCast 3655466900859906), (show D (4723703171134866:K)=0 from D.map_natCast 4723703171134866), (show D (5463583197801282:K)=0 from D.map_natCast 5463583197801282), (show D (5710691595976704:K)=0 from D.map_natCast 5710691595976704), (show D (12758617933479936:K)=0 from D.map_natCast 12758617933479936), (show D (27754183038164256:K)=0 from D.map_natCast 27754183038164256), (show D (28143321432226848:K)=0 from D.map_natCast 28143321432226848), (show D (29446366492143288:K)=0 from D.map_natCast 29446366492143288), (show D (42129634750283592:K)=0 from D.map_natCast 42129634750283592), (show D (74772828880109568:K)=0 from D.map_natCast 74772828880109568), (show D (173220382234839564:K)=0 from D.map_natCast 173220382234839564), (show D (196076183677304832:K)=0 from D.map_natCast 196076183677304832), (show D (196444130346461700:K)=0 from D.map_natCast 196444130346461700), (show D (203323385618324196:K)=0 from D.map_natCast 203323385618324196), (show D (234092630215759236:K)=0 from D.map_natCast 234092630215759236), (show D (312635419709669376:K)=0 from D.map_natCast 312635419709669376), (show D (411993971217137664:K)=0 from D.map_natCast 411993971217137664), (show D (607155601634954856:K)=0 from D.map_natCast 607155601634954856), (show D (840914843766439158:K)=0 from D.map_natCast 840914843766439158), (show D (957688595352649728:K)=0 from D.map_natCast 957688595352649728), (show D (979359577451790336:K)=0 from D.map_natCast 979359577451790336), (show D (1093433782216932216:K)=0 from D.map_natCast 1093433782216932216), (show D (1388990744786815488:K)=0 from D.map_natCast 1388990744786815488), (show D (1633252264359420366:K)=0 from D.map_natCast 1633252264359420366), (show D (1981209828969529344:K)=0 from D.map_natCast 1981209828969529344), (show D (2150556405561824256:K)=0 from D.map_natCast 2150556405561824256), (show D (2786172378402981276:K)=0 from D.map_natCast 2786172378402981276), (show D (4387861692796993536:K)=0 from D.map_natCast 4387861692796993536), (show D (5182049245512531312:K)=0 from D.map_natCast 5182049245512531312), (show D (6248703935043131328:K)=0 from D.map_natCast 6248703935043131328), (show D (6301647944508506112:K)=0 from D.map_natCast 6301647944508506112), (show D (7362541468734455808:K)=0 from D.map_natCast 7362541468734455808), (show D (8776784402883809280:K)=0 from D.map_natCast 8776784402883809280), (show D (9488703590417488896:K)=0 from D.map_natCast 9488703590417488896), (show D (9658972530766713516:K)=0 from D.map_natCast 9658972530766713516), (show D (15498597026878193664:K)=0 from D.map_natCast 15498597026878193664), (show D (19105672034173059072:K)=0 from D.map_natCast 19105672034173059072), (show D (21170420903128108032:K)=0 from D.map_natCast 21170420903128108032), (show D (48981907347462927168:K)=0 from D.map_natCast 48981907347462927168), (show D (74700682485855648768:K)=0 from D.map_natCast 74700682485855648768), (show D (108338409269241053184:K)=0 from D.map_natCast 108338409269241053184), (show D (154465695887265890304:K)=0 from D.map_natCast 154465695887265890304), (show D (155755550186661740544:K)=0 from D.map_natCast 155755550186661740544), (show D (215259329806499168496:K)=0 from D.map_natCast 215259329806499168496), (show D (228060818367592397184:K)=0 from D.map_natCast 228060818367592397184), (show D (250356011041208401920:K)=0 from D.map_natCast 250356011041208401920), (show D (356588408316283060224:K)=0 from D.map_natCast 356588408316283060224), (show D (601766096171603853312:K)=0 from D.map_natCast 601766096171603853312), (show D (606166503601690238976:K)=0 from D.map_natCast 606166503601690238976), (show D (825185804613013521984:K)=0 from D.map_natCast 825185804613013521984), (show D (1411250070693167253504:K)=0 from D.map_natCast 1411250070693167253504), (show D (1892972400018434555904:K)=0 from D.map_natCast 1892972400018434555904), (show D (2736586066990448246784:K)=0 from D.map_natCast 2736586066990448246784), (show D (2769367434184644306624:K)=0 from D.map_natCast 2769367434184644306624), (show D (2881425777361741264896:K)=0 from D.map_natCast 2881425777361741264896), (show D (4063729766050479734784:K)=0 from D.map_natCast 4063729766050479734784), (show D (5147243411731152629760:K)=0 from D.map_natCast 5147243411731152629760), (show D (6735798750750238310400:K)=0 from D.map_natCast 6735798750750238310400), (show D (8039339950934009290752:K)=0 from D.map_natCast 8039339950934009290752), (show D (8164270120271485201920:K)=0 from D.map_natCast 8164270120271485201920), (show D (9551922827804333309952:K)=0 from D.map_natCast 9551922827804333309952), (show D (9794682361366436118528:K)=0 from D.map_natCast 9794682361366436118528), (show D (11013921255601416830976:K)=0 from D.map_natCast 11013921255601416830976), (show D (12586537782554283343872:K)=0 from D.map_natCast 12586537782554283343872), (show D (13260296370659713155072:K)=0 from D.map_natCast 13260296370659713155072), (show D (13926625878452608106496:K)=0 from D.map_natCast 13926625878452608106496), (show D (21224690431729921836288:K)=0 from D.map_natCast 21224690431729921836288), (show D (22135392281359017836544:K)=0 from D.map_natCast 22135392281359017836544), (show D (48806675762568454789632:K)=0 from D.map_natCast 48806675762568454789632), (show D (55397634710513557438464:K)=0 from D.map_natCast 55397634710513557438464), (show D (99386707655401227141120:K)=0 from D.map_natCast 99386707655401227141120), (show D (123820191894379365924864:K)=0 from D.map_natCast 123820191894379365924864), (show D (179187883565815597031424:K)=0 from D.map_natCast 179187883565815597031424), (show D (224683403206361446612992:K)=0 from D.map_natCast 224683403206361446612992), (show D (286032432047980804300800:K)=0 from D.map_natCast 286032432047980804300800), (show D (344278728042129063149568:K)=0 from D.map_natCast 344278728042129063149568), (show D (404495407303221465612288:K)=0 from D.map_natCast 404495407303221465612288), (show D (461315279587295830867968:K)=0 from D.map_natCast 461315279587295830867968), (show D (506567772935206891388928:K)=0 from D.map_natCast 506567772935206891388928), (show D (543088496610673905500160:K)=0 from D.map_natCast 543088496610673905500160), (show D (559868944784403953614848:K)=0 from D.map_natCast 559868944784403953614848)]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
set_option maxRecDepth 5000 in
lemma certStep11 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue11 t f h g k)=certValue12 t f h g k := by

  dsimp [certValue11,certValue12]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,(show D (2:K)=0 from D.map_natCast 2), (show D (3:K)=0 from D.map_natCast 3), (show D (4:K)=0 from D.map_natCast 4), (show D (5:K)=0 from D.map_natCast 5), (show D (6:K)=0 from D.map_natCast 6), (show D (7:K)=0 from D.map_natCast 7), (show D (8:K)=0 from D.map_natCast 8), (show D (9:K)=0 from D.map_natCast 9), (show D (10:K)=0 from D.map_natCast 10), (show D (11:K)=0 from D.map_natCast 11), (show D (12:K)=0 from D.map_natCast 12), (show D (14:K)=0 from D.map_natCast 14), (show D (48:K)=0 from D.map_natCast 48), (show D (59049:K)=0 from D.map_natCast 59049), (show D (177147:K)=0 from D.map_natCast 177147), (show D (354294:K)=0 from D.map_natCast 354294), (show D (393216:K)=0 from D.map_natCast 393216), (show D (1062882:K)=0 from D.map_natCast 1062882), (show D (4298289:K)=0 from D.map_natCast 4298289), (show D (8313621:K)=0 from D.map_natCast 8313621), (show D (23663970:K)=0 from D.map_natCast 23663970), (show D (34009920:K)=0 from D.map_natCast 34009920), (show D (43504434:K)=0 from D.map_natCast 43504434), (show D (135742443:K)=0 from D.map_natCast 135742443), (show D (174089373:K)=0 from D.map_natCast 174089373), (show D (201326592:K)=0 from D.map_natCast 201326592), (show D (676722366:K)=0 from D.map_natCast 676722366), (show D (783509634:K)=0 from D.map_natCast 783509634), (show D (2097348957:K)=0 from D.map_natCast 2097348957), (show D (2397540597:K)=0 from D.map_natCast 2397540597), (show D (3202351104:K)=0 from D.map_natCast 3202351104), (show D (7924813938:K)=0 from D.map_natCast 7924813938), (show D (10611203634:K)=0 from D.map_natCast 10611203634), (show D (15269150856:K)=0 from D.map_natCast 15269150856), (show D (22712377032:K)=0 from D.map_natCast 22712377032), (show D (25101179220:K)=0 from D.map_natCast 25101179220), (show D (35867463936:K)=0 from D.map_natCast 35867463936), (show D (45674412768:K)=0 from D.map_natCast 45674412768), (show D (58349790246:K)=0 from D.map_natCast 58349790246), (show D (93206306088:K)=0 from D.map_natCast 93206306088), (show D (100101349656:K)=0 from D.map_natCast 100101349656), (show D (144793006986:K)=0 from D.map_natCast 144793006986), (show D (267559890240:K)=0 from D.map_natCast 267559890240), (show D (338228674560:K)=0 from D.map_natCast 338228674560), (show D (412316860416:K)=0 from D.map_natCast 412316860416), (show D (630527132808:K)=0 from D.map_natCast 630527132808), (show D (778678892820:K)=0 from D.map_natCast 778678892820), (show D (960308969472:K)=0 from D.map_natCast 960308969472), (show D (1489946612136:K)=0 from D.map_natCast 1489946612136), (show D (3680907895872:K)=0 from D.map_natCast 3680907895872), (show D (4310263987200:K)=0 from D.map_natCast 4310263987200), (show D (4980515368257:K)=0 from D.map_natCast 4980515368257), (show D (5029943574528:K)=0 from D.map_natCast 5029943574528), (show D (6220575698364:K)=0 from D.map_natCast 6220575698364), (show D (8915496468480:K)=0 from D.map_natCast 8915496468480), (show D (15191206972956:K)=0 from D.map_natCast 15191206972956), (show D (26388279066624:K)=0 from D.map_natCast 26388279066624), (show D (28511011841301:K)=0 from D.map_natCast 28511011841301), (show D (39582418599936:K)=0 from D.map_natCast 39582418599936), (show D (55452591194112:K)=0 from D.map_natCast 55452591194112), (show D (70191538233897:K)=0 from D.map_natCast 70191538233897), (show D (129925248908004:K)=0 from D.map_natCast 129925248908004), (show D (133162882228224:K)=0 from D.map_natCast 133162882228224), (show D (209869281951744:K)=0 from D.map_natCast 209869281951744), (show D (222177834722430:K)=0 from D.map_natCast 222177834722430), (show D (409018325532672:K)=0 from D.map_natCast 409018325532672), (show D (587652529127424:K)=0 from D.map_natCast 587652529127424), (show D (722407875995115:K)=0 from D.map_natCast 722407875995115), (show D (792232837806330:K)=0 from D.map_natCast 792232837806330), (show D (980270652063744:K)=0 from D.map_natCast 980270652063744), (show D (1055531162664960:K)=0 from D.map_natCast 1055531162664960), (show D (1405158349897728:K)=0 from D.map_natCast 1405158349897728), (show D (1621532081565765:K)=0 from D.map_natCast 1621532081565765), (show D (2330850968469504:K)=0 from D.map_natCast 2330850968469504), (show D (2761775440894419:K)=0 from D.map_natCast 2761775440894419), (show D (3002203060640478:K)=0 from D.map_natCast 3002203060640478), (show D (3933425538957312:K)=0 from D.map_natCast 3933425538957312), (show D (4413710322892800:K)=0 from D.map_natCast 4413710322892800), (show D (5620633399590912:K)=0 from D.map_natCast 5620633399590912), (show D (6331418523205632:K)=0 from D.map_natCast 6331418523205632), (show D (8522424462606336:K)=0 from D.map_natCast 8522424462606336), (show D (12423363381895410:K)=0 from D.map_natCast 12423363381895410), (show D (14195863345692672:K)=0 from D.map_natCast 14195863345692672), (show D (15684330433019904:K)=0 from D.map_natCast 15684330433019904), (show D (19489981433118720:K)=0 from D.map_natCast 19489981433118720), (show D (23106808066427445:K)=0 from D.map_natCast 23106808066427445), (show D (27601819468754742:K)=0 from D.map_natCast 27601819468754742), (show D (35474852360038230:K)=0 from D.map_natCast 35474852360038230), (show D (57257340265486083:K)=0 from D.map_natCast 57257340265486083), (show D (183089714184585216:K)=0 from D.map_natCast 183089714184585216), (show D (214891118688935046:K)=0 from D.map_natCast 214891118688935046), (show D (271378608774268122:K)=0 from D.map_natCast 271378608774268122), (show D (320181360830447616:K)=0 from D.map_natCast 320181360830447616), (show D (349416588935730294:K)=0 from D.map_natCast 349416588935730294), (show D (550281992827935690:K)=0 from D.map_natCast 550281992827935690), (show D (1980693909658927104:K)=0 from D.map_natCast 1980693909658927104), (show D (2643219943278512508:K)=0 from D.map_natCast 2643219943278512508), (show D (2684826103346941344:K)=0 from D.map_natCast 2684826103346941344), (show D (2689770121462877556:K)=0 from D.map_natCast 2689770121462877556), (show D (2831080909603990788:K)=0 from D.map_natCast 2831080909603990788), (show D (7259578751766233088:K)=0 from D.map_natCast 7259578751766233088), (show D (10813606699223482368:K)=0 from D.map_natCast 10813606699223482368), (show D (13590309668106939012:K)=0 from D.map_natCast 13590309668106939012), (show D (13622728406306716590:K)=0 from D.map_natCast 13622728406306716590), (show D (19184506812428688972:K)=0 from D.map_natCast 19184506812428688972), (show D (20759000053211725824:K)=0 from D.map_natCast 20759000053211725824), (show D (22466010811676917590:K)=0 from D.map_natCast 22466010811676917590), (show D (37843846654435786752:K)=0 from D.map_natCast 37843846654435786752), (show D (45315134683429420584:K)=0 from D.map_natCast 45315134683429420584), (show D (51167591379003506688:K)=0 from D.map_natCast 51167591379003506688), (show D (64551116674648964418:K)=0 from D.map_natCast 64551116674648964418), (show D (111110043279541856760:K)=0 from D.map_natCast 111110043279541856760), (show D (115180581311261143488:K)=0 from D.map_natCast 115180581311261143488), (show D (150454640386108882944:K)=0 from D.map_natCast 150454640386108882944), (show D (159273868663686972486:K)=0 from D.map_natCast 159273868663686972486), (show D (199146501095052791808:K)=0 from D.map_natCast 199146501095052791808), (show D (211386166218138189276:K)=0 from D.map_natCast 211386166218138189276), (show D (226035490019349823488:K)=0 from D.map_natCast 226035490019349823488), (show D (241379603765569781760:K)=0 from D.map_natCast 241379603765569781760), (show D (466706841456579969024:K)=0 from D.map_natCast 466706841456579969024), (show D (519883373013448291488:K)=0 from D.map_natCast 519883373013448291488), (show D (556510577351399468352:K)=0 from D.map_natCast 556510577351399468352), (show D (675634138915950133248:K)=0 from D.map_natCast 675634138915950133248), (show D (853990947856469458944:K)=0 from D.map_natCast 853990947856469458944), (show D (885058841164368291840:K)=0 from D.map_natCast 885058841164368291840), (show D (970733559726762916788:K)=0 from D.map_natCast 970733559726762916788), (show D (998358482606206402560:K)=0 from D.map_natCast 998358482606206402560), (show D (2394963635452426321920:K)=0 from D.map_natCast 2394963635452426321920), (show D (2420585940800907281376:K)=0 from D.map_natCast 2420585940800907281376), (show D (3106013390077899571200:K)=0 from D.map_natCast 3106013390077899571200), (show D (5143045328774896797624:K)=0 from D.map_natCast 5143045328774896797624), (show D (9181233490785627519936:K)=0 from D.map_natCast 9181233490785627519936), (show D (13195250325138802999296:K)=0 from D.map_natCast 13195250325138802999296), (show D (17476986542514581274624:K)=0 from D.map_natCast 17476986542514581274624), (show D (17811103479747506601984:K)=0 from D.map_natCast 17811103479747506601984), (show D (23857603299460287800640:K)=0 from D.map_natCast 23857603299460287800640), (show D (24254410073431691231232:K)=0 from D.map_natCast 24254410073431691231232), (show D (30552928692169876110720:K)=0 from D.map_natCast 30552928692169876110720), (show D (32544063083768683954176:K)=0 from D.map_natCast 32544063083768683954176), (show D (78062027821912726437888:K)=0 from D.map_natCast 78062027821912726437888), (show D (89661147565696312642560:K)=0 from D.map_natCast 89661147565696312642560), (show D (97372573570527523409472:K)=0 from D.map_natCast 97372573570527523409472), (show D (232587897702560880634368:K)=0 from D.map_natCast 232587897702560880634368), (show D (317583577202124033884160:K)=0 from D.map_natCast 317583577202124033884160), (show D (351212688070126350407040:K)=0 from D.map_natCast 351212688070126350407040), (show D (386494229414889583017984:K)=0 from D.map_natCast 386494229414889583017984), (show D (533820844728124914567168:K)=0 from D.map_natCast 533820844728124914567168), (show D (758836769068897888370688:K)=0 from D.map_natCast 758836769068897888370688), (show D (1040980896549767498170368:K)=0 from D.map_natCast 1040980896549767498170368), (show D (1085484021087004468236288:K)=0 from D.map_natCast 1085484021087004468236288), (show D (1124214761355530475982080:K)=0 from D.map_natCast 1124214761355530475982080), (show D (1473412781267615137923072:K)=0 from D.map_natCast 1473412781267615137923072), (show D (1959219497099263138136064:K)=0 from D.map_natCast 1959219497099263138136064), (show D (2595135574654835276906496:K)=0 from D.map_natCast 2595135574654835276906496), (show D (2669462837739518750097408:K)=0 from D.map_natCast 2669462837739518750097408), (show D (3141117097047174797180928:K)=0 from D.map_natCast 3141117097047174797180928), (show D (3204030216388796764629504:K)=0 from D.map_natCast 3204030216388796764629504), (show D (4008646727298103459184640:K)=0 from D.map_natCast 4008646727298103459184640), (show D (4466111617263267744546816:K)=0 from D.map_natCast 4466111617263267744546816), (show D (5318005102279311675359232:K)=0 from D.map_natCast 5318005102279311675359232), (show D (5616397022982901132492800:K)=0 from D.map_natCast 5616397022982901132492800), (show D (6135381722027002736148480:K)=0 from D.map_natCast 6135381722027002736148480), (show D (6241321030046269931126784:K)=0 from D.map_natCast 6241321030046269931126784), (show D (8147383757238108152001024:K)=0 from D.map_natCast 8147383757238108152001024), (show D (8678761306146871317626880:K)=0 from D.map_natCast 8678761306146871317626880), (show D (18509923799139310241430528:K)=0 from D.map_natCast 18509923799139310241430528), (show D (22873641681653344015220736:K)=0 from D.map_natCast 22873641681653344015220736), (show D (37614955983428286736017408:K)=0 from D.map_natCast 37614955983428286736017408), (show D (47882674055879078593953792:K)=0 from D.map_natCast 47882674055879078593953792), (show D (68437079625073690624425984:K)=0 from D.map_natCast 68437079625073690624425984), (show D (86224866554023277487980544:K)=0 from D.map_natCast 86224866554023277487980544), (show D (111504684257054615589912576:K)=0 from D.map_natCast 111504684257054615589912576), (show D (137124839499741555515719680:K)=0 from D.map_natCast 137124839499741555515719680), (show D (162565313184182392986992640:K)=0 from D.map_natCast 162565313184182392986992640), (show D (191685508396969163663867904:K)=0 from D.map_natCast 191685508396969163663867904), (show D (211789432098827307625611264:K)=0 from D.map_natCast 211789432098827307625611264), (show D (235318674497291143166558208:K)=0 from D.map_natCast 235318674497291143166558208), (show D (246267862118502559090606080:K)=0 from D.map_natCast 246267862118502559090606080), (show D (255304824656141351912079360:K)=0 from D.map_natCast 255304824656141351912079360)]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
set_option maxRecDepth 5000 in
lemma certStep12 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue12 t f h g k)=certValue13 t f h g k := by

  dsimp [certValue12,certValue13]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,(show D (2:K)=0 from D.map_natCast 2), (show D (3:K)=0 from D.map_natCast 3), (show D (4:K)=0 from D.map_natCast 4), (show D (5:K)=0 from D.map_natCast 5), (show D (6:K)=0 from D.map_natCast 6), (show D (7:K)=0 from D.map_natCast 7), (show D (8:K)=0 from D.map_natCast 8), (show D (9:K)=0 from D.map_natCast 9), (show D (11:K)=0 from D.map_natCast 11), (show D (12:K)=0 from D.map_natCast 12), (show D (13:K)=0 from D.map_natCast 13), (show D (15:K)=0 from D.map_natCast 15), (show D (48:K)=0 from D.map_natCast 48), (show D (177147:K)=0 from D.map_natCast 177147), (show D (531441:K)=0 from D.map_natCast 531441), (show D (786432:K)=0 from D.map_natCast 786432), (show D (1062882:K)=0 from D.map_natCast 1062882), (show D (3188646:K)=0 from D.map_natCast 3188646), (show D (14147184:K)=0 from D.map_natCast 14147184), (show D (27610356:K)=0 from D.map_natCast 27610356), (show D (78505812:K)=0 from D.map_natCast 78505812), (show D (102034176:K)=0 from D.map_natCast 102034176), (show D (146530260:K)=0 from D.map_natCast 146530260), (show D (497057100:K)=0 from D.map_natCast 497057100), (show D (647611476:K)=0 from D.map_natCast 647611476), (show D (805306368:K)=0 from D.map_natCast 805306368), (show D (2524062312:K)=0 from D.map_natCast 2524062312), (show D (3006487296:K)=0 from D.map_natCast 3006487296), (show D (8907765726:K)=0 from D.map_natCast 8907765726), (show D (9974656494:K)=0 from D.map_natCast 9974656494), (show D (12844007424:K)=0 from D.map_natCast 12844007424), (show D (35536690980:K)=0 from D.map_natCast 35536690980), (show D (45626809860:K)=0 from D.map_natCast 45626809860), (show D (76967107533:K)=0 from D.map_natCast 76967107533), (show D (123090317175:K)=0 from D.map_natCast 123090317175), (show D (182194152960:K)=0 from D.map_natCast 182194152960), (show D (255001632858:K)=0 from D.map_natCast 255001632858), (show D (394979845410:K)=0 from D.map_natCast 394979845410), (show D (499835692638:K)=0 from D.map_natCast 499835692638), (show D (673347964266:K)=0 from D.map_natCast 673347964266), (show D (912960275478:K)=0 from D.map_natCast 912960275478), (show D (993070323216:K)=0 from D.map_natCast 993070323216), (show D (1241786329236:K)=0 from D.map_natCast 1241786329236), (show D (2116463123664:K)=0 from D.map_natCast 2116463123664), (show D (2705829396480:K)=0 from D.map_natCast 2705829396480), (show D (3190271119542:K)=0 from D.map_natCast 3190271119542), (show D (3298534883328:K)=0 from D.map_natCast 3298534883328), (show D (4041326122464:K)=0 from D.map_natCast 4041326122464), (show D (6018041905152:K)=0 from D.map_natCast 6018041905152), (show D (6270253516608:K)=0 from D.map_natCast 6270253516608), (show D (32897775169536:K)=0 from D.map_natCast 32897775169536), (show D (34698331736640:K)=0 from D.map_natCast 34698331736640), (show D (42945377992704:K)=0 from D.map_natCast 42945377992704), (show D (47980684298484:K)=0 from D.map_natCast 47980684298484), (show D (63420617067459:K)=0 from D.map_natCast 63420617067459), (show D (106990588133376:K)=0 from D.map_natCast 106990588133376), (show D (362782421551281:K)=0 from D.map_natCast 362782421551281), (show D (422212465065984:K)=0 from D.map_natCast 422212465065984), (show D (512762975354880:K)=0 from D.map_natCast 512762975354880), (show D (554153860399104:K)=0 from D.map_natCast 554153860399104), (show D (582228429263892:K)=0 from D.map_natCast 582228429263892), (show D (1140079599750816:K)=0 from D.map_natCast 1140079599750816), (show D (1231683713892522:K)=0 from D.map_natCast 1231683713892522), (show D (1491563891183616:K)=0 from D.map_natCast 1491563891183616), (show D (3366979482157056:K)=0 from D.map_natCast 3366979482157056), (show D (6234952973771448:K)=0 from D.map_natCast 6234952973771448), (show D (7072058789855232:K)=0 from D.map_natCast 7072058789855232), (show D (9885610049217696:K)=0 from D.map_natCast 9885610049217696), (show D (10643879109467646:K)=0 from D.map_natCast 10643879109467646), (show D (11940276008386560:K)=0 from D.map_natCast 11940276008386560), (show D (13351672357060608:K)=0 from D.map_natCast 13351672357060608), (show D (23046506469017748:K)=0 from D.map_natCast 23046506469017748), (show D (23446514782568448:K)=0 from D.map_natCast 23446514782568448), (show D (37345103563456512:K)=0 from D.map_natCast 37345103563456512), (show D (46689691679358576:K)=0 from D.map_natCast 46689691679358576), (show D (77489914257294336:K)=0 from D.map_natCast 77489914257294336), (show D (98599598574010368:K)=0 from D.map_natCast 98599598574010368), (show D (123022157008601088:K)=0 from D.map_natCast 123022157008601088), (show D (130872178794037248:K)=0 from D.map_natCast 130872178794037248), (show D (134749287094419456:K)=0 from D.map_natCast 134749287094419456), (show D (140411521821478572:K)=0 from D.map_natCast 140411521821478572), (show D (146136468389363712:K)=0 from D.map_natCast 146136468389363712), (show D (172158304958171586:K)=0 from D.map_natCast 172158304958171586), (show D (328916053247578488:K)=0 from D.map_natCast 328916053247578488), (show D (330932779254546432:K)=0 from D.map_natCast 330932779254546432), (show D (375144236521095168:K)=0 from D.map_natCast 375144236521095168), (show D (381840356143005696:K)=0 from D.map_natCast 381840356143005696), (show D (523488715176148992:K)=0 from D.map_natCast 523488715176148992), (show D (525069286763397120:K)=0 from D.map_natCast 525069286763397120), (show D (648648859104506814:K)=0 from D.map_natCast 648648859104506814), (show D (735435747425906289:K)=0 from D.map_natCast 735435747425906289), (show D (854507030851878912:K)=0 from D.map_natCast 854507030851878912), (show D (2458879626860518149:K)=0 from D.map_natCast 2458879626860518149), (show D (3822864060669750756:K)=0 from D.map_natCast 3822864060669750756), (show D (5868449799207911424:K)=0 from D.map_natCast 5868449799207911424), (show D (6984058958346166524:K)=0 from D.map_natCast 6984058958346166524), (show D (7931815598021935104:K)=0 from D.map_natCast 7931815598021935104), (show D (28863311316033432726:K)=0 from D.map_natCast 28863311316033432726), (show D (31568097863618595774:K)=0 from D.map_natCast 31568097863618595774), (show D (33390676555289827302:K)=0 from D.map_natCast 33390676555289827302), (show D (36652394460773218086:K)=0 from D.map_natCast 36652394460773218086), (show D (51671580275562774528:K)=0 from D.map_natCast 51671580275562774528), (show D (177351030865731683310:K)=0 from D.map_natCast 177351030865731683310), (show D (241189443171783772920:K)=0 from D.map_natCast 241189443171783772920), (show D (259891031802806009856:K)=0 from D.map_natCast 259891031802806009856), (show D (283150443610309339854:K)=0 from D.map_natCast 283150443610309339854), (show D (295753073668447377096:K)=0 from D.map_natCast 295753073668447377096), (show D (369712218602842619904:K)=0 from D.map_natCast 369712218602842619904), (show D (1031587899490858696704:K)=0 from D.map_natCast 1031587899490858696704), (show D (1040049054451587860316:K)=0 from D.map_natCast 1040049054451587860316), (show D (1176510143485083517236:K)=0 from D.map_natCast 1176510143485083517236), (show D (1413886736152362221568:K)=0 from D.map_natCast 1413886736152362221568), (show D (2046928717281602496564:K)=0 from D.map_natCast 2046928717281602496564), (show D (2359537370478799503948:K)=0 from D.map_natCast 2359537370478799503948), (show D (2582030963527391379456:K)=0 from D.map_natCast 2582030963527391379456), (show D (3814090500170550255336:K)=0 from D.map_natCast 3814090500170550255336), (show D (5057927551514960109390:K)=0 from D.map_natCast 5057927551514960109390), (show D (10017326596460365155456:K)=0 from D.map_natCast 10017326596460365155456), (show D (10552223577652992147456:K)=0 from D.map_natCast 10552223577652992147456), (show D (12276755172065102739768:K)=0 from D.map_natCast 12276755172065102739768), (show D (12573509985916938092544:K)=0 from D.map_natCast 12573509985916938092544), (show D (16950432728672816960214:K)=0 from D.map_natCast 16950432728672816960214), (show D (17750335228995316584732:K)=0 from D.map_natCast 17750335228995316584732), (show D (19323549733560685088256:K)=0 from D.map_natCast 19323549733560685088256), (show D (21605245600337892016128:K)=0 from D.map_natCast 21605245600337892016128), (show D (25487337114355199311872:K)=0 from D.map_natCast 25487337114355199311872), (show D (33467095865886014177280:K)=0 from D.map_natCast 33467095865886014177280), (show D (45654224629268453469696:K)=0 from D.map_natCast 45654224629268453469696), (show D (45851015509721430884352:K)=0 from D.map_natCast 45851015509721430884352), (show D (48290967515223048585216:K)=0 from D.map_natCast 48290967515223048585216), (show D (64159422330278573198640:K)=0 from D.map_natCast 64159422330278573198640), (show D (86255847140914470261504:K)=0 from D.map_natCast 86255847140914470261504), (show D (96104326594870042656768:K)=0 from D.map_natCast 96104326594870042656768), (show D (106119382485434094214956:K)=0 from D.map_natCast 106119382485434094214956), (show D (112821164297850201096192:K)=0 from D.map_natCast 112821164297850201096192), (show D (264507108941149274898432:K)=0 from D.map_natCast 264507108941149274898432), (show D (274151906261533817044992:K)=0 from D.map_natCast 274151906261533817044992), (show D (293856050951369722522944:K)=0 from D.map_natCast 293856050951369722522944), (show D (583220460832929307501776:K)=0 from D.map_natCast 583220460832929307501776), (show D (639235084169413184716800:K)=0 from D.map_natCast 639235084169413184716800), (show D (1059629035731163426062336:K)=0 from D.map_natCast 1059629035731163426062336), (show D (1187026993503213800898240:K)=0 from D.map_natCast 1187026993503213800898240), (show D (1620708491269858066956288:K)=0 from D.map_natCast 1620708491269858066956288), (show D (2332885070443847482343424:K)=0 from D.map_natCast 2332885070443847482343424), (show D (2829701105520283544536272:K)=0 from D.map_natCast 2829701105520283544536272), (show D (4250308573226955573884160:K)=0 from D.map_natCast 4250308573226955573884160), (show D (5018307786771490167324672:K)=0 from D.map_natCast 5018307786771490167324672), (show D (10942778861323049584558080:K)=0 from D.map_natCast 10942778861323049584558080), (show D (12182834797446767966653344:K)=0 from D.map_natCast 12182834797446767966653344), (show D (13532537259309418153857792:K)=0 from D.map_natCast 13532537259309418153857792), (show D (38399366923858443215158272:K)=0 from D.map_natCast 38399366923858443215158272), (show D (46756254745083980977964544:K)=0 from D.map_natCast 46756254745083980977964544), (show D (50968659949695864271798272:K)=0 from D.map_natCast 50968659949695864271798272), (show D (51005524297760366395392000:K)=0 from D.map_natCast 51005524297760366395392000), (show D (93623633824265104011558912:K)=0 from D.map_natCast 93623633824265104011558912), (show D (97325615597215249186412544:K)=0 from D.map_natCast 97325615597215249186412544), (show D (130473587451803039302680576:K)=0 from D.map_natCast 130473587451803039302680576), (show D (160541462933400301677204480:K)=0 from D.map_natCast 160541462933400301677204480), (show D (220779131589010345167931392:K)=0 from D.map_natCast 220779131589010345167931392), (show D (296361856441106569195683840:K)=0 from D.map_natCast 296361856441106569195683840), (show D (308109704864403876728537088:K)=0 from D.map_natCast 308109704864403876728537088), (show D (448771025321699968186785792:K)=0 from D.map_natCast 448771025321699968186785792), (show D (494500095484560825016831488:K)=0 from D.map_natCast 494500095484560825016831488), (show D (622596316885249831282409472:K)=0 from D.map_natCast 622596316885249831282409472), (show D (817579709929423879419691008:K)=0 from D.map_natCast 817579709929423879419691008), (show D (1127931826426372326451838976:K)=0 from D.map_natCast 1127931826426372326451838976), (show D (1334720944138246622433607680:K)=0 from D.map_natCast 1334720944138246622433607680), (show D (1337819960798657680345399296:K)=0 from D.map_natCast 1337819960798657680345399296), (show D (1369326122219759640153048576:K)=0 from D.map_natCast 1369326122219759640153048576), (show D (1755152133625369810251546624:K)=0 from D.map_natCast 1755152133625369810251546624), (show D (1952316861858327985331503104:K)=0 from D.map_natCast 1952316861858327985331503104), (show D (2398339372902262211576070144:K)=0 from D.map_natCast 2398339372902262211576070144), (show D (2557877261851539426877636608:K)=0 from D.map_natCast 2557877261851539426877636608), (show D (2908369967451518339432054784:K)=0 from D.map_natCast 2908369967451518339432054784), (show D (2997428674031036727948214272:K)=0 from D.map_natCast 2997428674031036727948214272), (show D (3131894897029402815164055552:K)=0 from D.map_natCast 3131894897029402815164055552), (show D (3415015905211495844420994048:K)=0 from D.map_natCast 3415015905211495844420994048), (show D (3990471111858588391594524672:K)=0 from D.map_natCast 3990471111858588391594524672), (show D (7681387838766947014158446592:K)=0 from D.map_natCast 7681387838766947014158446592), (show D (9470152605286588804447076352:K)=0 from D.map_natCast 9470152605286588804447076352), (show D (15596712738703089680679972864:K)=0 from D.map_natCast 15596712738703089680679972864), (show D (19830448438266404083888816128:K)=0 from D.map_natCast 19830448438266404083888816128), (show D (28597505800246372995502940160:K)=0 from D.map_natCast 28597505800246372995502940160), (show D (36807250493513212886016589824:K)=0 from D.map_natCast 36807250493513212886016589824), (show D (47350197182165727003373240320:K)=0 from D.map_natCast 47350197182165727003373240320), (show D (59907401821714609133536149504:K)=0 from D.map_natCast 59907401821714609133536149504), (show D (70779958624421866836521779200:K)=0 from D.map_natCast 70779958624421866836521779200), (show D (85870829472556176351864815616:K)=0 from D.map_natCast 85870829472556176351864815616), (show D (95465369729930150270994481152:K)=0 from D.map_natCast 95465369729930150270994481152), (show D (109378857303113917247234506752:K)=0 from D.map_natCast 109378857303113917247234506752), (show D (116040060518806240687912255488:K)=0 from D.map_natCast 116040060518806240687912255488), (show D (124475577383147529927467728896:K)=0 from D.map_natCast 124475577383147529927467728896), (show D (126867479610745033696423968768:K)=0 from D.map_natCast 126867479610745033696423968768)]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section

set_option maxRecDepth 5000 in
def laurentT : LSeries := laurentEmbed X

set_option maxRecDepth 5000 in
lemma laurentT_ne_zero : laurentT≠0 := laurentEmbed_nonzero _ X_ne_zero
set_option maxRecDepth 5000 in
lemma laurentTheta_t : laurentTheta laurentT=laurentT := laurentTheta_X

set_option maxRecDepth 5000 in
lemma laurent_poly_ne (p : PowerSeries ℝ) (hp : constantCoeff p≠0) : laurentEmbed p≠0 := by
  apply laurentEmbed_nonzero
  intro h
  apply hp
  simp [h]

set_option maxRecDepth 5000 in
lemma laurent_nonzeros : laurentT+1≠0 ∧ 2*laurentT-1≠0 ∧ 2*laurentT+1≠0 ∧
    4*laurentT+1≠0 ∧ 8*laurentT-1≠0 ∧ 4*laurentT^2+2*laurentT+1≠0 := by
  have h1 := laurent_poly_ne (X+1) (by simp)
  have h2 := laurent_poly_ne (2*X-1) (by norm_num)
  have h3 := laurent_poly_ne (2*X+1) (by simp)
  have h4 := laurent_poly_ne (4*X+1) (by simp)
  have h5 := laurent_poly_ne (8*X-1) (by norm_num)
  have h6 := laurent_poly_ne (4*X^2+2*X+1) (by simp)
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] at h1 h2 h3 h4 h5 h6
  exact ⟨h1,h2,h3,h4,h5,h6⟩

set_option maxRecDepth 5000 in
lemma laurent_alpha : laurentEmbed alphaPull=laurentT^2/(1-2*laurentT)^3 := by
  have hd : 1-2*laurentT≠0 := by intro h; apply laurent_nonzeros.2.1; linear_combination -h
  apply (eq_div_iff (pow_ne_zero _ hd)).mpr
  have h := congrArg laurentEmbed alphaPull_relation
  simpa only [map_mul,map_pow,map_sub,map_one,map_ofNat, laurentT] using h

set_option maxRecDepth 5000 in
lemma laurent_beta : laurentEmbed betaPull =
    laurentT^2*(1+2*laurentT)^2/(1+2*laurentT+4*laurentT^2)^3 := by
  have hA : 1+2*laurentT+4*laurentT^2≠0 := by convert laurent_nonzeros.2.2.2.2.2 using 1 <;> ring
  apply (eq_div_iff (pow_ne_zero _ hA)).mpr
  have h := congrArg laurentEmbed betaPull_relation
  simpa only [baseA,map_mul,map_pow,map_add,map_one,map_ofNat, laurentT] using h

set_option maxRecDepth 5000 in
lemma laurent_alpha_nonzero : laurentEmbed alphaPull≠0 := by
  rw [laurent_alpha]
  exact div_ne_zero (pow_ne_zero _ laurentT_ne_zero) (pow_ne_zero _ (by
    intro h; apply laurent_nonzeros.2.1; linear_combination -h))
set_option maxRecDepth 5000 in
lemma laurent_beta_nonzero : laurentEmbed betaPull≠0 := by
  rw [laurent_beta]
  apply div_ne_zero
  · exact mul_ne_zero (pow_ne_zero _ laurentT_ne_zero) (pow_ne_zero _ (by simpa [add_comm] using laurent_nonzeros.2.2.1))
  · apply pow_ne_zero
    convert laurent_nonzeros.2.2.2.2.2 using 1 <;> ring

set_option maxRecDepth 5000 in
lemma laurent_alpha_J : laurentTheta (laurentEmbed alphaPull)/laurentEmbed alphaPull=pullJ0 laurentT := by
  obtain ⟨h1,h2,h3,h4,h8,hA⟩ := laurent_nonzeros
  have ht := laurentT_ne_zero
  have dc2 : laurentTheta (2:LSeries)=0 := laurentTheta.map_natCast 2
  rw [laurent_alpha]
  simp only [map_sub,Derivation.leibniz_div,Derivation.leibniz_pow,Derivation.leibniz,
    derivation_ofNat,Derivation.map_one_eq_zero,smul_eq_mul,nsmul_eq_mul,laurentTheta_t,dc2]
  unfold pullJ0
  have hd : 1-laurentT*2≠0 := by intro h; apply h2; linear_combination -h
  have h2n : laurentT*2-1≠0 := by simpa [mul_comm] using h2
  have hd0 : 1-2*laurentT≠0 := by simpa [mul_comm] using hd
  field_simp [ht,hd,hd0,h2,h2n]
  ring

set_option maxRecDepth 5000 in
lemma laurent_beta_J : laurentTheta (laurentEmbed betaPull)/laurentEmbed betaPull=pullJ1 laurentT := by
  obtain ⟨h1,h2,h3,h4,h8,hA⟩ := laurent_nonzeros
  have ht := laurentT_ne_zero
  have dc2 : laurentTheta (2:LSeries)=0 := laurentTheta.map_natCast 2
  have dc4 : laurentTheta (4:LSeries)=0 := laurentTheta.map_natCast 4
  rw [laurent_beta]
  simp only [map_add,Derivation.leibniz_div,Derivation.leibniz_pow,Derivation.leibniz,
    derivation_ofNat,Derivation.map_one_eq_zero,smul_eq_mul,nsmul_eq_mul,laurentTheta_t,dc2]
  simp only [dc4]
  unfold pullJ1
  have he : 1+laurentT*2≠0 := by convert h3 using 1 <;> ring
  have hen : laurentT*2+1≠0 := by simpa [mul_comm] using h3
  have hAn : laurentT*(laurentT*4+2)+1≠0 := by convert hA using 1 <;> ring
  have hA' : 1+laurentT*2+laurentT^2*4≠0 := by convert hA using 1 <;> ring
  have he0 : 1+2*laurentT≠0 := by simpa [mul_comm] using he
  have hA0 : 1+2*laurentT+laurentT^2*4≠0 := by convert hA using 1 <;> ring
  field_simp [ht,he,he0,hen,hAn,hA',hA0]
  ring

set_option maxRecDepth 5000 in
lemma laurent_alpha_K : 27*laurentEmbed alphaPull/(1-27*laurentEmbed alphaPull)=pullK0 laurentT := by
  obtain ⟨h1,h2,h3,h4,h8,hA⟩ := laurent_nonzeros
  rw [laurent_alpha]
  unfold pullK0
  have hd : 1-laurentT*2≠0 := by intro h; apply h2; linear_combination -h
  have hn : (1-laurentT*2)^3-27*laurentT^2=-(laurentT+1)^2*(8*laurentT-1) := by ring
  field_simp [hd]
  rw [hn]
  have h8n : laurentT*8-1≠0 := by simpa [mul_comm] using h8
  field_simp [h1,h8,h8n] <;> ring

set_option maxRecDepth 5000 in
lemma laurent_beta_K : 27*laurentEmbed betaPull/(1-27*laurentEmbed betaPull)=pullK1 laurentT := by
  obtain ⟨h1,h2,h3,h4,h8,hA⟩ := laurent_nonzeros
  rw [laurent_beta]
  unfold pullK1
  have hAn : laurentT*(laurentT*4+2)+1≠0 := by convert hA using 1 <;> ring
  have hA0 : 1+laurentT*2+laurentT^2*4≠0 := by convert hA using 1 <;> ring
  have hn : (1+laurentT*2+laurentT^2*4)^3-27*laurentT^2*(1+laurentT*2)^2 =
      (laurentT+1)^2*(2*laurentT-1)^2*(4*laurentT+1)^2 := by ring
  field_simp [hA0,hAn]
  rw [hn]
  have h2n : laurentT*2-1≠0 := by simpa [mul_comm] using h2
  have h4n : laurentT*4+1≠0 := by simpa [mul_comm] using h4
  field_simp [h1,h2,h4,h2n,h4n] <;> ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section

set_option maxRecDepth 5000 in
def branchF (q : PowerSeries ℝ) : LSeries := laurentEmbed (hyperSeries.subst q)
set_option maxRecDepth 5000 in
def branchH (q : PowerSeries ℝ) : LSeries := laurentEmbed (hyperTheta.subst q)
set_option maxRecDepth 5000 in
lemma alpha_system :
    laurentTheta (branchF alphaPull)=pullJ0 laurentT*branchH alphaPull ∧
    laurentTheta (branchH alphaPull)=pullJ0 laurentT*pullK0 laurentT*(branchH alphaPull+2/9*branchF alphaPull) := by
  have hq : alphaPull≠0 := fun h => laurent_alpha_nonzero (by simp [h])
  simpa only [branchF,branchH,laurent_alpha_J,laurent_alpha_K] using laurent_hyper_system alphaPull alphaPull_constant hq
set_option maxRecDepth 5000 in
lemma beta_system :
    laurentTheta (branchF betaPull)=pullJ1 laurentT*branchH betaPull ∧
    laurentTheta (branchH betaPull)=pullJ1 laurentT*pullK1 laurentT*(branchH betaPull+2/9*branchF betaPull) := by
  have hq : betaPull≠0 := fun h => laurent_beta_nonzero (by simp [h])
  simpa only [branchF,branchH,laurent_beta_J,laurent_beta_K] using laurent_hyper_system betaPull betaPull_constant hq
end
end A264946Proof

namespace A264946Proof
noncomputable section
variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma cert_initial_algebra (t f h g k : K)
    (ht : t≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0) (hA : 4*t^2+2*t+1≠0) :
    finalMultiplier t*certValue0 t f h g k = finalR t+finalFA t*f+finalTA t*h+finalFB t*g+finalTB t*k := by
  dsimp [finalMultiplier,certValue0,finalR,finalFA,finalTA,finalFB,finalTB,betaPolynomial]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,h2,hp2,hA,h2n,hp2n,hAn]
  ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section
set_option maxRecDepth 5000 in
lemma arraySeries_initial : laurentEmbed arraySeries =
    certValue0 laurentT (branchF alphaPull) (branchH alphaPull) (branchF betaPull) (branchH betaPull) := by
  obtain ⟨h1,h2,h3,h4,h8,hA⟩ := laurent_nonzeros
  have hd : 1-2*laurentT≠0 := by intro h; apply h2; linear_combination -h
  have he : 1+2*laurentT≠0 := by simpa [add_comm] using h3
  have hA' : 1+2*laurentT+4*laurentT^2≠0 := by convert hA using 1 <;> ring
  have hL : finalMultiplier laurentT≠0 := by
    unfold finalMultiplier
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ laurentT_ne_zero)) (pow_ne_zero _ hd)) (pow_ne_zero _ he)) (pow_ne_zero _ hA')
  apply mul_left_cancel₀ hL
  have h := congrArg laurentEmbed arraySeries_hypergeometric
  simp only [map_mul,map_add,map_finalMultiplier,map_finalR,map_finalFA,map_finalTA,map_finalFB,map_finalTB] at h
  rw [show finalMultiplier laurentT*laurentEmbed arraySeries = _ from h]
  exact (cert_initial_algebra _ _ _ _ _ laurentT_ne_zero h2 h3 hA).symm
end
end A264946Proof

namespace A264946Proof
noncomputable section
variable {K : Type*} [CommRing K]
set_option maxRecDepth 5000 in
def operatorCoeff0 (t : K) : K := t^3*(t*(t*(t*(91609265018880*t - 110417576951808) + 3090671603712) - 56806686720) - 4768243200)
set_option maxRecDepth 5000 in
def operatorCoeff1 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(294020940939264 - 239614227578880*t) - 236016065101824) - 4964684852736) + 714713112576) + 18099336960) - 47358259200) + 15423375744) - 12372030720
set_option maxRecDepth 5000 in
def operatorCoeff2 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-11105143357440*t - 56555051433984) + 310339791856512) - 226752321478656) - 20610992490624) + 1071659481600) + 60505758648) + 9315148032) - 38191711056) - 1496502144
set_option maxRecDepth 5000 in
def operatorCoeff3 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(793383256064*t + 140218471612416) + 194185672589120) - 133233644595200) - 24880072882368) + 785409342976) - 153487063924) + 75644737248) + 10907119652) + 8150234544
set_option maxRecDepth 5000 in
def operatorCoeff4 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(18815186085888*t + 123192049978368) + 94169696894240) - 49862203009664) - 17292367099200) + 286481357056) - 69153523438) + 851243928) + 10566975632) + 85959184
set_option maxRecDepth 5000 in
def operatorCoeff5 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(3702545313792*t + 40435942049792) + 35419525771312) - 10486969158464) - 7927330239344) - 95623113760) + 37241142725) - 27950883436) - 4447818035) - 1884544112
set_option maxRecDepth 5000 in
def operatorCoeff6 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-6444045878784*t - 299938790400) + 7897490746592) - 353422951520) - 2445797181048) - 130520683568) + 11561805236) + 1521533394) - 570212386) + 177627196
set_option maxRecDepth 5000 in
def operatorCoeff7 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-4287864940032*t - 5015404354816) + 26746904416) + 435161849872) - 478199268536) - 56417448904) - 815734984) + 3295190849) + 470507686) + 177177049
set_option maxRecDepth 5000 in
def operatorCoeff8 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-1245100703232*t - 1931849137344) - 554251831648) + 118112544640) - 45434995416) - 14502411356) - 392643832) - 547886742) - 27252250) - 33089426
set_option maxRecDepth 5000 in
def operatorCoeff9 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-206804831744*t - 382100913472) - 169142325952) + 14591476080) + 4543576456) - 2326368332) + 408184578) - 181650259) - 16242856) - 5331485
set_option maxRecDepth 5000 in
def operatorCoeff10 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-20854559232*t - 44686500480) - 25410134496) + 1222312224) + 2687735448) - 7870776) + 122289396) + 36898326) + 1565034) + 1739856
set_option maxRecDepth 5000 in
def operatorCoeff11 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-1258222080*t - 3087427200) - 2114305440) + 101406960) + 452474520) + 60146160) + 369540) + 6454515) + 209910) - 53985
set_option maxRecDepth 5000 in
def operatorCoeff12 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-41587200*t - 115704000) - 92289600) + 6350400) + 33607800) + 7560900) - 1942650) - 412650) - 10350) - 16650
set_option maxRecDepth 5000 in
def operatorCoeff13 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-576000*t - 1800000) - 1638000) + 162000) + 909000) + 274500) - 111375) - 55125) - 1125) + 1125
end
end A264946Proof
namespace A264946Proof
noncomputable section
variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
set_option maxRecDepth 5000 in
lemma operator_certificate (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0) :
  operatorCoeff0 t*certValue0 t f h g k +
    operatorCoeff1 t*certValue1 t f h g k +
    operatorCoeff2 t*certValue2 t f h g k +
    operatorCoeff3 t*certValue3 t f h g k +
    operatorCoeff4 t*certValue4 t f h g k +
    operatorCoeff5 t*certValue5 t f h g k +
    operatorCoeff6 t*certValue6 t f h g k +
    operatorCoeff7 t*certValue7 t f h g k +
    operatorCoeff8 t*certValue8 t f h g k +
    operatorCoeff9 t*certValue9 t f h g k +
    operatorCoeff10 t*certValue10 t f h g k +
    operatorCoeff11 t*certValue11 t f h g k +
    operatorCoeff12 t*certValue12 t f h g k +
    operatorCoeff13 t*certValue13 t f h g k =
  -96768*t*(1032930540*t^6+303677248*t^5+79068360*t^4+3445600*t^3-3224455*t^2+2918400*t+3570848) := by
  dsimp [operatorCoeff0, operatorCoeff1, operatorCoeff2, operatorCoeff3, operatorCoeff4, operatorCoeff5, operatorCoeff6, operatorCoeff7, operatorCoeff8, operatorCoeff9, operatorCoeff10, operatorCoeff11, operatorCoeff12, operatorCoeff13, certValue0, certValue1, certValue2, certValue3, certValue4, certValue5, certValue6, certValue7, certValue8, certValue9, certValue10, certValue11, certValue12, certValue13]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section
set_option maxRecDepth 5000 in
def operatorAction (s : PowerSeries ℝ) : PowerSeries ℝ :=
  operatorCoeff0 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[0]) s +
  operatorCoeff1 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[1]) s +
  operatorCoeff2 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2]) s +
  operatorCoeff3 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3]) s +
  operatorCoeff4 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4]) s +
  operatorCoeff5 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5]) s +
  operatorCoeff6 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6]) s +
  operatorCoeff7 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7]) s +
  operatorCoeff8 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8]) s +
  operatorCoeff9 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9]) s +
  operatorCoeff10 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10]) s +
  operatorCoeff11 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11]) s +
  operatorCoeff12 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12]) s +
  operatorCoeff13 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13]) s
set_option maxRecDepth 5000 in
lemma laurentTheta_iter (p : PowerSeries ℝ) (j : ℕ) :
    (laurentTheta : LSeries → LSeries)^[j] (laurentEmbed p)=laurentEmbed ((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[j] p) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,laurentTheta_embed]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
lemma arraySeries_operator : operatorAction arraySeries =
    -96768*X*(1032930540*X^6+303677248*X^5+79068360*X^4+3445600*X^3-3224455*X^2+2918400*X+3570848) := by
  obtain ⟨h1,h2,h3,h4,h8,hA⟩ := laurent_nonzeros
  have ht := laurentT_ne_zero
  let f := branchF alphaPull
  let h := branchH alphaPull
  let g := branchF betaPull
  let k := branchH betaPull
  have df : laurentTheta f=pullJ0 laurentT*h := alpha_system.1
  have dh : laurentTheta h=pullJ0 laurentT*pullK0 laurentT*(h+2/9*f) := alpha_system.2
  have dg : laurentTheta g=pullJ1 laurentT*k := beta_system.1
  have dk : laurentTheta k=pullJ1 laurentT*pullK1 laurentT*(k+2/9*g) := beta_system.2
  have v0 : (laurentTheta : LSeries → LSeries)^[0] (laurentEmbed arraySeries)=certValue0 laurentT f h g k := arraySeries_initial
  have v1 : (laurentTheta : LSeries → LSeries)^[1] (laurentEmbed arraySeries)=certValue1 laurentT f h g k := by
    rw [show 1=0+1 from rfl,Function.iterate_succ_apply',v0]
    exact certStep0 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v2 : (laurentTheta : LSeries → LSeries)^[2] (laurentEmbed arraySeries)=certValue2 laurentT f h g k := by
    rw [show 2=1+1 from rfl,Function.iterate_succ_apply',v1]
    exact certStep1 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v3 : (laurentTheta : LSeries → LSeries)^[3] (laurentEmbed arraySeries)=certValue3 laurentT f h g k := by
    rw [show 3=2+1 from rfl,Function.iterate_succ_apply',v2]
    exact certStep2 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v4 : (laurentTheta : LSeries → LSeries)^[4] (laurentEmbed arraySeries)=certValue4 laurentT f h g k := by
    rw [show 4=3+1 from rfl,Function.iterate_succ_apply',v3]
    exact certStep3 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v5 : (laurentTheta : LSeries → LSeries)^[5] (laurentEmbed arraySeries)=certValue5 laurentT f h g k := by
    rw [show 5=4+1 from rfl,Function.iterate_succ_apply',v4]
    exact certStep4 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v6 : (laurentTheta : LSeries → LSeries)^[6] (laurentEmbed arraySeries)=certValue6 laurentT f h g k := by
    rw [show 6=5+1 from rfl,Function.iterate_succ_apply',v5]
    exact certStep5 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v7 : (laurentTheta : LSeries → LSeries)^[7] (laurentEmbed arraySeries)=certValue7 laurentT f h g k := by
    rw [show 7=6+1 from rfl,Function.iterate_succ_apply',v6]
    exact certStep6 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v8 : (laurentTheta : LSeries → LSeries)^[8] (laurentEmbed arraySeries)=certValue8 laurentT f h g k := by
    rw [show 8=7+1 from rfl,Function.iterate_succ_apply',v7]
    exact certStep7 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v9 : (laurentTheta : LSeries → LSeries)^[9] (laurentEmbed arraySeries)=certValue9 laurentT f h g k := by
    rw [show 9=8+1 from rfl,Function.iterate_succ_apply',v8]
    exact certStep8 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v10 : (laurentTheta : LSeries → LSeries)^[10] (laurentEmbed arraySeries)=certValue10 laurentT f h g k := by
    rw [show 10=9+1 from rfl,Function.iterate_succ_apply',v9]
    exact certStep9 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v11 : (laurentTheta : LSeries → LSeries)^[11] (laurentEmbed arraySeries)=certValue11 laurentT f h g k := by
    rw [show 11=10+1 from rfl,Function.iterate_succ_apply',v10]
    exact certStep10 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v12 : (laurentTheta : LSeries → LSeries)^[12] (laurentEmbed arraySeries)=certValue12 laurentT f h g k := by
    rw [show 12=11+1 from rfl,Function.iterate_succ_apply',v11]
    exact certStep11 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v13 : (laurentTheta : LSeries → LSeries)^[13] (laurentEmbed arraySeries)=certValue13 laurentT f h g k := by
    rw [show 13=12+1 from rfl,Function.iterate_succ_apply',v12]
    exact certStep12 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have hc := operator_certificate laurentT f h g k ht h1 h2 h3 h4 h8 hA
  rw [←v0,←v1,←v2,←v3,←v4,←v5,←v6,←v7,←v8,←v9,←v10,←v11,←v12,←v13] at hc
  simp only [laurentTheta_iter] at hc
  apply laurentEmbed_injective
  simpa only [operatorAction,operatorCoeff0,operatorCoeff1,operatorCoeff2,operatorCoeff3,operatorCoeff4,operatorCoeff5,operatorCoeff6,operatorCoeff7,operatorCoeff8,operatorCoeff9,operatorCoeff10,operatorCoeff11,operatorCoeff12,operatorCoeff13,map_add,map_sub,map_mul,map_pow,map_neg,map_one,map_ofNat,laurentT] using hc
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section
set_option maxRecDepth 5000 in
def recurrenceReal (x : ℝ) (b : ℕ → ℝ) : ℝ :=
  (x + 7)*(x + 9)*(x + 11)*(x + 12)*(1125*x^9 + 71100*x^8 + 1849290*x^7 + 25782456*x^6 +
    208721101*x^5 + 972463852*x^4 + 2219593700*x^3 + 50298752*x^2 - 10311481536*x -
    14857032960)*b 9 - (x + 8)*(x + 11)*(1125*x^11 + 105975*x^10 + 4287165*x^9 + 97635351*x^8 +
    1380358747*x^7 + 12566316081*x^6 + 73253605103*x^5 + 255547606333*x^4 + 398433897060*x^3 -
    409020958588*x^2 - 2573789550288*x - 2893020641280)*b 8 - (x + 7)*(55125*x^12 +
    5043150*x^11 + 203593785*x^10 + 4783109874*x^9 + 72494563771*x^8 + 740695604282*x^7 +
    5151899227595*x^6 + 23797245731102*x^5 + 66502991649164*x^4 + 73821686951912*x^3 -
    148787634331808*x^2 - 594255830565888*x - 585045220193280)*b 7 + (-111375*x^13 -
    10629900*x^12 - 452242260*x^11 - 11349359364*x^10 - 187042020462*x^9 - 2127929201500*x^8 -
    17043729555112*x^7 - 95651673757276*x^6 - 362118971182795*x^5 - 819923758737640*x^4 -
    569404973885116*x^3 + 2298397321892016*x^2 + 6690359386550016*x + 5779315376271360)*b 6 +
    4*(68625*x^13 + 6350850*x^12 + 262268790*x^11 + 6397257006*x^10 + 102643250092*x^9 +
    1138907266426*x^8 + 8907524302014*x^7 + 48769985579898*x^6 + 178866084976275*x^5 +
    380439835948764*x^4 + 162302253918524*x^3 - 1409022793603840*x^2 - 3584273436805056*x -
    2901502849512960)*b 5 + 8*(113625*x^13 + 10109475*x^12 + 400010115*x^11 + 9340598391*x^10 +
    143726469497*x^9 + 1536021852345*x^8 + 11649644036681*x^7 + 62442624371309*x^6 +
    227373943553018*x^5 + 494618567601008*x^4 + 295071232164264*x^3 - 1523160592469296*x^2 -
    4224581839405248*x - 3597712690682880)*b 4 + 16*(10125*x^13 + 791775*x^12 + 27734085*x^11 +
    599490219*x^10 + 9285055875*x^9 + 110260636645*x^8 + 1005826848007*x^7 + 6794028883657*x^6
    + 32142152171668*x^5 + 97251455731576*x^4 + 145564079336272*x^3 - 68830984119216*x^2 -
    616978454170176*x - 699609347458560)*b 3 - 16*(102375*x^13 + 8429850*x^12 + 302519490*x^11
    + 6252315786*x^10 + 82728789292*x^9 + 735119632054*x^8 + 4454619907050*x^7 +
    18120079094814*x^6 + 45886145527965*x^5 + 51009713975544*x^4 - 78118093654492*x^3 -
    396941915101552*x^2 - 632960801821824*x - 397766739363840)*b 2 - 64*(x + 1)*(28125*x^11 +
    2145375*x^10 + 69983925*x^9 + 1286257695*x^8 + 14737434403*x^7 + 109491713225*x^6 +
    526473720215*x^5 + 1544097805013*x^4 + 2140227079172*x^3 - 1382380121116*x^2 -
    9705594256208*x - 11040556116480)*x*b 1 - 512*(x - 1)*(x + 1)*(1125*x^9 + 81225*x^8 +
    2458590*x^7 + 40812786*x^6 + 406374277*x^5 + 2472650097*x^4 + 8781110488*x^3 +
    15058677204*x^2 + 1549576672*x - 21689733120)*x^2*b 0



set_option maxRecDepth 5000 in
lemma coeff_theta_iter (p : PowerSeries ℝ) (j n : ℕ) :
    coeff n ((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[j] p)=(n:ℝ)^j*coeff n p := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply',coeff_thetaPS,ih]; ring

set_option maxRecDepth 5000 in
lemma coeff_monomial_theta (p : PowerSeries ℝ) (c : ℝ) (j d n : ℕ) (hd : d≤9) :
    coeff (n+9) (C c*(X^d*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[j] p))) =
      c*(n+(9-d):ℕ)^j*coeff (n+(9-d)) p := by
  rw [coeff_C_mul,coeff_X_pow_mul',if_pos (by omega),coeff_theta_iter]
  rw [show n+9-d=n+(9-d) by omega]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma operatorAction_expanded (p : PowerSeries ℝ) : operatorAction p =
  C (-4768243200:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[0] p)) +
  C (-56806686720:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[0] p)) +
  C (3090671603712:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[0] p)) +
  C (-110417576951808:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[0] p)) +
  C (91609265018880:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[0] p)) +
  C (-12372030720:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[1] p)) +
  C (15423375744:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[1] p)) +
  C (-47358259200:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[1] p)) +
  C (18099336960:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[1] p)) +
  C (714713112576:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[1] p)) +
  C (-4964684852736:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[1] p)) +
  C (-236016065101824:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[1] p)) +
  C (294020940939264:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[1] p)) +
  C (-239614227578880:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[1] p)) +
  C (-1496502144:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2] p)) +
  C (-38191711056:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2] p)) +
  C (9315148032:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2] p)) +
  C (60505758648:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2] p)) +
  C (1071659481600:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2] p)) +
  C (-20610992490624:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2] p)) +
  C (-226752321478656:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2] p)) +
  C (310339791856512:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2] p)) +
  C (-56555051433984:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2] p)) +
  C (-11105143357440:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2] p)) +
  C (8150234544:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3] p)) +
  C (10907119652:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3] p)) +
  C (75644737248:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3] p)) +
  C (-153487063924:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3] p)) +
  C (785409342976:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3] p)) +
  C (-24880072882368:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3] p)) +
  C (-133233644595200:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3] p)) +
  C (194185672589120:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3] p)) +
  C (140218471612416:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3] p)) +
  C (793383256064:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3] p)) +
  C (85959184:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4] p)) +
  C (10566975632:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4] p)) +
  C (851243928:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4] p)) +
  C (-69153523438:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4] p)) +
  C (286481357056:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4] p)) +
  C (-17292367099200:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4] p)) +
  C (-49862203009664:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4] p)) +
  C (94169696894240:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4] p)) +
  C (123192049978368:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4] p)) +
  C (18815186085888:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4] p)) +
  C (-1884544112:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5] p)) +
  C (-4447818035:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5] p)) +
  C (-27950883436:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5] p)) +
  C (37241142725:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5] p)) +
  C (-95623113760:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5] p)) +
  C (-7927330239344:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5] p)) +
  C (-10486969158464:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5] p)) +
  C (35419525771312:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5] p)) +
  C (40435942049792:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5] p)) +
  C (3702545313792:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5] p)) +
  C (177627196:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6] p)) +
  C (-570212386:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6] p)) +
  C (1521533394:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6] p)) +
  C (11561805236:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6] p)) +
  C (-130520683568:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6] p)) +
  C (-2445797181048:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6] p)) +
  C (-353422951520:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6] p)) +
  C (7897490746592:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6] p)) +
  C (-299938790400:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6] p)) +
  C (-6444045878784:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6] p)) +
  C (177177049:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7] p)) +
  C (470507686:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7] p)) +
  C (3295190849:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7] p)) +
  C (-815734984:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7] p)) +
  C (-56417448904:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7] p)) +
  C (-478199268536:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7] p)) +
  C (435161849872:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7] p)) +
  C (26746904416:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7] p)) +
  C (-5015404354816:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7] p)) +
  C (-4287864940032:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7] p)) +
  C (-33089426:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8] p)) +
  C (-27252250:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8] p)) +
  C (-547886742:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8] p)) +
  C (-392643832:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8] p)) +
  C (-14502411356:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8] p)) +
  C (-45434995416:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8] p)) +
  C (118112544640:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8] p)) +
  C (-554251831648:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8] p)) +
  C (-1931849137344:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8] p)) +
  C (-1245100703232:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8] p)) +
  C (-5331485:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9] p)) +
  C (-16242856:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9] p)) +
  C (-181650259:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9] p)) +
  C (408184578:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9] p)) +
  C (-2326368332:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9] p)) +
  C (4543576456:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9] p)) +
  C (14591476080:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9] p)) +
  C (-169142325952:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9] p)) +
  C (-382100913472:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9] p)) +
  C (-206804831744:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9] p)) +
  C (1739856:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10] p)) +
  C (1565034:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10] p)) +
  C (36898326:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10] p)) +
  C (122289396:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10] p)) +
  C (-7870776:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10] p)) +
  C (2687735448:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10] p)) +
  C (1222312224:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10] p)) +
  C (-25410134496:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10] p)) +
  C (-44686500480:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10] p)) +
  C (-20854559232:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10] p)) +
  C (-53985:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11] p)) +
  C (209910:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11] p)) +
  C (6454515:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11] p)) +
  C (369540:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11] p)) +
  C (60146160:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11] p)) +
  C (452474520:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11] p)) +
  C (101406960:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11] p)) +
  C (-2114305440:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11] p)) +
  C (-3087427200:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11] p)) +
  C (-1258222080:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11] p)) +
  C (-16650:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12] p)) +
  C (-10350:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12] p)) +
  C (-412650:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12] p)) +
  C (-1942650:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12] p)) +
  C (7560900:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12] p)) +
  C (33607800:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12] p)) +
  C (6350400:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12] p)) +
  C (-92289600:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12] p)) +
  C (-115704000:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12] p)) +
  C (-41587200:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12] p)) +
  C (1125:ℝ)*(X^0*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13] p)) +
  C (-1125:ℝ)*(X^1*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13] p)) +
  C (-55125:ℝ)*(X^2*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13] p)) +
  C (-111375:ℝ)*(X^3*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13] p)) +
  C (274500:ℝ)*(X^4*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13] p)) +
  C (909000:ℝ)*(X^5*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13] p)) +
  C (162000:ℝ)*(X^6*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13] p)) +
  C (-1638000:ℝ)*(X^7*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13] p)) +
  C (-1800000:ℝ)*(X^8*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13] p)) +
  C (-576000:ℝ)*(X^9*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13] p)) := by
  dsimp [operatorAction,operatorCoeff0,operatorCoeff1,operatorCoeff2,operatorCoeff3,operatorCoeff4,operatorCoeff5,operatorCoeff6,operatorCoeff7,operatorCoeff8,operatorCoeff9,operatorCoeff10,operatorCoeff11,operatorCoeff12,operatorCoeff13]
  simp only [map_neg,map_ofNat,map_one,map_zero]
  ring
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
lemma coeff_operatorAction (p : PowerSeries ℝ) (n : ℕ) :
    coeff (n+9) (operatorAction p)=recurrenceReal n (fun k => coeff (n+k) p) := by
  rw [operatorAction_expanded]
  simp only [map_add]
  simp only [coeff_monomial_theta p _ _ 0 n (by decide),show 9-0=9 from rfl]
  simp only [coeff_monomial_theta p _ _ 1 n (by decide),show 9-1=8 from rfl]
  simp only [coeff_monomial_theta p _ _ 2 n (by decide),show 9-2=7 from rfl]
  simp only [coeff_monomial_theta p _ _ 3 n (by decide),show 9-3=6 from rfl]
  simp only [coeff_monomial_theta p _ _ 4 n (by decide),show 9-4=5 from rfl]
  simp only [coeff_monomial_theta p _ _ 5 n (by decide),show 9-5=4 from rfl]
  simp only [coeff_monomial_theta p _ _ 6 n (by decide),show 9-6=3 from rfl]
  simp only [coeff_monomial_theta p _ _ 7 n (by decide),show 9-7=2 from rfl]
  simp only [coeff_monomial_theta p _ _ 8 n (by decide),show 9-8=1 from rfl]
  simp only [coeff_monomial_theta p _ _ 9 n (by decide),show 9-9=0 from rfl]
  dsimp [recurrenceReal]
  push_cast
  ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section
set_option maxRecDepth 5000 in
lemma arraySeries_coeff_pos (n : ℕ) (hn : 1≤n) : coeff n arraySeries=48*(OMA.S_oeis_a264946.a n:ℝ) := by
  by_cases h : 2≤n
  · exact arraySeries_coeff n h
  have hn1 : n=1 := by omega
  subst n
  rw [a_one]
  simp only [arraySeries,coeff_seriesLinear,coeff_mk,doubledRow,mul_pow]
  have he : (2:LaurentRing)^3=algebraMap ℝ LaurentRing 8 := by simp only [map_ofNat]; norm_num
  rw [he,←Algebra.smul_def,map_smul,smul_eq_mul]
  have hm : constantTerm (laurentU^3)=6 := by
    have hh := momentScalar_three 0
    norm_num [momentScalar,hyperCoeff] at hh
    exact hh
  rw [hm]
  norm_num

set_option maxRecDepth 5000 in
lemma recurrenceReal_cast (n : ℕ) (b : ℕ → ℤ) :
    recurrenceReal (n:ℝ) (fun k => (b k:ℝ))=(OMA.S_oeis_a264946.R n b:ℝ) := by
  simp only [recurrenceReal,OMA.S_oeis_a264946.R]
  push_cast
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
lemma counting_recurrence (n : ℕ) (hn : 1≤n) :
    OMA.S_oeis_a264946.R n (fun k => (OMA.S_oeis_a264946.a (n+k):ℤ))=0 := by
  have hc := congrArg (coeff (n+9)) arraySeries_operator
  rw [coeff_operatorAction] at hc
  have hz : coeff (n+9) (-96768*X*(1032930540*X^6+303677248*X^5+79068360*X^4+3445600*X^3-3224455*X^2+2918400*X+3570848):PowerSeries ℝ)=0 := by
    have he : (-96768*X*(1032930540*X^6+303677248*X^5+79068360*X^4+3445600*X^3-3224455*X^2+2918400*X+3570848):PowerSeries ℝ)=
        C (-96768)*(C 1032930540*X^7+C 303677248*X^6+C 79068360*X^5+C 3445600*X^4-C 3224455*X^3+C 2918400*X^2+C 3570848*X) := by
      simp only [map_neg,map_ofNat]; ring
    rw [he]
    simp only [coeff_C_mul,map_add,map_sub,coeff_X_pow,coeff_X]
    split_ifs <;> norm_num at * <;> omega
  rw [hz] at hc
  have he : recurrenceReal (n:ℝ) (fun k => coeff (n+k) arraySeries)=
      48*recurrenceReal (n:ℝ) (fun k => (OMA.S_oeis_a264946.a (n+k):ℝ)) := by
    have hcoef (k : ℕ) := arraySeries_coeff_pos (n+k) (by omega)
    simp only [hcoef,recurrenceReal]
    ring
  rw [he] at hc
  have hr : recurrenceReal (n:ℝ) (fun k => (OMA.S_oeis_a264946.a (n+k):ℝ))=0 := by linarith
  have hcast := recurrenceReal_cast n (fun k => (OMA.S_oeis_a264946.a (n+k):ℤ))
  simp only [Int.cast_natCast] at hcast
  rw [hcast] at hr
  exact_mod_cast hr
end
end A264946Proof

namespace A264946Proof
open PowerSeries Finset
noncomputable section

set_option maxRecDepth 5000 in
def AbsCoeffLE (p q : PowerSeries ℝ) : Prop := ∀ n, |coeff n p| ≤ coeff n q
set_option maxRecDepth 5000 in
lemma AbsCoeffLE.nonneg {p q : PowerSeries ℝ} (h : AbsCoeffLE p q) (n : ℕ) : 0≤coeff n q := (abs_nonneg _).trans (h n)
set_option maxRecDepth 5000 in
lemma AbsCoeffLE.mul {p q r s : PowerSeries ℝ} (h : AbsCoeffLE p q) (g : AbsCoeffLE r s) : AbsCoeffLE (p*r) (q*s) := by
  intro n
  simp only [coeff_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun ij _ => by
    rw [abs_mul]
    exact mul_le_mul (h ij.1) (g ij.2) (abs_nonneg _) (h.nonneg _)))
set_option maxRecDepth 5000 in
lemma AbsCoeffLE.one : AbsCoeffLE (1:PowerSeries ℝ) 1 := by
  intro n
  simp only [coeff_one]
  split_ifs <;> norm_num
set_option maxRecDepth 5000 in
lemma AbsCoeffLE.pow {p q : PowerSeries ℝ} (h : AbsCoeffLE p q) (m : ℕ) : AbsCoeffLE (p^m) (q^m) := by
  induction m with
  | zero => simpa using AbsCoeffLE.one
  | succ m ih => simpa only [pow_succ] using ih.mul h
set_option maxRecDepth 5000 in
lemma AbsCoeffLE.subst {p q r s : PowerSeries ℝ} (h : AbsCoeffLE p q) (g : AbsCoeffLE r s)
    (hr : constantCoeff r=0) (hs : constantCoeff s=0) : AbsCoeffLE (p.subst r) (q.subst s) := by
  intro n
  rw [coeff_subst_range _ _ hr,coeff_subst_range _ _ hs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun m _ => by
    rw [abs_mul]
    exact mul_le_mul (h m) (g.pow m n) (abs_nonneg _) (h.nonneg _)))

set_option maxRecDepth 5000 in
lemma coeff_mul_range (p q : PowerSeries ℝ) (n : ℕ) :
    coeff n (p*q)=∑ k ∈ range (n+1), coeff k p*coeff (n-k) q := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]

set_option maxRecDepth 5000 in
lemma coeff_inverse_geometric (q : PowerSeries ℝ) (hq : constantCoeff q=0) :
    (PowerSeries.mk (fun _ : ℕ => (1:ℝ))).subst q = (1-q)⁻¹ := by
  have hh : (1-(X:PowerSeries ℝ))*(PowerSeries.mk (fun _ : ℕ => (1:ℝ)))=(1:PowerSeries ℝ) := by
    ext n
    cases n <;> simp [sub_mul, coeff_succ_X_mul, coeff_C]
  have h := congrArg (fun p : PowerSeries ℝ => p.subst q) hh
  have hq' := HasSubst.of_constantCoeff_zero hq
  have hone : (1:PowerSeries ℝ).subst q=1 := by rw [←coe_substAlgHom hq',map_one]
  rw [subst_mul hq',subst_sub hq',hone,subst_X hq'] at h
  calc
    _ = (1-q)⁻¹*((1-q)*(PowerSeries.mk (fun _ : ℕ => (1:ℝ))).subst q) := by
      rw [←mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [hq]),one_mul]
    _ = _ := by rw [h,mul_one]

set_option maxRecDepth 5000 in
lemma geometric_subst_majorant (p q : PowerSeries ℝ) (hq : constantCoeff q=0)
    (C : ℝ) (hC : 0≤C) (hp : ∀ m, |coeff m p|≤C)
    (hqn : ∀ n, 0≤coeff n q) :
    AbsCoeffLE (p.subst q) (PowerSeries.C C*(1-q)⁻¹) := by
  have hqq : AbsCoeffLE q q := fun n => by rw [abs_of_nonneg (hqn n)]
  have h := AbsCoeffLE.subst (p:=p) (q:=PowerSeries.mk (fun _ => C)) (by simpa [AbsCoeffLE] using hp) hqq hq hq
  have he : PowerSeries.mk (fun _ : ℕ => C) = PowerSeries.C C*PowerSeries.mk (fun _ : ℕ => (1:ℝ)) := by ext n; simp
  rw [he,subst_mul (HasSubst.of_constantCoeff_zero hq),subst_C,coeff_inverse_geometric q hq] at h
  exact h
end
end A264946Proof

namespace A264946Proof
open PowerSeries Finset
noncomputable section

set_option maxRecDepth 5000 in
lemma inverse_coefficient_bound (p : PowerSeries ℝ) (hp : constantCoeff p=0)
    (hb : ∀ n, ∑ k ∈ Finset.range (n+1), |coeff (k+1) p|/(7:ℝ)^(k+1) ≤ 1) :
    ∀ n, |coeff n ((1-p)⁻¹)|≤(7:ℝ)^n := by
  have hi := PowerSeries.mul_inv_cancel (1-p) (by simp [hp])
  have he : (1-p)⁻¹=1+p*(1-p)⁻¹ := by linear_combination hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff_apply,constantCoeff_inv,hp]
    | succ n =>
      have hn := congrArg (coeff (n+1)) he
      rw [map_add,coeff_one,if_neg (by omega),zero_add,coeff_mul_range,Finset.sum_range_succ'] at hn
      simp only [coeff_zero_eq_constantCoeff_apply,hp,zero_mul,add_zero] at hn
      rw [hn]
      calc
        |∑ k ∈ range (n+1), coeff (k+1) p*coeff (n+1-(k+1)) ((1-p)⁻¹)|
            ≤ ∑ k ∈ range (n+1), |coeff (k+1) p| *(7:ℝ)^(n+1-(k+1)) := by
          apply (Finset.abs_sum_le_sum_abs _ _).trans
          apply Finset.sum_le_sum
          intro k hk
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_left (ih _ (by omega)) (abs_nonneg _)
        _ = (7:ℝ)^(n+1)*(∑ k ∈ range (n+1), |coeff (k+1) p|/(7:ℝ)^(k+1)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          have hkn : k+1≤n+1 := by simpa using Finset.mem_range.mp hk
          rw [pow_sub₀ 7 (by norm_num) hkn]
          ring
        _ ≤ (7:ℝ)^(n+1) := by simpa using mul_le_mul_of_nonneg_left (hb n) (by positivity : 0≤(7:ℝ)^(n+1))

set_option maxRecDepth 5000 in
def betaMajorPolynomial : Polynomial ℝ :=
    27*Polynomial.X^2+78*Polynomial.X^3+216*Polynomial.X^4+432*Polynomial.X^5+
      240*Polynomial.X^6+864*Polynomial.X^7+512*Polynomial.X^9

set_option maxRecDepth 5000 in
def betaMajorP : PowerSeries ℝ := C 27*X^2+C 78*X^3+C 216*X^4+C 432*X^5+C 240*X^6+C 864*X^7+C 512*X^9

set_option maxRecDepth 5000 in
lemma betaMajor_budget (n : ℕ) :
    ∑ k ∈ range (n+1), |coeff (k+1) betaMajorP|/(7:ℝ)^(k+1) ≤ 1 := by
  have hc (k : ℕ) : |coeff (k+1) betaMajorP|/(7:ℝ)^(k+1) =
      (if k=1 then 27/7^2 else 0)+(if k=2 then 78/7^3 else 0)+
      (if k=3 then 216/7^4 else 0)+(if k=4 then 432/7^5 else 0)+
      (if k=5 then 240/7^6 else 0)+(if k=6 then 864/7^7 else 0)+(if k=8 then 512/7^9 else 0) := by
    rcases lt_or_ge k 9 with hk|hk
    · interval_cases k <;> (simp only [betaMajorP,map_add,coeff_C_mul,coeff_X_pow]; norm_num)
    · have h2 : k+1≠2 := by omega
      have h3 : k+1≠3 := by omega
      have h4 : k+1≠4 := by omega
      have h5 : k+1≠5 := by omega
      have h6 : k+1≠6 := by omega
      have h7 : k+1≠7 := by omega
      have h9 : k+1≠9 := by omega
      simp only [betaMajorP,map_add,coeff_C_mul,coeff_X_pow]
      simp [h2,h3,h4,h5,h6,h7,h9,show k≠1 by omega,show k≠2 by omega,show k≠3 by omega,show k≠4 by omega,show k≠5 by omega,show k≠6 by omega,show k≠8 by omega]
  simp_rw [hc,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_range]
  split_ifs <;> norm_num

set_option maxRecDepth 5000 in
lemma betaMajor_inverse_bound (n : ℕ) : |coeff n ((1-betaMajorP)⁻¹)|≤(7:ℝ)^n :=
  inverse_coefficient_bound betaMajorP (by simp [betaMajorP,betaMajorPolynomial]) betaMajor_budget n
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section

set_option maxRecDepth 5000 in
def CoeffNonneg (p : PowerSeries ℝ) : Prop := ∀ n, 0≤coeff n p
set_option maxRecDepth 5000 in
lemma CoeffNonneg.absLE {p : PowerSeries ℝ} (hp : CoeffNonneg p) : AbsCoeffLE p p :=
  fun n => le_of_eq (abs_of_nonneg (hp n))
set_option maxRecDepth 5000 in
lemma CoeffNonneg.mul {p q : PowerSeries ℝ} (hp : CoeffNonneg p) (hq : CoeffNonneg q) : CoeffNonneg (p*q) :=
  (hp.absLE.mul hq.absLE).nonneg
set_option maxRecDepth 5000 in
lemma CoeffNonneg.pow {p : PowerSeries ℝ} (hp : CoeffNonneg p) (k : ℕ) : CoeffNonneg (p^k) :=
  (hp.absLE.pow k).nonneg
set_option maxRecDepth 5000 in
lemma CoeffNonneg.inv_one_sub {p : PowerSeries ℝ} (hp : CoeffNonneg p) (hp0 : constantCoeff p=0) : CoeffNonneg (1-p)⁻¹ := by
  rw [←coeff_inverse_geometric p hp0]
  intro n
  rw [coeff_subst_range _ _ hp0]
  apply Finset.sum_nonneg
  intro k hk
  simp only [coeff_mk,one_mul]
  exact hp.pow k n

set_option maxRecDepth 5000 in
lemma scaled_subst_majorant (p q b : PowerSeries ℝ) (hq : constantCoeff q=0) (hb : constantCoeff b=0)
    (hqb : AbsCoeffLE q b) (C : ℝ) (hC : 0≤C)
    (hp : ∀ m, |coeff m p|≤C*(27:ℝ)^m) :
    AbsCoeffLE (p.subst q) (PowerSeries.C C*(1-PowerSeries.C 27*b)⁻¹) := by
  have hb27 : constantCoeff (PowerSeries.C 27*b)=0 := by simp [hb]
  intro n
  rw [coeff_C_mul,←coeff_inverse_geometric _ hb27,coeff_subst_range _ _ hq,coeff_subst_range _ _ hb27,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro m hm
  rw [abs_mul]
  calc
    _ ≤ (C*(27:ℝ)^m)*coeff n (b^m) :=
      mul_le_mul (hp m) (hqb.pow m n) (abs_nonneg _) (by positivity)
    _ = C*(coeff m (mk (fun _ : ℕ => (1:ℝ)))*coeff n ((PowerSeries.C 27*b)^m)) := by
      rw [mul_pow,←map_pow,coeff_C_mul,coeff_mk]
      ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section

set_option maxRecDepth 5000 in
def betaSigned : PowerSeries ℝ := 1-C 2*X-C 8*X^2+C 16*X^3+C 16*X^4-C 32*X^5
set_option maxRecDepth 5000 in
def betaAbsolute : PowerSeries ℝ := 1+C 2*X+C 8*X^2+C 16*X^3+C 16*X^4+C 32*X^5
set_option maxRecDepth 5000 in
def cubeD : PowerSeries ℝ := 1-C 8*X^3
set_option maxRecDepth 5000 in
def betaMajor : PowerSeries ℝ := X^2*betaAbsolute*(cubeD⁻¹)^3

set_option maxRecDepth 5000 in
lemma betaSigned_abs : AbsCoeffLE betaSigned betaAbsolute := by
  intro n
  by_cases hn : n≤5
  · interval_cases n <;> (simp only [betaSigned,betaAbsolute,map_add,map_sub,coeff_C_mul,coeff_X_pow,coeff_one,coeff_X]; norm_num)
  · have h0 : n≠0 := by omega
    have h1 : n≠1 := by omega
    have h2 : n≠2 := by omega
    have h3 : n≠3 := by omega
    have h4 : n≠4 := by omega
    have h5 : n≠5 := by omega
    simp only [betaSigned,betaAbsolute,map_add,map_sub,coeff_C_mul,coeff_X_pow,coeff_one,coeff_X]
    simp [h0,h1,h2,h3,h4,h5]

set_option maxRecDepth 5000 in
lemma cubeD_constant : constantCoeff cubeD=1 := by simp [cubeD]
set_option maxRecDepth 5000 in
lemma cubeD_inverse_nonneg : CoeffNonneg (cubeD⁻¹) := by
  apply CoeffNonneg.inv_one_sub
  · intro n
    simp only [coeff_C_mul,coeff_X_pow]
    split_ifs <;> norm_num
  · simp

set_option maxRecDepth 5000 in
lemma betaPull_signed : betaPull=X^2*betaSigned*(cubeD⁻¹)^3 := by
  have hA : baseA≠0 := by intro h; have hc:=congrArg constantCoeff h; norm_num [baseA] at hc
  have hbase : baseA*(1-2*X)=cubeD := by simp only [baseA,cubeD,map_ofNat]; ring
  have hInv : baseA⁻¹=(1-2*X)*cubeD⁻¹ := by
    apply mul_left_cancel₀ hA
    rw [PowerSeries.mul_inv_cancel _ (by simp [baseA]),←mul_assoc,hbase,PowerSeries.mul_inv_cancel _ (by rw [cubeD_constant]; norm_num)]
  have hs : (1+2*X)^2*(1-2*X)^3=betaSigned := by
    simp only [betaSigned,map_ofNat]
    ring
  unfold betaPull
  rw [hInv,mul_pow]
  rw [show X^2*(1+2*X)^2*((1-2*X)^3*(cubeD⁻¹)^3)=X^2*((1+2*X)^2*(1-2*X)^3)*(cubeD⁻¹)^3 by ring,hs]

set_option maxRecDepth 5000 in
lemma betaPull_majorant : AbsCoeffLE betaPull betaMajor := by
  rw [betaPull_signed]
  have hX : AbsCoeffLE (X:PowerSeries ℝ) X := by
    intro n
    simp only [coeff_X]
    split_ifs <;> norm_num
  exact ((hX.pow 2).mul betaSigned_abs).mul ((cubeD_inverse_nonneg.pow 3).absLE)

set_option maxRecDepth 5000 in
lemma betaMajor_constant : constantCoeff betaMajor=0 := by simp [betaMajor]

set_option maxRecDepth 5000 in
lemma betaMajor_inverse : (1-C 27*betaMajor)⁻¹=cubeD^3*(1-betaMajorP)⁻¹ := by
  have hi : cubeD⁻¹*cubeD=1 := PowerSeries.inv_mul_cancel _ (by rw [cubeD_constant]; norm_num)
  have hd : (1-C 27*betaMajor)*cubeD^3=1-betaMajorP := by
    calc
      _ = cubeD^3-C 27*X^2*betaAbsolute*(cubeD⁻¹*cubeD)^3 := by unfold betaMajor; ring
      _ = cubeD^3-C 27*X^2*betaAbsolute := by rw [hi]; ring
      _ = _ := by simp only [cubeD,betaAbsolute,betaMajorP,map_ofNat]; ring
  have hz : (1-C 27*betaMajor)≠0 := by
    intro h
    have hc:=congrArg constantCoeff h
    norm_num [betaMajor_constant] at hc
  apply mul_left_cancel₀ hz
  rw [PowerSeries.mul_inv_cancel _ (by simp [betaMajor_constant]),←mul_assoc,hd,
    PowerSeries.mul_inv_cancel _ (by simp [betaMajorP])]

set_option maxRecDepth 5000 in
lemma hyperCoeff_bounds : ∃ C : ℝ, 0≤C ∧
    (∀ m, |coeff m hyperSeries|≤C*(27:ℝ)^m) ∧ (∀ m, |coeff m hyperTheta|≤C*(27:ℝ)^m) := by
  obtain ⟨A,hA,hboundA⟩ := (Metric.isBounded_range_of_tendsto _ hyperCoeff_scaled_limit_zero).exists_pos_norm_le
  obtain ⟨B,hB,hboundB⟩ := (Metric.isBounded_range_of_tendsto _ hyperCoeff_limit).exists_pos_norm_le
  refine ⟨A+B,by positivity,?_,?_⟩
  · intro m
    have h := hboundA _ ⟨m,rfl⟩
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ)<27^m)] at h
    have hh := (div_le_iff₀ (by positivity : (0:ℝ)<27^m)).mp h
    simp only [hyperSeries,coeff_mk]
    nlinarith [show (0:ℝ)<27^m by positivity]
  · intro m
    have h := hboundB _ ⟨m,rfl⟩
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ)<27^m)] at h
    have hh := (div_le_iff₀ (by positivity : (0:ℝ)<27^m)).mp h
    simp only [hyperTheta,coeff_mk]
    rw [mul_comm] at hh
    nlinarith [show (0:ℝ)<27^m by positivity]
end
end A264946Proof

namespace A264946Proof
open PowerSeries Filter
open scoped Topology
noncomputable section

set_option maxRecDepth 5000 in
def ExpBound (p : PowerSeries ℝ) : Prop := ∃ C : ℝ, 0≤C ∧ ∃ k : ℕ,
  ∀ n, |coeff n p|≤C*((n:ℝ)+1)^k*7^n

set_option maxRecDepth 5000 in
lemma ExpBound.of_bound {p : PowerSeries ℝ} (C : ℝ) (hC : 0≤C) (h : ∀ n, |coeff n p|≤C*7^n) : ExpBound p :=
  ⟨C,hC,0,by simpa using h⟩
set_option maxRecDepth 5000 in
lemma ExpBound.of_absLE {p q : PowerSeries ℝ} (h : AbsCoeffLE p q) (hq : ExpBound q) : ExpBound p := by
  obtain ⟨C,hC,k,hk⟩ := hq
  exact ⟨C,hC,k,fun n => (h n).trans ((le_abs_self _).trans (hk n))⟩
set_option maxRecDepth 5000 in
lemma ExpBound.neg {p : PowerSeries ℝ} (hp : ExpBound p) : ExpBound (-p) := by
  simpa only [ExpBound,map_neg,abs_neg] using hp
set_option maxRecDepth 5000 in
lemma ExpBound.add {p q : PowerSeries ℝ} (hp : ExpBound p) (hq : ExpBound q) : ExpBound (p+q) := by
  obtain ⟨C,hC,k,hk⟩ := hp
  obtain ⟨D,hD,l,hl⟩ := hq
  refine ⟨C+D,add_nonneg hC hD,k+l,fun n => ?_⟩
  have hn : (1:ℝ)≤n+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hk' : ((n:ℝ)+1)^k≤((n:ℝ)+1)^(k+l) := pow_le_pow_right₀ hn (by omega)
  have hl' : ((n:ℝ)+1)^l≤((n:ℝ)+1)^(k+l) := pow_le_pow_right₀ hn (by omega)
  rw [map_add]
  calc
    _ ≤ |coeff n p|+|coeff n q| := abs_add_le _ _
    _ ≤ C*((n:ℝ)+1)^k*7^n+D*((n:ℝ)+1)^l*7^n := add_le_add (hk n) (hl n)
    _ ≤ (C+D)*((n:ℝ)+1)^(k+l)*7^n := by nlinarith [mul_le_mul_of_nonneg_left hk' hC,mul_le_mul_of_nonneg_left hl' hD,show (0:ℝ)≤7^n by positivity]
set_option maxRecDepth 5000 in
lemma ExpBound.sub {p q : PowerSeries ℝ} (hp : ExpBound p) (hq : ExpBound q) : ExpBound (p-q) := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg
set_option maxRecDepth 5000 in
lemma ExpBound.mul {p q : PowerSeries ℝ} (hp : ExpBound p) (hq : ExpBound q) : ExpBound (p*q) := by
  obtain ⟨C,hC,k,hk⟩ := hp
  obtain ⟨D,hD,l,hl⟩ := hq
  refine ⟨C*D,mul_nonneg hC hD,k+l+1,fun n => ?_⟩
  rw [coeff_mul_range]
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), |coeff i p| * |coeff (n-i) q| := by
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (s:=Finset.range (n+1)) (f:=fun i => coeff i p*coeff (n-i) q)
    _ ≤ ∑ i ∈ Finset.range (n+1), C*D*((n:ℝ)+1)^(k+l)*7^n := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i≤n := by simpa using Finset.mem_range.mp hi
      have hi' : (i:ℝ)≤n := by exact_mod_cast hin
      have hni : ((n-i:ℕ):ℝ)≤n := by exact_mod_cast Nat.sub_le n i
      calc
        _ ≤ (C*((i:ℝ)+1)^k*7^i)*(D*((n-i:ℕ)+1)^l*7^(n-i)) :=
          mul_le_mul (hk i) (hl (n-i)) (abs_nonneg _) (by positivity)
        _ ≤ (C*((n:ℝ)+1)^k*7^i)*(D*((n:ℝ)+1)^l*7^(n-i)) := by
          apply mul_le_mul
          · gcongr
          · gcongr
          · positivity
          · positivity
        _ = C*D*((n:ℝ)+1)^(k+l)*7^n := by
          rw [pow_add,show n=i+(n-i) by omega,pow_add]
          simp only [Nat.add_sub_cancel_left]
          ring
    _ = C*D*((n:ℝ)+1)^(k+l+1)*7^n := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,pow_succ]
      ring
set_option maxRecDepth 5000 in
lemma ExpBound.C (c : ℝ) : ExpBound (PowerSeries.C c) := by
  apply ExpBound.of_bound |c| (abs_nonneg _)
  intro n
  cases n <;> simp [coeff_C,abs_nonneg]
set_option maxRecDepth 5000 in
lemma ExpBound.X : ExpBound (X:PowerSeries ℝ) := by
  apply ExpBound.of_bound 1 (by norm_num)
  intro n
  simp only [coeff_X]
  split_ifs with hn
  · subst n; norm_num
  · norm_num
set_option maxRecDepth 5000 in
lemma ExpBound.pow {p : PowerSeries ℝ} (hp : ExpBound p) (k : ℕ) : ExpBound (p^k) := by
  induction k with
  | zero => simpa using ExpBound.C 1
  | succ k ih => simpa only [pow_succ] using ih.mul hp
set_option maxRecDepth 5000 in
lemma ExpBound.polynomial (P : Polynomial ℝ) : ExpBound (P.eval₂ PowerSeries.C PowerSeries.X) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial k c => simpa using (ExpBound.C c).mul (ExpBound.X.pow k)
set_option maxRecDepth 5000 in
lemma ExpBound.geom (r : ℝ) (hr : |r|≤7) : ExpBound (mk (fun n => r^n)) := by
  apply ExpBound.of_bound 1 (by norm_num)
  intro n
  simp only [coeff_mk,abs_pow,one_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) hr n

set_option maxRecDepth 5000 in
lemma ExpBound.limit_zero {p : PowerSeries ℝ} (hp : ExpBound p) : CoeffLimit p 0 := by
  obtain ⟨C,hC,k,hk⟩ := hp
  have ht := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (k+1) (r:=(7/8:ℝ)) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have ht' := ht.const_mul (C*(8/7))
  simp only [mul_zero] at ht'
  refine squeeze_zero_norm ?_ ht'
  · intro n
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg n),abs_of_pos (by positivity : (0:ℝ)<8^n)]
    calc
      _ ≤ (n:ℝ)*(C*((n:ℝ)+1)^k*7^n)/8^n := by gcongr; exact hk n
      _ ≤ ((n:ℝ)+1)*(C*((n:ℝ)+1)^k*7^n)/8^n := by gcongr; exact le_add_of_nonneg_right zero_le_one
      _ = _ := by simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,pow_succ,div_pow]; ring

end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section

set_option maxRecDepth 5000 in
def rationalPolynomial : Polynomial ℝ := -15*Polynomial.X^3*(44*Polynomial.X^2-48*Polynomial.X+37)
set_option maxRecDepth 5000 in
def betaFPolynomial : Polynomial ℝ := 18*Polynomial.X^2*(1-2*Polynomial.X)*(4*Polynomial.X+1)^2*(10*Polynomial.X^3-6*Polynomial.X^2+12*Polynomial.X+1)
set_option maxRecDepth 5000 in
def betaHPolynomial : Polynomial ℝ := -3*(1-2*Polynomial.X)*(4*Polynomial.X+1)^2*(96*Polynomial.X^8-1088*Polynomial.X^7-704*Polynomial.X^6-984*Polynomial.X^5-1090*Polynomial.X^4-406*Polynomial.X^3-54*Polynomial.X^2-2*Polynomial.X+1)
set_option maxRecDepth 5000 in
def geomMinusTwo : PowerSeries ℝ := mk (fun n => (-2:ℝ)^n)
set_option maxRecDepth 5000 in
def rationalShift : PowerSeries ℝ := rationalPolynomial.eval₂ C X*geomTwo*geomMinusTwo
set_option maxRecDepth 5000 in
def betaShift : PowerSeries ℝ :=
  betaFPolynomial.eval₂ C X*geomMinusTwo*(baseA⁻¹)^2*hyperSeries.subst betaPull+
  betaHPolynomial.eval₂ C X*geomMinusTwo^3*(baseA⁻¹)^2*hyperTheta.subst betaPull

set_option maxRecDepth 5000 in
lemma geom_inverse (r : ℝ) : (1-C r*X)*mk (fun n => r^n)=(1:PowerSeries ℝ) := by
  ext n
  cases n with
  | zero => simp [sub_mul]
  | succ n => simp only [sub_mul,one_mul,map_sub,mul_assoc,coeff_C_mul,coeff_succ_X_mul,coeff_mk,pow_succ,coeff_one]; norm_num; ring

set_option maxRecDepth 5000 in
lemma geomTwo_bound : ExpBound geomTwo := by
  have he : geomTwo=mk (fun n => (2:ℝ)^n) := by
    ext n
    simp [geomTwo,coeff_rescale,invOneSubPow_val_succ_eq_mk_add_choose ℝ 0]
  rw [he]
  exact ExpBound.geom 2 (by norm_num)
set_option maxRecDepth 5000 in
lemma cubeD_inverse_bound : ExpBound (cubeD⁻¹) := by
  apply ExpBound.of_bound 1 (by norm_num)
  intro n
  simp only [one_mul]
  apply inverse_coefficient_bound (C 8*X^3) (by simp) _ n
  intro m
  have he (k : ℕ) : |coeff (k+1) (C (8:ℝ)*X^3)|/7^(k+1) = if k=2 then 8/343 else 0 := by
    simp only [coeff_C_mul,coeff_X_pow]
    by_cases hk : k=2
    · subst k; norm_num
    · have h : k+1≠3 := by omega
      simp [hk,h]
  simp_rw [he]
  simp only [Finset.sum_ite_eq',Finset.mem_range]
  split_ifs <;> norm_num
set_option maxRecDepth 5000 in
lemma baseA_inverse_bound : ExpBound (baseA⁻¹) := by
  have hA : baseA≠0 := by intro h; have hc:=congrArg constantCoeff h; norm_num [baseA] at hc
  have he : baseA⁻¹=(1-2*X)*cubeD⁻¹ := by
    apply mul_left_cancel₀ hA
    have hh : baseA*(1-2*X)=cubeD := by simp only [baseA,cubeD,map_ofNat]; ring
    rw [PowerSeries.mul_inv_cancel _ (by simp [baseA]),←mul_assoc,hh,PowerSeries.mul_inv_cancel _ (by rw [cubeD_constant]; norm_num)]
  rw [he]
  have hp : ExpBound (1-2*X) := by simpa only [map_one,map_ofNat] using (ExpBound.C 1).sub ((ExpBound.C 2).mul ExpBound.X)
  exact hp.mul cubeD_inverse_bound

set_option maxRecDepth 5000 in
lemma beta_hyper_bounds : ExpBound (hyperSeries.subst betaPull) ∧ ExpBound (hyperTheta.subst betaPull) := by
  obtain ⟨C,hC,hF,hH⟩ := hyperCoeff_bounds
  have hinv : ExpBound (1-PowerSeries.C 27*betaMajor)⁻¹ := by
    rw [betaMajor_inverse]
    have hd : ExpBound cubeD := (by simpa [cubeD] using (ExpBound.C 1).sub ((ExpBound.C 8).mul (ExpBound.X.pow 3)))
    exact (hd.pow 3).mul (ExpBound.of_bound 1 (by norm_num) (by simpa using betaMajor_inverse_bound))
  have hm := (ExpBound.C C).mul hinv
  exact ⟨ExpBound.of_absLE (scaled_subst_majorant _ _ _ betaPull_constant betaMajor_constant betaPull_majorant C hC hF) hm,
    ExpBound.of_absLE (scaled_subst_majorant _ _ _ betaPull_constant betaMajor_constant betaPull_majorant C hC hH) hm⟩

set_option maxRecDepth 5000 in
lemma rationalShift_bound : ExpBound rationalShift :=
  ((ExpBound.polynomial rationalPolynomial).mul geomTwo_bound).mul (ExpBound.geom (-2) (by norm_num))
set_option maxRecDepth 5000 in
lemma betaShift_bound : ExpBound betaShift := by
  have hg : ExpBound geomMinusTwo := ExpBound.geom (-2) (by norm_num)
  exact ((((ExpBound.polynomial betaFPolynomial).mul hg).mul (baseA_inverse_bound.pow 2)).mul beta_hyper_bounds.1).add
    ((((ExpBound.polynomial betaHPolynomial).mul (hg.pow 3)).mul (baseA_inverse_bound.pow 2)).mul beta_hyper_bounds.2)
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section
set_option maxRecDepth 5000 in
lemma normalize_subst (f : PowerSeries ℝ) (q : PowerSeries ℝ) (hq : constantCoeff q=0) :
    (mk (fun m => coeff m f/(27:ℝ)^m)).subst (C 27*q)=f.subst q := by
  ext n
  rw [coeff_subst_range _ _ (by simp [hq]),coeff_subst_range _ _ hq]
  apply Finset.sum_congr rfl
  intro m hm
  rw [coeff_mk,mul_pow,←map_pow,coeff_C_mul]
  field_simp
set_option maxRecDepth 5000 in
lemma normalized_alpha : normalizedHyperSeries.subst alphaNorm=hyperSeries.subst alphaPull := by
  have he : alphaNorm=C 27*alphaPull := by simp only [alphaNorm,alphaPull,map_ofNat]; ring
  rw [he]
  simpa only [normalizedHyperSeries,hyperSeries,coeff_mk] using normalize_subst hyperSeries alphaPull alphaPull_constant
set_option maxRecDepth 5000 in
lemma lower_alpha : normalizedLowerSeries.subst alphaNorm=
    (1-C 27*alphaPull)*hyperTheta.subst alphaPull := by
  have he : alphaNorm=C 27*alphaPull := by simp only [alphaNorm,alphaPull,map_ofNat]; ring
  rw [he]
  have hn := normalize_subst (mk lowerCoeff) alphaPull alphaPull_constant
  simp only [coeff_mk] at hn
  change normalizedLowerSeries.subst (C 27*alphaPull)=(mk lowerCoeff).subst alphaPull at hn
  rw [hn,←hyperTheta_identity]
  have ha := HasSubst.of_constantCoeff_zero alphaPull_constant
  have hone : (1:PowerSeries ℝ).subst alphaPull=1 := by rw [←coe_substAlgHom ha,map_one]
  rw [subst_mul ha,subst_sub ha,hone,subst_mul ha,subst_C,subst_X ha]
  rfl
end
end A264946Proof

namespace A264946Proof
noncomputable section
variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma branch_algebra (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0) (hA : 4*t^2+2*t+1≠0) :
    15*t^3*certValue0 t f h g k =
      (6*t^2*(10*t^3-114*t^2+120*t+1))*((1/(1-2*t))*((1/(1-2*t))*f))-
      ((46*t^4-374*t^3+330*t^2+22*t+1)*(1-2*t))*
        ((1/(1+t))*((1/(1+t))*((1-27*(t^2/(1-2*t)^3))*h)))+
      (-15*t^3*(44*t^2-48*t+37))*(1/(1-2*t))*(1/(1+2*t))+
      ((18*t^2*(1-2*t)*(4*t+1)^2*(10*t^3-6*t^2+12*t+1))*(1/(1+2*t))*(1/(1+2*t+4*t^2))^2*g+
      (-3*(1-2*t)*(4*t+1)^2*(96*t^8-1088*t^7-704*t^6-984*t^5-1090*t^4-406*t^3-54*t^2-2*t+1))*(1/(1+2*t))^3*(1/(1+2*t+4*t^2))^2*k) := by
  dsimp [certValue0]
  have hd : 1-t*2≠0 := by intro h; apply h2; linear_combination -h
  have hd0 : 1-2*t≠0 := by simpa [mul_comm] using hd
  have he : 1+t*2≠0 := by convert hp2 using 1 <;> ring
  have he0 : 1+2*t≠0 := by simpa [mul_comm] using he
  have hp : 1+t≠0 := by simpa [add_comm] using hm1
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  have hA0 : 1+t*2+t^2*4≠0 := by convert hA using 1 <;> ring
  have hA1 : 1+2*t+t^2*4≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,hA,hd,hd0,he,he0,hp,h2n,hp2n,hAn,hA0,hA1]
  ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section
set_option maxRecDepth 5000 in
lemma laurentEmbed_C (r : ℝ) : laurentEmbed (C r)=algebraMap ℝ LSeries r := by
  change HahnSeries.ofPowerSeries ℤ ℝ (C r)=_
  rw [HahnSeries.ofPowerSeries_C,LaurentSeries.algebraMap_apply]

set_option maxRecDepth 5000 in
lemma laurent_geom (r : ℝ) (hr : 1-algebraMap ℝ LSeries r*laurentT≠0) :
    laurentEmbed (mk (fun n => r^n))=1/(1-algebraMap ℝ LSeries r*laurentT) := by
  apply (eq_div_iff hr).mpr
  have h := congrArg laurentEmbed (geom_inverse r)
  simpa only [map_mul,map_sub,map_one,laurentEmbed_C,mul_comm,laurentT] using h
set_option maxRecDepth 5000 in
lemma laurent_geomTwo : laurentEmbed geomTwo=1/(1-2*laurentT) := by
  have hd : 1-2*laurentT≠0 := by intro h; apply laurent_nonzeros.2.1; linear_combination -h
  apply (eq_div_iff hd).mpr
  have h := congrArg laurentEmbed geomTwo_inverse
  simpa only [map_mul,map_sub,map_one,map_ofNat,laurentT] using h
set_option maxRecDepth 5000 in
lemma laurent_baseA_inverse : laurentEmbed (baseA⁻¹)=1/(1+2*laurentT+4*laurentT^2) := by
  have hA : 1+2*laurentT+4*laurentT^2≠0 := by convert laurent_nonzeros.2.2.2.2.2 using 1 <;> ring
  apply (eq_div_iff hA).mpr
  have h := congrArg laurentEmbed (PowerSeries.inv_mul_cancel baseA (by simp [baseA]))
  simpa only [baseA,map_mul,map_add,map_pow,map_one,map_ofNat,laurentT] using h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma arraySeries_decomposition :
    C 15*X^3*arraySeries=dominantShift+rationalShift+betaShift := by
  obtain ⟨h1,h2,h3,h4,h8,hA⟩ := laurent_nonzeros
  have e1 : 1-algebraMap ℝ LSeries (-1)*laurentT=laurentT+1 := by
    rw [map_neg,map_one]
    ring
  have e2 : 1-algebraMap ℝ LSeries (-2)*laurentT=1+2*laurentT := by
    have hc : algebraMap ℝ LSeries (2:ℝ)=(2:LSeries) := map_natCast _ 2
    rw [map_neg,hc]
    ring
  have hm1 : 1-algebraMap ℝ LSeries (-1)*laurentT≠0 := by rw [e1]; exact h1
  have hm2 : 1-algebraMap ℝ LSeries (-2)*laurentT≠0 := by rw [e2]; simpa only [add_comm] using h3
  have hgeom1 := laurent_geom (-1) hm1
  have hgeom2 := laurent_geom (-2) hm2
  rw [e1,show laurentT+1=1+laurentT by ring] at hgeom1
  rw [e2] at hgeom2
  apply laurentEmbed_injective
  unfold dominantShift rationalShift betaShift geomMinusTwo
  rw [normalized_alpha,lower_alpha]
  simp only [dominantPolynomial,lowerPolynomial,rationalPolynomial,betaFPolynomial,betaHPolynomial,
    Polynomial.eval₂_add,Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_pow,
    Polynomial.eval₂_neg,Polynomial.eval₂_X,Polynomial.eval₂_one,Polynomial.eval₂_ofNat,
    map_add,map_sub,map_mul,map_pow,map_neg,map_one,map_ofNat,laurentT,
    laurent_geomTwo,laurent_baseA_inverse,hgeom1,hgeom2,laurentEmbed_C]
  rw [arraySeries_initial,laurent_alpha]
  exact branch_algebra laurentT (branchF alphaPull) (branchH alphaPull)
    (branchF betaPull) (branchH betaPull) laurentT_ne_zero h1 h2 h3 hA
end
end A264946Proof

namespace A264946Proof
open PowerSeries Filter
open scoped Topology
noncomputable section
set_option maxRecDepth 5000 in
lemma CoeffLimit.of_C_mul {p : PowerSeries ℝ} {a c : ℝ} (hc : c≠0) (hp : CoeffLimit (C c*p) a) : CoeffLimit p (a/c) := by
  have h := hp.div_const c
  apply h.congr
  intro n
  simp only [coeff_C_mul]
  field_simp

set_option maxRecDepth 5000 in
lemma arraySeries_limit : CoeffLimit arraySeries (81*(Real.sqrt 3/(2*Real.pi))) := by
  have h := (dominantShift_limit.add rationalShift_bound.limit_zero).add betaShift_bound.limit_zero
  rw [←arraySeries_decomposition] at h
  simp only [add_zero] at h
  have hc : CoeffLimit (C 15*(X*(X*(X*arraySeries)))) (1215/512*(Real.sqrt 3/(2*Real.pi))) := by
    convert h using 1 <;> ring
  have hh := (hc.of_C_mul (by norm_num : (15:ℝ)≠0)).of_X_mul.of_X_mul.of_X_mul
  convert hh using 1 <;> ring

set_option maxRecDepth 5000 in
lemma counting_limit : Tendsto (fun n : ℕ => (n:ℝ)*OMA.S_oeis_a264946.a n/8^n) atTop
    (𝓝 ((3:ℝ)^(7/2:ℝ)/(32*Real.pi))) := by
  have hp : (3:ℝ)^(7/2:ℝ)=27*Real.sqrt 3 := by
    rw [show (7/2:ℝ)=3+(1/2) by norm_num,Real.rpow_add (by norm_num),←Real.sqrt_eq_rpow]
    norm_num
  have h := arraySeries_limit.div_const 48
  have he : 81*(Real.sqrt 3/(2*Real.pi))/48=(3:ℝ)^(7/2:ℝ)/(32*Real.pi) := by rw [hp]; ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [arraySeries_coeff n hn]
  ring

set_option maxRecDepth 5000 in
lemma counting_asymptotic : Asymptotics.IsEquivalent atTop (fun n : ℕ => (OMA.S_oeis_a264946.a n:ℝ))
      (fun n : ℕ => (3:ℝ)^(7/2:ℝ)*(2:ℝ)^(3*(n:ℝ)-5)/(Real.pi*n)) := by
  let K := (3:ℝ)^(7/2:ℝ)/(32*Real.pi)
  have hK : K≠0 := by dsimp [K]; positivity
  have h := counting_limit.div_const K
  change Tendsto _ atTop (𝓝 (K/K)) at h
  rw [div_self hK] at h
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have pw : (2:ℝ)^(3*(n:ℝ)-5)=(8:ℝ)^n/32 := by
    rw [Real.rpow_sub (by norm_num),Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
    norm_num
  change ((n:ℝ)*OMA.S_oeis_a264946.a n/8^n)/K=(OMA.S_oeis_a264946.a n:ℝ)/_
  dsimp only
  rw [pw]
  dsimp [K]
  have hp : (3:ℝ)^(7/2:ℝ)≠0 := by positivity
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp [hp,hn',Real.pi_ne_zero] <;> ring
end
end A264946Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a264946.main := by
  exact ⟨A264946Proof.counting_recurrence, A264946Proof.counting_asymptotic⟩
