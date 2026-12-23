import Mathlib
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Finset

namespace Ico
variable {α : Type*} [DecidableEq α]

/-- ordered adjacent pairs -/
def adjS (A : α → α → Prop) [DecidableRel A] (X : Finset α) : ℕ :=
  ∑ x ∈ X, #{y ∈ X | A x y}

def codeg (A : α → α → Prop) [DecidableRel A] (X : Finset α) (x y : α) : ℕ :=
  #{z ∈ X | A x z ∧ A y z}

lemma mul_pred_le {n m : ℕ} (h : n ≤ m) : n * (n-1) ≤ m * (m-1) :=
  Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)

variable (A : α → α → Prop) [DecidableRel A] (X : Finset α)

lemma sum_sq (hs : ∀ x y, A x y → A y x) :
    ∑ x ∈ X, (#{y ∈ X | A x y})^2 = ∑ x ∈ X, ∑ y ∈ X, codeg A X x y := by
  have h1 : ∀ x ∈ X, (#{y ∈ X | A x y})^2 = ∑ u ∈ X, ∑ v ∈ X, if A u x ∧ A v x then 1 else 0 := by
    intro x _
    rw [card_filter, sq, sum_mul_sum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    have hu : A x u ↔ A u x := ⟨hs _ _, hs _ _⟩
    have hv : A x v ↔ A v x := ⟨hs _ _, hs _ _⟩
    by_cases a : A u x <;> by_cases b : A v x <;> simp [hu, hv, a, b]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [codeg, card_filter]

lemma nbr_sum (hs : ∀ x y, A x y → A y x) (x : α) :
    ∑ y ∈ X, codeg A X x y = ∑ w ∈ X with A x w, #{y ∈ X | A w y} := by
  simp only [codeg, card_filter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : A x w
  · simp only [h, true_and, if_true]
    refine sum_congr rfl fun v _ => ?_
    have : A v w ↔ A w v := ⟨hs _ _, hs _ _⟩
    simp [this]
  · simp [h]

/-- ordered triangles -/
def tri : ℕ := ∑ x ∈ X, ∑ y ∈ X, if A x y then codeg A X x y else 0

def triSet : Finset (α × α × α) :=
  (X ×ˢ X ×ˢ X).filter fun t => A t.1 t.2.1 ∧ A t.1 t.2.2 ∧ A t.2.1 t.2.2

lemma tri_eq : tri A X = #(triSet A X) := by
  unfold tri triSet codeg
  rw [card_filter, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : A x y
  · simp only [h, true_and, if_true]
    rw [card_filter]
  · simp [h]

lemma two_dvd_card {β : Type*} [DecidableEq β] (S : Finset β) (g : β → β)
    (hg : ∀ a ∈ S, g a ∈ S) (hne : ∀ a ∈ S, g a ≠ a) (hi : ∀ a ∈ S, g (g a) = a) : 2 ∣ #S := by
  have : ∑ a ∈ S, (1 : ZMod 2) = 0 :=
    sum_involution (fun a _ => g a) (fun _ _ => by decide) (fun a ha _ => hne a ha)
      (fun a ha => hg a ha) (fun a ha => hi a ha)
  rw [sum_const, nsmul_eq_mul, mul_one] at this
  exact (ZMod.natCast_eq_zero_iff _ _).1 this

lemma three_dvd_card {β : Type*} [DecidableEq β] (S : Finset β) (g : β → β)
    (hg : ∀ a ∈ S, g a ∈ S) (hne : ∀ a ∈ S, g a ≠ a) (hi : ∀ a ∈ S, g (g (g a)) = a) :
    3 ∣ #S := by
  classical
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let f : Function.End S := fun a => ⟨g a.1, hg _ a.2⟩
  have hf : f ^ 3 ^ 1 = 1 := by
    funext a
    apply Subtype.ext
    exact hi a.1 a.2
  have h := Equiv.Perm.card_fixedPoints_modEq (p := 3) (n := 1) hf
  have h0 : Fintype.card (Function.fixedPoints f) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun a => hne a.1.1 a.1.2 (congrArg Subtype.val a.2)⟩
  rw [h0, Fintype.card_coe] at h
  exact (Nat.modEq_zero_iff_dvd).1 h

lemma six_dvd_tri (hs : ∀ x y, A x y → A y x) (hi : ∀ x, ¬ A x x) : 6 ∣ tri A X := by
  rw [tri_eq]
  have h2 : 2 ∣ #(triSet A X) := by
    refine two_dvd_card _ (fun t => (t.2.1, t.1, t.2.2)) ?_ ?_ ?_
    · rintro ⟨a, b, c⟩ h
      simp only [triSet, mem_filter, mem_product] at h ⊢
      exact ⟨⟨h.1.2.1, h.1.1, h.1.2.2⟩, hs _ _ h.2.1, h.2.2.2, h.2.2.1⟩
    · rintro ⟨a, b, c⟩ h e
      simp only [triSet, mem_filter, Prod.mk.injEq] at h e
      exact hi a (by have := h.2.1; rwa [e.1] at this)
    · intro a _; rfl
  have h3 : 3 ∣ #(triSet A X) := by
    refine three_dvd_card _ (fun t => (t.2.1, t.2.2, t.1)) ?_ ?_ ?_
    · rintro ⟨a, b, c⟩ h
      simp only [triSet, mem_filter, mem_product] at h ⊢
      exact ⟨⟨h.1.2.1, h.1.2.2, h.1.1⟩, h.2.2.2, hs _ _ h.2.1, hs _ _ h.2.2.1⟩
    · rintro ⟨a, b, c⟩ h e
      simp only [triSet, mem_filter, Prod.mk.injEq] at h e
      exact hi a (by have := h.2.1; rwa [e.1] at this)
    · intro a _; rfl
  omega

lemma even_adjS (hs : ∀ x y, A x y → A y x) (hi : ∀ x, ¬ A x x) : 2 ∣ adjS A X := by
  have : adjS A X = #((X ×ˢ X).filter fun t => A t.1 t.2) := by
    rw [adjS, card_filter, sum_product]
    exact sum_congr rfl fun x _ => by rw [card_filter]
  rw [this]
  refine two_dvd_card _ (fun t => (t.2, t.1)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [mem_filter, mem_product] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, hs _ _ h.2⟩
  · rintro ⟨a, b⟩ h e
    simp only [mem_filter, Prod.mk.injEq] at h e
    exact hi a (by have := h.2; rwa [e.1] at this)
  · intro a _; rfl

lemma codeg_self (x : α) : codeg A X x x = #{y ∈ X | A x y} := by simp [codeg]

/-- total codegree with deficiency `def` on adjacent pairs -/
lemma sq_bound (hs : ∀ x y, A x y → A y x) (hi : ∀ x, ¬ A x x) (c : ℕ)
    (hc : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → codeg A X x y ≤ c) :
    (∑ x ∈ X, (#{y ∈ X | A x y})^2) + c * adjS A X
      ≤ adjS A X + c * (#X * (#X - 1)) + tri A X ∧ tri A X ≤ c * adjS A X := by
  have hterm : ∀ x ∈ X, ∀ y ∈ X, codeg A X x y + (if A x y then c else 0) ≤
      (if x = y then #{z ∈ X | A x z} else 0) + (if x = y then 0 else c)
        + (if A x y then codeg A X x y else 0) := by
    intro x hx y hy
    by_cases h : x = y
    · subst h; simp [hi, codeg_self]
    · have := hc x hx y hy h
      by_cases a : A x y <;> simp [h, a] <;> omega
  have h1 := sum_le_sum fun x hx => sum_le_sum fun y hy => hterm x hx y hy
  simp only [sum_add_distrib] at h1
  have e1 : ∑ x ∈ X, ∑ y ∈ X, (if A x y then c else 0) = c * adjS A X := by
    rw [adjS, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  have e2 : ∑ x ∈ X, ∑ y ∈ X, (if x = y then #{z ∈ X | A x z} else 0) = adjS A X := by
    rw [adjS]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_ite_eq]; simp [hx]
  have e3 : ∑ x ∈ X, ∑ y ∈ X, (if x = y then 0 else c) = c * (#X * (#X - 1)) := by
    have : ∀ x ∈ X, ∑ y ∈ X, (if x = y then 0 else c) = (#X - 1) * c := by
      intro x hx
      rw [← sum_erase_add _ _ hx]
      rw [sum_congr rfl (g := fun _ => c)]
      · simp [card_erase_of_mem hx]
      · intro y hy
        rw [if_neg (ne_of_mem_erase hy).symm]
    rw [sum_congr rfl this, sum_const, smul_eq_mul]; ring
  refine ⟨?_, ?_⟩
  · rw [sum_sq A X hs]
    rw [e1, e2, e3] at h1
    exact h1
  · rw [← e1, tri]
    refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
    by_cases a : A x y
    · have hne : x ≠ y := by rintro rfl; exact hi _ a
      simpa [a] using hc x hx y hy hne
    · simp [a]

/-- tangent line `(d-m)(d-m-1) ≥ 0`, summed -/
lemma tangent (m : ℕ) :
    (2*m+1) * adjS A X ≤ (∑ x ∈ X, (#{y ∈ X | A x y})^2) + m*(m+1) * #X := by
  rw [adjS, mul_sum, mul_comm (m*(m+1)), ← smul_eq_mul (#X), ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  generalize #{y ∈ X | A x y} = d
  rcases le_or_gt d m with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith [Nat.zero_le (t*t)]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
    nlinarith [Nat.zero_le (t*t)]

/-! ### oblique caps -/
section oblique
variable (hs : ∀ x y, A x y → A y x) (hi : ∀ x, ¬ A x x)
  (hc : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → codeg A X x y ≤ 2)
include hs hi hc

lemma obl_le_ten (h : #X ≤ 10) : adjS A X ≤ 50 := by
  obtain ⟨h1, h2⟩ := sq_bound A X hs hi 2 hc
  have h3 := tangent A X 5
  have : #X * (#X - 1) ≤ 90 := (mul_pred_le h).trans (by norm_num)
  omega

lemma obl_eleven (h : #X = 11) : adjS A X ≤ 54 := by
  obtain ⟨h1, h2⟩ := sq_bound A X hs hi 2 hc
  have h3 := tangent A X 5
  have h4 := even_adjS A X hs hi
  rw [h] at h1 h3
  omega

lemma obl_twelve (h : #X = 12) : adjS A X ≤ 60 := by
  obtain ⟨h1, h2⟩ := sq_bound A X hs hi 2 hc
  have h3 := tangent A X 5
  have h4 := even_adjS A X hs hi
  have h5 := six_dvd_tri A X hs hi
  rw [h] at h1 h3
  by_contra hcon
  have h62 : adjS A X = 62 := by omega
  have hsq : ∑ x ∈ X, (#{y ∈ X | A x y})^2 = 322 := by omega
  -- all degrees are 5 or 6
  have hdeg : ∀ x ∈ X, #{y ∈ X | A x y} = 5 ∨ #{y ∈ X | A x y} = 6 := by
    have hz : ∑ x ∈ X, (((#{y ∈ X | A x y} : ℕ) : ℤ) - 5) * ((#{y ∈ X | A x y} : ℕ) - 6) = 0 := by
      have a1 : ∑ x ∈ X, ((#{y ∈ X | A x y} : ℕ) : ℤ)^2 = 322 := by exact_mod_cast hsq
      have a2 : ∑ x ∈ X, ((#{y ∈ X | A x y} : ℕ) : ℤ) = 62 := by
        rw [adjS] at h62; exact_mod_cast h62
      have : ∀ x ∈ X, (((#{y ∈ X | A x y} : ℕ) : ℤ) - 5) * ((#{y ∈ X | A x y} : ℕ) - 6)
          = ((#{y ∈ X | A x y} : ℕ) : ℤ)^2 - 11 * (#{y ∈ X | A x y} : ℕ) + 30 := by
        intro x _; ring
      rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, a1, a2]
      simp [h]
    have hnn : ∀ x ∈ X, 0 ≤ (((#{y ∈ X | A x y} : ℕ) : ℤ) - 5) * ((#{y ∈ X | A x y} : ℕ) - 6) := by
      intro x _
      generalize ((#{y ∈ X | A x y} : ℕ) : ℤ) = d
      rcases le_or_gt d 5 with h | h
      · nlinarith
      · nlinarith
    intro x hx
    have := (sum_eq_zero_iff_of_nonneg hnn).1 hz x hx
    rcases mul_eq_zero.1 this with h | h
    · left; omega
    · right; omega
  have hex : ∃ x ∈ X, #{y ∈ X | A x y} = 6 := by
    by_contra hno
    push Not at hno
    have : adjS A X = ∑ x ∈ X, 5 :=
      sum_congr rfl fun x hx => (hdeg x hx).resolve_right (hno x hx)
    rw [sum_const, h] at this
    simp at this; omega
  obtain ⟨x, hx, hx6⟩ := hex
  have hup : ∑ y ∈ X, codeg A X x y ≤ 28 := by
    rw [← add_sum_erase _ _ hx, codeg_self, hx6]
    have : ∑ y ∈ X.erase x, codeg A X x y ≤ ∑ y ∈ X.erase x, 2 :=
      sum_le_sum fun y hy => hc x hx y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm
    rw [sum_const, card_erase_of_mem hx, h] at this
    simp at this; omega
  rw [nbr_sum A X hs] at hup
  have hlo : ∑ w ∈ X with A x w, 5 ≤ ∑ w ∈ X with A x w, #{y ∈ X | A w y} :=
    sum_le_sum fun w hw => by
      rcases hdeg w (mem_filter.1 hw).1 with h | h <;> omega
  rw [sum_const, hx6] at hlo
  simp at hlo; omega
end oblique

/-! ### graphs with codegree at most one -/
section lines
variable (hs : ∀ x y, A x y → A y x) (hi : ∀ x, ¬ A x x)
  (hc : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → codeg A X x y ≤ 1)
include hs hi hc

lemma lin_four (h : #X ≤ 4) : adjS A X ≤ 8 := by
  obtain ⟨h1, h2⟩ := sq_bound A X hs hi 1 hc
  have h3 := tangent A X 2
  have h4 := even_adjS A X hs hi
  have : #X * (#X - 1) ≤ 12 := (mul_pred_le h).trans (by norm_num)
  omega

lemma lin_five (h : #X ≤ 5) : adjS A X ≤ 12 := by
  obtain ⟨h1, h2⟩ := sq_bound A X hs hi 1 hc
  have h3 := tangent A X 2
  have h4 := even_adjS A X hs hi
  have : #X * (#X - 1) ≤ 20 := (mul_pred_le h).trans (by norm_num)
  omega

lemma lin_six (h : #X ≤ 6) : adjS A X ≤ 14 := by
  obtain ⟨h1, h2⟩ := sq_bound A X hs hi 1 hc
  have h3 := tangent A X 2
  have h4 := even_adjS A X hs hi
  have h5 := six_dvd_tri A X hs hi
  have : #X * (#X - 1) ≤ 30 := (mul_pred_le h).trans (by norm_num)
  omega
end lines
end Ico
