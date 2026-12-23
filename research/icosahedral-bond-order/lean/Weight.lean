import Comb
set_option linter.unusedSectionVars false
open Finset

namespace Ico
variable {α : Type*} [DecidableEq α]
variable (A : α → α → Prop) [DecidableRel A] (Y : Finset α)

/-- weighted number of ordered adjacent pairs -/
def wsum (w : α → ℕ) : ℕ := ∑ x ∈ Y, ∑ y ∈ Y, if A x y then w x * w y else 0

def ones (w : α → ℕ) : Finset α := {x ∈ Y | w x = 1}

def shift (w : α → ℕ) (s t : α) : α → ℕ := fun x => if x = s then 2 else if x = t then 0 else w x

lemma shift_sum (w : α → ℕ) {s t : α} (hsY : s ∈ Y) (htY : t ∈ Y) (hst : s ≠ t)
    (h1 : w s = 1) (h2 : w t = 1) : ∑ x ∈ Y, shift w s t x = ∑ x ∈ Y, w x := by
  have ht' : t ∈ Y.erase s := mem_erase.2 ⟨hst.symm, htY⟩
  rw [← add_sum_erase _ _ hsY, ← add_sum_erase _ _ ht', ← add_sum_erase _ w hsY,
    ← add_sum_erase _ w ht']
  have : ∑ x ∈ (Y.erase s).erase t, shift w s t x = ∑ x ∈ (Y.erase s).erase t, w x := by
    refine sum_congr rfl fun x hx => ?_
    simp only [mem_erase] at hx
    simp [shift, hx.1, hx.2.1]
  rw [this]; simp [shift, h1, h2, hst.symm]; omega

lemma shift_ones (w : α → ℕ) {s t : α} (hsY : s ∈ Y) (htY : t ∈ Y) (hst : s ≠ t)
    (h1 : w s = 1) (h2 : w t = 1) : #(ones Y (shift w s t)) + 2 = #(ones Y w) := by
  have hs1 : s ∈ ones Y w := by simp [ones, hsY, h1]
  have ht1 : t ∈ (ones Y w).erase s := by simp [ones, htY, h2, hst.symm]
  have : ones Y (shift w s t) = ((ones Y w).erase s).erase t := by
    ext x
    rw [mem_erase, mem_erase, ones, ones, mem_filter, mem_filter, shift]
    by_cases a : x = s <;> by_cases b : x = t <;> simp [a, b, hst.symm]
  rw [this, ← card_erase_add_one hs1, ← card_erase_add_one ht1]

lemma shift_wsum (hs : ∀ x y, A x y → A y x) (hi : ∀ x, ¬ A x x) (w : α → ℕ) {s t : α}
    (hsY : s ∈ Y) (htY : t ∈ Y) (hst : s ≠ t) (h1 : w s = 1) (h2 : w t = 1)
    (hD : (∑ y ∈ Y, if A t y then w y else 0) ≤ ∑ y ∈ Y, if A s y then w y else 0) :
    wsum A Y w ≤ wsum A Y (shift w s t) + if A s t then 2 else 0 := by
  let a : α → α → ℤ := fun x y => if A x y then 1 else 0
  have asymm : ∀ x y, a x y = a y x := fun x y => by
    have : A x y ↔ A y x := ⟨hs _ _, hs _ _⟩
    simp [a, this]
  have cast : ∀ v : α → ℕ, (wsum A Y v : ℤ) = ∑ x ∈ Y, ∑ y ∈ Y, a x y * ((v x : ℤ) * v y) := by
    intro v
    simp only [wsum, a]
    push_cast
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  have castD : ∀ u, ((∑ y ∈ Y, if A u y then w y else 0 : ℕ) : ℤ) = ∑ y ∈ Y, a u y * w y := by
    intro u
    push_cast
    refine sum_congr rfl fun y _ => ?_
    simp only [a]; split_ifs <;> simp
  let e : α → ℤ := fun x => (if x = s then 1 else 0) - (if x = t then 1 else 0)
  have hw' : ∀ x, ((shift w s t x : ℕ) : ℤ) = w x + e x := by
    intro x
    by_cases p : x = s
    · subst p; simp [shift, e, h1, hst]
    · by_cases q : x = t
      · subst q; simp [shift, e, h2, p]
      · simp [shift, e, p, q]
  have lin : ∀ g : α → ℤ, ∑ x ∈ Y, e x * g x = g s - g t := by
    intro g
    simp only [e, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq', hsY, htY,
      if_true]
  have hexp : (wsum A Y (shift w s t) : ℤ) = wsum A Y w
      + ∑ x ∈ Y, e x * ∑ y ∈ Y, a x y * w y + ∑ y ∈ Y, e y * ∑ x ∈ Y, a x y * w x
      + ∑ x ∈ Y, e x * ∑ y ∈ Y, e y * a x y := by
    rw [cast, cast]
    have : ∑ y ∈ Y, e y * ∑ x ∈ Y, a x y * (w x : ℤ) = ∑ x ∈ Y, ∑ y ∈ Y, e y * (a x y * w x) := by
      rw [sum_comm]; exact sum_congr rfl fun y _ => by rw [mul_sum]
    rw [this]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [hw', hw']; ring
  rw [lin, lin, lin, lin, lin] at hexp
  have s1 : ∀ u, ∑ x ∈ Y, a x u * (w x : ℤ) = ∑ x ∈ Y, a u x * (w x : ℤ) := fun u =>
    sum_congr rfl fun x _ => by rw [asymm]
  rw [s1, s1, ← castD, ← castD] at hexp
  have a0 : ∀ u, a u u = 0 := fun u => by simp [a, hi]
  rw [a0, a0, asymm t s] at hexp
  have hast : a s t = if A s t then 1 else 0 := rfl
  by_cases q : A s t
  · simp only [q, if_true] at hast ⊢
    rw [hast] at hexp
    omega
  · simp only [q, if_false] at hast ⊢
    rw [hast] at hexp
    omega

lemma codeg_mono {Z : Finset α} (h : Z ⊆ Y) (x y : α) : codeg A Z x y ≤ codeg A Y x y :=
  card_le_card (filter_subset_filter _ h)

/-- weights 0, 2 and at most one 1 -/
lemma base_eq (hi : ∀ x, ¬ A x x) (w : α → ℕ) (hw : ∀ x ∈ Y, w x ≤ 2) (h1 : #(ones Y w) ≤ 1) :
    wsum A Y w = 2 * adjS A {x ∈ Y | w x = 2} + 2 * adjS A {x ∈ Y | w x ≠ 0} := by
  have key : ∀ p : α → Prop, ∀ _ : DecidablePred p, adjS A {x ∈ Y | p x} =
      ∑ x ∈ Y, ∑ y ∈ Y, if p x ∧ p y ∧ A x y then 1 else 0 := by
    intro p _
    rw [adjS, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : p x
    · simp only [h, if_true, true_and]
      rw [filter_filter, card_filter]
    · simp [h]
  rw [key, key, mul_sum, mul_sum, ← sum_add_distrib, wsum]
  refine sum_congr rfl fun x hx => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  by_cases a : A x y
  · have hne : x ≠ y := by rintro rfl; exact hi _ a
    have hx2 := hw x hx
    have hy2 := hw y hy
    have hno : ¬ (w x = 1 ∧ w y = 1) := by
      rintro ⟨p, q⟩
      exact hne (card_le_one.1 h1 x (by simp [ones, hx, p]) y (by simp [ones, hy, q]))
    simp only [a, if_true, and_true]
    generalize w x = m at *
    generalize w y = n at *
    interval_cases m <;> interval_cases n <;> simp_all
  · simp [a]

lemma count (w : α → ℕ) (hw : ∀ x ∈ Y, w x ≤ 2) :
    2 * #{x ∈ Y | w x = 2} + #(ones Y w) = ∑ x ∈ Y, w x ∧
    #{x ∈ Y | w x ≠ 0} = #{x ∈ Y | w x = 2} + #(ones Y w) := by
  simp only [ones, card_filter, mul_sum, ← sum_add_distrib]
  constructor <;> refine sum_congr rfl fun x hx => ?_ <;> have := hw x hx <;>
    generalize w x = m at * <;> interval_cases m <;> simp

section main
variable (hs : ∀ x y, A x y → A y x) (hi : ∀ x, ¬ A x x)
  (hc : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → codeg A Y x y ≤ 1)
  (hK : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, ∀ d ∈ Y,
    ¬ (A a b ∧ A a c ∧ A a d ∧ A b c ∧ A b d ∧ A c d))
include hs hi hc

lemma base_bound (w : α → ℕ) (hw : ∀ x ∈ Y, w x ≤ 2) (h1 : #(ones Y w) ≤ 1) :
    (∑ x ∈ Y, w x ≤ 10 → wsum A Y w ≤ 48) ∧ (∑ x ∈ Y, w x = 11 → wsum A Y w ≤ 52) ∧
    (∑ x ∈ Y, w x = 12 → wsum A Y w ≤ 56) := by
  rw [base_eq A Y hi w hw h1]
  obtain ⟨c1, c2⟩ := count Y w hw
  have hP : ∀ x ∈ {x ∈ Y | w x = 2}, ∀ y ∈ {x ∈ Y | w x = 2}, x ≠ y →
      codeg A {x ∈ Y | w x = 2} x y ≤ 1 := fun x hx y hy h =>
    (codeg_mono A Y (filter_subset _ _) x y).trans
      (hc x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 h)
  have hQ : ∀ x ∈ {x ∈ Y | w x ≠ 0}, ∀ y ∈ {x ∈ Y | w x ≠ 0}, x ≠ y →
      codeg A {x ∈ Y | w x ≠ 0} x y ≤ 1 := fun x hx y hy h =>
    (codeg_mono A Y (filter_subset _ _) x y).trans
      (hc x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 h)
  have p4 := lin_four A _ hs hi hP
  have p5 := lin_five A _ hs hi hP
  have p6 := lin_six A _ hs hi hP
  have q4 := lin_four A _ hs hi hQ
  have q5 := lin_five A _ hs hi hQ
  have q6 := lin_six A _ hs hi hQ
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases (by omega : #{x ∈ Y | w x = 2} ≤ 4 ∨
      (#{x ∈ Y | w x = 2} = 5 ∧ #(ones Y w) = 0)) with h' | ⟨h', h''⟩
    · have := p4 h'; have := q5 (by omega); omega
    · have := p5 (by omega); have := q5 (by omega); omega
  · have := p5 (by omega); have := q6 (by omega); omega
  · have := p6 (by omega); have := q6 (by omega); omega

include hK in
lemma weight_bound (B k : ℕ)
    (hB : ∀ w : α → ℕ, (∀ x ∈ Y, w x ≤ 2) → #(ones Y w) ≤ 1 → ∑ x ∈ Y, w x = k →
      wsum A Y w ≤ B) :
    ∀ n, ∀ w : α → ℕ, (∀ x ∈ Y, w x ≤ 2) → #(ones Y w) = n → ∑ x ∈ Y, w x = k →
      wsum A Y w ≤ B + 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw hn hk
  rcases le_or_gt n 1 with h1 | h1
  · have := hB w hw (by omega) hk; omega
  -- one step
  have step : ∀ s ∈ Y, ∀ t ∈ Y, s ≠ t → w s = 1 → w t = 1 → ∃ w' : α → ℕ,
      (∀ x ∈ Y, w' x ≤ 2) ∧ #(ones Y w') + 2 = n ∧ ∑ x ∈ Y, w' x = k ∧
      wsum A Y w ≤ wsum A Y w' + if A s t then 2 else 0 := by
    intro s hsY t htY hst hs1 ht1
    have hle : ∀ s t, ∀ x ∈ Y, shift w s t x ≤ 2 := by
      intro s t x hx
      simp only [shift]; split_ifs
      · exact le_rfl
      · omega
      · exact hw x hx
    rcases le_total (∑ y ∈ Y, if A t y then w y else 0) (∑ y ∈ Y, if A s y then w y else 0)
      with hD | hD
    · exact ⟨shift w s t, hle s t, by rw [shift_ones Y w hsY htY hst hs1 ht1, hn],
        by rw [shift_sum Y w hsY htY hst hs1 ht1, hk],
        shift_wsum A Y hs hi w hsY htY hst hs1 ht1 hD⟩
    · refine ⟨shift w t s, hle t s, by rw [shift_ones Y w htY hsY hst.symm ht1 hs1, hn],
        by rw [shift_sum Y w htY hsY hst.symm ht1 hs1, hk], ?_⟩
      have := shift_wsum A Y hs hi w htY hsY hst.symm ht1 hs1 hD
      have e : A t s ↔ A s t := ⟨hs _ _, hs _ _⟩
      simpa only [e] using this
  have hmem : ∀ x ∈ ones Y w, x ∈ Y ∧ w x = 1 := fun x hx => mem_filter.1 hx
  rcases le_or_gt n 3 with h3 | h3
  · obtain ⟨s, hs', t, ht', hst⟩ := one_lt_card.1 (by omega : 1 < #(ones Y w))
    obtain ⟨w', a1, a2, a3, a4⟩ := step s (hmem s hs').1 t (hmem t ht').1 hst
      (hmem s hs').2 (hmem t ht').2
    have := hB w' a1 (by omega) a3
    split_ifs at a4 <;> omega
  · have : ∃ s ∈ ones Y w, ∃ t ∈ ones Y w, s ≠ t ∧ ¬ A s t := by
      by_contra hcon
      push Not at hcon
      obtain ⟨T, hT, hT4⟩ := exists_subset_card_eq (by omega : 4 ≤ #(ones Y w))
      obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := card_eq_four.1 hT4
      have ha := hT (by simp : a ∈ ({a, b, c, d} : Finset α))
      have hb := hT (by simp : b ∈ ({a, b, c, d} : Finset α))
      have hc' := hT (by simp : c ∈ ({a, b, c, d} : Finset α))
      have hd := hT (by simp : d ∈ ({a, b, c, d} : Finset α))
      exact hK a (hmem a ha).1 b (hmem b hb).1 c (hmem c hc').1 d (hmem d hd).1
        ⟨hcon a ha b hb hab, hcon a ha c hc' hac, hcon a ha d hd had, hcon b hb c hc' hbc,
          hcon b hb d hd hbd, hcon c hc' d hd hcd⟩
    obtain ⟨s, hs', t, ht', hst, hA⟩ := this
    obtain ⟨w', a1, a2, a3, a4⟩ := step s (hmem s hs').1 t (hmem t ht').1 hst
      (hmem s hs').2 (hmem t ht').2
    have := ih _ (by omega : #(ones Y w') < n) w' a1 rfl a3
    simp only [hA, if_false] at a4
    omega

include hK in
/-- caps for right angles, as ordered counts -/
theorem right_caps (w : α → ℕ) (hw : ∀ x ∈ Y, w x ≤ 2) :
    (∑ x ∈ Y, w x ≤ 10 → wsum A Y w ≤ 50) ∧ (∑ x ∈ Y, w x = 11 → wsum A Y w ≤ 54) ∧
    (∑ x ∈ Y, w x = 12 → wsum A Y w ≤ 58) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact weight_bound A Y hs hi hc hK 48 _
      (fun w' a b c => (base_bound A Y hs hi hc w' a b).1 (by omega)) _ w hw rfl rfl
  · exact weight_bound A Y hs hi hc hK 52 11
      (fun w' a b c => (base_bound A Y hs hi hc w' a b).2.1 c) _ w hw rfl h
  · exact weight_bound A Y hs hi hc hK 56 12
      (fun w' a b c => (base_bound A Y hs hi hc w' a b).2.2 c) _ w hw rfl h
end main
end Ico
