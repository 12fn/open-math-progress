import Mathlib

/-! The definitions below are those of the A261993 statement.
The upper bound, the equivalence to the exponent-one classification,
and the implication to the exact segment conjecture need no assumptions
about the distribution of primes. -/

namespace OMA.S_oeis_a261993

/-- The `i`-th prime, 1-indexed: `prime 1 = 2`. -/
noncomputable def prime (i : ℕ) : ℕ := Nat.nth Nat.Prime (i - 1)

/-- A261993(n): the number of distinct values of `Int.fract (∑_{i=j..k} 1/(prime i - 1))` over
`1 ≤ j ≤ k ≤ n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.1 ≤ p.2)).image (fun p =>
    Int.fract (∑ i ∈ Finset.Icc p.1 p.2, (1 : ℚ) / ((prime i : ℚ) - 1)))).card

end OMA.S_oeis_a261993

namespace A261993
open Finset OMA.S_oeis_a261993
noncomputable section

abbrev Pair := ℕ × ℕ
def term (i : ℕ) : ℚ := 1 / ((prime i : ℚ) - 1)
def S (p : Pair) := ∑ i ∈ Icc p.1 p.2, term i
def F (p : Pair) := Int.fract (S p)
def dom (m n : ℕ) := ((Icc m n) ×ˢ (Icc m n)).filter fun p => p.1 ≤ p.2
def exc : Finset Pair := {(5,5), (18,18), (6,18)}
def reps (n : ℕ) := insert (1,1) (dom 2 n \ exc)

lemma mem_dom {m n j k : ℕ} : (j,k) ∈ dom m n ↔ m ≤ j ∧ j ≤ k ∧ k ≤ n := by
  simp only [dom, mem_filter, mem_product, mem_Icc]
  omega

lemma ico (j k : ℕ) : Icc j k = Ico j (k + 1) := by
  ext i
  simp only [mem_Icc, mem_Ico]
  omega

lemma card_dom (n : ℕ) (h : 18 < n) : (dom 2 n).card = n * (n-1) / 2 := by
  rw [dom, card_filter, sum_product_right]
  calc
    _ = ∑ k ∈ Icc 2 n, (k - 1) := by
      refine sum_congr rfl ?_
      intro k hk
      simp only [mem_Icc] at hk
      change (∑ j ∈ Icc 2 n, if j ≤ k then 1 else 0) = _
      rw [← card_filter]
      have e : (Icc 2 n).filter (fun j => j ≤ k) = Icc 2 k := by
        ext j
        simp only [mem_filter, mem_Icc]
        omega
      rw [e, Nat.card_Icc]
      omega
    _ = ∑ k ∈ Icc 1 n, (k - 1) := by
      have e : Icc 1 n = insert 1 (Icc 2 n) := by
        ext j
        simp only [mem_insert, mem_Icc]
        omega
      rw [e, sum_insert (by simp)]
      simp
    _ = _ := by
      rw [ico, sum_Ico_eq_sum_range]
      simpa [Nat.add_comm 1] using sum_range_id n

lemma card_reps (n : ℕ) (h : 18 < n) : (reps n).card = n * (n-1) / 2 - 2 := by
  have sub : exc ⊆ dom 2 n := by
    intro p hp
    simp only [exc, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> rw [mem_dom] <;> omega
  have out : (1,1) ∉ dom 2 n \ exc := by simp [mem_dom]
  have he : exc.card = 3 := by decide
  have hc := card_le_card sub
  rw [reps, card_insert_of_notMem out, card_sdiff_of_subset sub, he, card_dom n h]
  rw [he, card_dom n h] at hc
  omega

lemma term1 : term 1 = 1 := by
  norm_num [term, prime, Nat.nth_prime_zero_eq_two]

lemma term18 : term 18 = 1/60 := by
  have e : Nat.nth Nat.Prime 17 = 61 := by
    have hc : Nat.count Nat.Prime 61 = 17 := by decide
    rw [← hc]
    exact Nat.nth_count (by decide)
  norm_num [term, prime, e]

lemma sum25 : S (2,5) = 61/60 := by
  have e : Icc 2 5 = ({2,3,4,5} : Finset ℕ) := by decide
  norm_num [S, e, term, prime, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
    Nat.nth_prime_four_eq_eleven]

lemma sum55 : S (5,5) = S (2,6) - 1 := by
  have p6 : Nat.nth Nat.Prime 5 = 13 := by
    have hc : Nat.count Nat.Prime 13 = 5 := by decide
    rw [← hc]
    exact Nat.nth_count (by decide)
  have t : term 6 = 1/12 := by norm_num [term, prime, p6]
  have e : S (2,6) = S (2,5) + term 6 := by
    simp only [S, ico]
    exact sum_Ico_succ_top (by decide) term
  rw [e, sum25, t]
  norm_num [S, term, prime, Nat.nth_prime_four_eq_eleven]

lemma sum1818 : S (18,18) = S (2,5) - 1 := by
  rw [sum25]
  norm_num [S, term18]

lemma sum618 : S (6,18) = S (2,17) - 1 := by
  have u : S (2,5) + S (6,17) = S (2,17) := by
    simp only [S, ico]
    exact sum_Ico_consecutive term (by decide) (by decide)
  have v : S (6,18) = S (6,17) + term 18 := by
    simp only [S, ico]
    exact sum_Ico_succ_top (by decide) term
  rw [v, ← u, term18, sum25]
  ring

lemma sum1k (k : ℕ) (hk : 2 ≤ k) : S (1,k) = S (2,k) + 1 := by
  simp only [S, ico]
  rw [sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1), term1, add_comm]

/-- Recover the original interval from a representative and its integer shift. -/
def recover (r : Pair) (b : ℤ) : Pair :=
  if b = 0 then r
  else if b = 1 then (1,r.2)
  else if r.2 = 6 then (5,5)
  else if r.2 = 5 then (18,18)
  else (6,18)

lemma two_mem {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) : (2,k) ∈ reps n := by
  simp [reps, mem_dom, exc, hk, hkn]

lemma represent {n : ℕ} (hn : 18 < n) {p : Pair} (hp : p ∈ dom 1 n) :
    ∃ r ∈ reps n, ∃ b : ℤ, S p = S r + b ∧ recover r b = p := by
  by_cases he : p ∈ exc
  · simp only [exc, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · refine ⟨(2,6), two_mem (by decide) (by omega), -1, ?_, by decide⟩
      simpa [sub_eq_add_neg] using sum55
    · refine ⟨(2,5), two_mem (by decide) (by omega), -1, ?_, by decide⟩
      simpa [sub_eq_add_neg] using sum1818
    · refine ⟨(2,17), two_mem (by decide) (by omega), -1, ?_, by decide⟩
      simpa [sub_eq_add_neg] using sum618
  obtain ⟨j,k⟩ := p
  rw [mem_dom] at hp
  by_cases h : j = 1 ∧ 2 ≤ k
  · obtain ⟨rfl,hk⟩ := h
    refine ⟨(2,k), two_mem hk hp.2.2, 1, ?_, rfl⟩
    simpa using sum1k k hk
  refine ⟨(j,k), ?_, 0, by simp, rfl⟩
  rw [reps, mem_insert, mem_sdiff, mem_dom, Prod.mk.injEq]
  by_cases hj : j = 1
  · exact Or.inl ⟨hj, by omega⟩
  exact Or.inr ⟨⟨by omega, hp.2⟩, he⟩

lemma image_eq {n : ℕ} (hn : 18 < n) :
    (dom 1 n).image F = (reps n).image F := by
  apply le_antisymm
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨r, hr, b, hb, _⟩ := represent hn hp
    refine mem_image.mpr ⟨r, hr, ?_⟩
    rw [F, F, hb, Int.fract_add_intCast]
  · apply image_mono
    rintro ⟨j,k⟩ hp
    rw [reps, mem_insert, Prod.mk.injEq, mem_sdiff, mem_dom] at hp
    rw [mem_dom]
    omega

lemma count_eq {n : ℕ} (hn : 18 < n) : a n = ((reps n).image F).card := by
  change ((dom 1 n).image F).card = _
  rw [image_eq hn]

theorem upper_bound {n : ℕ} (hn : 18 < n) : a n ≤ n * (n - 1) / 2 - 2 := by
  rw [count_eq hn, ← card_reps n hn]
  exact card_image_le

theorem count_iff {n : ℕ} (hn : 18 < n) :
    a n = n * (n - 1) / 2 - 2 ↔ Set.InjOn F ↑(reps n) := by
  rw [count_eq hn, ← card_reps n hn, card_image_iff]

lemma segments_injective {n : ℕ} (hn : 18 < n)
    (h : a n = n * (n - 1) / 2 - 2) : Set.InjOn S ↑(dom 1 n) := by
  intro p hp q hq e
  obtain ⟨r, hr, b, hb, hbp⟩ := represent hn hp
  obtain ⟨s, hs, c, hc, hcq⟩ := represent hn hq
  have hrs : r = s := by
    apply (count_iff hn).mp h hr hs
    have ef := congrArg (Int.fract : ℚ → ℚ) e
    rw [hb, hc, Int.fract_add_intCast, Int.fract_add_intCast] at ef
    exact ef
  subst s
  rw [hb, hc] at e
  have ebc : b = c := by exact_mod_cast add_left_cancel e
  subst c
  exact hbp.symm.trans hcq

/-- The count implies the first assertion of Sun's Conjecture 4.2(i) for exponent 1,
the exact segment question at https://mathoverflow.net/q/316456. -/
theorem sun_segments_of_count
    (h : ∀ n : ℕ, 18 < n → a n = n * (n - 1) / 2 - 2)
    {j k s t : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hs : 1 ≤ s) (hst : s ≤ t)
    (e : (∑ i ∈ Icc j k, (1 : ℚ) / ((prime i : ℚ) - 1)) =
         (∑ i ∈ Icc s t, (1 : ℚ) / ((prime i : ℚ) - 1))) :
    j = s ∧ k = t := by
  let n := max 19 (max k t)
  have hn : 18 < n := by unfold n; omega
  have hp : (j,k) ∈ dom 1 n := mem_dom.mpr ⟨hj, hjk, by unfold n; omega⟩
  have hq : (s,t) ∈ dom 1 n := mem_dom.mpr ⟨hs, hst, by unfold n; omega⟩
  exact Prod.mk.inj (segments_injective hn (h n hn) hp hq e)

def Normal (p : Pair) : Prop :=
  0 < min 2 p.2 ∧ min 2 p.2 ≤ p.1 ∧ p.1 ≤ p.2

def Listed (p q : Pair) : Prop :=
  (p = (2,6) ∧ q = (5,5)) ∨ (p = (2,5) ∧ q = (18,18)) ∨
  (p = (2,17) ∧ q = (6,18))

def Classification : Prop :=
  ∀ p q : Pair, Normal p → Normal q → p.1 ≤ q.1 → p ≠ q → F p = F q →
    S p = 1 + S q ∧ Listed p q

lemma listed_sum {p q : Pair} (e : Listed p q) : S p = 1 + S q := by
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [sum55]; ring
  · rw [sum1818]; ring
  · rw [sum618]; ring

lemma normal_rep {n : ℕ} (hn : 18 < n) {p : Pair} (hp : Normal p) (hk : p.2 ≤ n) :
    ∃ r ∈ reps n, F r = F p ∧ (r = p ∨ Listed r p) := by
  suffices ∃ r ∈ reps n, r = p ∨ Listed r p by
    obtain ⟨r, hr, h⟩ := this
    refine ⟨r, hr, ?_, h⟩
    rcases h with rfl | h
    · rfl
    rw [F, F, listed_sum h, add_comm]
    simp
  by_cases he : p ∈ exc
  · simp only [exc, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨(2,6), two_mem (by decide) (by omega), Or.inr (.inl ⟨rfl,rfl⟩)⟩
    · exact ⟨(2,5), two_mem (by decide) (by omega), Or.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
    · exact ⟨(2,17), two_mem (by decide) (by omega), Or.inr (.inr (.inr ⟨rfl,rfl⟩))⟩
  refine ⟨p, ?_, Or.inl rfl⟩
  obtain ⟨j,k⟩ := p
  simp only [Normal] at hp
  change k ≤ n at hk
  rw [reps, mem_insert, Prod.mk.injEq, mem_sdiff, mem_dom]
  by_cases hj : 2 ≤ j
  · exact Or.inr ⟨⟨hj, hp.2.2, hk⟩, he⟩
  exact Or.inl ⟨by omega, by omega⟩

lemma same_rep {p q r : Pair} (hp : r = p ∨ Listed r p)
    (hq : r = q ∨ Listed r q) (hle : p.1 ≤ q.1) (hne : p ≠ q) : Listed p q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  obtain ⟨u,v⟩ := r
  simp only [Listed, Prod.mk.injEq, ne_eq] at *
  omega

theorem classification_of_count (h : ∀ n : ℕ, 18 < n → a n = n * (n - 1) / 2 - 2) :
    Classification := by
  intro p q hp hq hle hne eq
  let n := max 19 (max p.2 q.2)
  have hn : 18 < n := by unfold n; omega
  obtain ⟨r,hr,fr,pr⟩ := normal_rep hn hp (by unfold n; omega)
  obtain ⟨s,hs,fs,qs⟩ := normal_rep hn hq (by unfold n; omega)
  have hrs := (count_iff hn).mp (h n hn) hr hs (fr.trans (eq.trans fs.symm))
  subst s
  have hl := same_rep pr qs hle hne
  exact ⟨listed_sum hl, hl⟩

lemma rep_normal {n : ℕ} {p : Pair} (hp : p ∈ reps n) : Normal p ∧ p ∉ exc := by
  rw [reps, mem_insert, mem_sdiff] at hp
  rcases hp with rfl | ⟨h,e⟩
  · exact ⟨by simp [Normal], by decide⟩
  refine ⟨?_, e⟩
  obtain ⟨j,k⟩ := p
  rw [mem_dom] at h
  simp only [Normal]
  omega

theorem count_iff_classification :
    (∀ n : ℕ, 18 < n → a n = n * (n - 1) / 2 - 2) ↔ Classification := by
  refine ⟨classification_of_count, ?_⟩
  intro h n hn
  apply (count_iff hn).mpr
  have ordered : ∀ p q : Pair, p ∈ reps n → q ∈ reps n → p.1 ≤ q.1 → F p = F q → p = q := by
    intro p q hp hq hle e
    by_contra hne
    have hl := (h p q (rep_normal hp).1 (rep_normal hq).1 hle hne e).2
    apply (rep_normal hq).2
    rcases hl with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  intro p hp q hq e
  rcases le_total p.1 q.1 with u | u
  · exact ordered p q hp hq u e
  · exact (ordered q p hq hp u e.symm).symm

end
end A261993


#print axioms A261993.mem_dom
#print axioms A261993.ico
#print axioms A261993.card_dom
#print axioms A261993.card_reps
#print axioms A261993.term1
#print axioms A261993.term18
#print axioms A261993.sum25
#print axioms A261993.sum55
#print axioms A261993.sum1818
#print axioms A261993.sum618
#print axioms A261993.sum1k
#print axioms A261993.two_mem
#print axioms A261993.represent
#print axioms A261993.image_eq
#print axioms A261993.count_eq
#print axioms A261993.upper_bound
#print axioms A261993.count_iff
#print axioms A261993.segments_injective
#print axioms A261993.sun_segments_of_count
#print axioms A261993.listed_sum
#print axioms A261993.normal_rep
#print axioms A261993.same_rep
#print axioms A261993.classification_of_count
#print axioms A261993.rep_normal
#print axioms A261993.count_iff_classification
