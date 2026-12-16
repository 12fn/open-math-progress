import Width
namespace A282161.Sum
open Finset Brun

noncomputable def screened (n M z : ℕ) : Finset Mark := by
  classical
  exact (lines n M).filter (fun v => ∀ p ≤ z, Inert p → ¬p ∣ remN n v)

lemma two_lines {n : ℕ} (hn : 8388608 ≤ n) (hh : Hard n) (M : ℕ) :
    2 ≤ (screened n M 1).card := by
  classical
  have hs : 2500 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have have_line {t : ℕ} (ht : t=1 ∨ t=3 ∨ t=7) (hl : clearLine n t) :
      line t ∈ screened n M 1 := by
    apply mem_filter.mpr
    refine ⟨(line_kept hh ?_ ?_ ?_ hl M).1,fun p hp hi => by have := inert_large hi;omega⟩
    · rcases ht with rfl|rfl|rfl <;> decide
    · rcases ht with rfl|rfl|rfl <;> decide
    · rcases ht with rfl|rfl|rfl <;> omega
  have h₁ : clearLine n 1 ∨ (clearLine n 3 ∧ clearLine n 7) := by unfold clearLine;omega
  have h₂ : clearLine n 3 ∨ clearLine n 7 := by unfold clearLine;omega
  apply Finset.one_lt_card.mpr
  rcases h₁ with h|⟨a,b⟩
  · rcases h₂ with h'|h'
    · exact ⟨_,have_line (.inl rfl) h,_,have_line (.inr (.inl rfl)) h',by decide⟩
    · exact ⟨_,have_line (.inl rfl) h,_,have_line (.inr (.inr rfl)) h',by decide⟩
  · exact ⟨_,have_line (.inr (.inl rfl)) a,_,have_line (.inr (.inr rfl)) b,by decide⟩

lemma size_ok {z n : ℕ} (hz : 2≤z) (hu : z^16500 ≤ n) :
    10*(540*z^2048)^4 ≤ n.sqrt := by
  apply Nat.le_sqrt.mpr
  rw [← sq,mul_pow,mul_pow,mul_pow,← mul_assoc,← pow_mul,← pow_mul]
  have h : 10^2*(540^4)^2 ≤ z^116 :=
    le_trans (by decide : 10^2*(540^4)^2 ≤ 2^116) (Nat.pow_le_pow_left hz 116)
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← pow_mul,← pow_add]
  exact hu

lemma select_band {N n : ℕ} (hN : 0<N) (hn : 10*(540*N)^4 ≤ n.sqrt) :
    ∃ b : ℕ, (b=1 ∨ b=3) ∧ Root (6*b^4) ∧
      ∀ i < N, clearLine n (b*scaleI N i) ∧ 10*(b*scaleI N i)^4+5 ≤ 10*n.sqrt := by
  have h₀ (i : ℕ) (h : i<N) : scaleI N i ≤ 180*N ∧ 270*N ≤ 3*scaleI N i := by
    unfold scaleI;omega
  have h₁ : 10*(180*N)^4 ≤ 6*(270*N)^4 := by
    rw [mul_pow,mul_pow]
    linarith [Nat.zero_le (N^4)]
  have hwidth {t : ℕ} (ht : t ≤ 540*N) : 10*t^4+5 ≤ 10*n.sqrt := by
    have := Nat.pow_le_pow_left ht 4
    have : 0 < (540*N)^4 := by positivity
    omega
  by_cases h : 10*(180*N)^4 ≤ gap n
  · refine ⟨1,.inl rfl,⟨1,by decide⟩,fun i hi => ?_⟩
    have hci := (h₀ i hi).1
    rw [one_mul]
    exact ⟨.inr (le_trans (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hci 4)) h),hwidth (by omega)⟩
  refine ⟨3,.inr rfl,⟨101,by decide⟩,fun i hi => ?_⟩
  obtain ⟨hci,hci'⟩ := h₀ i hi
  exact ⟨.inl (le_trans (by omega : gap n ≤ 6*(270*N)^4)
    (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hci' 4))),hwidth (by omega)⟩

theorem abundant {n z : ℕ} (hn : 8388608 ≤ n) (hh : Hard n)
    (hz : 1≤z) (hu : z^16500 ≤ n) (M : ℕ) :
    max 2 (z^2020) ≤ (screened n M z).card := by
  classical
  by_cases he : z=1
  · subst z
    simpa only [one_pow,show max 2 (1:ℕ)=2 by decide] using two_lines hn hh M
  have hz' : 2≤z := by omega
  have hN : 0<z^2048 := by positivity
  obtain ⟨b,hb,hm,hs⟩ := select_band hN (size_ok hz' hu)
  obtain ⟨S,hcard,hS⟩ := many_avoid hz' hm n
  have hle : 2 ≤ z^2020 := hz'.trans (Nat.le_self_pow (by decide) _)
  rw [max_eq_right hle]
  refine hcard.trans (card_le_card_of_injOn (fun i => line (b*scaleI (z^2048) i)) ?_ ?_)
  · intro i hi
    obtain ⟨hi,hp⟩ := hS i hi
    obtain ⟨hl,hw⟩ := hs i hi
    have hot : Odd (b*scaleI (z^2048) i) := by
      rw [Nat.odd_iff];unfold scaleI;rcases hb with rfl|rfl <;>omega
    have h5 : ¬5 ∣ b*scaleI (z^2048) i := by
      unfold scaleI;rcases hb with rfl|rfl <;>omega
    obtain ⟨hmem,hrem⟩ := line_kept hh hot h5 hw hl M
    refine mem_filter.mpr ⟨hmem,?_⟩
    intro p hpl hin hd
    apply hp p hpl hin
    rw [← hrem,mul_pow,← mul_assoc]
    simpa using (Nat.modEq_zero_iff_dvd.mpr hd).symm.add_right (6*b^4*scaleI (z^2048) i^4)
  intro i _ j _ h
  have he : b*scaleI (z^2048) i = b*scaleI (z^2048) j := congrArg Prod.fst h
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) he
  unfold scaleI at this
  omega

end A282161.Sum
