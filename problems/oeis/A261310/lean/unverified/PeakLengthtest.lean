import PeakShape
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem three_length (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hs : S.card=3) (hf : ∀ x ∈ S, 1<x) : l.length ≤ 11 := by
  have hn : S.Nonempty := card_pos.mp (by omega)
  let R := S.max' hn
  have hr : R ∈ S := max'_mem _ _
  have hc : (S.erase R).card=2 := by rw [card_erase_of_mem hr];omega
  have hb : ∀ {d u}, Word d u → (∀ x ∈ u, x ∈ S.erase R) → u.length+1 ≤ 4 := by
    intro d u hu ha
    have := hu.size _ ha
    rw [hc,show bound 2 = 3 by decide] at this
    omega
  have he : ∃ p q, p<q ∧ S.erase R={p,q} := by
    obtain ⟨p,q,hpq,he⟩ := card_eq_two.mp hc
    rcases lt_or_gt_of_ne hpq with hh|hh
    · exact ⟨p,q,hh,he⟩
    exact ⟨q,p,hh,by rw [he,pair_comm]⟩
  obtain ⟨p,q,hpq,he⟩ := he
  have hp : p ∈ S.erase R := by simp [he]
  have hq : q ∈ S.erase R := by simp [he]
  have hq' : q < R := lt_of_le_of_ne (le_max' S _ (mem_erase.mp hq).2) (mem_erase.mp hq).1
  have ht := h.peak_twice (hf _ (mem_erase.mp hp).2) hpq hq' (by
    intro x hx hne
    have := mem_erase.mpr ⟨hne,hl x hx⟩
    simpa [he,pairLetters] using this)
  have := h.divide_at hl hb
  omega


theorem via_windows {k : ℕ} (h : Word c l) (hs : ∀ x ∈ l, x ∈ S)
    (ih : ∀ {d u}, Word d u → ∀ y ∈ S, (∀ x ∈ u, x ∈ S.erase y) → u.length ≤ k) :
    l.length ≤ k+S.card*(S.card-1)^k := by
    have sub (i) : window l k i ⊆ l :=
      fun {_} hx => List.drop_subset _ _ (List.take_subset _ _ hx)
    have hw (i) (hi : i ∈ range (l.length-k)) : (window l k i).length = k+1 := by
      rw [window,List.length_take,List.length_drop]
      have := mem_range.mp hi
      omega
    have hb (i) (hi : i ∈ range (l.length-k)) : l ⊆ window l k i := by
      intro y hy
      by_contra hn
      have hl := ((h.cut i).2.cut (k+1)).1
      have hh : (window l k i).length ≤ k :=
        ih hl y (hs _ hy) (by
          intro r hr
          refine mem_erase.mpr ⟨?_,hs r (sub i hr)⟩
          rintro rfl
          exact hn hr)
      rw [hw i hi] at hh
      exact Nat.not_succ_le_self k hh
    have hle : (range (l.length-k)).card ≤ (windows S k).card := by
      apply card_le_card_of_injOn (window l k)
      · exact fun i hi => mem_windows ((h.cut i).2.cut (k+1)).1
          (fun r hr => hs r (sub i hr)) (hw i hi)
      · intro i hi j hj he
        have := mem_range.mp hi
        have := mem_range.mp hj
        rcases lt_trichotomy i j with hh|hh|hh
        · exact False.elim (h.distinct_windows hh (by omega) (hb i hi) he)
        · exact hh
        · exact False.elim (h.distinct_windows hh (by omega) (hb j hj) he.symm)

    have hcard := hle.trans (count_windows S k)
    rw [card_range] at hcard
    omega

theorem four_length (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hs : S.card=4) (hf : ∀ x ∈ S, 1<x) : l.length ≤ 708599 := by
  apply (h.via_windows (k:=11) hl ?_).trans
  · rw [hs];decide
  intro d u hw y hy hv
  exact hw.three_length hv (by rw [card_erase_of_mem hy,hs])
    (fun x hx => hf _ (mem_erase.mp hx).2)

end ZeroSpacing.Word

