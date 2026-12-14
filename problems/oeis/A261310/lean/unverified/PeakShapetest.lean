import PeakGap
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem one_shape (h : Word c l) (hl : ∀ r ∈ l, r=p) :
    l=[] ∨ l=[p] := by
  cases l with
  | nil => simp
  | cons r l =>
    have hr := hl r (by simp)
    cases l with
    | nil => simp [hr]
    | cons t l => exact absurd (hr.trans (hl t (by simp)).symm) h.different

theorem peak_forms (h : Word c (R::(u++R::l))) (hp : 1<p) (hq : p<q) (hr : q<R)
    (hu : ∀ x ∈ u, pairLetters p q x) :
    (u=[p,q] ∧ R+3=p+q) ∨ (u=[q,p] ∧ R+3=q+p) ∨
      (u=[p,q,p] ∧ R+4=2*p+q) := by
  have hl := h.next.split.1.size {p,q} (by simpa [pairLetters] using hu)
  rw [card_pair hq.ne] at hl
  have hd := h.gap_exact (hl.trans (show bound 2 ≤ 3 by decide)) (by
    intro z hz
    rcases hu z hz with rfl|rfl <;> omega)
  have hw := h.next.split.1
  by_cases hh : q ∈ u
  · obtain ⟨a,b,rfl,hne⟩ := stride_first hh
    have hv := hw.split.2.pair_unique hp hq (fun z hz => hu z (by simp [hz]))
    have h1 := hw.split.1.one_shape (p:=p) (by
      intro r hr
      exact (hu r (by simp [hr])).resolve_right (by rintro rfl;contradiction))
    have h2 := hw.split.2.next.one_shape (p:=p) (by
      intro r hr
      exact (hu r (by simp [hr])).resolve_right (by rintro rfl;contradiction))
    rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;>
      simp [distance] at hd ⊢ <;> omega
  have := hw.only_one (p:=p) (fun z hz => (hu _ hz).resolve_right (by rintro rfl;contradiction))
    (by omega)
  omega

theorem same_gap (h : Word c (R::(u++R::(u++R::l)))) : False := by
  have hu : Word c ((R::u)++((R::u)++R::l)) := h
  exact hu.split.1.no_repeat (by simp) hu.split.1 hu.split.2.split.1 (by simp)


theorem no_three_peaks (h : Word c (R::(u++R::(v++R::l))))
    (hp : 1<p) (hq : p<q) (hr : q<R) (hu : ∀ x ∈ u, pairLetters p q x)
    (hv : ∀ x ∈ v, pairLetters p q x) : False := by
  have h1 := h.peak_forms hp hq hr hu
  have h2 := h.next.split.2.peak_forms hp hq hr hv
  rcases h1 with ⟨rfl,ha⟩|⟨rfl,ha⟩|⟨rfl,ha⟩ <;>
    rcases h2 with ⟨rfl,hb⟩|⟨rfl,hb⟩|⟨rfl,hb⟩
  · exact h.same_gap
  · exact crossed_impossible (x:=p) (y:=q) h ha
  · omega
  · exact crossed_impossible (x:=q) (y:=p) h ha
  · exact h.same_gap
  · omega
  · omega
  · omega
  · exact h.same_gap

theorem peak_twice (h : Word c l) (hp : 1<p) (hq : p<q) (hr : q<R)
    (hl : ∀ x ∈ l, x ≠ R → pairLetters p q x) : l.count R ≤ 2 := by
  by_contra! hh
  obtain ⟨a,b,rfl,ha⟩ := stride_first (List.count_pos_iff.mp (by omega : 0<l.count R))
  rw [List.count_append,List.count_eq_zero_of_not_mem ha,List.count_cons_self] at hh
  obtain ⟨u,d,rfl,hu⟩ := stride_first (List.count_pos_iff.mp (by omega : 0<b.count R))
  rw [List.count_append,List.count_eq_zero_of_not_mem hu,List.count_cons_self] at hh
  obtain ⟨v,e,rfl,hv⟩ := stride_first (List.count_pos_iff.mp (by omega : 0<d.count R))
  apply h.split.2.no_three_peaks hp hq hr
  · exact fun x hx => hl x (by simp [hx]) (by rintro rfl;contradiction)
  exact fun x hx => hl x (by simp [hx]) (by rintro rfl;contradiction)

end ZeroSpacing.Word

