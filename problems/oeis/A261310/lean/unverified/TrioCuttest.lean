import Stamps
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Trio
variable {S : Finset ℕ} {p r x y c t z v : ℕ} {l w u : List ℕ}

theorem enough_part (he : enough r x y (l++w) = true) : enough r x y l = true := by
  induction l generalizing x y with
  | nil => rfl
  | cons z l ih =>
    rw [List.cons_append,enough,Bool.and_eq_true] at he
    rw [enough,Bool.and_eq_true]
    exact ⟨he.1,ih he.2⟩

theorem timely_part (ht : timely t (l++w) = true) : timely t l = true := by
  induction l generalizing t with
  | nil => rfl
  | cons z l ih =>
    rw [List.cons_append,timely,Bool.and_eq_true] at ht
    rw [timely,Bool.and_eq_true]
    exact ⟨enough_part ht.1,ih ht.2⟩

theorem first_cut {P : ℕ → Prop} (h : ∃ x ∈ l, P x) :
    ∃ u x w, l=u++x::w ∧ P x ∧ ∀ y ∈ u, ¬P y := by
  induction l with
  | nil => simp at h
  | cons z l ih =>
    by_cases hz : P z
    · exact ⟨[],z,l,rfl,hz,by simp⟩
    obtain ⟨u,x,w,rfl,hx,hu⟩ := ih (by simpa [hz] using h)
    exact ⟨z::u,x,w,rfl,hx,by simpa using And.intro hz hu⟩

theorem near_cut {P : ℕ → Prop} (h : ∃ x ∈ l, P x) (hl : l.length ≤ 6) :
    ∃ u x w, l=u++x::w ∧ P x ∧
      (u.length ≤ 2 ∧ (∀ y ∈ u, ¬P y) ∨ w.length ≤ 2 ∧ (∀ y ∈ w, ¬P y)) := by
  obtain ⟨a,z,b,he,hz,_⟩ := first_cut h
  have h1 := congrArg List.length he
  simp only [List.length_append,List.length_cons] at h1
  by_cases hb : b.length ≤ 2
  · obtain ⟨w,x,u,hf,hx,hw⟩ := first_cut (P:=P) (l:=l.reverse) (by simpa)
    have hg := congrArg List.reverse hf
    simp at hg
    refine ⟨u.reverse,x,w.reverse,by simpa [List.append_assoc] using hg,hx,
      Or.inr ⟨?_,by simpa using hw⟩⟩
    rw [List.length_reverse]
    by_contra! hn
    have hm : z ∈ w := by
      have he' : b.reverse ++ z::a.reverse = w++x::u := by simpa [he] using hf
      have hh := congrArg (List.take (b.length+1)) he'
      have : z ∈ (b.reverse ++ z::a.reverse).take (b.length+1) := by
        rw [List.take_append]; simp
      rw [hh,List.take_append_of_le_length (by omega)] at this
      exact List.take_subset _ _ this
    exact hw _ hm hz
  · obtain ⟨u,x,w,hf,hx,hu⟩ := first_cut h
    refine ⟨u,x,w,hf,hx,Or.inl ⟨?_,hu⟩⟩
    by_contra! hn
    have hsub : z ∈ u := by
      rw [hf] at he
      have hh := congrArg (List.take (a.length+1)) he
      have : z ∈ (a ++ z::b).take (a.length+1) := by rw [List.take_append]; simp
      rw [←hh,List.take_append_of_le_length (by omega)] at this
      exact List.take_subset _ _ this
    exact hu _ hsub hz


theorem no_r {x : ℕ} (hf : usesPrimes (insert r S) x) (hn : ¬r ∣ x) : usesPrimes S x := by
  intro p hp hd
  rcases mem_insert.mp (hf p hp hd) with rfl|ha
  · exact (hn hd).elim
  exact ha

theorem Frame.find_r (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : 7 ≤ l.length) :
    ∃ u x w, l=u++x::w ∧ r ∣ x ∧ u.length ≤ 6 ∧ ∀ y ∈ u, usesPrimes S y := by
  have hq : ∃ x ∈ l, r ∣ x := by
    by_contra! hh
    have hv := h.six ht (h.two_comparable f.few (fun y hy => no_r (ha _ hy) (hh _ hy)))
    omega
  obtain ⟨u,x,w,rfl,hx,hu⟩ := first_cut hq
  have hb : ∀ y ∈ u, usesPrimes S y := fun y hy =>
    no_r (ha y (List.mem_append_left _ hy)) (hu _ hy)
  exact ⟨_,_,_,rfl,hx,h.split.1.six (timely_part ht) (h.split.1.two_comparable f.few hb),hb⟩

end ZeroSpacing.Trio

