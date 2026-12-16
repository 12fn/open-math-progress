import J17
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

def Spaced (L : Finset ℕ) :=
  ∀ a ∈ L, 0 < a ∧ ∀ b ∈ L, b < a → 2*b ≤ a

theorem Spaced.sub (h : Spaced L) (hs : T ⊆ L) : Spaced T :=
  fun a ha => ⟨(h a (hs ha)).1,fun b hb => (h a (hs ha)).2 b (hs hb)⟩

theorem select (T : Finset ℕ) (ht : ∀ a ∈ T, 0 < a) :
    ∃ L ⊆ T, Spaced L ∧ ∀ b ∈ T, ∃ a ∈ L, a ≤ b ∧ b < 2*a := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h|h
    · exact ⟨∅,empty_subset _,by simp [Spaced],by simp [h]⟩
    let x := T.min' h
    have hx : x ∈ T := T.min'_mem h
    let U := T.filter fun z => 2*x ≤ z
    have hu : U ⊆ T := filter_subset ..
    have hc : U ⊂ T := ⟨hu, fun hs => by
      have := (mem_filter.mp (hs hx)).2
      have := ht x hx
      omega⟩
    obtain ⟨L,hl,hs,hcover⟩ := ih U hc (fun _ h => ht _ (hu h))
    have hxl (a) (ha : a ∈ L) : 2*x ≤ a := (mem_filter.mp (hl ha)).2
    refine ⟨insert x L,insert_subset hx (hl.trans hu),?_,?_⟩
    · intro a ha
      refine ⟨ht a (insert_subset hx (hl.trans hu) ha),?_⟩
      intro b hb he
      rcases mem_insert.mp ha with rfl|ha
      · have hh := min'_le T b (insert_subset hx (hl.trans hu) hb)
        exact False.elim (he.not_ge hh)
      rcases mem_insert.mp hb with rfl|hb
      · exact hxl a ha
      exact (hs a ha).2 b hb he
    intro b hb
    rcases lt_or_ge b (2*x) with hh|hh
    · exact ⟨x,mem_insert_self ..,min'_le T b hb,hh⟩
    obtain ⟨a,ha,ha'⟩ := hcover b (mem_filter.mpr ⟨hb,hh⟩)
    exact ⟨a,mem_insert_of_mem ha,ha'⟩

end
end A239428.Cyclic
