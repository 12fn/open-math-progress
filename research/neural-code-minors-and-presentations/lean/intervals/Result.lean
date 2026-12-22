import Finite
namespace Neural
open Finset

theorem normalize {C : Code} (lo : Minor L C) (hi : Minor C H) :
    ∃ e : C.Row ≃ R, Good (move e C.tr) := by
  obtain ⟨f,hf,mf⟩ := hi
  obtain ⟨g,hg,mg⟩ := lo
  have a : Fintype.card C.Row ≤ Fintype.card R := Fintype.card_le_of_surjective f hf
  have b : Fintype.card R ≤ Fintype.card C.Row := Fintype.card_le_of_surjective g hg
  let u : H.Row ≃ C.Row :=
    Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).2 ⟨hf,le_antisymm b a⟩)
  let v : C.Row ≃ L.Row :=
    Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).2 ⟨hg,le_antisymm a b⟩)
  have hu := move_mono u.symm ((morph_iff u).mp mf)
  rw [move_inv] at hu
  have hv := move_mono (v.symm.trans u.symm) ((morph_iff v).mp mg)
  rw [move_comp,move_comp,move_inv] at hv
  let p : R ≃ R := v.symm.trans u.symm
  rw [← move_comp] at hv
  change move p B ⊆ move u.symm C.tr at hv
  rw [rigid p (hv.trans hu), move_id] at hv
  exact ⟨u.symm,hv,hu,move_closed _ C.cl⟩

theorem below {S T : F} {h : Good S} {k : Good T} (le : S ⊆ T) :
    Minor (code S h) (code T k) := by
  exact ⟨id, Function.surjective_id,fun s hs => ⟨s,le hs,fun _ => Iff.rfl⟩⟩

theorem unique_rep {S T : F} {h : Good S} {k : Good T}
    (eq : orbit (code S h) = orbit (code T k)) : S = T := by
  obtain ⟨p,hp⟩ := orbit_eq.mp eq
  change move (X := R) (Y := R) p S = T at hp
  have he := rigid p ((move_mono p h.1).trans (hp.le.trans k.2.1))
  rw [he,move_id] at hp
  exact hp

def rep (D : F) (hd : D ∈ opts) := code (B ∪ D) ⟨subset_union_left, allGood D hd⟩

theorem count (r : ℕ) : width L H r = (choices r).card := by
  unfold width
  rw [← Set.ncard_coe_finset]
  symm
  apply Set.ncard_congr (fun D hd => orbit (rep D (mem_filter.mp hd).1))
  · intro D hd
    obtain ⟨p,q⟩ := mem_filter.mp hd
    exact ⟨rep D p,below subset_union_left,below (allGood D p).1,q,rfl⟩
  · intro D E hd he eq
    have heq := unique_rep eq
    rw [← disj D (mem_filter.mp hd).1, ← disj E (mem_filter.mp he).1, heq]
  · rintro _ ⟨C,lo,hi,hr,rfl⟩
    obtain ⟨e,h⟩ := normalize lo hi
    obtain ⟨D,hd,eq⟩ := enumerate h
    have m : D ∈ choices r := by
      apply mem_filter.mpr
      refine ⟨hd,?_⟩
      rw [eq,move,card_image_of_injective _ (image_injective e.injective)]
      exact hr
    exact ⟨D,m,(orbit_eq.mpr ⟨e,eq.symm⟩).symm⟩

theorem profile : width L H 5 = 1 ∧ width L H 6 = 2 ∧ width L H 7 = 1 ∧
    width L H 8 = 2 ∧ width L H 9 = 1 := by
  simp only [count]
  exact sizes

def Unimodal (f : ℕ → ℕ) (l u : ℕ) :=
  ∃ k, l ≤ k ∧ k ≤ u ∧
    (∀ i j, l ≤ i → i ≤ j → j ≤ k → f i ≤ f j) ∧
    (∀ i j, k ≤ i → i ≤ j → j ≤ u → f j ≤ f i)

theorem counterexample : ∃ A Z : Code, Minor A Z ∧
    ¬ Unimodal (width A Z) (rank A) (rank Z) := by
  refine ⟨L,H,below bu,?_⟩
  rw [show rank L = 5 by decide +kernel, show rank H = 9 by decide +kernel]
  obtain ⟨_,h6,h7,h8,_⟩ := profile
  rintro ⟨k,_,_,inc,dec⟩
  rcases le_total 7 k with h|h
  · have := inc 6 7 (by decide) (by decide) h
    omega
  · have := dec 7 8 h (by decide) (by decide)
    omega
#print axioms realize
#print axioms iso_def
#print axioms rank_iso
#print axioms profile
#print axioms counterexample
end Neural
