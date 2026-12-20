import Frame

noncomputable section
open Finset Module
open scoped Classical
set_option linter.unusedSectionVars false
namespace Nine
variable {K V : Type} [Field K] [Fintype K] [CharP K 3] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V] [Fintype V]
variable (q : Fintype.card K = 9) (g : Forms K V)
variable (small : ∀ x : V, x ≠ 0 → (zeros g x).card ≤ 5) (dim : finrank K V = 4)

include q small dim
lemma four {i j k l : I} (h : distinct3 i j k) (hl : apart i j k l)
    (gi : good g i) (gj : good g j) (gk : good g k) (gl : good g l)
    {d : V} (nd : d ≠ 0) (di : g i d = 0) (dj : g j d = 0) (dk : g k d = 0) :
    g l d ≠ 0 := by
  intro dl
  obtain ⟨a,b,c,ax⟩ := make_axes q g small dim h di dj dk
  obtain ⟨⟨ia,ib,ic,_⟩,⟨ja,jb,jc,_⟩,⟨ka,kb,kc,_⟩⟩ := id ax
  apply kill q g small dim h nd ax gi gj gk gl _ _ _ (Or.inl dl)
  · intro e
    obtain ⟨r,hr⟩ := triple_line q g small dim (show distinct3 l j k from
        ⟨hl.2.1,hl.2.2,h.2.2⟩) nd dl dj dk a e ja ka
    simp [hr,di] at ia
  · intro e
    obtain ⟨r,hr⟩ := triple_line q g small dim (show distinct3 l i k from
        ⟨hl.1,hl.2.2,h.2.1⟩) nd dl di dk b e ib kb
    simp [hr,dj] at jb
  · intro e
    obtain ⟨r,hr⟩ := triple_line q g small dim (show distinct3 l i j from
        ⟨hl.1,hl.2.1,h.1⟩) nd dl di dj c e ic jc
    simp [hr,dk] at kc

lemma finish {i j k l m : I} (h : distinct3 i j k) (hl : apart i j k l)
    (hm : apart i j k m) (ne : m ≠ l)
    (gi : good g i) (gj : good g j) (gk : good g k) (gl : good g l) (gm : good g m) : False := by
  have h3 : ({i,j,k} : Finset I).card = 3 := by simp [h.1,h.2.1,h.2.2]
  have hs := slice_card q g small dim _ h3.le
  rw [h3] at hs
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (slice g {i,j,k}).card by omega)
  simp only [mem_slice,insert_subset_iff,singleton_subset_iff,mem_zeros] at hd
  obtain ⟨nd,di,dj,dk⟩ := hd
  have dl := four q g small dim h hl gi gj gk gl nd di dj dk
  obtain ⟨a,b,c,ax⟩ := make_axes q g small dim h di dj dk
  obtain ⟨⟨ia,ib,ic,_⟩,⟨ja,jb,jc,_⟩,⟨ka,kb,kc,_⟩⟩ := id ax
  let P (v : V) := (projectTo g d l dl v).val
  have pa (v : V) : g l (P v) = 0 := (inU g).mp (projectTo g d l dl v).property
  have ax' : axes g i j k (P a) (P b) (P c) d := by
    simp [axes,P,projectTo,di,dj,dk,ia,ib,ic,ja,jb,jc,ka,kb,kc]
  obtain ⟨⟨ia',ib',ic',_⟩,⟨ja',jb',jc',_⟩,⟨ka',kb',kc',_⟩⟩ := id ax'
  apply kill q g small dim h nd ax' gi gj gk gm
  · exact four q g small dim (show distinct3 l j k from ⟨hl.2.1,hl.2.2,h.2.2⟩)
      ⟨ne,hm.2.1,hm.2.2⟩ gl gj gk gm (fun e => by simp [e] at ia') (pa a) ja' ka'
  · exact four q g small dim (show distinct3 l i k from ⟨hl.1,hl.2.2,h.2.1⟩)
      ⟨ne,hm.1,hm.2.2⟩ gl gi gk gm (fun e => by simp [e] at jb') (pa b) ib' kb'
  · exact four q g small dim (show distinct3 l i j from ⟨hl.1,hl.2.1,h.1⟩)
      ⟨ne,hm.1,hm.2.1⟩ gl gi gj gm (fun e => by simp [e] at kc') (pa c) ic' jc'
  · exact Or.inr (fun x y z => gl _ (by simp [pa]))

theorem impossible : False := by
  have h5 := five q g small dim
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 5) ≤ Fintype.card ↥(goodSet g) by simpa using h5)
  let i (r : Fin 5) := (f r).val
  have ok (r : Fin 5) : good g (i r) := (mem_filter.mp (f r).property).2
  have diff {r s : Fin 5} (ne : r ≠ s) : i r ≠ i s :=
    fun e => ne (f.injective (Subtype.ext e))
  refine finish q g small dim ?_ ?_ ?_ ?_ (ok 0) (ok 1) (ok 2) (ok 3) (ok 4)
  all_goals first | exact diff (by decide) | exact ⟨diff (by decide),diff (by decide),diff (by decide)⟩

omit q small dim in
/-- For any 29 coordinate maps on a four-dimensional message space
    over a field of nine elements, some nonzero message has ≥ 6 zeros. -/
theorem upper_bound (card : Fintype.card K = 9) (hdim : finrank K V = 4) :
    ∃ x : V, x ≠ 0 ∧ 6 ≤ (zeros g x).card := by
  by_contra! h
  exact impossible card g (fun x nx => Nat.le_of_lt_succ (h x nx)) hdim
#check @upper_bound
#print axioms upper_bound
end Nine
