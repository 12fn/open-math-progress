import Chains

open Finset
namespace Stump
variable {m l r : ℕ}

lemma pair_extra (hr : r = m/2) (R : Finset (Finset (Fin m)))
    (size : ∀ s ∈ R, s.card = r) (small : R.card ≤ 1) :
    ∃ g : Bool → Finset (Fin m), (∀ b, (g b).card = r) ∧
      Disjoint (g false) (g true) ∧ ∀ s ∈ R, g false = s := by
  have ex : ∃ a : Finset (Fin m), a.card = r ∧ ∀ s ∈ R, a = s := by
    rcases R.eq_empty_or_nonempty with h|⟨a,ha⟩
    · obtain ⟨a,_,he⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m))) (n := r)
        (by rw [card_univ,Fintype.card_fin];omega)
      exact ⟨a,he,by simp [h]⟩
    · exact ⟨a,size a ha,fun s hs => card_le_one.mp small a ha s hs⟩
  obtain ⟨a,ha,h⟩ := ex
  obtain ⟨b,hb,he⟩ := exists_subset_card_eq (s := aᶜ) (n := r)
    (by rw [card_compl,Fintype.card_fin];omega)
  exact ⟨fun z => if z then b else a,by rintro (_|_) <;> simp [ha,he],
    disjoint_left.mpr fun x hx hy => mem_compl.mp (hb hy) hx,h⟩

lemma saturate (hr : r = m/2) (h : m.choose r < 2*l) :
    ∃ F : Table m l, Good F 0 r := by
  let n := m.choose r / 2
  have hn : n < l := by unfold n; omega
  have top : ∃ A : Layer m n, (∀ i, (A i).card = r) ∧
      (∀ i, Disjoint (A (i,false)) (A (i,true))) ∧ (univ.image A).card = 2*n := by
    by_cases h₀ : n = 0
    · refine ⟨fun _ => ∅,?_,by simp,?_⟩
      · rintro ⟨i,b⟩; have := i.isLt; omega
      · have hu : (univ : Finset (Ix n)) = ∅ := by apply card_eq_zero.mp; simp [Ix,h₀]
        rw [hu,image_empty,card_empty,h₀,mul_zero]
    · have hle : 2*n ≤ m.choose r := by unfold n;omega
      obtain ⟨F,hF⟩ := through_middle hr (Nat.pos_of_ne_zero h₀) hle
      exact ⟨F r,hF.size r (Nat.zero_le _) le_rfl,hF.pair,
        (hF.count r (Nat.zero_le _) le_rfl).trans (min_eq_left hle)⟩
  obtain ⟨A,sz,pp,ca⟩ := top
  let P := (univ : Finset (Fin m)).powersetCard r
  have sub : univ.image A ⊆ P := by simp [P,image_subset_iff,mem_powersetCard,sz]
  have rest : (P \ univ.image A).card ≤ 1 := by
    rw [card_sdiff_of_subset sub,ca]
    have : P.card = m.choose r := by simp [P]
    unfold n; omega
  obtain ⟨g,gs,gp,gc⟩ := pair_extra hr _ (fun s hs =>
    (mem_powersetCard.mp (mem_sdiff.mp hs).1).2) rest
  let B : Layer m l := fun i => if h : i.1.val < n then A (⟨i.1.val,h⟩,i.2) else g i.2
  have sb : ∀ i, (B i).card = r := by
    intro i; unfold B; split
    · exact sz _
    · exact gs _
  have cb : Complete B r := by
    intro s es
    by_cases hs : s ∈ univ.image A
    · obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp hs
      exact ⟨(⟨i.val,lt_trans i.isLt hn⟩,b),by simp [B,i.isLt]⟩
    · refine ⟨(⟨n,hn⟩,false),?_⟩
      simpa [B] using gc s (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,es⟩,hs⟩)
  refine finish le_rfl hr.le h.le (F := fun _ => B) ⟨?_,?_,?_,?_⟩
  · intro j a b i; rw [le_antisymm b a];exact sb i
  · intro j a b;omega
  · intro i
    by_cases hi : i.val < n
    · simpa [B,hi] using pp ⟨i.val,hi⟩
    · simpa [B,hi] using gp
  · intro j a b;rw [le_antisymm b a,min_eq_right h.le]; exact (full_count sb).mp cb

theorem half_chains (m : ℕ) (hl : 0 < l) :
    ∃ F : Table m l, Good F 0 (m/2) := by
  rcases le_or_gt (2*l) (m.choose (m/2)) with h|h
  · exact through_middle rfl hl h
  · exact saturate rfl h

end Stump
