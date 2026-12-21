import Routes
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SetFamily.LYM

open Finset Function
namespace Stump
open scoped Classical
variable {m l r k : ℕ}
abbrev Ix (l : ℕ) := Fin l × Bool
abbrev Layer (m l : ℕ) := Ix l → Finset (Fin m)
abbrev Table (m l : ℕ) := ℕ → Layer m l

def Complete (F : Layer m l) (j : ℕ) := ∀ s, s.card = j → ∃ i, F i = s

structure Good (F : Table m l) (k r : ℕ) : Prop where
  size : ∀ j, k ≤ j → j ≤ r → ∀ i, (F j i).card = j
  nested : ∀ j, k ≤ j → j < r → ∀ i, F j i ⊆ F (j+1) i
  pair : ∀ i, Disjoint (F r (i,false)) (F r (i,true))
  count : ∀ j, k ≤ j → j ≤ r → (univ.image (F j)).card = min (2*l) (m.choose j)

lemma full_count {F : Layer m l} (size : ∀ i, (F i).card = k) :
    Complete F k ↔ (univ.image F).card = m.choose k := by
  have sub : univ.image F ⊆ univ.powersetCard k := by
    simp [image_subset_iff, mem_powersetCard, size]
  have eq : (univ.powersetCard k : Finset (Finset (Fin m))).card = m.choose k := by simp
  rw [← eq]
  constructor
  · intro h
    refine congrArg Finset.card (Subset.antisymm sub ?_)
    intro s hs
    obtain ⟨i,hi⟩ := h s (mem_powersetCard.mp hs).2
    exact mem_image.mpr ⟨i,mem_univ _,hi⟩
  · intro h s hs
    have sy : s ∈ univ.image F := by
      rw [eq_of_subset_of_card_le sub h.ge]
      exact mem_powersetCard.mpr ⟨subset_univ _,hs⟩
    exact (mem_image.mp sy).imp fun _ hi => hi.2

lemma choose_mono {a b : ℕ} (h : a ≤ b) (hb : b ≤ m/2) :
    m.choose a ≤ m.choose b := by
  induction b,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma hall_step (h : k < m/2) :
    ∃ f : {s : Finset (Fin m) // s.card = k} → Finset (Fin m),
      Injective f ∧ ∀ a, a.val ⊆ f a ∧ (f a).card = k+1 := by
  let L := {s : Finset (Fin m) // s.card = k}
  let t := fun a : L => (univ.powersetCard (k+1)).filter fun s => a.val ⊆ s
  suffices hh : ∀ s : Finset L, s.card ≤ (s.biUnion t).card by
    obtain ⟨f,hf,ha⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hh
    exact ⟨f,hf,fun a => ⟨(mem_filter.mp (ha a)).2,
      (mem_powersetCard.mp (mem_filter.mp (ha a)).1).2⟩⟩
  intro s
  apply le_of_mul_le_mul_right _ (Nat.succ_pos k)
  refine card_mul_le_card_mul (fun (a : L) b => a.val ⊆ b) ?_ ?_
  · intro a ha
    calc
      _ ≤ a.valᶜ.card := by rw [card_compl,Fintype.card_fin,a.property]; omega
      _ ≤ _ := by
        refine card_le_card_of_injOn _ ?_ (insert_inj_on' a.val)
        intro x hx
        have he : (insert x a.val).card = k+1 := by
          rw [card_insert_of_notMem (mem_compl.mp hx), a.property]
        exact (mem_bipartiteAbove _).mpr
          ⟨mem_biUnion.mpr ⟨a,ha,mem_filter.mpr
            ⟨mem_powersetCard.mpr ⟨subset_univ _,he⟩,subset_insert _ _⟩⟩,subset_insert _ _⟩
  · intro b hb
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hb
    have hc := (mem_powersetCard.mp (mem_filter.mp ha).1).2
    calc
      _ ≤ (b.powersetCard k).card := by
        refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
        intro x hx
        exact mem_powersetCard.mpr ⟨((mem_bipartiteBelow _).mp hx).2,x.property⟩
      _ = k+1 := by rw [card_powersetCard,hc,Nat.choose_succ_self_right]

lemma descend {F : Layer m l} (h : k < m/2) (size : ∀ i, (F i).card = k+1)
    (full : Complete F (k+1)) :
    ∃ B : Layer m l, (∀ i, B i ⊆ F i ∧ (B i).card = k) ∧ Complete B k := by
  obtain ⟨f,inj,hf⟩ := hall_step h
  choose g hg using fun i => exists_subset_card_eq (Nat.le_of_succ_le (size i).ge)
  let B := fun i => extend f Subtype.val (fun _ => g i) (F i)
  refine ⟨B,?_,?_⟩
  · intro i
    unfold B
    by_cases he : ∃ a, f a = F i
    · obtain ⟨a,ha⟩ := he
      rw [← ha,inj.extend_apply]
      exact ⟨(hf a).1,a.property⟩
    · rw [extend_apply' _ _ _ he]; exact hg i
  · intro s hs
    let a : {s : Finset (Fin m) // s.card = k} := ⟨s,hs⟩
    obtain ⟨i,hi⟩ := full (f a) (hf a).2
    exact ⟨i,by unfold B; rw [hi,inj.extend_apply]⟩

lemma finish (kr : k ≤ r) (hr : r ≤ m/2) (n : m.choose k ≤ 2*l)
    {F : Table m l} (hf : Good F k r) : ∃ B : Table m l, Good B 0 r := by
  induction k generalizing F with
  | zero => exact ⟨F,hf⟩
  | succ k ih =>
    have h := hf.size _ le_rfl kr
    have full := (full_count h).mpr ((hf.count _ le_rfl kr).trans (min_eq_right n))
    obtain ⟨G,hg,hfull⟩ := descend (by omega) h full
    let B : Table m l := fun j => if j = k then G else F j
    have ne : ∀ j, k < j → B j = F j := fun j h => if_neg h.ne'
    have nb := (Nat.choose_le_succ_of_lt_half_left (by omega : k < m/2)).trans n
    refine ih (by omega) nb (F := B) ⟨?_,?_,?_,?_⟩
    · intro j lo hi i
      rcases lo.eq_or_lt with rfl|lt
      · simpa [B] using (hg i).2
      · rw [ne j lt]; exact hf.size _ lt hi _
    · intro j lo hi i
      rw [ne (j+1) (by omega)]
      rcases lo.eq_or_lt with rfl|lt
      · simpa [B] using (hg i).1
      · rw [ne j lt]; exact hf.nested _ lt hi _
    · rw [ne _ kr]; exact hf.pair
    · intro j lo hi
      rcases lo.eq_or_lt with rfl|lt
      · rw [min_eq_right nb]
        simpa [B] using (full_count (fun i => (hg i).2)).mp hfull
      · rw [ne j lt]; exact hf.count _ lt hi

namespace Band.Routing
variable {p : Band} (d : Routing p)

lemma step_path {j : ℕ} (lo : p.k ≤ j) (hi : j < p.r) (s : p.Start) :
    p.label (d.path s j) ⊆ p.label (d.path s (j+1)) := by
  have hs := (d.covers j lo hi.le).1 s
  obtain ⟨a,h,st,_⟩ := d.forward hs.1 (hs.2.trans_lt hi)
  rw [path,if_neg (not_lt.mpr lo),advance,h]
  exact st.2

lemma high_size {j : ℕ} (lo : p.k < j) (hi : j ≤ p.r) (s : p.Start) :
    (p.label (d.path s j)).card = j := by
  have h := ((d.covers j lo.le hi).1 s).2
  cases e : d.path s j with
  | inl a => rw [e] at h; exact (lo.ne h).elim
  | inr a => rw [e] at h; exact h

lemma high_inj {j : ℕ} (lo : p.k < j) (hi : j ≤ p.r) :
    Injective (fun s => p.label (d.path s j)) := by
  obtain ⟨all,inj,_⟩ := d.covers j lo.le hi
  intro s t h
  apply inj
  have hs := (all s).2
  have ht := (all t).2
  cases es : d.path s j with
  | inl a => rw [es] at hs; exact (lo.ne hs).elim
  | inr a =>
    cases et : d.path t j with
    | inl b => rw [et] at ht; exact (lo.ne ht).elim
    | inr b =>
      simp only [es,et] at h ⊢
      exact congrArg Sum.inr (Subtype.ext h)

include d in
lemma chains (hl : p.t = 2*l) : ∃ F : Table p.m l, Good F p.k p.r := by
  obtain ⟨e,ep⟩ := d.paired hl
  have he : ∀ s, ∃ a, p.label (.inl s) ⊆ a ∧ a ⊆ p.label (d.path s (p.k+1)) ∧ a.card = p.k := by
    intro s
    have h := d.step_path le_rfl p.kr s
    rw [d.initial] at h
    exact exists_subsuperset_card_eq h (p.bounds (.inl s)).2.2
      (by rw [d.high_size (Nat.lt_succ_self p.k) p.kr]; omega)
  choose g hg using he
  let F : Table p.m l := fun j i => if j = p.k then g (e i) else p.label (d.path (e i) j)
  have base : F p.k = fun i => g (e i) := by simp [F]
  have up : ∀ j, p.k < j → F j = fun i => p.label (d.path (e i) j) := by
    intro j lt; simp [F,lt.ne']
  have sz : ∀ j, p.k ≤ j → j ≤ p.r → ∀ i, (F j i).card = j := by
    intro j lo hi i
    rcases lo.eq_or_lt with rfl|lt
    · rw [base]; exact (hg _).2.2
    · rw [up j lt]; exact d.high_size lt hi _
  refine ⟨F,sz,?_,?_,?_⟩
  · intro j lo hi i
    rw [up (j+1) (by omega)]
    rcases lo.eq_or_lt with rfl|lt
    · rw [base]; exact (hg _).2.1
    · rw [up j lt]; exact d.step_path lt.le hi _
  · rw [up _ p.kr]; exact ep
  · intro j lo hi
    rw [← hl]
    rcases lo.eq_or_lt with rfl|lt
    · rw [min_eq_right p.lower, ← full_count (sz _ le_rfl hi)]
      intro a ha
      obtain ⟨i,ei⟩ := e.surjective (.inr ⟨a,ha⟩)
      refine ⟨i,?_⟩
      simp only [base,ei]
      exact (eq_of_subset_of_card_le (hg (.inr ⟨a,ha⟩)).1
        ((hg _).2.2.trans ha.symm).le).symm
    · have inj : Injective (F j) := by rw [up _ lt]; exact (d.high_inj lt hi).comp e.injective
      rw [min_eq_left (p.upper _ lt hi),card_image_of_injective _ inj]
      simp [Ix,hl,mul_comm]

end Band.Routing

theorem through_middle (hr : r = m/2) (hl : 0 < l) (h : 2*l ≤ m.choose r) :
    ∃ F : Table m l, Good F 0 r := by
  have e : ∃ j, 2*l ≤ m.choose j := ⟨r,h⟩
  let j := Nat.find e
  have lo : 2*l ≤ m.choose j := Nat.find_spec e
  have hi : j ≤ r := Nat.find_min' e h
  have pos : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega,Nat.choose_zero_right] at lo
    omega
  have hk : m.choose (j-1) ≤ 2*l :=
    (lt_of_not_ge (Nat.find_min e (show j-1 < j by omega))).le
  let p : Band := ⟨m,r,j-1,2*l,by omega,by omega,even_two_mul _,hk,
    fun i li ui => lo.trans (choose_mono (by omega) (by omega))⟩
  obtain ⟨d⟩ := p.routed
  obtain ⟨F,hf⟩ := d.chains (l := l) rfl
  exact finish p.kr.le hr.le hk hf

end Stump
