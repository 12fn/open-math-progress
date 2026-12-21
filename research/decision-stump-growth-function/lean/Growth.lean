import Orders

open Finset Function
namespace Stump
open scoped Classical
noncomputable section
variable {m l : ℕ}

def sides (x : Sample m l) : Finset (Finset (Fin m)) :=
  univ.filter fun s => realizable x s ∧ 1 ≤ s.card ∧ s.card < m

def parts (s : Finset (Fin m)) : Finset (Finset (Fin m)) := {s,sᶜ}

def splits (x : Sample m l) := (sides x).image parts
def binary (x : Sample m l) := insert ∅ (insert univ (sides x))
def width (m l j : ℕ) := min (2*l) (m.choose j)
def bound (m l : ℕ) := ∑ j ∈ Ico 1 m, width m l j

def row (x : Sample m l) (j : ℕ) := (sides x).filter (fun s => s.card = j)

lemma in_row {x : Sample m l} {j : ℕ} {s : Finset (Fin m)} (hj : j ∈ Ico 1 m) :
    s ∈ row x j ↔ realizable x s ∧ s.card = j := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hj
  simp only [row,sides,mem_filter,mem_univ,true_and]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega,by omega⟩,h.2⟩⟩

lemma reverse_side {x : Sample m l} {s : Finset (Fin m)} (hs : s ∈ sides x) :
    sᶜ ∈ sides x := by
  obtain ⟨a,b,c⟩ := (mem_filter.mp hs).2
  refine mem_filter.mpr ⟨mem_univ _,rev a,?_⟩
  rw [card_compl,Fintype.card_fin];omega

lemma upper (x : Sample m l) (j : ℕ) (hj : j ∈ Ico 1 m) :
    (row x j).card ≤ width m l j := by
  apply le_min
  · let D := fun i : Ix l => (row x j).filter fun s => ∃ t, side x i t = s
    have one : ∀ i, (D i).card ≤ 1 := by
      intro i
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨ma,u,eu⟩ := mem_filter.mp ha
      obtain ⟨mb,v,ev⟩ := mem_filter.mp hb
      have e := ((in_row hj).mp ma).2.trans ((in_row hj).mp mb).2.symm
      have h := side_chain x i u v
      rw [eu,ev] at h
      exact h.elim (fun s => eq_of_subset_of_card_le s e.ge)
        (fun s => (eq_of_subset_of_card_le s e.le).symm)
    have sub : row x j ⊆ univ.biUnion D := by
      intro s hs
      obtain ⟨i,hi⟩ := ((in_row hj).mp hs).1
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hs,hi⟩⟩
    exact (card_le_card sub).trans (card_biUnion_le.trans
      ((sum_le_sum fun i _ => one i).trans (by simp [Ix,mul_comm])))
  · have sub : row x j ⊆ univ.powersetCard j :=
      fun _ hs => mem_powersetCard.mpr ⟨subset_univ _,((in_row hj).mp hs).2⟩
    simpa using card_le_card sub

lemma tight {F : Table m l} (d : Good F 0 (m/2)) (j : ℕ) (hj : j ∈ Ico 1 m) :
    (row d.sample j).card = width m l j := by
  refine (upper _ j hj).antisymm ?_
  obtain ⟨lo,hi⟩ := mem_Ico.mp hj
  by_cases h : j ≤ m/2
  · rw [width,← d.count j (Nat.zero_le _) h]
    apply card_le_card
    intro s hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    exact (in_row hj).mpr ⟨d.realized h i,d.size _ (Nat.zero_le _) h i⟩
  · have h' : m-j ≤ m/2 := by omega
    rw [width,← Nat.choose_symm hi.le,← d.count _ (Nat.zero_le _) h']
    refine card_le_card_of_injOn (fun s => sᶜ) ?_ compl_injective.injOn
    intro s hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    refine (in_row hj).mpr ⟨rev (d.realized h' i),?_⟩
    rw [card_compl,Fintype.card_fin,d.size _ (Nat.zero_le _) h']
    omega

lemma rows (x : Sample m l) : (sides x).card = ∑ j ∈ Ico 1 m, (row x j).card :=
  card_eq_sum_card_fiberwise (f := Finset.card) (fun _ h => mem_Ico.mpr (mem_filter.mp h).2.2)

lemma pair_of_mem {s : Finset (Fin m)} {x : Sample m l} {a}
    (h : a ∈ splits x) (hs : s ∈ a) : s ∈ sides x ∧ parts s = a := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp h
  simp only [parts,mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl
  · exact ⟨hb,rfl⟩
  · exact ⟨reverse_side hb,by ext; simp [parts,or_comm]⟩

lemma twice (hm : 0 < m) (x : Sample m l) : 2*(splits x).card = (sides x).card := by
  have diff : ∀ s : Finset (Fin m), s ≠ sᶜ := by
    intro s h
    have : (⟨0,hm⟩ : Fin m) ∈ s ↔ (⟨0,hm⟩ : Fin m) ∉ s :=
      (congrArg (fun t => (⟨0,hm⟩ : Fin m) ∈ t) h).to_iff.trans mem_compl
    tauto
  have eq : (splits x).biUnion id = sides x := by
    ext s
    constructor
    · intro h
      obtain ⟨a,ha,hs⟩ := mem_biUnion.mp h
      exact (pair_of_mem ha hs).1
    · intro h
      exact mem_biUnion.mpr ⟨parts s,mem_image_of_mem _ h,by simp [parts]⟩
  have disj : (↑(splits x) : Set (Finset (Finset (Fin m)))).PairwiseDisjoint id := by
    intro a ha b hb ne
    exact disjoint_left.mpr fun s sa sb =>
      ne ((pair_of_mem ha sa).2.symm.trans (pair_of_mem hb sb).2)
  rw [← eq,card_biUnion disj]
  have two : ∀ a ∈ splits x, (id a).card = 2 := by
    intro a ha
    obtain ⟨s,_,rfl⟩ := mem_image.mp ha
    exact card_pair (diff s)
  rw [sum_congr rfl two]
  simp [mul_comm]

lemma constants (hm : 0 < m) (x : Sample m l) :
    (binary x).card = 2 + (sides x).card := by
  have h : (univ : Finset (Fin m)) ≠ ∅ := ne_empty_of_mem (mem_univ (⟨0,hm⟩ : Fin m))
  have a : (univ : Finset (Fin m)) ∉ sides x := by simp [sides]
  have b : (∅ : Finset (Fin m)) ∉ insert univ (sides x) := by simp [h.symm,sides]
  rw [binary,card_insert_of_notMem b,card_insert_of_notMem a]
  omega

theorem exact_counts (hm : 0 < m) (hl : 0 < l) :
    (∀ x : Sample m l, 2*(splits x).card ≤ bound m l ∧ (binary x).card ≤ 2 + bound m l) ∧
    ∃ x : Sample m l, Injective x ∧ 2*(splits x).card = bound m l ∧
      (binary x).card = 2 + bound m l ∧
      ∀ j ∈ Ico 1 m, (row x j).card = min (2*l) (m.choose j) := by
  constructor
  · intro x
    have h : (sides x).card ≤ bound m l := (rows x).trans_le (sum_le_sum (upper x))
    rw [twice hm,constants hm]
    exact ⟨h,Nat.add_le_add_left h 2⟩
  · obtain ⟨F,d⟩ := half_chains m hl
    have h : (sides d.sample).card = bound m l := (rows _).trans (sum_congr rfl (tight d))
    refine ⟨d.sample,d.distinct hl,?_,?_,tight d⟩
    · rw [twice hm,h]
    · rw [constants hm,h]

theorem theorem7 (hm : 0 < m) (hl : 0 < l) :
    IsGreatest {n : ℕ | ∃ x : Sample m l, Injective x ∧ (splits x).card = n}
      ((∑ j ∈ Ico 1 m, min (2*l) (m.choose j)) / 2) := by
  change IsGreatest _ (bound m l / 2)
  obtain ⟨up,x,hx,he,_⟩ := exact_counts hm hl
  refine ⟨⟨x,hx,by omega⟩,?_⟩
  rintro n ⟨y,_,rfl⟩
  have := (up y).1
  omega

theorem growth (hm : 0 < m) (hl : 0 < l) :
    IsGreatest {n : ℕ | ∃ x : Sample m l, Injective x ∧ (binary x).card = n}
      (2 + ∑ j ∈ Ico 1 m, min (2*l) (m.choose j)) := by
  obtain ⟨up,x,hx,_,he,_⟩ := exact_counts hm hl
  refine ⟨⟨x,hx,he⟩,?_⟩
  rintro n ⟨y,_,rfl⟩
  exact (up y).2

end
end Stump
#print axioms Stump.exact_counts
#print axioms Stump.theorem7
#print axioms Stump.growth
